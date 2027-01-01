//! The device: adapter choice, precision, the compiled interpreter, and the buffers of one
//! conversion.

use super::program::Encoded;
use super::shader::{self, Product};
use std::fmt;
use std::sync::{mpsc, Arc, Mutex, OnceLock, PoisonError};

/// The number format the shaders compute in.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Precision {
    /// Native `f64`: needs `SHADER_F64`, which Vulkan on NVIDIA and AMD has, Metal and DX12 do
    /// not.
    Float64,
    /// Double-float: two `f32` per number, about 48 bits of mantissa. Runs everywhere.
    DoubleFloat,
}

/// Which adapter to ask the system for.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum Power {
    /// The discrete GPU when there is one.
    #[default]
    HighPerformance,
    /// The integrated GPU when there is one.
    LowPower,
}

/// How a block of points travels to the device and back.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Transfer {
    /// The buffers the shader reads and writes are mapped: a point is written once, into the
    /// memory the shader reads, and read once from the memory it wrote. Needs
    /// `MAPPABLE_PRIMARY_BUFFERS`; right when the GPU shares the memory of the CPU.
    Mapped,
    /// Through a staging buffer each way, as WebGPU does: every device.
    Staged,
}

/// How a [`GpuContext`] is made and when it is worth using.
#[derive(Clone, Debug)]
#[non_exhaustive]
pub struct GpuOptions {
    /// `None` takes the best the device offers: `f64` where it has it, double-float otherwise.
    pub precision: Option<Precision>,
    /// Adapter preference.
    pub power: Power,
    /// A call with fewer points than this runs on the CPU: a trip to the device has a floor, 0.4
    /// ms on an Apple M1 Max, which is what one core takes for about ten thousand UTM points.
    /// The right value depends on the device and the transform, measure it with
    /// `proj-rs-gpu-bench`.
    pub min_points: usize,
    /// Points per dispatch. Two dispatches are in flight during a call, each with an input and an
    /// output buffer of `16 * chunk_points` bytes. The context keeps them for the next call
    /// ([`GpuContext::release_buffers`] frees them). Capped by the limits of the device.
    pub chunk_points: usize,
    /// `None` takes [`Transfer::Mapped`] on a device that shares its memory with the CPU
    /// (integrated GPU, Apple silicon) and [`Transfer::Staged`] on any other.
    pub transfer: Option<Transfer>,
    /// Threads that write a block to the device format and read it back, the part of a call the
    /// CPU does. `0` takes up to four of the cores of the machine.
    pub threads: usize,
}

impl Default for GpuOptions {
    fn default() -> Self {
        Self {
            precision: None,
            power: Power::default(),
            min_points: 1 << 16,
            chunk_points: 1 << 19,
            transfer: None,
            threads: 0,
        }
    }
}

impl GpuOptions {
    /// Compute in `precision` instead of the best the device offers.
    #[must_use]
    pub fn with_precision(mut self, precision: Precision) -> Self {
        self.precision = Some(precision);
        self
    }

    /// Prefer the adapter of `power`.
    #[must_use]
    pub fn with_power(mut self, power: Power) -> Self {
        self.power = power;
        self
    }

    /// Calls under `min_points` run on the CPU. `0` sends every call to the GPU.
    #[must_use]
    pub fn with_min_points(mut self, min_points: usize) -> Self {
        self.min_points = min_points;
        self
    }

    /// Points per dispatch.
    #[must_use]
    pub fn with_chunk_points(mut self, chunk_points: usize) -> Self {
        self.chunk_points = chunk_points;
        self
    }

    /// Write and read the blocks on `threads` threads. `1` keeps the call on its own thread.
    #[must_use]
    pub fn with_threads(mut self, threads: usize) -> Self {
        self.threads = threads;
        self
    }

    /// Move the blocks by `transfer` instead of the one the device suggests.
    #[must_use]
    pub fn with_transfer(mut self, transfer: Transfer) -> Self {
        self.transfer = Some(transfer);
        self
    }
}

/// Why a [`GpuContext`] could not be made.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum GpuError {
    /// No adapter: no GPU, no driver, or no software Vulkan.
    NoAdapter(String),
    /// The adapter refused the device.
    Device(String),
    /// [`Precision::Float64`] was asked and the adapter has no `SHADER_F64`.
    Float64Unavailable,
    /// The shader or its pipeline was refused, or double-float failed its self-check.
    Unusable(String),
}

impl fmt::Display for GpuError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NoAdapter(why) => write!(f, "no GPU adapter: {why}"),
            Self::Device(why) => write!(f, "the GPU device was refused: {why}"),
            Self::Float64Unavailable => f.write_str("the adapter has no 64-bit float in shaders"),
            Self::Unusable(why) => write!(f, "no usable GPU precision: {why}"),
        }
    }
}

impl std::error::Error for GpuError {}

/// A GPU device with the interpreter compiled for one precision.
///
/// Make one and keep it: creating it compiles the shader, and it keeps the buffers of a call for
/// the next one. It is `Send + Sync`; calls from several threads share the device.
pub struct GpuContext {
    link: Link,
    pipeline: wgpu::ComputePipeline,
    options: GpuOptions,
    chunk_points: usize,
    adapter: String,
    backend: String,
    /// The buffers of the last calls, at most [`IN_FLIGHT`] sets.
    pool: Mutex<Vec<Slot>>,
}

impl fmt::Debug for GpuContext {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("GpuContext")
            .field("adapter", &self.adapter)
            .field("backend", &self.backend)
            .field("precision", &self.link.precision)
            .field("transfer", &self.link.transfer)
            .field("chunk_points", &self.chunk_points)
            .finish_non_exhaustive()
    }
}

/// Workgroup size of the interpreter, `@workgroup_size(64)`.
const GROUP: usize = 64;

/// Blocks on the device at once: the next block is written while the device computes this one.
pub(crate) const IN_FLIGHT: usize = 2;

/// Bytes of one point on the device, in either precision.
pub(crate) const POINT: usize = 16;

/// Room for the constants and the instructions of a program in a slot. A longer program gets a
/// slot of its own size.
const PARAMS_BYTES: usize = 4096;
const PROGRAM_BYTES: usize = 1024;

impl GpuContext {
    /// The default adapter, [`GpuOptions::default`].
    ///
    /// # Errors
    ///
    /// [`GpuError`] when no adapter, device or precision works.
    pub fn new() -> Result<Self, GpuError> {
        Self::with_options(GpuOptions::default())
    }

    /// The context of the process, [`GpuOptions::default`], made at the first call and kept:
    /// the adapter, the device and the compiled shader are paid once, whoever asks.
    ///
    /// # Errors
    ///
    /// The [`GpuError`] of the first call, kept as the context would be.
    pub fn shared() -> Result<&'static Self, &'static GpuError> {
        static SHARED: OnceLock<Result<GpuContext, GpuError>> = OnceLock::new();
        SHARED.get_or_init(Self::new).as_ref()
    }

    /// A context with `options`.
    ///
    /// # Errors
    ///
    /// [`GpuError`] when no adapter, device or precision works.
    pub fn with_options(options: GpuOptions) -> Result<Self, GpuError> {
        let instance = wgpu::Instance::default();
        let power_preference = match options.power {
            Power::HighPerformance => wgpu::PowerPreference::HighPerformance,
            Power::LowPower => wgpu::PowerPreference::LowPower,
        };
        let adapter = pollster::block_on(instance.request_adapter(&wgpu::RequestAdapterOptions {
            power_preference,
            ..Default::default()
        }))
        .map_err(|error| GpuError::NoAdapter(error.to_string()))?;
        let info = adapter.get_info();
        let has_f64 = adapter.features().contains(wgpu::Features::SHADER_F64);
        if options.precision == Some(Precision::Float64) && !has_f64 {
            return Err(GpuError::Float64Unavailable);
        }
        let want_f64 = has_f64 && options.precision != Some(Precision::DoubleFloat);
        let can_map = adapter
            .features()
            .contains(wgpu::Features::MAPPABLE_PRIMARY_BUFFERS);
        let shared_memory = matches!(
            info.device_type,
            wgpu::DeviceType::IntegratedGpu | wgpu::DeviceType::Cpu
        );
        let transfer = match options.transfer {
            Some(Transfer::Mapped) if !can_map => {
                return Err(GpuError::Device(
                    "the adapter cannot map the buffers a shader uses".to_owned(),
                ));
            }
            Some(transfer) => transfer,
            None if can_map && shared_memory => Transfer::Mapped,
            None => Transfer::Staged,
        };
        let mut required_features = wgpu::Features::empty();
        if want_f64 {
            required_features |= wgpu::Features::SHADER_F64;
        }
        if transfer == Transfer::Mapped {
            required_features |= wgpu::Features::MAPPABLE_PRIMARY_BUFFERS;
        }
        let (device, queue) = pollster::block_on(adapter.request_device(&wgpu::DeviceDescriptor {
            label: Some("proj-rs"),
            required_features,
            ..Default::default()
        }))
        .map_err(|error| GpuError::Device(error.to_string()))?;
        // An error no scope catches lands here, not in a panic: the call that finds it sends
        // its points to the CPU.
        let failures = Arc::new(Mutex::new(Failures::default()));
        let sink = Arc::clone(&failures);
        device.on_uncaptured_error(Arc::new(move |error: wgpu::Error| {
            let mut failures = sink.lock().unwrap_or_else(PoisonError::into_inner);
            // verus-mirror:start gpu_count_failure
            failures.count += 1;
            // verus-mirror:end gpu_count_failure
            failures.last = error.to_string();
        }));
        let limits = device.limits();
        let chunk_points = fitting_points(
            options.chunk_points,
            limits.max_storage_buffer_binding_size,
            limits.max_compute_workgroups_per_dimension,
        );
        if chunk_points == 0 {
            return Err(GpuError::Unusable(
                "the storage buffers of the device do not hold one point".to_owned(),
            ));
        }
        let order: &[Precision] = if want_f64 {
            &[Precision::Float64, Precision::DoubleFloat]
        } else {
            &[Precision::DoubleFloat]
        };
        let mut link = Link {
            device,
            queue,
            precision: Precision::DoubleFloat,
            transfer,
            threads: match options.threads {
                0 => std::thread::available_parallelism().map_or(1, |cores| cores.get().min(4)),
                threads => threads,
            },
            failures,
        };
        let mut refused = Vec::new();
        for &precision in order {
            if options.precision.is_some_and(|asked| asked != precision) {
                continue;
            }
            link.precision = precision;
            match build(&link) {
                Ok(pipeline) => {
                    return Ok(Self {
                        link,
                        pipeline,
                        options,
                        chunk_points,
                        adapter: info.name,
                        backend: format!("{:?}", info.backend),
                        pool: Mutex::new(Vec::new()),
                    });
                }
                Err(why) => refused.push(format!("{precision:?}: {why}")),
            }
        }
        Err(GpuError::Unusable(refused.join("; ")))
    }

    /// The precision the shaders compute in.
    #[must_use]
    pub fn precision(&self) -> Precision {
        self.link.precision
    }

    /// How the blocks travel to the device and back.
    #[must_use]
    pub fn transfer(&self) -> Transfer {
        self.link.transfer
    }

    /// The adapter name the driver reports.
    #[must_use]
    pub fn adapter_name(&self) -> &str {
        &self.adapter
    }

    /// The graphics API in use: `Vulkan`, `Metal`, `Dx12`.
    #[must_use]
    pub fn backend(&self) -> &str {
        &self.backend
    }

    /// The options this context was made with.
    #[must_use]
    pub fn options(&self) -> &GpuOptions {
        &self.options
    }

    /// Threads that write and read a block.
    #[must_use]
    pub fn threads(&self) -> usize {
        self.link.threads
    }

    /// Points per dispatch after the limits of the device.
    #[must_use]
    pub fn chunk_points(&self) -> usize {
        self.chunk_points
    }

    /// Bytes the context keeps between calls: buffers of the device, and one copy of a block in
    /// the device format per buffer set.
    #[must_use]
    pub fn held_bytes(&self) -> usize {
        self.pool().iter().map(Slot::bytes).sum()
    }

    /// Frees the buffers kept for the next call. The next call makes its own again.
    pub fn release_buffers(&self) {
        self.pool().clear();
    }

    fn pool(&self) -> std::sync::MutexGuard<'_, Vec<Slot>> {
        self.pool.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// One conversion: `program` loaded in up to [`IN_FLIGHT`] slots of `capacity` points, taken
    /// from the buffers the context kept when they are large enough.
    pub(crate) fn session(
        &self,
        program: &Encoded,
        capacity: usize,
        slots: usize,
    ) -> Result<Session<'_>, String> {
        let capacity = capacity.clamp(1, self.chunk_points);
        let need = Room::of(program, capacity);
        let before = self.link.failures();
        // verus-mirror:start gpu_session_loop
        let mut kept = std::mem::take(&mut *self.pool());
        let mut taken = Vec::with_capacity(slots);
        while taken.len() < slots {
            let slot = match kept.iter().position(|slot| slot.room.holds(need)) {
                Some(at) => kept.swap_remove(at),
                None => Slot::new(&self.link, &self.pipeline, need)?,
            };
            let mut slot = slot;
            slot.load(&self.link, program);
            taken.push(slot);
        }
        // verus-mirror:end gpu_session_loop
        Ok(Session {
            context: self,
            before,
            instructions: u32::try_from(program.instructions.len()).map_err(|e| e.to_string())?,
            capacity,
            free: taken,
        })
    }
}

/// The points of a block: `asked`, one workgroup at least, within the bytes a buffer binds and the
/// workgroups of a dispatch. Zero when a buffer does not hold a point.
// verus-mirror:start gpu_fitting_points
fn fitting_points(asked: usize, binding_size: u64, workgroups: u32) -> usize {
    let bytes = usize::try_from(binding_size).unwrap_or(usize::MAX);
    let groups = usize::try_from(workgroups).unwrap_or(usize::MAX);
    asked
        .max(GROUP)
        .min(bytes / POINT)
        .min(groups.saturating_mul(GROUP))
}
// verus-mirror:end gpu_fitting_points

/// The device and what every transfer needs to know about it.
struct Link {
    device: wgpu::Device,
    queue: wgpu::Queue,
    precision: Precision,
    transfer: Transfer,
    threads: usize,
    /// The errors no scope caught, see [`GpuContext::with_options`].
    failures: Arc<Mutex<Failures>>,
}

/// The errors a device reported. An error does not say which work it is of, so every session open
/// when it comes takes it as its own.
#[derive(Default)]
struct Failures {
    count: u64,
    last: String,
}

impl Link {
    /// The errors so far, for a later [`Self::failed`].
    fn failures(&self) -> u64 {
        self.failures
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .count
    }

    /// The error the device reported past the first `before`, if any.
    fn failed(&self, before: u64) -> Result<(), String> {
        let failures = self.failures.lock().unwrap_or_else(PoisonError::into_inner);
        if failures.count > before {
            Err(failures.last.clone())
        } else {
            Ok(())
        }
    }

    fn wait(&self, submission: Option<wgpu::SubmissionIndex>) -> Result<(), String> {
        self.device
            .poll(wgpu::PollType::Wait {
                submission_index: submission,
                timeout: None,
            })
            .map(|_| ())
            .map_err(|error| error.to_string())
    }
}

/// The interpreter pipeline of the precision of `link`. Double-float must first prove it still
/// does exact arithmetic on this driver, with the fused product when the driver has a real one.
fn build(link: &Link) -> Result<wgpu::ComputePipeline, String> {
    let products: &[Product] = match link.precision {
        Precision::DoubleFloat => &[Product::Fma, Product::Dekker],
        Precision::Float64 => &[Product::Dekker],
    };
    let mut refused = Vec::new();
    for &product in products {
        let before = link.failures();
        let module = link
            .device
            .create_shader_module(wgpu::ShaderModuleDescriptor {
                label: Some("proj-rs interpreter"),
                source: wgpu::ShaderSource::Wgsl(shader::source(link.precision, product).into()),
            });
        let make = |entry: &str| {
            link.device
                .create_compute_pipeline(&wgpu::ComputePipelineDescriptor {
                    label: Some(entry),
                    layout: None,
                    module: &module,
                    entry_point: Some(entry),
                    compilation_options: wgpu::PipelineCompilationOptions::default(),
                    cache: None,
                })
        };
        if link.precision == Precision::DoubleFloat {
            // The self-check first: the interpreter is compiled once, with the product that
            // passed.
            let canary = make("canary");
            let exact = link
                .failed(before)
                .and_then(|()| double_float_exact(link, &canary));
            let why = match exact {
                Ok(true) => None,
                Ok(false) => {
                    Some("two_sum or two_prod is not exact: the driver reassociates".to_owned())
                }
                Err(why) => Some(why),
            };
            if let Some(why) = why {
                refused.push(format!("{product:?}: {why}"));
                continue;
            }
        }
        let pipeline = make("main");
        match link.failed(before) {
            Ok(()) => return Ok(pipeline),
            Err(why) => refused.push(format!("{product:?}: {why}")),
        }
    }
    Err(refused.join("; "))
}

/// The self-check of the double-float: `two_sum(1, 2^-30)` must be `(1, 2^-30)` and
/// `two_prod(1 + 2^-12, 1 + 2^-12)` must be `(1 + 2^-11, 2^-24)`. A driver that reassociates
/// floating-point operations (fast-math) returns zero for the error terms.
fn double_float_exact(link: &Link, canary: &wgpu::ComputePipeline) -> Result<bool, String> {
    let program = Encoded {
        instructions: vec![[u32::MAX, 0, 0, 0]],
        constants: vec![0.0],
    };
    let before = link.failures();
    let mut slot = Slot::new(link, canary, Room::of(&program, 2))?;
    slot.load(link, &program);
    let tiny = 2f64.powi(-30);
    let step = 1.0 + 2f64.powi(-12);
    let flight = slot.send(link, 1, &|_| [1.0 + tiny, step], 1)?;
    let (_, got) = flight.receive(link, before, |bytes| {
        bytes
            .first_chunk()
            .map(|point| decode(link.precision, point))
    })?;
    let want = [1.0 + tiny, 1.0 + 2f64.powi(-11) + 2f64.powi(-24)];
    Ok(got.flatten() == Some(want))
}

/// What a slot has room for.
#[derive(Clone, Copy)]
struct Room {
    points: usize,
    params: usize,
    program: usize,
}

impl Room {
    // verus-mirror:start gpu_room_of
    fn of(program: &Encoded, points: usize) -> Self {
        // A constant is 8 bytes in either precision: an `f64`, or two `f32`.
        Self {
            points,
            params: (program.constants.len() * 8).max(PARAMS_BYTES),
            program: (program.instructions.len() * 16).max(PROGRAM_BYTES),
        }
    }
    // verus-mirror:end gpu_room_of

    fn holds(self, need: Self) -> bool {
        self.points >= need.points && self.params >= need.params && self.program >= need.program
    }
}

/// The buffers and the bind group of one block on the device.
struct Slot {
    room: Room,
    params: wgpu::Buffer,
    instructions: wgpu::Buffer,
    input: wgpu::Buffer,
    output: wgpu::Buffer,
    status: wgpu::Buffer,
    count: wgpu::Buffer,
    /// [`Transfer::Staged`]: the copy of the output the CPU reads.
    read: Option<wgpu::Buffer>,
    status_read: wgpu::Buffer,
    bind: wgpu::BindGroup,
    pipeline: wgpu::ComputePipeline,
    /// [`Transfer::Mapped`]: the answer to the request to map `input` again, sent with the
    /// dispatch that reads it. `None` when no request is out.
    remap: Option<mpsc::Receiver<Result<(), wgpu::BufferAsyncError>>>,
    /// The block in the device format, written by the threads before it is copied to the device.
    scratch: Vec<u8>,
    /// Sixteen zero bytes on the device: the status word is cleared by a copy in the command
    /// buffer of the dispatch, not by an upload of its own.
    zero: wgpu::Buffer,
    /// What `params`, `instructions` and `count` hold: a call that repeats the last one uploads
    /// none of them.
    loaded: Loaded,
}

/// The small buffers of a slot as they are on the device.
#[derive(Default)]
struct Loaded {
    constants: Vec<u8>,
    instructions: Vec<[u32; 4]>,
    header: [u32; 4],
}

fn entry(binding: u32, buffer: &wgpu::Buffer) -> wgpu::BindGroupEntry<'_> {
    wgpu::BindGroupEntry {
        binding,
        resource: buffer.as_entire_binding(),
    }
}

fn buffer(device: &wgpu::Device, size: usize, usage: wgpu::BufferUsages) -> wgpu::Buffer {
    device.create_buffer(&wgpu::BufferDescriptor {
        label: None,
        size: u64::try_from(size).unwrap_or(u64::MAX),
        usage,
        // A buffer the CPU writes first is born mapped: no request, no wait.
        mapped_at_creation: usage.contains(wgpu::BufferUsages::MAP_WRITE),
    })
}

/// A map request and the channel its answer comes on.
fn map(
    buffer: &wgpu::Buffer,
    mode: wgpu::MapMode,
    bytes: u64,
) -> mpsc::Receiver<Result<(), wgpu::BufferAsyncError>> {
    let (tx, rx) = mpsc::channel();
    buffer.slice(..bytes).map_async(mode, move |result| {
        let _ = tx.send(result);
    });
    rx
}

fn mapped(answer: &mpsc::Receiver<Result<(), wgpu::BufferAsyncError>>) -> Result<(), String> {
    answer
        .recv()
        .map_err(|error| error.to_string())?
        .map_err(|error| error.to_string())
}

/// The 16 bytes of a point on the device.
#[inline]
fn encode(precision: Precision, [a, b]: [f64; 2]) -> [u8; POINT] {
    let mut bytes = [0; POINT];
    match precision {
        Precision::Float64 => {
            bytes[..8].copy_from_slice(&a.to_le_bytes());
            bytes[8..].copy_from_slice(&b.to_le_bytes());
        }
        Precision::DoubleFloat => {
            let (a, b) = (shader::split(a), shader::split(b));
            for (slot, part) in bytes
                .as_chunks_mut::<4>()
                .0
                .iter_mut()
                .zip([a.0, a.1, b.0, b.1])
            {
                slot.copy_from_slice(&part.to_le_bytes());
            }
        }
    }
    bytes
}

/// The point of 16 bytes of the device.
#[inline]
// verus-mirror:start gpu_decode
pub(crate) fn decode(precision: Precision, bytes: &[u8; POINT]) -> [f64; 2] {
    let (words, _) = bytes.as_chunks::<4>();
    match precision {
        Precision::Float64 => {
            let (doubles, _) = bytes.as_chunks::<8>();
            [
                f64::from_le_bytes(doubles[0]),
                f64::from_le_bytes(doubles[1]),
            ]
        }
        Precision::DoubleFloat => {
            let part = |at: usize| f64::from(f32::from_le_bytes(words[at]));
            [part(0) + part(1), part(2) + part(3)]
        }
    }
}
// verus-mirror:end gpu_decode

/// Points under which a block is written and read on the calling thread: starting a thread costs
/// more than it saves.
pub(crate) const THREAD_POINTS: usize = 1 << 15;

/// The parts a block of `count` points is cut into for the threads of `link`.
pub(crate) fn share(threads: usize, count: usize) -> usize {
    count
        .div_ceil(threads.min(count / THREAD_POINTS).max(1))
        .max(1)
}

/// `source(i)` for each of `count` points, in the device format, into `bytes`, on the threads of
/// `link`. The threads write plain memory: a view of device memory does not cross threads.
fn fill(link: &Link, bytes: &mut [u8], source: &(impl Fn(usize) -> [f64; 2] + Sync), count: usize) {
    let precision = link.precision;
    // verus-mirror:start gpu_fill
    let write = |part: &mut [u8], from: usize| {
        for (i, slot) in part.as_chunks_mut::<POINT>().0.iter_mut().enumerate() {
            slot.copy_from_slice(&encode(precision, source(from + i)));
        }
    };
    let share = share(link.threads, count);
    if share >= count {
        return write(bytes, 0);
    }
    std::thread::scope(|scope| {
        let write = &write;
        for (part, bytes) in bytes.chunks_mut(share * POINT).enumerate() {
            scope.spawn(move || write(bytes, part * share));
        }
    });
    // verus-mirror:end gpu_fill
}

impl Slot {
    fn new(link: &Link, pipeline: &wgpu::ComputePipeline, room: Room) -> Result<Self, String> {
        use wgpu::BufferUsages as U;
        let before = link.failures();
        let device = &link.device;
        // verus-mirror:start gpu_slot_size
        let bytes = room.points * POINT;
        // verus-mirror:end gpu_slot_size
        let direct = link.transfer == Transfer::Mapped;
        let params = buffer(device, room.params, U::STORAGE | U::COPY_DST);
        let instructions = buffer(device, room.program, U::STORAGE | U::COPY_DST);
        let input = if direct {
            buffer(device, bytes, U::STORAGE | U::MAP_WRITE)
        } else {
            buffer(device, bytes, U::STORAGE | U::COPY_DST)
        };
        let output = if direct {
            buffer(device, bytes, U::STORAGE | U::MAP_READ)
        } else {
            buffer(device, bytes, U::STORAGE | U::COPY_SRC)
        };
        let status = buffer(device, 16, U::STORAGE | U::COPY_DST | U::COPY_SRC);
        let count = buffer(device, 16, U::UNIFORM | U::COPY_DST);
        let read = (!direct).then(|| buffer(device, bytes, U::MAP_READ | U::COPY_DST));
        let status_read = buffer(device, 16, U::MAP_READ | U::COPY_DST);
        let zero = buffer(device, 16, U::COPY_SRC);
        let bind = device.create_bind_group(&wgpu::BindGroupDescriptor {
            label: None,
            layout: &pipeline.get_bind_group_layout(0),
            entries: &[
                entry(0, &params),
                entry(1, &input),
                entry(2, &output),
                entry(3, &count),
                entry(4, &instructions),
                entry(5, &status),
            ],
        });
        link.failed(before)?;
        Ok(Self {
            room,
            params,
            instructions,
            input,
            output,
            status,
            count,
            read,
            status_read,
            bind,
            pipeline: pipeline.clone(),
            remap: None,
            scratch: Vec::new(),
            zero,
            loaded: Loaded::default(),
        })
    }

    /// Memory of the slot: the buffers of the device, and the block in the device format.
    // verus-mirror:start gpu_slot_bytes
    fn bytes(&self) -> usize {
        let copies = if self.read.is_some() { 3 } else { 2 };
        self.room.points * POINT * copies
            + self.room.params
            + self.room.program
            + self.scratch.capacity()
    }
    // verus-mirror:end gpu_slot_bytes

    /// The constants and the instructions of `program`.
    fn load(&mut self, link: &Link, program: &Encoded) {
        let constants: Vec<u8> = match link.precision {
            Precision::Float64 => bytemuck::cast_slice::<f64, u8>(&program.constants).to_vec(),
            Precision::DoubleFloat => program
                .constants
                .iter()
                .flat_map(|&value| {
                    let (hi, lo) = shader::split(value);
                    let mut pair = [0; 8];
                    pair[..4].copy_from_slice(&hi.to_le_bytes());
                    pair[4..].copy_from_slice(&lo.to_le_bytes());
                    pair
                })
                .collect(),
        };
        if self.loaded.constants != constants {
            link.queue.write_buffer(&self.params, 0, &constants);
            self.loaded.constants = constants;
        }
        if self.loaded.instructions != program.instructions {
            link.queue.write_buffer(
                &self.instructions,
                0,
                bytemuck::cast_slice(&program.instructions),
            );
            self.loaded.instructions.clone_from(&program.instructions);
        }
    }

    /// Writes `count` points where the shader reads them: point `i` is `source(i)`.
    fn write(
        &mut self,
        link: &Link,
        source: &(impl Fn(usize) -> [f64; 2] + Sync),
        count: usize,
    ) -> Result<(), String> {
        // verus-mirror:start gpu_slot_write
        let size = u64::try_from(count * POINT).map_err(|e| e.to_string())?;
        self.scratch.resize(count * POINT, 0);
        fill(link, &mut self.scratch, source, count);
        // verus-mirror:end gpu_slot_write
        if link.transfer == Transfer::Mapped {
            if let Some(answer) = self.remap.take() {
                // The request went out with the last dispatch of this slot, which is over.
                link.device
                    .poll(wgpu::PollType::Poll)
                    .map_err(|error| error.to_string())?;
                mapped(&answer)?;
            }
            {
                let mut view = self
                    .input
                    .slice(..size)
                    .get_mapped_range_mut()
                    .map_err(|error| error.to_string())?;
                view.copy_from_slice(&self.scratch);
            }
            self.input.unmap();
        } else {
            let size = wgpu::BufferSize::new(size).ok_or("an empty block")?;
            let mut view = link
                .queue
                .write_buffer_with(&self.input, 0, size)
                .ok_or("the device refused the upload")?;
            view.copy_from_slice(&self.scratch);
        }
        Ok(())
    }

    /// `repeats` dispatches of `instructions` operations over `count` points, and what reads the
    /// result back.
    fn dispatch(
        &mut self,
        link: &Link,
        instructions: u32,
        count: usize,
        repeats: u32,
    ) -> Result<wgpu::SubmissionIndex, String> {
        let points = u32::try_from(count).map_err(|e| e.to_string())?;
        let header = [points, u32::MAX, instructions, 0];
        if self.loaded.header != header {
            link.queue
                .write_buffer(&self.count, 0, bytemuck::cast_slice(&header));
            self.loaded.header = header;
        }
        let mut encoder = link.device.create_command_encoder(&Default::default());
        encoder.copy_buffer_to_buffer(&self.zero, 0, &self.status, 0, 16);
        {
            let mut pass = encoder.begin_compute_pass(&Default::default());
            pass.set_pipeline(&self.pipeline);
            pass.set_bind_group(0, &self.bind, &[]);
            let groups = u32::try_from(count.div_ceil(GROUP)).map_err(|e| e.to_string())?;
            for _ in 0..repeats {
                pass.dispatch_workgroups(groups, 1, 1);
            }
        }
        if let Some(read) = &self.read {
            // verus-mirror:start gpu_copy_back_size
            let size = u64::try_from(count * POINT).map_err(|e| e.to_string())?;
            encoder.copy_buffer_to_buffer(&self.output, 0, read, 0, size);
            // verus-mirror:end gpu_copy_back_size
        }
        encoder.copy_buffer_to_buffer(&self.status, 0, &self.status_read, 0, 16);
        let submission = link
            .queue
            .submit([encoder.finish()])
            .ok_or("the device refused the dispatch")?;
        if link.transfer == Transfer::Mapped {
            // Answered when this dispatch is over: the input is then ready for the next block.
            // verus-mirror:start gpu_remap_size
            let whole = u64::try_from(self.room.points * POINT).map_err(|e| e.to_string())?;
            // verus-mirror:end gpu_remap_size
            self.remap = Some(map(&self.input, wgpu::MapMode::Write, whole));
        }
        Ok(submission)
    }

    /// The block on its way: written, dispatched, and its read-back asked for.
    fn send(
        mut self,
        link: &Link,
        instructions: u32,
        source: &(impl Fn(usize) -> [f64; 2] + Sync),
        count: usize,
    ) -> Result<Flight, String> {
        self.write(link, source, count)?;
        let submission = self.dispatch(link, instructions, count, 1)?;
        // verus-mirror:start gpu_sent_size
        let size = u64::try_from(count * POINT).map_err(|e| e.to_string())?;
        let data = map(
            // verus-mirror:end gpu_sent_size
            self.read.as_ref().unwrap_or(&self.output),
            wgpu::MapMode::Read,
            size,
        );
        let flag = map(&self.status_read, wgpu::MapMode::Read, 16);
        Ok(Flight {
            slot: self,
            submission,
            data,
            flag,
            size,
        })
    }
}

/// A block on the device.
pub(crate) struct Flight {
    slot: Slot,
    submission: wgpu::SubmissionIndex,
    data: mpsc::Receiver<Result<(), wgpu::BufferAsyncError>>,
    flag: mpsc::Receiver<Result<(), wgpu::BufferAsyncError>>,
    size: u64,
}

impl Flight {
    /// Waits for the block and gives its points to `read`, or `None` when the shader flagged a
    /// point it does not decide. The slot comes back for the next block. An error the device
    /// reported past the first `before` fails the block.
    fn receive<T>(
        self,
        link: &Link,
        before: u64,
        read: impl FnOnce(&[u8]) -> T,
    ) -> Result<(Slot, Option<T>), String> {
        link.wait(Some(self.submission))?;
        link.failed(before)?;
        mapped(&self.data)?;
        mapped(&self.flag)?;
        let slot = self.slot;
        let flagged = {
            let view = slot
                .status_read
                .slice(..)
                .get_mapped_range()
                .map_err(|error| error.to_string())?;
            // verus-mirror:start gpu_flag_read
            view[..4] != [0; 4]
            // verus-mirror:end gpu_flag_read
        };
        slot.status_read.unmap();
        let source = slot.read.as_ref().unwrap_or(&slot.output);
        let result = if flagged {
            None
        } else {
            let view = source
                .slice(..self.size)
                .get_mapped_range()
                .map_err(|error| error.to_string())?;
            Some(read(&view))
        };
        source.unmap();
        Ok((slot, result))
    }
}

/// What a block of points came to.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Block {
    /// The results were handed over.
    Done,
    /// A point the GPU cannot guarantee: nothing was handed over and the CPU takes the block.
    Flagged,
}

/// One conversion: its program, and the slots its blocks travel in.
pub(crate) struct Session<'a> {
    context: &'a GpuContext,
    /// [`Link::failures`] when the session began.
    before: u64,
    instructions: u32,
    capacity: usize,
    free: Vec<Slot>,
}

impl Session<'_> {
    /// Points per block.
    pub(crate) fn capacity(&self) -> usize {
        self.capacity
    }

    /// A slot is free for [`Self::send`].
    pub(crate) fn has_room(&self) -> bool {
        !self.free.is_empty()
    }

    /// The precision of the device: how [`decode`] reads the bytes of [`Self::receive`].
    pub(crate) fn precision(&self) -> Precision {
        self.context.link.precision
    }

    /// Sends `count` points to the device, point `i` being `source(i)`. Needs
    /// [`Self::has_room`].
    pub(crate) fn send(
        &mut self,
        source: &(impl Fn(usize) -> [f64; 2] + Sync),
        count: usize,
    ) -> Result<Flight, String> {
        if count > self.capacity {
            return Err("block larger than the session".to_owned());
        }
        let slot = self.free.pop().ok_or("no free slot")?;
        slot.send(&self.context.link, self.instructions, source, count)
    }

    /// Waits for `flight` and hands its bytes, [`POINT`] per point, to `read` when the shader
    /// decided every point.
    pub(crate) fn receive(
        &mut self,
        flight: Flight,
        read: impl FnOnce(&[u8]),
    ) -> Result<Block, String> {
        let (slot, done) = flight.receive(&self.context.link, self.before, read)?;
        self.free.push(slot);
        Ok(match done {
            Some(()) => Block::Done,
            None => Block::Flagged,
        })
    }

    /// Seconds for `repeats` dispatches of the program over `points`, which are uploaded once:
    /// the compute alone, with no transfer back. For the benchmark, not for conversion.
    pub(crate) fn time_dispatches(
        &mut self,
        points: &[[f64; 2]],
        repeats: u32,
    ) -> Result<f64, String> {
        // verus-mirror:start gpu_time_dispatches
        if points.len() > self.capacity {
            return Err("block larger than the session".to_owned());
        }
        let link = &self.context.link;
        let mut slot = self.free.pop().ok_or("no free slot")?;
        slot.write(link, &|i| points[i], points.len())?;
        // verus-mirror:end gpu_time_dispatches
        let start = std::time::Instant::now();
        let submission = slot.dispatch(link, self.instructions, points.len(), repeats)?;
        link.wait(Some(submission))?;
        let seconds = start.elapsed().as_secs_f64();
        link.failed(self.before)?;
        self.free.push(slot);
        Ok(seconds)
    }
}

impl Drop for Session<'_> {
    /// The slots that came back go to the context for the next call. One still in flight, after
    /// a failure, is dropped with its buffers.
    fn drop(&mut self) {
        let mut pool = self.context.pool();
        pool.append(&mut self.free);
        // The largest ones stay.
        pool.sort_by_key(|slot| std::cmp::Reverse(slot.room.points));
        pool.truncate(IN_FLIGHT);
    }
}
