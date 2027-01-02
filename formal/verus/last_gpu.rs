use vstd::prelude::*;

verus! {

global size_of usize == 8;

const GROUP: usize = 64;

const POINT: usize = 16;

spec const MOST_POINTS: int = 0x40_0000_0000;

struct Message;

#[verifier::external_body]
fn told<E>(error: E) -> Message {
    Message
}

fn to_u64(number: usize) -> (wide: Result<u64, Message>)
    ensures
        wide matches Ok(wide) ==> wide == number,
{
    Ok(number as u64)
}

#[verifier::external_body]
fn usize_or_max(number: u64) -> (size: usize)
    ensures
        size == number,
{
    usize::try_from(number).unwrap_or(usize::MAX)
}

// verus-mirror:start gpu_fitting_points
// prod: fn fitting_points(asked: usize, binding_size: u64, workgroups: u32) -> usize {
// verus-begin
fn fitting_points(asked: usize, binding_size: u64, workgroups: u32) -> (points: usize)
    ensures
        points <= MOST_POINTS,
        points * POINT <= binding_size,
{
// verus-end
    // prod: let bytes = usize::try_from(binding_size).unwrap_or(usize::MAX);
    // prod: let groups = usize::try_from(workgroups).unwrap_or(usize::MAX);
    let bytes = usize_or_max(binding_size); let groups = workgroups as usize; // verus
    asked
        .max(GROUP)
        .min(bytes / POINT)
        .min(groups.saturating_mul(GROUP))
}
// verus-mirror:end gpu_fitting_points

#[verifier::external_body]
fn share_of(threads: usize, count: usize) -> (share: usize)
    ensures
        share >= 1,
{
    unimplemented!()
}

#[verifier::external_body]
fn write_point(at: usize, point: [f64; 2]) {
}

#[verifier::external_body]
fn parts_of(length: usize, size: usize) -> (parts: usize)
    requires
        size > 0,
    ensures
        parts > 0 ==> (parts - 1) * size < length,
{
    length.div_ceil(size)
}

proof fn a_part_begins_in_the_block(part: int, parts: int, share: int, count: int)
    requires
        0 <= part < parts,
        share >= 1,
        (parts - 1) * (share * 16) < count * 16,
    ensures
        0 <= part * share < count,
        part * (share * 16) == 16 * (part * share),
{
    assert(part * (share * 16) == 16 * (part * share)) by (nonlinear_arith);
    assert(part * (share * 16) <= (parts - 1) * (share * 16)) by (nonlinear_arith)
        requires part <= parts - 1, share >= 1;
    assert(part * share >= 0) by (nonlinear_arith) requires part >= 0, share >= 1;
}

fn fill<F: Fn(usize) -> [f64; 2]>(bytes: usize, source: &F, count: usize, threads: usize)
    requires
        bytes == count * POINT,
        forall|i: usize| i < count ==> #[trigger] call_requires(source, (i,)),
{
    // verus-mirror:start gpu_fill
    // prod: let write = |part: &mut [u8], from: usize| {
    // verus-begin
    let write = |part: usize, from: usize|
        requires
            from + part / 16 <= count,
            forall|i: usize| i < count ==> #[trigger] call_requires(source, (i,)),
    {
    // verus-end
        // prod: for (i, slot) in part.as_chunks_mut::<POINT>().0.iter_mut().enumerate() {
        // verus-begin
        for i in 0..part / POINT
            invariant
                from + part / 16 <= count,
                forall|i: usize| i < count ==> #[trigger] call_requires(source, (i,)),
        {
        // verus-end
            // prod: slot.copy_from_slice(&encode(precision, source(from + i)));
            write_point(i, source(from + i)); // verus
        }
    };
    // prod: let share = share(link.threads, count);
    let share = share_of(threads, count); // verus
    if share >= count {
        return write(bytes, 0);
    }
    // prod: std::thread::scope(|scope| {
    // prod: let write = &write;
    // prod: for (part, bytes) in bytes.chunks_mut(share * POINT).enumerate() {
    // verus-begin
    let size = share * POINT;
    let parts = parts_of(bytes, size);
    for part in 0..parts
        invariant
            parts > 0 ==> (parts - 1) * size < bytes,
            size == share * POINT,
            share >= 1,
            bytes == count * POINT,
            forall|i: usize| i < count ==> #[trigger] call_requires(source, (i,)),
            forall|length: usize, from: usize| from + length / 16 <= count ==> #[trigger] call_requires(write, (length, from)),
    {
        proof { a_part_begins_in_the_block(part as int, parts as int, share as int, count as int); }
        let whole = bytes;
        let bytes = if whole - part * size < size { whole - part * size } else { size };
    // verus-end
            // prod: scope.spawn(move || write(bytes, part * share));
            write(bytes, part * share); // verus
        }
    // prod: });
    // verus-mirror:end gpu_fill
}

#[derive(Clone, Copy)]
struct Room {
    points: usize,
    params: usize,
    program: usize,
}

struct Slot {
    room: Room,
    copied: bool,
    scratch: Vec<u8>,
}

#[verifier::external_body]
fn buffer(size: usize) {
}

#[verifier::external_body]
fn resize(bytes: &mut Vec<u8>, size: usize)
    ensures
        final(bytes)@.len() == size,
{
    bytes.resize(size, 0);
}

spec fn fits(room: Room) -> bool {
    &&& room.points <= MOST_POINTS
    &&& room.params <= isize::MAX / 4
    &&& room.program <= isize::MAX / 4
}

fn new_slot(room: Room) -> usize
    requires
        fits(room),
{
        // verus-mirror:start gpu_slot_size
        let bytes = room.points * POINT;
        // verus-mirror:end gpu_slot_size
        bytes
}

impl Slot {
    // verus-mirror:start gpu_slot_bytes
    // prod: fn bytes(&self) -> usize {
    // verus-begin
    fn bytes(&self, capacity: usize) -> (bytes: usize)
        requires
            fits(self.room),
            capacity <= isize::MAX,
    {
    // verus-end
        // prod: let copies = if self.read.is_some() { 3 } else { 2 };
        let copies: usize = if self.copied { 3 } else { 2 }; // verus
        proof { assert(self.room.points * 16 * copies <= MOST_POINTS * 48) by (nonlinear_arith) requires 0 <= self.room.points <= MOST_POINTS, 0 <= copies <= 3; } // verus
        proof { assert(self.room.points * 16 <= MOST_POINTS * 16); } // verus
        self.room.points * POINT * copies
            + self.room.params
            + self.room.program
            // prod: + self.scratch.capacity()
            + capacity // verus
    }
    // verus-mirror:end gpu_slot_bytes

    fn write<F: Fn(usize) -> [f64; 2]>(&mut self, source: &F, count: usize, threads: usize) -> Result<(), Message>
        requires
            count <= MOST_POINTS,
            forall|i: usize| i < count ==> #[trigger] call_requires(source, (i,)),
    {
        // verus-mirror:start gpu_slot_write
        // prod: let size = u64::try_from(count * POINT).map_err(|e| e.to_string())?;
        let size = to_u64(count * POINT)?; // verus
        // prod: self.scratch.resize(count * POINT, 0);
        resize(&mut self.scratch, count * POINT); // verus
        // prod: fill(link, &mut self.scratch, source, count);
        fill(self.scratch.len(), source, count, threads); // verus
        // verus-mirror:end gpu_slot_write
        Ok(())
    }

    fn copy_back(&self, count: usize) -> Result<u64, Message>
        requires
            count <= MOST_POINTS,
    {
            // verus-mirror:start gpu_copy_back_size
            // prod: let size = u64::try_from(count * POINT).map_err(|e| e.to_string())?;
            // prod: encoder.copy_buffer_to_buffer(&self.output, 0, read, 0, size);
            let size = to_u64(count * POINT)?; // verus
            // verus-mirror:end gpu_copy_back_size
        Ok(size)
    }

    fn whole_block(&self) -> Result<u64, Message>
        requires
            fits(self.room),
    {
            // verus-mirror:start gpu_remap_size
            // prod: let whole = u64::try_from(self.room.points * POINT).map_err(|e| e.to_string())?;
            let whole = to_u64(self.room.points * POINT)?; // verus
            // verus-mirror:end gpu_remap_size
        Ok(whole)
    }

    fn sent(&self, count: usize) -> Result<u64, Message>
        requires
            count <= MOST_POINTS,
    {
        // verus-mirror:start gpu_sent_size
        // prod: let size = u64::try_from(count * POINT).map_err(|e| e.to_string())?;
        // prod: let data = map(
        let size = to_u64(count * POINT)?; // verus
        // verus-mirror:end gpu_sent_size
        Ok(size)
    }
}

struct Session {
    capacity: usize,
    free: Vec<Slot>,
}

impl Session {
    fn time_dispatches(&mut self, points: &[[f64; 2]], threads: usize) -> Result<Slot, Message>
        requires
            old(self).capacity <= MOST_POINTS,
    {
        // verus-mirror:start gpu_time_dispatches
        if points.len() > self.capacity {
            // prod: return Err("block larger than the session".to_owned());
            return Err(Message); // verus
        }
        // prod: let link = &self.context.link;
        // prod: let mut slot = self.free.pop().ok_or("no free slot")?;
        // prod: slot.write(link, &|i| points[i], points.len())?;
        // verus-begin
        let mut slot = match self.free.pop() { Some(slot) => slot, None => return Err(Message) };
        let source = |i: usize| -> [f64; 2] requires i < points@.len() { points[i] };
        slot.write(&source, points.len(), threads)?;
        // verus-end
        // verus-mirror:end gpu_time_dispatches
        Ok(slot)
    }
}

#[verifier::external_body]
fn any_set(flag: &[u8]) -> bool {
    flag != [0; 4]
}

fn flagged(view: &[u8]) -> bool
    requires
        view@.len() == 16,
{
            // verus-mirror:start gpu_flag_read
            // prod: view[..4] != [0; 4]
            any_set(&view[..4]) // verus
            // verus-mirror:end gpu_flag_read
}

struct GpuReport {
    gpu_points: usize,
    cpu_points: usize,
}

fn all_on_cpu(points: usize, report: GpuReport) -> (after: GpuReport)
    requires
        report.cpu_points == 0,
    ensures
        after.cpu_points == points,
{
    // verus-mirror:start gpu_all_on_cpu
    // prod: let count = points.len();
    let count = points; // verus
    // prod: let points = proj.fill_array(points, direction)?;
    // prod: Ok((
    // prod: points,
        GpuReport {
            cpu_points: report.cpu_points + count,
            // prod: fallback: report.fallback.or(Some(why)),
            ..report
        // prod: },
        } // verus
    // prod: ))
    // verus-mirror:end gpu_all_on_cpu
}

fn landed_parts(share: usize, window: usize) -> usize
    requires
        share <= MOST_POINTS,
{
        // verus-mirror:start gpu_land_parts
            // prod: .zip(bytes.chunks(share * POINT))
            let size = share * POINT; // verus
        // verus-mirror:end gpu_land_parts
        size
}

struct Failures {
    count: u64,
}

fn note_failure(failures: &mut Failures)
    requires
        old(failures).count < u64::MAX,
{
            // verus-mirror:start gpu_count_failure
            failures.count += 1;
            // verus-mirror:end gpu_count_failure
}

#[verifier::external_body]
fn signed_over_factorial(negative: bool, n: u32) -> f64 {
    unimplemented!()
}

fn alternating(first: u32) -> Vec<f64>
    requires
        first <= 3,
{
    let mut terms = Vec::new();
    // verus-mirror:start gpu_alternating
    // prod: let alternating = |first: u32| -> Vec<f64> {
        // prod: (0..8)
            // prod: .map(|j| {
            for j in 0..8u32 invariant first <= 3 { // verus
                // prod: let sign = if j % 2 == 0 { -1.0 } else { 1.0 };
                // prod: sign / factorial(2 * j + first)
                terms.push(signed_over_factorial(j % 2 == 0, 2 * j + first)); // verus
            // prod: })
            } // verus
            // prod: .collect()
    // prod: };
    // verus-mirror:end gpu_alternating
    terms
}

} // verus!

fn main() {}
