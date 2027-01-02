//! Remote grids replaced on their server while operations read them. No answer mixes two versions of a
//! file, and none keeps failing once the new version can be read (branch `claude/formal`: `formal/tla/ChunkCache.tla`,
//! `Reload.tla`, `TileCache.tla`, `Download.tla`). PROJ 9.9.1 compares the replies of a file with
//! what it knew when it opened it; here the bytes that come from a cache are compared too.
//!
//! The expected value of a point is that of an operation which has only ever read the new version.
#![cfg(feature = "network")]

use std::collections::HashMap;
use std::f64::consts::PI;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

#[path = "net_support/grids.rs"]
#[expect(dead_code, reason = "this test uses the GeoTIFF writers only")]
mod grids;
#[path = "net_support/mod.rs"]
#[expect(dead_code, reason = "this test does not look at the requests")]
mod net_support;

use proj_rs::{NetworkCallbacks, NetworkError, NetworkHandle, OpenReply, Proj, ProjBuilder};

const URL: &str = "https://foo/h.tif";

/// Serves one of several versions of a file, as an HTTP server would: each reply is of the version
/// of its time, whatever the handle.
struct Versions {
    files: Vec<Vec<u8>>,
    current: AtomicUsize,
    calls: AtomicUsize,
    /// The number of calls after which the second version is served by itself.
    switch_after: usize,
    /// The number of bytes of the first reply, when it is cut.
    first_reply: usize,
    next: AtomicU64,
    replies: Mutex<HashMap<u64, usize>>,
}

impl Versions {
    fn new(files: Vec<Vec<u8>>) -> Arc<Self> {
        Self::switching(files, usize::MAX)
    }

    fn switching(files: Vec<Vec<u8>>, switch_after: usize) -> Arc<Self> {
        Arc::new(Self::with(files, switch_after, usize::MAX))
    }

    fn cutting(file: Vec<u8>, first_reply: usize) -> Arc<Self> {
        Arc::new(Self::with(vec![file], usize::MAX, first_reply))
    }

    fn with(files: Vec<Vec<u8>>, switch_after: usize, first_reply: usize) -> Self {
        Self {
            files,
            current: AtomicUsize::new(0),
            calls: AtomicUsize::new(0),
            switch_after,
            first_reply,
            next: AtomicU64::new(1),
            replies: Mutex::new(HashMap::new()),
        }
    }

    fn serve(&self, version: usize) {
        self.current.store(version, Ordering::SeqCst);
    }

    fn reply(&self, handle: u64, offset: u64, size: usize) -> Vec<u8> {
        let call = self.calls.fetch_add(1, Ordering::SeqCst);
        if call == self.switch_after {
            self.serve(1);
        }
        let size = if call == 0 {
            size.min(self.first_reply)
        } else {
            size
        };
        let version = self.current.load(Ordering::SeqCst);
        self.replies
            .lock()
            .expect("replies")
            .insert(handle, version);
        let file = &self.files[version];
        let start = usize::try_from(offset).expect("offset").min(file.len());
        file[start..start.saturating_add(size).min(file.len())].to_vec()
    }
}

impl NetworkCallbacks for Versions {
    fn open(&self, _: &str, offset: u64, size: usize) -> Result<OpenReply, NetworkError> {
        let id = self.next.fetch_add(1, Ordering::SeqCst);
        Ok(OpenReply {
            handle: NetworkHandle(id),
            data: self.reply(id, offset, size),
        })
    }

    fn header(&self, handle: NetworkHandle, name: &str) -> Option<String> {
        let version = *self.replies.lock().expect("replies").get(&handle.0)?;
        match name {
            "Content-Range" => Some(format!("bytes 0-1/{}", self.files[version].len())),
            "Last-Modified" => Some("some_date".to_owned()),
            "ETag" => Some(format!("version {version}")),
            _ => None,
        }
    }

    fn read_range(
        &self,
        handle: NetworkHandle,
        offset: u64,
        size: usize,
    ) -> Result<Vec<u8>, NetworkError> {
        Ok(self.reply(handle.0, offset, size))
    }

    fn close(&self, _: NetworkHandle) {}
}

/// How the bands of a test grid are stored, one strip per band.
#[derive(Clone, Copy)]
enum Compression {
    None,
    PackBits,
}

/// A grid of `size` x `size` pixels over 32 degrees, north-west corner (0, 32), whose bands are constant.
fn planar(size: u32, bands: [f32; 2], compression: Compression, front: usize) -> Vec<u8> {
    let count = usize::try_from(size * size).expect("size");
    let strips = bands.map(|value| {
        let raw: Vec<u8> = value.to_le_bytes().repeat(count);
        match compression {
            Compression::None => raw,
            Compression::PackBits => raw
                .chunks(128)
                .flat_map(|run| {
                    let mut coded = vec![u8::try_from(run.len() - 1).expect("run")];
                    coded.extend_from_slice(run);
                    coded
                })
                .collect(),
        }
    });
    let word = |n: usize| u32::try_from(n).expect("offset");
    let mut out = b"II\x2a\0\0\0\0\0".to_vec();
    let mut arrays = Vec::new();
    // The tags come first, so that they are in the first 16 KiB of the file.
    let scale = 32.0 / f64::from(size);
    let place = |out: &mut Vec<u8>, bytes: &[u8]| {
        let at = word(out.len());
        out.extend_from_slice(bytes);
        at
    };
    let doubles =
        |values: &[f64]| -> Vec<u8> { values.iter().flat_map(|v| v.to_le_bytes()).collect() };
    let scale_at = place(&mut out, &doubles(&[scale, scale, 0.0]));
    let tie_at = place(&mut out, &doubles(&[0.0, 0.0, 0.0, 0.0, 32.0, 0.0]));
    let keys: Vec<u8> = [
        1_u16, 1, 0, 3, 1024, 0, 1, 2, 1025, 0, 1, 1, 2048, 0, 1, 4326,
    ]
    .iter()
    .flat_map(|v| v.to_le_bytes())
    .collect();
    let keys_at = place(&mut out, &keys);
    let data = out.len() + 16 + 2 + 14 * 12 + 4 + front;
    for at in [
        data,
        data + strips[0].len(),
        strips[0].len(),
        strips[1].len(),
    ] {
        arrays.extend_from_slice(&word(at).to_le_bytes());
    }
    let arrays_at = place(&mut out, &arrays);
    let ifd = word(out.len());
    out[4..8].copy_from_slice(&ifd.to_le_bytes());
    let code = match compression {
        Compression::None => 1,
        Compression::PackBits => 32773,
    };
    let entries: [(u16, u16, u32, u32); 14] = [
        (256, 4, 1, size),
        (257, 4, 1, size),
        (258, 3, 2, 32 | 32 << 16),
        (259, 3, 1, code),
        (262, 3, 1, 1),
        (273, 4, 2, arrays_at),
        (277, 3, 1, 2),
        (278, 4, 1, size),
        (279, 4, 2, arrays_at + 8),
        (284, 3, 1, 2),
        (339, 3, 2, 3 | 3 << 16),
        (33_550, 12, 3, scale_at),
        (33_922, 12, 6, tie_at),
        (34_735, 3, 16, keys_at),
    ];
    out.extend_from_slice(&14_u16.to_le_bytes());
    for (tag, kind, n, value) in entries {
        out.extend_from_slice(&tag.to_le_bytes());
        out.extend_from_slice(&kind.to_le_bytes());
        out.extend_from_slice(&n.to_le_bytes());
        out.extend_from_slice(&value.to_le_bytes());
    }
    out.extend_from_slice(&[0; 4]);
    out.resize(data, 0xFF);
    out.extend(strips.concat());
    out
}

fn chunky(bands: [f32; 2]) -> Vec<u8> {
    grids::geotiff(64, 64, 0.0, 32.0, 0.5, 2, &bands.repeat(64 * 64))
}

/// A `.gtx` of 100 x 100 nodes of 0.32 degree from (0, 0), every one `value`: 40 KB.
fn gtx(value: f32) -> Vec<u8> {
    let mut out = Vec::new();
    for head in [0.0_f64, 0.0, 0.32, 0.32] {
        out.extend_from_slice(&head.to_be_bytes());
    }
    for n in [100_i32, 100] {
        out.extend_from_slice(&n.to_be_bytes());
    }
    out.extend(value.to_be_bytes().repeat(100 * 100));
    out
}

struct Scratch(PathBuf);

impl Scratch {
    fn new(name: &str) -> Self {
        let dir =
            std::env::temp_dir().join(format!("proj-rs-versions-{name}-{}", std::process::id()));
        let _gone = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("a directory");
        Self(dir)
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _gone = std::fs::remove_dir_all(&self.0);
    }
}

fn builder(server: &Arc<Versions>, cache: Option<&Path>) -> ProjBuilder {
    let mut builder = ProjBuilder::new();
    if let Some(dir) = cache {
        builder
            .set_user_writable_directory(dir)
            .expect("the directory");
    }
    builder
        .grid_cache_enable(cache.is_some())
        .expect("the cache");
    builder.enable_network(true).expect("network on");
    let callbacks: Arc<dyn NetworkCallbacks> = Arc::<Versions>::clone(server);
    builder.set_network_callbacks(callbacks);
    builder
}

fn at(proj: &Proj, lon: f64, lat: f64) -> Result<(f64, f64, f64), proj_rs::ProjError> {
    proj.convert_xyz(lon / 180.0 * PI, lat / 180.0 * PI, 0.0)
}

/// The answer of an operation that has only read `file`.
fn fresh(file: &[u8], definition: &str, lon: f64, lat: f64) -> (f64, f64, f64) {
    let server = Versions::new(vec![file.to_vec()]);
    let proj = builder(&server, None)
        .proj(definition)
        .expect("the operation");
    at(&proj, lon, lat).expect("the point is in the grid")
}

#[test]
fn two_steps_on_one_grid_see_the_change_each() {
    let files = vec![chunky([1.0, 2.0]), chunky([3.0, 6.0])];
    let definition = format!(
        "+proj=pipeline +step +proj=hgridshift +grids={URL} +step +proj=hgridshift +grids={URL}"
    );
    let expected = fresh(&files[1], &definition, 3.0, 2.0);
    let server = Versions::new(files);
    let proj = builder(&server, None)
        .proj(&definition)
        .expect("the operation");
    server.serve(1);
    assert_eq!(at(&proj, 3.0, 2.0).expect("the new version"), expected);
}

/// The second operation finds the bytes of the new version in the cache: it makes no request, and no
/// reply tells it that the file has changed.
#[test]
fn bytes_of_the_new_version_from_the_cache_are_seen() {
    let files = vec![
        planar(64, [1.0, 2.0], Compression::None, 20_000),
        planar(64, [3.0, 6.0], Compression::None, 20_000),
    ];
    let definition = format!("+proj=hgridshift +grids={URL}");
    let expected = fresh(&files[1], &definition, 3.0, 2.0);
    let dir = Scratch::new("cache");
    for cache in [None, Some(dir.0.as_path())] {
        let server = Versions::new(files.clone());
        let builder = builder(&server, cache);
        let first = builder.clone().proj(&definition).expect("the first");
        let second = builder.proj(&definition).expect("the second");
        server.serve(1);
        assert_eq!(at(&first, 3.0, 2.0).expect("the first"), expected);
        assert_eq!(at(&second, 3.0, 2.0).expect("the second"), expected);
    }
}

/// Another process has stored the new version in `cache.db`.
#[test]
fn chunks_of_another_process_are_of_the_version_this_one_reads() {
    let files = vec![
        planar(64, [1.0, 2.0], Compression::None, 20_000),
        planar(64, [3.0, 6.0], Compression::None, 20_000),
    ];
    let definition = format!("+proj=hgridshift +grids={URL}");
    let expected = fresh(&files[1], &definition, 3.0, 2.0);
    let dir = Scratch::new("processes");
    let server = Versions::new(files);
    let mine = builder(&server, Some(&dir.0))
        .proj(&definition)
        .expect("this one");
    server.serve(1);
    // A builder of its own has a memory cache of its own, as a process does.
    let other = builder(&server, Some(&dir.0))
        .proj(&definition)
        .expect("the other");
    assert_eq!(at(&other, 3.0, 2.0).expect("the other"), expected);
    assert_eq!(at(&mine, 3.0, 2.0).expect("this one"), expected);
}

/// The strips of the new version do not decode at the places of the old ones.
#[test]
fn a_compressed_grid_is_loaded_again_when_its_strips_do_not_decode() {
    let files = vec![
        planar(64, [1.0, 2.0], Compression::PackBits, 20_000),
        planar(64, [3.0, 6.0], Compression::PackBits, 40_000),
    ];
    let definition = format!("+proj=hgridshift +grids={URL}");
    let expected = fresh(&files[1], &definition, 3.0, 2.0);
    let server = Versions::new(files);
    let proj = builder(&server, None)
        .proj(&definition)
        .expect("the operation");
    server.serve(1);
    assert_eq!(at(&proj, 3.0, 2.0).expect("the new version"), expected);
}

/// The old strips are past the end of the new file: the replies are short.
#[test]
fn a_grid_replaced_by_a_shorter_file_is_loaded_again() {
    let files = vec![
        planar(64, [1.0, 2.0], Compression::None, 60_000),
        planar(64, [3.0, 6.0], Compression::None, 20_000),
    ];
    let definition = format!("+proj=hgridshift +grids={URL}");
    let expected = fresh(&files[1], &definition, 3.0, 2.0);
    let server = Versions::new(files);
    let proj = builder(&server, None)
        .proj(&definition)
        .expect("the operation");
    server.serve(1);
    // PROJ makes no other request after a short reply (`simul_short_range_response`).
    assert!(
        at(&proj, 3.0, 2.0).is_err(),
        "the first short reply is an error"
    );
    assert_eq!(at(&proj, 3.0, 2.0).expect("the new version"), expected);
}

#[test]
fn a_grid_read_whole_is_of_one_version() {
    let files = vec![gtx(10.0), gtx(20.0)];
    let definition = "+proj=vgridshift +grids=https://foo/v.gtx +multiplier=1";
    let server = Versions::switching(files, 1);
    let proj = builder(&server, None)
        .proj(definition)
        .expect("the operation");
    for lat in [1.0, 10.0, 20.0, 30.0] {
        let z = at(&proj, 5.0, lat).expect("in the grid").2;
        assert!((z - 20.0).abs() < 1e-9, "latitude {lat}: {z}");
    }
}

/// Each band is one strip of 16 MiB: together they are more than an image keeps in memory.
#[test]
fn a_point_that_needs_more_than_the_memory_of_a_grid_is_answered() {
    let dir = Scratch::new("large");
    let path = dir.0.join("large.tif");
    std::fs::write(&path, planar(2048, [3.0, 6.0], Compression::None, 0)).expect("the grid");
    let small = planar(64, [3.0, 6.0], Compression::None, 0);
    let (x, y, _) = fresh(&small, &format!("+proj=hgridshift +grids={URL}"), 3.0, 2.0);
    let proj = ProjBuilder::new()
        .proj(&format!("+proj=hgridshift +grids={}", path.display()))
        .expect("the operation");
    let got = at(&proj, 3.0, 2.0).expect("the point is in the grid");
    assert!(
        (got.0 - x).abs() < 1e-12 && (got.1 - y).abs() < 1e-12,
        "{got:?}"
    );
}

#[test]
fn downloads_of_one_file_at_once_leave_it_in_place() {
    let body = gtx(1.0).repeat(50);
    let server = net_support::LocalServer::spawn(vec![net_support::Route {
        path: "/v.gtx",
        status: 200,
        body: body.clone(),
    }]);
    let dir = Scratch::new("download");
    let url = format!("{}/v.gtx", server.url());
    let file = proj_rs::projsync::download(&dir.0, &url).expect("the first download");
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| {
                for _ in 0..10 {
                    proj_rs::projsync::download(&dir.0, &url).expect("a download");
                    assert_eq!(std::fs::read(&file).expect("the file is there"), body);
                }
            });
        }
    });
    let left: Vec<_> = std::fs::read_dir(&dir.0)
        .expect("the directory")
        .map(|entry| entry.expect("an entry").file_name())
        .collect();
    assert_eq!(left.len(), 2, "the file and cache.db: {left:?}");
}

/// PROJ opens the grid with what the first reply holds, keeps it as the first chunk, and never asks for the rest.
#[test]
fn the_rest_of_a_first_reply_that_was_cut_is_asked_for() {
    let file = planar(64, [1.0, 2.0], Compression::None, 0);
    let definition = format!("+proj=hgridshift +grids={URL}");
    let expected = fresh(&file, &definition, 3.0, 2.0);
    let dir = Scratch::new("cut");
    let server = Versions::cutting(file, 2_000);
    for _ in 0..2 {
        let proj = builder(&server, Some(&dir.0))
            .proj(&definition)
            .expect("the operation");
        assert_eq!(at(&proj, 3.0, 2.0).expect("a point in the grid"), expected);
    }
}
