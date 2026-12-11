//! A GeoTIFF grid of the search path is read tile by tile, as PROJ reads it (`GTiffGrid`,
//! `src/grids.cpp`): opening it reads its directory, and a point reads the tiles it needs.
//!
//! The grid is `planar_deflate_predictor3_tiled.tif` (30094 bytes, 100 by 70 samples in 32 by 32
//! tiles, three planes, 36 tiles). The values are libproj 9.9.0's (`docs/PORTING-network.md`,
//! « GeoTIFF compressé, mesures »): an inner tile at (20.125, 49.875), an edge tile at
//! (34.625, 42.875). The file is read through a [`proj_rs::FileApi`] that counts the bytes of the
//! tiles (the file from its first tile on) each read returns.

mod common;

use std::fs::File;
use std::io::{self, Read, Seek, SeekFrom, Write};
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;

use proj_rs::{ApiFile, FileAccess, FileApi, ProjBuilder};

const GRID: &str = "planar_deflate_predictor3_tiled.tif";
/// The offset of the first tile of the file: the directory and its tags come before it.
const FIRST_TILE: u64 = 806;
/// The bytes of the 36 tiles: the file from its first tile to its end.
const TILE_BYTES: u64 = 30_094 - FIRST_TILE;

/// `std::fs` under each callback. The tile bytes its files return are added to `read`.
struct CountingApi {
    read: Arc<AtomicU64>,
}

impl FileApi for CountingApi {
    fn open(&self, path: &Path, _access: FileAccess) -> io::Result<Box<dyn ApiFile>> {
        Ok(Box::new(CountedFile {
            file: File::open(path)?,
            read: Arc::clone(&self.read),
        }))
    }

    fn exists(&self, path: &Path) -> bool {
        path.exists()
    }

    fn mkdir(&self, path: &Path) -> io::Result<()> {
        std::fs::create_dir(path)
    }

    fn unlink(&self, path: &Path) -> io::Result<()> {
        std::fs::remove_file(path)
    }

    fn rename(&self, from: &Path, to: &Path) -> io::Result<()> {
        std::fs::rename(from, to)
    }
}

struct CountedFile {
    file: File,
    read: Arc<AtomicU64>,
}

impl Read for CountedFile {
    fn read(&mut self, buffer: &mut [u8]) -> io::Result<usize> {
        let start = self.file.stream_position()?;
        let count = self.file.read(buffer)?;
        let end = start + u64::try_from(count).expect("a read fits in u64");
        self.read
            .fetch_add(end.saturating_sub(start.max(FIRST_TILE)), Ordering::Relaxed);
        Ok(count)
    }
}

impl Write for CountedFile {
    fn write(&mut self, _buffer: &[u8]) -> io::Result<usize> {
        Err(io::Error::other("the grid is read only"))
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

impl Seek for CountedFile {
    fn seek(&mut self, position: SeekFrom) -> io::Result<u64> {
        self.file.seek(position)
    }
}

#[test]
fn a_local_tiled_grid_reads_the_tiles_of_its_points() {
    common::use_fixture_search_path();
    let read = Arc::new(AtomicU64::new(0));
    let mut builder = ProjBuilder::new();
    builder.set_file_api(Arc::new(CountingApi {
        read: Arc::clone(&read),
    }));
    let proj = builder
        .proj(&format!("proj=vgridshift grids={GRID} multiplier=1"))
        .expect("the grid is opened");
    assert_eq!(
        read.load(Ordering::Relaxed),
        0,
        "opening the grid reads no tile"
    );

    let offset = |lon: f64, lat: f64| {
        proj.convert_xyz(lon.to_radians(), lat.to_radians(), 0.0)
            .expect("the point is in the grid")
            .2
    };
    let inner = offset(20.125, 49.875);
    assert!(
        (inner - 0.859_148_681_163_788).abs() < 1e-12,
        "{inner}, libproj 9.9.0 gives 0.859148681163788"
    );
    // The tile of the point is 26409 to 27364 of the file.
    let after_inner = read.load(Ordering::Relaxed);
    assert_eq!(after_inner, 27_364 - 26_409, "one tile is read");

    let edge = offset(34.625, 42.875);
    assert!(
        (edge - 0.880_941_569_805_145).abs() < 1e-12,
        "{edge}, libproj 9.9.0 gives 0.880941569805145"
    );
    let after_edge = read.load(Ordering::Relaxed);
    assert_eq!(after_edge - after_inner, 30_094 - 29_927, "one more tile");
    assert!(after_edge < TILE_BYTES / 10, "{after_edge} of {TILE_BYTES}");

    // A tile that is read stays in memory: the same points read nothing more.
    let _again = (offset(20.125, 49.875), offset(34.625, 42.875));
    assert_eq!(read.load(Ordering::Relaxed), after_edge);
}
