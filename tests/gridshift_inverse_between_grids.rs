//! `pj_hgrid_apply_internal` and `gridshiftData::grid_apply_internal`: an inverse whose guess leaves the grid goes on in the
//! grid that holds the guess, of the same file or of another one. Expected values from `cct -d 9 -I` of PROJ 9.9.1 on the same
//! files.

use proj_rs::{Operation, Xyzt};
use std::path::PathBuf;

const TOLERANCE: f64 = 2e-9;

fn file(name: &str, bytes: &[u8]) -> PathBuf {
    let path = std::env::temp_dir().join(format!("proj-rs-{}-{name}", std::process::id()));
    std::fs::write(&path, bytes).expect("write");
    path
}

fn inverse(definition: &str, lon: f64, lat: f64) -> (f64, f64) {
    let operation = Operation::create(definition).expect("a grid");
    let out = operation
        .inverse(Xyzt::xy(lon.to_radians(), lat.to_radians()))
        .expect("a point");
    (out.x.to_degrees(), out.y.to_degrees())
}

fn assert_at(found: (f64, f64), lon: f64, lat: f64) {
    assert!(
        (found.0 - lon).abs() < TOLERANCE && (found.1 - lat).abs() < TOLERANCE,
        "{found:?} instead of {lon} {lat}"
    );
}

fn text(key: &str, value: &str) -> Vec<u8> {
    format!("{key:<8}{value:<8}").into_bytes()
}

fn integer(key: &str, value: i32) -> Vec<u8> {
    let mut out = format!("{key:<8}").into_bytes();
    out.extend(value.to_le_bytes());
    out.extend([0; 4]);
    out
}

fn real(key: &str, value: f64) -> Vec<u8> {
    let mut out = format!("{key:<8}").into_bytes();
    out.extend(value.to_le_bytes());
    out
}

struct Sub {
    name: &'static str,
    parent: &'static str,
    lon: (f64, f64),
    lat: (f64, f64),
    nodes: i32,
    step: f64,
    shift: f32,
}

fn ntv2(subs: &[Sub]) -> Vec<u8> {
    let mut out = integer("NUM_OREC", 11);
    out.extend(integer("NUM_SREC", 11));
    out.extend(integer("NUM_FILE", i32::try_from(subs.len()).expect("few")));
    out.extend(text("GS_TYPE", "SECONDS"));
    out.extend(text("VERSION", "T"));
    out.extend(text("SYSTEM_F", "A"));
    out.extend(text("SYSTEM_T", "B"));
    for (key, value) in [
        ("MAJOR_F", 6_378_137.0),
        ("MINOR_F", 6_356_752.0),
        ("MAJOR_T", 6_378_137.0),
        ("MINOR_T", 6_356_752.0),
    ] {
        out.extend(real(key, value));
    }
    for sub in subs {
        out.extend(text("SUB_NAME", sub.name));
        out.extend(text("PARENT", sub.parent));
        out.extend(text("CREATED", ""));
        out.extend(text("UPDATED", ""));
        for (key, value) in [
            ("S_LAT", sub.lat.0),
            ("N_LAT", sub.lat.1),
            ("E_LONG", -sub.lon.1),
            ("W_LONG", -sub.lon.0),
            ("LAT_INC", sub.step),
            ("LONG_INC", sub.step),
        ] {
            out.extend(real(key, value * 3600.0));
        }
        out.extend(integer("GS_COUNT", sub.nodes));
        for _ in 0..sub.nodes {
            for value in [0.0, -sub.shift, 0.0, 0.0] {
                out.extend(value.to_le_bytes());
            }
        }
    }
    out.extend(text("END", ""));
    out.extend([0; 8]);
    out
}

#[test]
fn from_a_subgrid_to_its_parent() {
    let path = file(
        "between.gsb",
        &ntv2(&[
            Sub {
                name: "PARENT",
                parent: "NONE",
                lon: (2.0, 5.0),
                lat: (44.0, 47.0),
                nodes: 16,
                step: 1.0,
                shift: 72.0,
            },
            Sub {
                name: "CHILD",
                parent: "PARENT",
                lon: (3.0, 4.0),
                lat: (45.0, 46.0),
                nodes: 9,
                step: 0.5,
                shift: 36.0,
            },
        ]),
    );
    let definition = format!("+proj=hgridshift +grids={}", path.display());
    let (edge, inside) = (
        inverse(&definition, 3.005, 45.5),
        inverse(&definition, 3.5, 45.5),
    );
    std::fs::remove_file(&path).expect("remove");
    assert_at(edge, 2.985, 45.5);
    assert_at(inside, 3.49, 45.5);
}

fn ctable2(west: f64, shift: f32) -> Vec<u8> {
    let mut out = vec![0_u8; 160];
    out[..9].copy_from_slice(b"CTABLE V2");
    for (at, value) in [(96, west), (104, 45.0), (112, 1.0), (120, 1.0)] {
        out[at..at + 8].copy_from_slice(&f64::to_le_bytes(value.to_radians()));
    }
    for at in [128, 132] {
        out[at..at + 4].copy_from_slice(&2_i32.to_le_bytes());
    }
    for _ in 0..4 {
        out.extend(shift.to_radians().to_le_bytes());
        out.extend(0.0_f32.to_le_bytes());
    }
    out
}

#[test]
fn from_a_file_to_its_neighbour() {
    let west = file("west.ct2", &ctable2(2.0, 0.01));
    let east = file("east.ct2", &ctable2(3.0, 0.02));
    let found = inverse(
        &format!(
            "+proj=hgridshift +grids={},{}",
            west.display(),
            east.display()
        ),
        2.995,
        45.5,
    );
    std::fs::remove_file(&west).expect("remove");
    std::fs::remove_file(&east).expect("remove");
    assert_at(found, 3.015, 45.5);
}

#[test]
fn from_a_geotiff_to_its_neighbour() {
    let folder = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/data/gridshift_neighbours"
    );
    let found = inverse(
        &format!("+proj=gridshift +grids={folder}/west.tif,{folder}/east.tif"),
        2.995,
        45.5,
    );
    assert_at(found, 3.015, 45.5);
}
