//! `NTv2GridSet::open` and its neighbours in `grids.cpp` know a CTable2 grid by the nine bytes
//! `CTABLE V2`. Expected value from `cct -d 9 +proj=hgridshift` of PROJ 9.9.1 on the same file.

use proj_rs::{Operation, Xyzt};

#[test]
fn a_ctable2_grid_needs_nine_bytes_of_signature() {
    let mut bytes = vec![0_u8; 160];
    bytes[..9].copy_from_slice(b"CTABLE V2");
    let degree = 1.0_f64.to_radians();
    for (at, value) in [
        (96, 0.0),
        (104, 0.0),
        (112, 2.0 * degree),
        (120, 2.0 * degree),
    ] {
        bytes[at..at + 8].copy_from_slice(&f64::to_le_bytes(value));
    }
    for at in [128, 132] {
        bytes[at..at + 4].copy_from_slice(&2_i32.to_le_bytes());
    }
    for _ in 0..4 {
        bytes.extend(1e-5_f32.to_le_bytes());
        bytes.extend(2e-5_f32.to_le_bytes());
    }
    let path = std::env::temp_dir().join(format!("proj-rs-ctable2-{}.ct2", std::process::id()));
    std::fs::write(&path, &bytes).expect("write");
    let operation = Operation::create(&format!("+proj=hgridshift +grids={}", path.display()));
    let out = operation.map(|operation| operation.forward(Xyzt::xy(degree, degree)));
    std::fs::remove_file(&path).expect("remove");
    let out = out.expect("a grid").expect("a point");
    let (x, y) = (out.x.to_degrees(), out.y.to_degrees());
    assert!(
        (x - 0.999_427_042_219).abs() < 1e-9 && (y - 1.001_145_915_561).abs() < 1e-9,
        "{x} {y}"
    );
}
