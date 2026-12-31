use super::*;

#[kani::proof]
#[kani::unwind(3)]
fn bbox_new_moves_both_longitudes_together() {
    let (west, east): (f64, f64) = (kani::any(), kani::any());
    kani::assume(west.abs() <= 1e6 && east.abs() <= 1e6);
    let bbox = Bbox::new(west, -90.0, east, 90.0);
    assert!((bbox.west - west).abs() <= 360.000_001);
    assert!((bbox.east - east).abs() <= 360.000_001);
    assert!(!(west < east) || bbox.west <= bbox.east);
    kani::cover!(bbox.west != west);
    kani::cover!(bbox.west == west && bbox.east != east);
}

#[kani::proof]
#[kani::unwind(5)]
fn bbox_matches_never_makes_a_nan() {
    let bound = || {
        let value: f64 = kani::any();
        kani::assume(!value.is_nan());
        value
    };
    let query = Query {
        bbox: Some(Bbox {
            west: bound(),
            south: bound(),
            east: bound(),
            north: bound(),
        }),
        ..Query::default()
    };
    let geometry = Geometry::Bounds {
        west: bound(),
        south: bound(),
        east: bound(),
        north: bound(),
    };
    kani::cover!(bbox_matches(geometry, &query));
}

#[kani::proof]
#[kani::unwind(5)]
fn a_downloaded_file_stays_in_its_folder() {
    let bytes: [u8; 3] = kani::any();
    let Ok(url) = std::str::from_utf8(&bytes) else {
        return;
    };
    let name = file_name_of(url);
    if let Some(name) = name {
        let name = name.as_bytes();
        assert!(!name.is_empty() && name != b"." && name != b"..");
        assert!(name.iter().all(|byte| !matches!(byte, b'/' | b'\\' | b'?')));
    }
    kani::cover!(name.is_some_and(|name| name.len() == 1));
}
