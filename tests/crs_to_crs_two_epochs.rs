//! A pair whose two sides carry a coordinate epoch, built from coordinate metadata objects. The
//! null geographic offset of one geographic CRS is `proj=noop` in the order of the CRS, and
//! `proj_normalize_for_visualization` writes the two epochs as `proj=set` steps.
//! `tests/proj_meta_facade.rs` covers two CRS. Expected values: `proj_create_crs_to_crs_from_pj`
//! of C PROJ 9.9.1 on `proj_coordinate_metadata_create` objects, then
//! `proj_normalize_for_visualization`.

use proj_rs::unstable::{Direction, Xyzt};
use proj_rs::Proj;

fn at(code: &str, epoch: f64) -> Proj {
    Proj::new(code)
        .expect("CRS")
        .coordinate_metadata_create(epoch)
        .expect("coordinate metadata")
}

/// EPSG:9000 is GDAL's `test_osr_ct_take_into_account_srs_coordinate_epoch`. EPSG:8254
/// (NAD83(CSRS)v7) has point motion operations, whose grid is not installed.
#[test]
fn two_epochs_of_one_crs_leave_the_point() {
    for (code, first, last) in [
        ("EPSG:9000", 2020.0, 2030.0),
        ("EPSG:9000", 2020.0, 2020.0),
        ("EPSG:4326", 2020.0, 2030.0),
        ("EPSG:7912", 2010.0, 2020.0),
        ("EPSG:8254", 2010.0, 2020.0),
        ("EPSG:8254", 2010.0, 2010.0),
    ] {
        let transform = at(code, first)
            .create_crs_to_crs_from_pj(&at(code, last), None, None)
            .expect("created");
        assert_eq!(
            transform.def().expect("definition"),
            format!("proj=pipeline step proj=set v_4={first} step proj=set v_4={last}"),
            "{code}"
        );
        assert_eq!(
            transform
                .definition_in_authority_order()
                .expect("definition"),
            "proj=noop ellps=GRS80",
            "{code}"
        );
        let (x, y): (f64, f64) = transform.convert((-100.0, 60.0)).expect("converted");
        assert!(
            (x + 100.0).abs() < 1e-12 && (y - 60.0).abs() < 1e-12,
            "{code}: {x} {y}"
        );
    }
}

/// The time of each point, one at a time and in a batch. The point enters with the time 1990, and
/// PROJ replaces it by the epoch of the side it leaves on, or by the only epoch of the pair.
#[test]
fn a_batch_has_the_time_of_a_point_alone() {
    let pair = |source: Proj, target: Proj| {
        source
            .create_crs_to_crs_from_pj(&target, None, None)
            .expect("created")
    };
    let undated = |code: &str| Proj::new(code).expect("CRS");
    let point = Xyzt {
        x: 10.0,
        y: 60.0,
        z: 0.0,
        t: 1990.0,
    };
    for (transform, forward, inverse) in [
        (
            pair(at("EPSG:9000", 2020.0), at("EPSG:9000", 2030.0)),
            2030.0,
            2020.0,
        ),
        (
            pair(at("EPSG:7912", 2010.0), at("EPSG:7931", 2025.0)),
            2025.0,
            2010.0,
        ),
        (
            pair(at("EPSG:7912", 2010.0), undated("EPSG:7931")),
            2010.0,
            2010.0,
        ),
        (
            pair(undated("EPSG:7912"), at("EPSG:7931", 2025.0)),
            2025.0,
            2025.0,
        ),
    ] {
        for (way, time) in [(Direction::Forward, forward), (Direction::Inverse, inverse)] {
            let alone = transform.trans_coord(point, way).expect("one point");
            let mut batch = [point; 40];
            let mut failed = vec![None; batch.len()];
            transform.trans_batch(&mut batch, way, &mut failed);
            assert!(failed.iter().all(Option::is_none));
            assert_eq!(alone.t, time, "{way:?} of {:?}", transform.def());
            for out in batch {
                assert_eq!(out.t, time, "{way:?} of {:?}", transform.def());
                let near = (out.x - alone.x).abs() < 1e-11
                    && (out.y - alone.y).abs() < 1e-11
                    && (out.z - alone.z).abs() < 1e-6;
                assert!(near, "{out:?} {alone:?}");
            }
        }
    }
}
