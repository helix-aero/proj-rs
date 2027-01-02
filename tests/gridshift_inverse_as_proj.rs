//! `gridshiftData::grid_apply_internal`: a node without data, the last allowed iteration, and the height at a grid edge.
//! Expected values from `cct -d 9` of PROJ 9.9.1 on the same files. The grids are 5 x 5 nodes, from 2 E 46 N to 6 E 50 N.

use proj_rs::{Operation, Xyzt};

fn operation(method: &str, file: &str, options: &str) -> Operation {
    let grids = format!(
        "{}/tests/data/gridshift_inverse/{file}",
        env!("CARGO_MANIFEST_DIR")
    );
    Operation::create(&format!("+proj={method} +grids={grids} {options}")).expect("a grid")
}

fn point(lat: f64, height: f64) -> Xyzt {
    Xyzt {
        z: height,
        ..Xyzt::xy(4_f64.to_radians(), lat.to_radians())
    }
}

fn assert_at(found: Xyzt, lat: f64, height: f64) {
    let (lon, found_lat) = (found.x.to_degrees(), found.y.to_degrees());
    assert!(
        (lon - 4.0).abs() < 1e-9 && (found_lat - lat).abs() < 1e-9 && found.z == height,
        "{lon} {found_lat} {} instead of 4 {lat} {height}",
        found.z
    );
}

#[test]
fn a_node_without_height_refuses_the_point() {
    for interpolation in ["bilinear", "biquadratic"] {
        let options = format!("+interpolation={interpolation}");
        let shift = operation("gridshift", "height_nodata.tif", &options);
        assert!(shift.forward(point(46.5, 100.0)).is_err(), "{options}");
        assert!(shift.inverse(point(46.5, 100.0)).is_err(), "{options}");
        assert_at(
            shift.forward(point(48.5, 100.0)).expect("data"),
            49.5,
            110.0,
        );
        assert_at(shift.inverse(point(48.5, 100.0)).expect("data"), 47.5, 90.0);
    }
}

#[test]
fn a_height_that_is_not_shifted_needs_no_data() {
    let shift = operation("gridshift", "height_nodata.tif", "+no_z_transform");
    assert_at(
        shift.forward(point(46.5, 100.0)).expect("data"),
        47.5,
        100.0,
    );
}

#[test]
fn an_inverse_that_uses_its_last_iteration_is_refused() {
    for method in ["gridshift", "hgridshift"] {
        let shift = operation(method, "slow.tif", "");
        assert!(shift.inverse(point(48.3, 0.0)).is_err(), "{method}");
        assert_at(
            shift.inverse(point(46.2, 0.0)).expect("inverse"),
            46.181_818_182,
            0.0,
        );
    }
}

#[test]
fn the_first_approximation_at_a_grid_edge_keeps_the_height() {
    let shift = operation("gridshift", "height_edge.tif", "");
    assert_at(
        shift.inverse(point(46.2, 100.0)).expect("inverse"),
        45.68,
        100.0,
    );
}
