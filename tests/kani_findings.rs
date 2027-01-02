//! Answers that the Kani harnesses of `formal/kani` found wrong, where PROJ is right or refuses.

use proj_rs::iso19111::{Equivalence, Measure, ParameterValue, UnitOfMeasure};
use proj_rs::Proj;
use std::io::Write;
use std::process::{Command, Output, Stdio};

fn run(program: &str, args: &[&str], input: &str) -> Output {
    let mut child = Command::new(program)
        .args(args)
        .env(
            "PROJ_DATA",
            std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("data"),
        )
        .env("PROJ_NETWORK", "OFF")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("the program starts");
    // A program that refuses its arguments does not read.
    let _sent = child
        .stdin
        .take()
        .expect("a pipe")
        .write_all(input.as_bytes());
    child.wait_with_output().expect("the program ends")
}

fn numbers(output: &Output) -> Vec<f64> {
    String::from_utf8_lossy(&output.stdout)
        .split_whitespace()
        .map(|word| word.parse().expect("a number"))
        .collect()
}

fn refused(args: &[&str], input: &str) {
    let output = run(env!("CARGO_BIN_EXE_cct"), args, input);
    let text = String::from_utf8_lossy(&output.stdout).into_owned();
    assert!(
        text.contains("TRANSFORMATION ERROR") || output.status.code() == Some(1),
        "{text}"
    );
    assert!(!String::from_utf8_lossy(&output.stderr).contains("panicked"));
}

#[test]
fn guam_on_a_sphere_is_the_plain_projection() {
    let sphere = ["+proj=aeqd", "+R=6371000", "+lat_0=13", "+lon_0=144"];
    let guam = [&["+guam"], &sphere[..]].concat();
    let point = "144.7 13.4 0 0\n";
    let with = numbers(&run(env!("CARGO_BIN_EXE_cct"), &guam, point));
    let without = numbers(&run(env!("CARGO_BIN_EXE_cct"), &sphere, point));
    assert_eq!(with, without);
    // cct 9.9.1
    assert!((with[0] - 75_717.936_5).abs() < 1e-4 && (with[1] - 44_583.068_4).abs() < 1e-4);
}

#[test]
fn a_zone_that_no_integer_holds_is_refused() {
    refused(
        &[
            "-I",
            "+proj=tmerczoned",
            "+ellps=GRS80",
            "+width=6",
            "+x_0=500000",
        ],
        "1e300 0 0 0\n",
    );
}

#[test]
fn a_nan_latitude_is_not_the_south_pole() {
    for map in ["+proj=tmerc +R=6400000", "+proj=tmerc +algo=auto"] {
        let map = Proj::new(map).expect("a map");
        let (east, north) = map.convert((0.03_f64, f64::NAN)).expect("no error");
        assert!(east.is_nan() && north.is_nan(), "{east} {north}");
    }
}

#[test]
fn projinfo_counts_its_arguments_as_proj_does() {
    let refusals: [(&[&str], &str); 4] = [
        (
            &["-s", "EPSG:4326", "EPSG:4258"],
            "Source CRS specified, but missing target CRS",
        ),
        (
            &["-t", "EPSG:4326", "EPSG:4258"],
            "Target CRS specified, but missing source CRS",
        ),
        (
            &["-s", "EPSG:4326", "-t", "EPSG:4258", "EPSG:3857"],
            "Unused extra value",
        ),
        (
            &["EPSG:4326", "EPSG:4258", "EPSG:3857"],
            "Too many parameters: EPSG:4258",
        ),
    ];
    for (args, message) in refusals {
        let output = run(env!("CARGO_BIN_EXE_projinfo"), args, "");
        let told = String::from_utf8_lossy(&output.stderr).into_owned();
        assert!(told.contains(message), "{args:?}: {told}");
        assert_ne!(output.status.code(), Some(0));
    }
}

#[test]
fn a_bounding_box_is_finite() {
    let args = ["--bbox", "nan,0,1,1", "-s", "EPSG:4326", "-t", "EPSG:4258"];
    let output = run(env!("CARGO_BIN_EXE_projinfo"), &args, "");
    assert_ne!(output.status.code(), Some(0));
}

#[test]
fn a_velocity_grid_with_a_tiny_step_refuses_the_point() {
    for steps in [[1e-300_f64, 0.1], [0.1, 1e-300]] {
        let mut bytes = Vec::new();
        for value in [40.0, 10.0, steps[0], steps[1]] {
            bytes.extend_from_slice(&f64::to_be_bytes(value));
        }
        bytes.extend_from_slice(&[0, 0, 0, 4, 0, 0, 0, 4]);
        bytes.extend_from_slice(&[0; 64]);
        let path = std::path::Path::new(env!("CARGO_TARGET_TMPDIR"))
            .join(format!("tiny_step_{:e}.gtx", steps[0]));
        std::fs::write(&path, bytes).expect("the grid is written");
        let args = [
            "+proj=deformation",
            "+dt=1",
            "+ellps=GRS80",
            &format!("+xy_grids={}", path.display()),
            &format!("+z_grids={}", path.display()),
        ];
        let answer = run(
            env!("CARGO_BIN_EXE_cct"),
            &args,
            "3200000 1100000 5400000 2020\n",
        );
        let text = String::from_utf8_lossy(&answer.stdout);
        assert!(text.contains("outside grid"), "{answer:?}");
    }
}

#[test]
fn an_angle_is_a_length_in_neither_order() {
    let metre = UnitOfMeasure::metre();
    let turn_and_one = Measure::new(std::f64::consts::TAU + 1.0, UnitOfMeasure::radian());
    let angle = ParameterValue::Measure(turn_and_one);
    let length = ParameterValue::Measure(Measure::new(1.0, metre));
    for criterion in [
        Equivalence::Strict,
        Equivalence::Equivalent,
        Equivalence::ExceptAxisOrder,
    ] {
        assert!(!angle.is_equivalent_to_with(&length, criterion));
        assert!(!length.is_equivalent_to_with(&angle, criterion));
    }
}
