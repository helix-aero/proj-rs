//! Texts from outside that made a program panic, found by the Kani harnesses of `formal/kani`.

use std::process::{Command, Output};

fn run(program: &str, args: &[&str]) -> Output {
    Command::new(program)
        .args(args)
        .env(
            "PROJ_DATA",
            std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("data"),
        )
        .env("PROJ_NETWORK", "OFF")
        .output()
        .expect("the program runs")
}

#[test]
fn a_datum_name_is_not_cut_in_the_middle_of_a_letter() {
    for before in 14..=18 {
        let datum = format!("{}é unknown", "a".repeat(before));
        let wkt = format!(
            "GEOGCRS[\"WGS 84\",DATUM[\"{datum}\",ELLIPSOID[\"WGS 84\",6378137,298.257223563]],\
             CS[ellipsoidal,2],AXIS[\"latitude\",north],AXIS[\"longitude\",east],\
             ANGLEUNIT[\"degree\",0.0174532925199433]]"
        );
        let output = run(env!("CARGO_BIN_EXE_projinfo"), &["--identify", &wkt]);
        assert_eq!(output.status.code(), Some(0), "{datum}");
    }
}

#[test]
fn a_count_of_decimals_that_rust_cannot_write_is_refused() {
    let output = run(
        env!("CARGO_BIN_EXE_cct"),
        &["-d", "70000", "+proj=merc", "+ellps=GRS80"],
    );
    assert_eq!(output.status.code(), Some(1));
    let message = String::from_utf8_lossy(&output.stderr).into_owned();
    assert!(message.contains("-d 70000"), "{message}");
}

#[test]
fn a_compound_url_nested_without_end_is_refused() {
    // A command line of Windows holds 32,767 characters.
    let levels = if cfg!(windows) { 700 } else { 2_000 };
    let url = "http://www.opengis.net/def/crs-compound?1=".repeat(levels);
    let output = run(env!("CARGO_BIN_EXE_projinfo"), &[&url]);
    assert_eq!(output.status.code(), Some(1));
    assert!(!output.stderr.is_empty());
}
