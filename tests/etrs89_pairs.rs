//! Operation chosen between two national ETRS89 frames. The names are those of
//! `projinfo --summary --spatial-test intersects` of PROJ 9.9.1, but where a test says otherwise.

use std::path::Path;
use std::process::Command;

fn best(source: &str, target: &str) -> String {
    let output = Command::new(env!("CARGO_BIN_EXE_projinfo"))
        .args(["-s", source, "-t", target, "--summary"])
        .args(["--spatial-test", "intersects", "--hide-ballpark"])
        .env(
            "PROJ_DATA",
            Path::new(env!("CARGO_MANIFEST_DIR")).join("data"),
        )
        .env("PROJ_NETWORK", "OFF")
        .output()
        .expect("projinfo runs");
    let text = String::from_utf8(output.stdout).expect("UTF-8");
    text.lines().nth(1).unwrap_or_default().to_owned()
}

/// PROJ 9.9.1 takes `Inverse of ETRS89 to ETRS89-ALB [KRGJSH 2014] + ETRS89 to ETRS89-ALB [2008]`, as
/// if the two realizations were the same, although its source quotes IOGP 373-07-7: the ETRF2000 hub
/// when there is no direct transformation.
#[test]
fn etrf2000_hub_goes_before_the_ensemble() {
    for (source, target) in [("EPSG:11053", "EPSG:11047"), ("EPSG:11047", "EPSG:11053")] {
        let name = best(source, target);
        assert!(name.contains("to ETRF2000 (1) + Inverse of"), "{name}");
        assert!(!name.contains("ETRS89 to ETRS89-"), "{name}");
    }
}

/// Hungary ends at 48.58° north, where Czechia starts.
#[test]
fn areas_that_only_touch() {
    assert_eq!(
        best("EPSG:11163", "EPSG:11070"),
        "unknown id, Inverse of ETRS89 to ETRS89-HUN [ETRF2000] + ETRS89 to ETRS89-CZE [2007], \
         0.1 m, unknown domain of validity"
    );
}
