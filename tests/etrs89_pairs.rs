//! Operation chosen between two national ETRS89 frames. The names come from
//! `projinfo --summary --spatial-test intersects` of PROJ 9.9.1.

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

#[test]
fn etrf2000_hub_does_not_go_before_the_ensemble() {
    assert_eq!(
        best("EPSG:11053", "EPSG:11047"),
        "unknown id, Inverse of ETRS89 to ETRS89-ALB [KRGJSH 2014] + ETRS89 to ETRS89-ALB [2008] \
         , 0.1 m, Albania - onshore and offshore."
    );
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
