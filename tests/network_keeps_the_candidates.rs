//! What `proj_create_crs_to_crs` keeps of the candidates with the network on, and the ballpark change of height that closes
//! the list of a pair whose height goes through another version of the system.
//! Measured with PROJ 9.9.1 built with TIFF and curl.
#![cfg(feature = "network")]

use std::io::Write;
use std::process::{Command, Stdio};

mod common;
#[path = "net_support/mod.rs"]
mod net_support;
use net_support::LocalServer;

/// `crs_to_crs.cpp:612-615`: with the network on, a missing grid is not a reason to search again without it. The height
/// left as it is was the answer of the ballpark candidate of that second search.
#[test]
fn a_grid_left_to_the_network_is_not_replaced_by_a_ballpark() {
    let server = LocalServer::spawn(Vec::new());
    for option in ["--only-best", "--only-best=no"] {
        let mut child = Command::new(env!("CARGO_BIN_EXE_cs2cs"))
            .args(["-d", "4", option, "EPSG:8251", "+to", "EPSG:6663"])
            .env("PROJ_DATA", common::fixture_search_path())
            .env("PROJ_NETWORK", "ON")
            .env("PROJ_NETWORK_ENDPOINT", server.url())
            .env("PROJ_SKIP_READ_USER_WRITABLE_DIRECTORY", "YES")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .expect("cs2cs starts");
        child
            .stdin
            .take()
            .expect("its input")
            .write_all(b"59.978990303 -69.059846567 2549.470\n")
            .expect("a point");
        let output = child.wait_with_output().expect("its answer");
        let text = String::from_utf8_lossy(&output.stdout).into_owned();
        assert!(
            server
                .requests()
                .iter()
                .any(|line| line.contains("ca_nrc_CGG2013n83.tif")),
            "{option}: the grid was not asked for: {:?}",
            server.requests()
        );
        assert!(!text.contains("2549.4700"), "{option}: {text}");
    }
}

/// `coordinateoperationfactory.cpp:4396-4401`: the registry gives `NAD83(CSRS)` to `CGVD2013(CGG2013) height` only through
/// `NAD83(CSRS)v6` and `ITRF2008`, both with an accuracy of 0 m, and the ballpark change still follows.
#[test]
fn a_height_reached_through_another_version_keeps_its_ballpark() {
    for (source, target) in [
        ("EPSG:8251", "EPSG:6663"),
        ("EPSG:6663", "EPSG:8251"),
        ("EPSG:8251", "EPSG:4617+6647"),
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_projinfo"))
            .args([
                "-s",
                source,
                "-t",
                target,
                "--summary",
                "--spatial-test",
                "intersects",
            ])
            .env("PROJ_DATA", common::fixture_search_path())
            .env("PROJ_NETWORK", "OFF")
            .env("PROJ_SKIP_READ_USER_WRITABLE_DIRECTORY", "YES")
            .output()
            .expect("projinfo runs");
        let text = String::from_utf8_lossy(&output.stdout).into_owned();
        assert!(
            text.contains("Candidate operations found: 3"),
            "{source} {target}: {text}"
        );
        let last = text.trim_end().lines().last().expect("a line");
        assert!(last.contains("ballpark vertical transformation"), "{last}");
    }
}
