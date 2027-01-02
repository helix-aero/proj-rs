//! Vendored PROJ 9.9 `gie` suite.
//!
//! The runner is `proj_rs::gie`. `tests/gie/passing.txt` is the ratchet: the
//! live pass count must equal that file.

mod common;

use proj_rs::gie::{run_text, Config, Counts};
use std::fs;
use std::path::PathBuf;

/// Files PROJ runs only when the network is on: `test/CMakeLists.txt` adds them
/// with `PROJ_NETWORK=ON` and no test without it.
const NETWORK_FILES: &[&str] = &["nkg.gie", "epsg_grid.gie", "tinshift_gpkg_network.gie"];

fn network_enabled() -> bool {
    std::env::var("PROJ_NETWORK").is_ok_and(|value| {
        value.eq_ignore_ascii_case("on")
            || value.eq_ignore_ascii_case("yes")
            || value.eq_ignore_ascii_case("true")
    })
}

/// The directories `common::fixture_search_path` puts on `PROJ_DATA`, which is
/// where a `require_grid` name is looked for.
fn test_config() -> Config {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    Config {
        network: network_enabled(),
        grid_dirs: vec![root.join("data"), root.join("data").join("tests")],
    }
}

/// Cases of the vendored files whose expected value is a defect of PROJ that proj-rs corrects
/// (`docs/PROJ-9.9.1-DEFECTS.md`): file, start of the definition, number of cases. The files keep the
/// values of PROJ. These cases must differ from them, and count as handled.
const CORRECTED: &[(&str, &str, usize)] = &[
    // The inverse of Krovak divided by the axis of the ellipsoid as written: 2 cm.
    ("builtins.gie", "+proj=krovak +ellps=GRS80", 4),
    // The conformal sphere of `+R_C` ignored `+lat_0`.
    (
        "builtins.gie",
        "+proj=merc   +R_C +ellps=WGS84 +lat_0=45",
        1,
    ),
    // Constants cut at nine digits: 0.1 mm.
    ("builtins.gie", "+proj=putp4p   +a=6400000", 4),
    // One degree of latitude was 55 km to the north and 169 km to the south.
    (
        "builtins.gie",
        "+proj=tissot   +a=6400000    +lat_1=0.5 +lat_2=2",
        8,
    ),
    (
        "builtins.gie",
        "+proj=tissot   +ellps=GRS80  +lat_1=0.5 +lat_2=2",
        8,
    ),
    // Next to the poles the expected easting is that of a parallel of no width: 7 km.
    ("builtins.gie", "+proj=wink2   +a=6400000    +lat_1=0.5", 4),
    // The latitude of Wagner V is multiplied by 0.8855: the pole was not half as long as the equator.
    ("builtins.gie", "+proj=wag5   +a=6400000", 8),
    // The image of a place on the limb, `0 -60`, was refused: the iteration did not converge.
    ("builtins.gie", "+proj=ortho +ellps=WGS84 +lat_0=30", 1),
];

/// Moves the cases of [`CORRECTED`] from the failures to the handled cases.
fn accept_corrected(name: &str, counts: &mut Counts, notes: &mut Vec<String>) {
    for (_, definition, cases) in CORRECTED.iter().filter(|(file, ..)| *file == name) {
        let before = notes.len();
        notes.retain(|note| {
            !note.contains(&format!("[{definition}")) && !note.contains(&format!("[\"{definition}"))
        });
        let found = before - notes.len();
        assert_eq!(found, *cases, "{name}: corrected cases of {definition}");
        let found = u64::try_from(found).expect("a count");
        counts.failed -= found;
        counts.passed += found;
    }
}

fn main_counts() -> (Counts, Vec<(String, Counts)>, Vec<String>) {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/gie");
    let mut files: Vec<_> = fs::read_dir(&root)
        .expect("vendored gie directory")
        .map(|entry| entry.expect("gie entry").path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "gie"))
        .collect();
    files.sort();
    let config = test_config();
    let mut total = Counts::default();
    let mut per_file = Vec::new();
    let mut failures = Vec::new();
    for path in files {
        let name = path
            .file_name()
            .expect("file name")
            .to_string_lossy()
            .into_owned();
        if !network_enabled() && NETWORK_FILES.contains(&name.as_str()) {
            continue;
        }
        let text = fs::read_to_string(&path).expect("read gie");
        let mut report = run_text(&text, &config);
        accept_corrected(&name, &mut report.counts, &mut report.notes);
        for note in report.notes {
            failures.push(format!("{name}: {note}"));
        }
        total.passed += report.counts.passed;
        total.failed += report.counts.failed;
        total.skipped += report.counts.skipped;
        per_file.push((name, report.counts));
    }
    (total, per_file, failures)
}

#[test]
fn vendored_gie_ratchet() {
    common::use_fixture_search_path();
    let (total, per_file, failures) = main_counts();
    for (name, counts) in &per_file {
        println!(
            "{name} passed={} failed={} skipped={}",
            counts.passed, counts.failed, counts.skipped
        );
    }
    println!(
        "total passed={} failed={} skipped={}",
        total.passed, total.failed, total.skipped
    );
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/gie/passing.txt");
    let mode = if network_enabled() {
        "network"
    } else {
        "offline"
    };
    let expected: u64 = fs::read_to_string(&path)
        .expect("passing.txt")
        .lines()
        .find_map(|line| {
            let mut fields = line.split_whitespace();
            (fields.next() == Some(mode)).then(|| fields.next()?.parse().ok())?
        })
        .expect("passing.txt has no count for this mode");
    assert_eq!(
        total.passed, expected,
        "update the {mode} line of tests/gie/passing.txt to the live pass count"
    );
    // `files.txt` holds `name cases passed` for every file, network ones included.
    // The progress chart in the README is drawn from it.
    let files =
        fs::read_to_string(PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/gie/files.txt"))
            .expect("files.txt");
    for (name, counts) in &per_file {
        let line = files
            .lines()
            .find(|line| line.split_whitespace().next() == Some(name))
            .unwrap_or_else(|| panic!("tests/gie/files.txt has no line for {name}"));
        let numbers: Vec<u64> = line
            .split_whitespace()
            .skip(1)
            .map(|n| n.parse().expect("number"))
            .collect();
        assert_eq!(
            numbers,
            [
                counts.passed + counts.failed + counts.skipped,
                counts.passed
            ],
            "update the {name} line of tests/gie/files.txt (name cases passed)"
        );
    }
    let builtins = per_file
        .iter()
        .find(|(name, _)| name == "builtins.gie")
        .expect("builtins");
    assert_eq!(builtins.1.failed, 0);
    assert_eq!(builtins.1.skipped, 0, "builtins.gie still skips operations");
}

#[test]
fn vendored_9_9_1_cases_all_pass() {
    common::use_fixture_search_path();
    let readme =
        fs::read_to_string(PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/gie/README.md"))
            .expect("README.md");
    assert!(
        readme.contains("(tag `9.9.1`)"),
        "tests/gie/README.md must name tag 9.9.1"
    );
    let (_, per_file, _) = main_counts();
    for (file, cases) in [("builtins.gie", 2639), ("gridshift.gie", 60)] {
        let counts = &per_file
            .iter()
            .find(|(name, _)| name == file)
            .expect(file)
            .1;
        assert_eq!(
            (counts.passed, counts.failed, counts.skipped),
            (cases, 0, 0),
            "{file}"
        );
    }
}
