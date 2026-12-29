//! Defects of the port found while proving its translation (branch `claude/formal`). Every number and every
//! text is an output of `cct -d 6`, `cs2cs -d 9` or `projinfo -o PROJ` of PROJ 9.9.1.

use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};

fn run(program: &str, args: &[&str], input: &str) -> String {
    let mut child = Command::new(program)
        .args(args)
        .env(
            "PROJ_DATA",
            Path::new(env!("CARGO_MANIFEST_DIR")).join("data"),
        )
        .env("PROJ_NETWORK", "OFF")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("the program runs");
    child
        .stdin
        .take()
        .expect("a pipe")
        .write_all(input.as_bytes())
        .expect("the input is read");
    let output = child.wait_with_output().expect("the program ends");
    String::from_utf8(output.stdout).expect("UTF-8")
}

fn cct(args: &str, point: &str) -> String {
    let args: Vec<&str> = ["-d", "6"]
        .into_iter()
        .chain(args.split_whitespace())
        .collect();
    let text = run(env!("CARGO_BIN_EXE_cct"), &args, &format!("{point}\n"));
    let words: Vec<&str> = text.split_whitespace().take(3).collect();
    words.join(" ")
}

fn proj_text(definition: &str) -> String {
    let text = run(
        env!("CARGO_BIN_EXE_projinfo"),
        &["-o", "PROJ", "-q", "--single-line", definition],
        "",
    );
    text.trim().to_owned()
}

#[test]
fn an_angle_is_read_as_dmstor_does() {
    let point = "10 20 0 0";
    for (origin, easting) in [
        ("12d30'r", "-278298.726983"),
        ("-12d30mn", "2504688.542849"),
        ("10°30'W", "2282049.561262"),
    ] {
        assert_eq!(
            cct(&format!("+proj=merc +lon_0={origin}"), point),
            format!("{easting} 2258423.649025 0.000000"),
            "{origin}"
        );
    }
}

#[test]
fn a_step_alone_keeps_the_direction_it_omits() {
    assert_eq!(
        cct("+proj=affine +xoff=1 +omit_fwd", "4e6 1e6 5e6 0"),
        "4000000.000000 1000000.000000 5000000.000000"
    );
}

#[test]
fn calcofi_and_nzmg_read_the_units_and_the_latitude() {
    assert_eq!(
        cct("+proj=calcofi +units=km", "-120 30 0 0"),
        "0.100348 0.078767 0.000000"
    );
    assert_eq!(
        cct("-I +proj=nzmg +geoc", "2595164.375764 6112643.479681 0 0"),
        "174.000000 -40.000000 0.000000"
    );
}

/// `North_American_Datum_27` is NAD27: without the shift the point is 35 m away.
#[test]
fn a_year_of_two_digits_names_the_same_datum() {
    let source = r#"GEOGCS["x",DATUM["North_American_Datum_27",SPHEROID["Clarke 1866",6378206.4,294.978698213898]],PRIMEM["Greenwich",0],UNIT["degree",0.0174532925199433]]"#;
    let text = run(
        env!("CARGO_BIN_EXE_cs2cs"),
        &["-d", "9", source, "EPSG:4326"],
        "-100 40 0\n",
    );
    let words: Vec<&str> = text.split_whitespace().collect();
    assert_eq!(words, ["39.999996882", "-100.000415589", "0.000000000"]);
}

fn geographic(datum: &str) -> String {
    format!(
        r#"{{"type":"GeographicCRS","name":"x","datum":{datum},"coordinate_system":{{"subtype":"ellipsoidal","axis":[{{"name":"Geodetic latitude","abbreviation":"Lat","direction":"north","unit":"degree"}},{{"name":"Geodetic longitude","abbreviation":"Lon","direction":"east","unit":"degree"}}]}}}}"#
    )
}

const ELLIPSOID: &str =
    r#""ellipsoid":{"name":"WGS 84","semi_major_axis":6378137,"inverse_flattening":298.257223563}"#;

#[test]
fn a_name_with_a_nul_ends_there() {
    let crs = geographic(&format!(
        r#"{{"type":"GeodeticReferenceFrame","name":"World Geodetic System 1984\u0000",{ELLIPSOID}}}"#
    ));
    assert_eq!(
        proj_text(&crs),
        "+proj=longlat +datum=WGS84 +no_defs +type=crs"
    );
}
