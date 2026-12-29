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

/// The zero `+towgs84` of `+datum=WGS84` and `+datum=NAD83` still changes the ellipsoid. `proj` drops
/// it, as every shift.
#[test]
fn a_datum_without_shift_changes_the_ellipsoid() {
    let point = "-150 60 100 2010";
    for (datum, expected) in [
        (
            "+datum=WGS84 +ellps=intl",
            "-16698580.735454 8363028.973942 -82.530932",
        ),
        ("+datum=NAD83", "-16697923.618991 8362698.548501 100.000079"),
        (
            "+datum=WGS84 +ellps=WGS84",
            "-16697923.618991 8362698.548501 100.000000",
        ),
    ] {
        assert_eq!(cct(&format!("+proj=merc {datum}"), point), expected);
    }
    assert_eq!(
        cct("+proj=helmert +datum=WGS84 +ellps=intl +x=1", point),
        "-150.000000 60.000000 100.000000"
    );
    let planar = run(
        env!("CARGO_BIN_EXE_proj"),
        &["-f", "%.6f", "+proj=merc", "+datum=WGS84", "+ellps=intl"],
        "3 45\n",
    );
    assert_eq!(planar.trim(), "333971.614709\t5591388.073922");
}

/// `alsk` and `gs50` replace the ellipsoid, and `+geoc` keeps the flattening of the first one. The inverse
/// of `alsk` differs from PROJ, whose inverse divides by another semi-major axis.
#[test]
fn geocentric_latitudes_use_the_ellipsoid_as_written() {
    let point = "-150 60 100 2010";
    assert_eq!(
        cct("+proj=alsk +geoc", point),
        "110652.883076 -424514.003992 100.000000"
    );
    assert_eq!(
        cct("+proj=gs50 +geoc", point),
        "-1648070.900205 1959080.412450 100.000000"
    );
    assert_eq!(
        cct("-I +proj=alsk +geoc", "182867.3870 -442734.7600 100 2010"),
        "-148.715095 59.809749 100.000000"
    );
    assert_eq!(
        cct("-I +proj=calcofi +geoc", "-77.725836 99.076559 100 2010"),
        "-150.000000 60.000000 100.000000"
    );
    assert_eq!(
        cct("+proj=bertin1953 +geoc", point),
        "-818775.512248 7849774.684118 100.000000"
    );
    assert_eq!(
        cct("+proj=peirce_q +geoc", point),
        "-1708131.794145 2961629.570770 100.000000"
    );
}

#[test]
fn every_step_that_gives_longitudes_wraps_them() {
    for (step, expected) in [
        ("+proj=geoc +ellps=GRS80", "210.000000 59.833076 100.000000"),
        (
            "+proj=geogoffset +dlon=3600",
            "211.000000 60.000000 100.000000",
        ),
        (
            "+proj=vertoffset +lat_0=40 +lon_0=5 +dh=1",
            "210.000000 60.000000 101.000000",
        ),
        (
            "+proj=unitconvert +xy_in=deg +xy_out=rad",
            "210.000000 60.000000 100.000000",
        ),
    ] {
        assert_eq!(
            cct(&format!("{step} +lon_wrap=180"), "-150 60 100 2010"),
            expected
        );
    }
}

/// Two dynamic datums of one name and one epoch are the same only with the same deformation model.
#[test]
fn dynamic_datums_of_other_models_are_not_the_same() {
    let geographic = |model: &str| {
        format!(
            "GEOGCRS[\"A\",DYNAMIC[FRAMEEPOCH[2010]{model}],DATUM[\"My datum\",\
             ELLIPSOID[\"GRS 1980\",6378137,298.257222101]],CS[ellipsoidal,2],\
             AXIS[\"latitude\",north],AXIS[\"longitude\",east],\
             ANGLEUNIT[\"degree\",0.0174532925199433]]"
        )
    };
    let vertical = |model: &str| {
        format!(
            "VERTCRS[\"A\",DYNAMIC[FRAMEEPOCH[2010]{model}],VDATUM[\"My vdatum\"],\
             CS[vertical,1],AXIS[\"up (H)\",up],LENGTHUNIT[\"metre\",1]]"
        )
    };
    let summary = |source: &str, target: &str| {
        let args = ["--summary", "-s", source, "-t", target];
        run(env!("CARGO_BIN_EXE_projinfo"), &args, "")
            .lines()
            .last()
            .unwrap_or_default()
            .to_owned()
    };
    let alpha = ",MODEL[\"alpha model\"]";
    for (model, expected) in [
        (
            ",MODEL[\"beta model\"]",
            "unknown id, Ballpark geographic offset from A to A, unknown accuracy, World, has ballpark \
             transformation",
        ),
        (
            "",
            "unknown id, Ballpark geographic offset from A to A, unknown accuracy, World, has ballpark \
             transformation",
        ),
        (
            ",MODEL[\"ALPHA_model\"]",
            "unknown id, Null geographic offset from A to A, 0 m, World",
        ),
    ] {
        assert_eq!(summary(&geographic(alpha), &geographic(model)), expected);
    }
    let earlier = geographic(alpha).replace("FRAMEEPOCH[2010]", "FRAMEEPOCH[2005]");
    assert_eq!(
        summary(&geographic(alpha), &earlier),
        "unknown id, Ballpark geographic offset from A to A, unknown accuracy, World, has ballpark \
         transformation"
    );
    for (model, expected) in [
        (
            ",MODEL[\"beta model\"]",
            "unknown id, Transformation from A to A (ballpark vertical transformation), unknown accuracy, \
             World, has ballpark transformation",
        ),
        (
            ",MODEL[\"ALPHA_model\"]",
            "unknown id, Conversion from A to A, 0 m, World",
        ),
    ] {
        assert_eq!(summary(&vertical(alpha), &vertical(model)), expected);
    }
}

#[test]
fn ellipsoid_parameters_have_the_limits_and_the_order_of_proj() {
    for rf in ["0.5", "0.9", "1"] {
        let definition = format!("+proj=merc +a=1000 +rf={rf}");
        assert!(proj_rs::Operation::create(&definition).is_err(), "{rf}");
    }
    let point = "2 45 0 0";
    assert_eq!(
        cct("+proj=merc +a=1000 +rf=1.5", point),
        "34.906585 122.677279 0.000000"
    );
    assert_eq!(
        cct("+proj=merc +ellps=GRS80 +R_C +R_lat_a=45", point),
        "222638.040954 5621497.735704 0.000000"
    );
    assert_eq!(
        cct("+proj=merc +ellps=GRS80 +R_C +R_lat_g=45", point),
        "222637.726004 5621489.783361 0.000000"
    );
}

#[test]
fn a_pipeline_end_in_grads_is_not_an_angle_in_degrees() {
    let utm =
        "+proj=pipeline +step +proj=unitconvert +xy_in=grad +xy_out=rad +step +proj=utm +zone=31";
    assert_eq!(
        cct(utm, "1.5 46.75 0 0"),
        "363509.544191 4659420.603453 0.000000"
    );
    assert_eq!(
        cct(&format!("-I {utm}"), "363509.544181 4659420.603595 0 0"),
        "1.500000 46.750000 0.000000"
    );
    let swapped = "+proj=pipeline +step +proj=axisswap +order=2,1 +step +proj=unitconvert +xy_in=grad +xy_out=rad \
                   +step +proj=merc";
    assert_eq!(
        cct(swapped, "2 45 0 0"),
        "4508439.377128 199066.882673 0.000000"
    );
}

#[test]
fn a_step_without_unit_takes_the_unit_of_the_step_after_it() {
    let mismatched =
        "+proj=pipeline +step +proj=merc +step +proj=axisswap +order=2,1 +step +proj=utm +zone=31";
    assert!(proj_rs::Operation::create(mismatched).is_err());
}

#[test]
fn omit_flags_name_the_direction_of_the_caller_even_under_a_global_inv() {
    let chain = "+proj=pipeline +inv +step +proj=axisswap +order=2,1 +step +proj=helmert +x=10";
    for (definition, expected) in [
        (format!("{chain} +omit_fwd"), "2.000000 1.000000 3.000000"),
        (
            format!("-I {chain} +omit_fwd"),
            "12.000000 1.000000 3.000000",
        ),
        (format!("{chain} +omit_inv"), "2.000000 -9.000000 3.000000"),
        (
            format!("-I {chain} +omit_inv"),
            "2.000000 1.000000 3.000000",
        ),
    ] {
        assert_eq!(cct(&definition, "1 2 3 4"), expected, "{definition}");
    }
}

#[test]
fn the_factors_ignore_the_datum_and_the_output_unit() {
    for definition in [
        "+proj=utm +zone=31 +datum=NAD83 +units=us-ft",
        "+proj=utm +zone=31 +ellps=GRS80 +towgs84=100,0,0 +units=us-ft",
        "+proj=utm +zone=31 +ellps=GRS80",
    ] {
        let factors = proj_rs::Proj::new(definition)
            .expect(definition)
            .factors(4f64.to_radians(), 46f64.to_radians())
            .expect("factors");
        assert!(
            (factors.meridional_scale - 0.999_673_706_724_857_4).abs() < 1e-9,
            "{definition}: {}",
            factors.meridional_scale
        );
        assert!(
            (factors.parallel_scale - 0.999_673_706_674_754).abs() < 1e-9,
            "{definition}: {}",
            factors.parallel_scale
        );
    }
}

/// PROJ stops at 16 levels of nodes (`WKTNode::createFrom`).
#[test]
fn a_wkt_nested_without_end_is_refused() {
    let nested = |levels: usize| {
        format!(
            "GEOGCS[\"x\",{}\"x\"{}]",
            "A[".repeat(levels),
            "]".repeat(levels)
        )
    };
    for levels in [16, 17, 200_000] {
        let Err(error) = proj_rs::Proj::new(&nested(levels)) else {
            panic!("{levels} levels are read");
        };
        assert!(error.to_string().contains("nesting"), "{levels}: {error}");
    }
}

#[test]
fn a_control_character_is_escaped_in_projjson() {
    let wkt = "GEOGCRS[\"a\tb\u{1}c\rd\u{8}e\u{c}f\u{1f}g\",DATUM[\"World Geodetic System 1984\",\
        ELLIPSOID[\"WGS 84\",6378137,298.257223563]],CS[ellipsoidal,2],AXIS[\"lat\",north],\
        AXIS[\"lon\",east],ANGLEUNIT[\"degree\",0.0174532925199433]]";
    let text = run(
        env!("CARGO_BIN_EXE_projinfo"),
        &[wkt, "-o", "PROJJSON", "-q"],
        "",
    );
    assert!(
        text.contains(r#""name": "a\tb\u0001c\rd\be\ff\u001Fg","#),
        "{text}"
    );
}

fn projjson_named(name: &str) -> String {
    format!(
        r#"{{"type":"GeographicCRS","name":"{name}","datum":{{"type":"GeodeticReferenceFrame","name":"d","ellipsoid":{{"name":"e","semi_major_axis":6378137,"inverse_flattening":298.257223563}}}},"coordinate_system":{{"subtype":"ellipsoidal","axis":[{{"name":"Latitude","abbreviation":"lat","direction":"north","unit":"degree"}},{{"name":"Longitude","abbreviation":"lon","direction":"east","unit":"degree"}}]}}}}"#
    )
}

#[test]
fn a_surrogate_pair_is_one_character_in_projjson() {
    let crs = projjson_named(r"a\ud83d\ude00b");
    let text = run(
        env!("CARGO_BIN_EXE_projinfo"),
        &[&crs, "-o", "PROJJSON", "-q"],
        "",
    );
    assert!(text.contains("\"name\": \"a\u{1f600}b\","), "{text}");
    assert!(proj_rs::Proj::new(&crs).is_ok());
    for name in [r"a\ud83db", r"a\ud83d\u0041", r"a\ude00", "a\tb"] {
        assert!(proj_rs::Proj::new(&projjson_named(name)).is_err(), "{name}");
    }
}

#[test]
fn projjson_on_a_single_line() {
    let text = run(
        env!("CARGO_BIN_EXE_projinfo"),
        &[
            "EPSG:7030",
            "-k",
            "ellipsoid",
            "-o",
            "PROJJSON",
            "-q",
            "--single-line",
        ],
        "",
    );
    assert_eq!(
        text.trim_end(),
        r#"{"$schema":"https://proj.org/schemas/v0.7/projjson.schema.json","type":"Ellipsoid","name":"WGS 84","semi_major_axis":6378137,"inverse_flattening":298.257223563,"id":{"authority":"EPSG","code":7030}}"#
    );
}

#[test]
fn a_rotated_geographic_crs_keeps_its_datum_shift_and_its_meridian() {
    let rotation = "+o_lat_p=39.25 +o_lon_p=0 +lon_0=18 +ellps=bessel";
    for (input, expected) in [
        (
            "+towgs84=1,2,3",
            format!("{rotation} +towgs84=1,2,3,0,0,0,0"),
        ),
        ("+nadgrids=@null", format!("{rotation} +nadgrids=@null")),
        ("+pm=paris", format!("+pm=paris {rotation} +pm=paris")),
        ("", rotation.to_owned()),
    ] {
        let definition = format!("+proj=ob_tran +o_proj=longlat {rotation} {input} +type=crs");
        let text = run(
            env!("CARGO_BIN_EXE_projinfo"),
            &[&definition, "-o", "PROJ", "-q"],
            "",
        );
        assert_eq!(
            text.trim_end(),
            format!("+proj=ob_tran +o_proj=longlat {expected} +no_defs +type=crs"),
            "{input}"
        );
    }
}

#[test]
fn a_derived_vertical_crs_is_dynamic_when_its_base_is() {
    let metadata = r#"COORDINATEMETADATA[VERTCRS["derived",BASEVERTCRS["base",DYNAMIC[FRAMEEPOCH[2010]],VDATUM["frame"]],DERIVINGCONVERSION["c",METHOD["Vertical Offset",ID["EPSG",9616]],PARAMETER["Vertical Offset",0.1,LENGTHUNIT["metre",1],ID["EPSG",8603]]],CS[vertical,1],AXIS["gravity-related height (H)",up],LENGTHUNIT["metre",1]],EPOCH[2020]]"#;
    let mut parser = proj_rs::WktParser::new();
    let object = parser.create_from_wkt(metadata).expect("PROJ reads it");
    assert!(
        matches!(&object, proj_rs::WktObject::CoordinateMetadata(metadata)
            if metadata.crs().is_dynamic() && metadata.coordinate_epoch() == Some(2020.0)),
        "{object:?}"
    );
}
