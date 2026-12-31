//! Defects of the port found while proving its translation (branch `claude/formal`). Every number and every
//! text is an output of `cct`, `cs2cs` or `projinfo` of PROJ 9.9.1, except for the GeoTIFF grids: the reference
//! is built without TIFF, and their values follow from the samples of the file.

use proj_rs::create_crs_from_proj_string;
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
    let _ = child
        .stdin
        .take()
        .expect("a pipe")
        .write_all(input.as_bytes());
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

fn cct_with_dictionary(name: &str, args: &str, point: &str) -> Option<String> {
    let dir = std::env::temp_dir().join(format!("proj-rs-{name}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a directory");
    let text = "<plain> +proj=merc +lat_ts=10 +ellps=GRS80 <>\n<nest> +init=my:plain <>\n\
        <pipe> +proj=pipeline +step +proj=unitconvert +xy_in=deg +xy_out=rad +step +proj=merc <>\n";
    std::fs::write(dir.join("my"), text).expect("the dictionary is written");
    let mut child = Command::new(env!("CARGO_BIN_EXE_cct"))
        .args(["-d", "3"])
        .args(args.split_whitespace())
        .env("PROJ_DATA", &dir)
        .env("PROJ_NETWORK", "OFF")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .expect("the program runs");
    let _ = child
        .stdin
        .take()
        .expect("a pipe")
        .write_all(point.as_bytes());
    let output = child.wait_with_output().expect("the program ends");
    std::fs::remove_dir_all(&dir).expect("the directory is removed");
    let text = String::from_utf8(output.stdout).expect("UTF-8");
    let words: Vec<&str> = text.split_whitespace().take(2).collect();
    output.status.success().then(|| words.join(" "))
}

#[test]
fn a_dictionary_line_comes_before_the_words_of_the_caller() {
    for args in [
        "+init=my:plain +lat_ts=40",
        "+lat_ts=40 +init=my:plain",
        "+proj=pipeline +step +lat_ts=40 +init=my:plain",
    ] {
        assert_eq!(
            cct_with_dictionary("order", args, "2 49 0 0\n").as_deref(),
            Some("219278.728 6148377.527"),
            "{args}"
        );
    }
}

#[test]
fn a_dictionary_line_does_not_name_another_one() {
    assert_eq!(
        cct_with_dictionary("nest", "+init=my:nest", "2 49 0 0\n"),
        None
    );
}

#[test]
fn a_dictionary_line_may_be_a_pipeline_inside_a_pipeline() {
    let step = "+proj=pipeline +step +init=my:pipe";
    assert_eq!(
        cct_with_dictionary("pipe", step, "2 49 0 0\n").as_deref(),
        Some("222638.982 6242596.000")
    );
    for args in [
        "+init=my:pipe +inv",
        "+proj=pipeline +step +inv +init=my:pipe",
        "+proj=pipeline +inv +step +init=my:pipe",
    ] {
        assert_eq!(
            cct_with_dictionary("pipe-inv", args, "222638.982 6242596 0 0\n").as_deref(),
            Some("2.000 49.000"),
            "{args}"
        );
    }
}

/// A vertical grid of 2 by 2 nodes at 1.5 m, uncompressed, whose GDAL scale is 2 with a blank before it.
fn grid_file(name: &str, fill_order: u16, predictor: u16) -> std::path::PathBuf {
    const SHORT: u16 = 3;
    const LONG: u16 = 4;
    const DOUBLE: u16 = 12;
    let doubles = |values: &[f64]| -> Vec<u8> {
        values
            .iter()
            .flat_map(|value| value.to_le_bytes())
            .collect()
    };
    let metadata = "<GDALMetadata><Item name=\"SCALE\" sample=\"0\" role=\"scale\"> 2</Item>\
        <Item name=\"OFFSET\" sample=\"0\" role=\"offset\"> 0</Item></GDALMetadata>\0";
    let samples: Vec<u8> = [1.5_f32; 4].iter().flat_map(|v| v.to_le_bytes()).collect();
    let short = |value: u16| value.to_le_bytes().to_vec();
    let geo_keys: Vec<u8> = [1_u16, 1, 0, 1, 1025, 0, 1, 2]
        .iter()
        .flat_map(|value| value.to_le_bytes())
        .collect();
    let tags: Vec<(u16, u16, u32, Vec<u8>)> = vec![
        (256, SHORT, 1, short(2)),
        (257, SHORT, 1, short(2)),
        (258, SHORT, 1, short(32)),
        (259, SHORT, 1, short(1)),
        (262, SHORT, 1, short(1)),
        (266, SHORT, 1, short(fill_order)),
        (273, LONG, 1, 8_u32.to_le_bytes().to_vec()),
        (277, SHORT, 1, short(1)),
        (278, SHORT, 1, short(2)),
        (279, LONG, 1, 16_u32.to_le_bytes().to_vec()),
        (284, SHORT, 1, short(1)),
        (317, SHORT, 1, short(predictor)),
        (339, SHORT, 1, short(3)),
        (33550, DOUBLE, 3, doubles(&[1.0, 1.0, 0.0])),
        (33922, DOUBLE, 6, doubles(&[0.0, 0.0, 0.0, 10.0, 50.0, 0.0])),
        (34735, SHORT, 8, geo_keys),
        (
            42112,
            2,
            u32::try_from(metadata.len()).expect("short"),
            metadata.into(),
        ),
    ];
    let mut file = b"II*\0".to_vec();
    file.extend(24_u32.to_le_bytes());
    file.extend(&samples);
    let count = u16::try_from(tags.len()).expect("few tags");
    let mut place = 24 + 2 + 12 * u32::from(count) + 4;
    let mut extra: Vec<u8> = Vec::new();
    file.extend(count.to_le_bytes());
    for (tag, kind, length, mut value) in tags {
        file.extend(tag.to_le_bytes());
        file.extend(kind.to_le_bytes());
        file.extend(length.to_le_bytes());
        if value.len() <= 4 {
            value.resize(4, 0);
            file.extend(&value);
        } else {
            file.extend(place.to_le_bytes());
            place += u32::try_from(value.len()).expect("short");
            extra.extend(&value);
        }
    }
    file.extend(0_u32.to_le_bytes());
    file.extend(&extra);
    let path = std::env::temp_dir().join(format!("proj-rs-{name}-{}.tif", std::process::id()));
    std::fs::write(&path, file).expect("the grid is written");
    path
}

/// libtiff applies a predictor to LZW and Deflate only, and PROJ skips the blanks before a number.
#[test]
fn an_uncompressed_grid_has_no_predictor_and_its_scale_is_read() {
    for predictor in [1, 2, 3] {
        let path = grid_file(&format!("predictor-{predictor}"), 1, predictor);
        let definition = format!("+proj=vgridshift +multiplier=1 +grids={}", path.display());
        let answer = cct(&definition, "10.5 49.5 0 0");
        std::fs::remove_file(&path).expect("the grid is removed");
        assert_eq!(answer, "10.500000 49.500000 3.000000", "{predictor}");
    }
}

#[test]
fn a_grid_with_its_bits_in_reverse_order_is_refused() {
    let path = grid_file("fill-order", 2, 1);
    let definition = format!("+proj=vgridshift +multiplier=1 +grids={}", path.display());
    let answer = cct(&definition, "10.5 49.5 0 0");
    std::fs::remove_file(&path).expect("the grid is removed");
    assert!(!answer.contains("49.5"), "{answer}");
}

#[test]
fn projinfo_reads_back_every_kind_of_object() {
    let one_line = |arguments: &[&str]| {
        let fixed = ["-q", "--single-line"];
        let arguments: Vec<&str> = fixed.iter().chain(arguments).copied().collect();
        run(env!("CARGO_BIN_EXE_projinfo"), &arguments, "")
    };
    for (kind, code) in [
        ("ellipsoid", "EPSG:7019"),
        ("datum", "EPSG:6258"),
        ("datum", "EPSG:5129"),
        ("ensemble", "EPSG:6326"),
        ("operation", "EPSG:1149"),
        ("operation", "EPSG:9103"),
        ("crs", "EPSG:7912@2010"),
    ] {
        for format in ["WKT2:2019", "PROJJSON"] {
            let text = if kind == "crs" {
                one_line(&["-o", format, code])
            } else {
                one_line(&["-o", format, "-k", kind, code])
            };
            assert!(!text.trim().is_empty(), "{code}");
            assert_eq!(one_line(&["-o", format, text.trim()]), text, "{code}");
        }
    }
}

fn velocity_grids(name: &str, up: [f32; 4]) -> (std::path::PathBuf, std::path::PathBuf) {
    let radians = std::f64::consts::PI / 180.0;
    let mut horizontal = b"CTABLE V2.0     ".to_vec();
    horizontal.resize(96, 0);
    for value in [10.0, 50.0, 1.0, 2.0] {
        horizontal.extend((value * radians).to_le_bytes());
    }
    for size in [2_i32, 2] {
        horizontal.extend(size.to_le_bytes());
    }
    horizontal.resize(160 + 4 * 8, 0);
    let mut vertical = Vec::new();
    for value in [50.0_f64, 10.0, 2.0, 1.0] {
        vertical.extend(value.to_be_bytes());
    }
    for size in [2_i32, 2] {
        vertical.extend(size.to_be_bytes());
    }
    for value in up {
        vertical.extend(value.to_be_bytes());
    }
    let place = |kind: &str| {
        std::env::temp_dir().join(format!("proj-rs-{name}-{}.{kind}", std::process::id()))
    };
    let paths = (place("ct2"), place("gtx"));
    std::fs::write(&paths.0, horizontal).expect("the grid is written");
    std::fs::write(&paths.1, vertical).expect("the grid is written");
    paths
}

/// -88.8888 marks a GTX node without data. The velocity of the three others is 500 mm a year.
#[test]
fn a_node_without_data_leaves_the_velocity_of_the_others() {
    let (horizontal, vertical) = velocity_grids("velocity", [500.0, -88.8888, 500.0, 500.0]);
    let definition = format!(
        "+proj=pipeline +step +proj=unitconvert +xy_in=deg +xy_out=rad +step +proj=cart +ellps=GRS80 \
         +step +proj=deformation +dt=1 +ellps=GRS80 +xy_grids={} +z_grids={} \
         +step +inv +proj=cart +ellps=GRS80 +step +proj=unitconvert +xy_in=rad +xy_out=deg",
        horizontal.display(),
        vertical.display()
    );
    for latitude in ["50.500000", "51.500000"] {
        assert_eq!(
            cct(&definition, &format!("10.5 {latitude} 100 0")),
            format!("10.500000 {latitude} 100.500000")
        );
    }
    std::fs::remove_file(horizontal).expect("the grid is removed");
    std::fs::remove_file(vertical).expect("the grid is removed");
}

/// A grid of 3 by 3 nodes, one degree apart, with 10 and 20 in its two samples. `last` names the tag whose
/// value ends the file.
fn velocity_tiff(last: u16) -> Vec<u8> {
    let data: Vec<u8> = [10.0_f32, 20.0]
        .repeat(9)
        .iter()
        .flat_map(|value| value.to_le_bytes())
        .collect();
    let doubles = |values: &[f64]| -> Vec<u8> {
        values
            .iter()
            .flat_map(|value| value.to_le_bytes())
            .collect()
    };
    let shorts = |values: &[u16]| -> Vec<u8> {
        values
            .iter()
            .flat_map(|value| value.to_le_bytes())
            .collect()
    };
    let item = |sample: u16, role: &str, value: &str| {
        format!("<Item name=\"{role}\" sample=\"{sample}\" role=\"{role}\">{value}</Item>")
    };
    let metadata = format!(
        "<GDALMetadata>{}{}{}{}{}{}</GDALMetadata>\0",
        item(0, "description", "east_velocity"),
        item(1, "description", "north_velocity"),
        item(0, "unittype", "millimetres per year"),
        item(1, "unittype", "millimetres per year"),
        item(0, "scale", "100"),
        item(1, "scale", "100"),
    );
    let long = |value: u32| (4_u16, 1_u32, value.to_le_bytes().to_vec());
    let short = |value: u16| (3_u16, 1_u32, vec![value.to_le_bytes()[0], 0]);
    let size = u32::try_from(data.len()).expect("a size");
    let tags = [
        (256, short(3)),
        (257, short(3)),
        (258, (3, 2, shorts(&[32, 32]))),
        (259, short(1)),
        (262, short(1)),
        (273, (4, 18, data)),
        (277, short(2)),
        (278, short(3)),
        (279, long(size)),
        (284, short(1)),
        (339, (3, 2, shorts(&[3, 3]))),
        (33550, (12, 3, doubles(&[1.0, 1.0, 0.0]))),
        (33922, (12, 6, doubles(&[0.0, 0.0, 0.0, 9.0, 52.0, 0.0]))),
        (34735, (3, 8, shorts(&[1, 1, 0, 1, 1024, 0, 1, 2]))),
        (
            42112,
            (
                2,
                u32::try_from(metadata.len()).expect("a size"),
                metadata.into_bytes(),
            ),
        ),
        (42113, (2, 8, b"-9999.0\0".to_vec())),
    ];
    let mut order: Vec<usize> = (0..tags.len()).collect();
    order.sort_by_key(|index| tags[*index].0 == last);
    let mut at = 8 + 2 + 12 * tags.len() + 4;
    let mut places = vec![0; tags.len()];
    let mut values: Vec<u8> = Vec::new();
    for index in order {
        let bytes = &tags[index].1 .2;
        if bytes.len() > 4 {
            places[index] = at;
            at += bytes.len();
            values.extend(bytes);
        }
    }
    let mut file = b"II*\0\x08\0\0\0".to_vec();
    file.extend(u16::try_from(tags.len()).expect("a count").to_le_bytes());
    for ((tag, (kind, count, bytes)), place) in tags.iter().zip(places) {
        let strip = *tag == 273;
        file.extend(u16::to_le_bytes(*tag));
        file.extend(u16::to_le_bytes(*kind));
        file.extend(u32::to_le_bytes(if strip { 1 } else { *count }));
        if place == 0 {
            let mut inline = bytes.clone();
            inline.resize(4, 0);
            file.extend(inline);
        } else {
            file.extend(u32::try_from(place).expect("a place").to_le_bytes());
        }
    }
    file.extend([0; 4]);
    file.extend(values);
    file
}

/// 10 and 20 scaled by 100 are 1 m a year to the east and 2 m to the north. A file cut in the middle of the
/// scale, of the marker of the missing nodes or of the keys of its system is refused, not read without them.
#[test]
fn a_velocity_file_cut_in_a_tag_is_refused() {
    let (horizontal, vertical) = velocity_grids("cut-tag", [0.0; 4]);
    let grid = std::env::temp_dir().join(format!("proj-rs-cut-tag-{}.tif", std::process::id()));
    let definition = format!(
        "+proj=pipeline +step +proj=unitconvert +xy_in=deg +xy_out=rad +step +proj=cart +ellps=GRS80 \
         +step +proj=deformation +dt=1 +ellps=GRS80 +xy_grids={} +z_grids={} \
         +step +inv +proj=cart +ellps=GRS80 +step +proj=unitconvert +xy_in=rad +xy_out=deg",
        grid.display(),
        vertical.display()
    );
    let (a, es) = (6_378_137.0_f64, 0.006_694_380_022_9);
    let sine = 51.0_f64.to_radians().sin();
    let w = 1.0 - es * sine * sine;
    let east = (w.sqrt() / (a * (1.0 - sine * sine).sqrt())).to_degrees();
    let north = (2.0 * w * w.sqrt() / (a * (1.0 - es))).to_degrees();
    for last in [34735, 42112, 42113] {
        let whole = velocity_tiff(last);
        std::fs::write(&grid, &whole).expect("the grid is written");
        assert_eq!(
            cct(&definition, "10.5 51 0 0"),
            format!("{:.6} {:.6} 0.000000", 10.5 + east, 51.0 + north)
        );
        std::fs::write(&grid, &whole[..whole.len() - 3]).expect("the grid is written");
        assert_eq!(cct(&definition, "10.5 51 0 0"), "", "{last}");
    }
    for path in [&grid, &horizontal, &vertical] {
        std::fs::remove_file(path).expect("the grid is removed");
    }
}

#[test]
fn a_rotated_system_names_the_shift_of_its_datum() {
    let text = run(
        env!("CARGO_BIN_EXE_projinfo"),
        &[
            "-q",
            "-o",
            "WKT2:2019",
            "+proj=ob_tran +o_proj=longlat +o_lon_p=-162 +o_lat_p=39.25 +ellps=intl +towgs84=-87,-98,-121 +type=crs",
        ],
        "",
    );
    assert!(
        text.contains("ellipsoid using towgs84=-87,-98,-121\""),
        "{text}"
    );
}

#[test]
fn a_derived_system_with_an_affine_method_is_converted() {
    let site = std::fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data/derived_projected/affine_site.wkt"),
    )
    .expect("the system");
    for (source, target, point, expected) in [
        (
            site.trim(),
            "EPSG:4326",
            "100000 4000000",
            "34.683740 -3.283681 0.000000",
        ),
        (
            "EPSG:4326",
            site.trim(),
            "36.5 4.2",
            "1171229.343132 4013221.399090 0.000000",
        ),
    ] {
        let text = run(
            env!("CARGO_BIN_EXE_cs2cs"),
            &["-f", "%.6f", source, target],
            &format!("{point}\n"),
        );
        let words: Vec<&str> = text.split_whitespace().collect();
        assert_eq!(words.join(" "), expected);
    }
}

fn projinfo_text(format: &str, object: &str) -> String {
    run(
        env!("CARGO_BIN_EXE_projinfo"),
        &["-o", format, "-q", "--single-line", object],
        "",
    )
}

#[test]
fn a_parametric_unit_stays_parametric() {
    let object = r#"{"type":"VerticalCRS","name":"a","datum":{"type":"VerticalReferenceFrame","name":"da"},
        "coordinate_system":{"subtype":"vertical","axis":[{"name":"Pressure","abbreviation":"p","direction":"up",
        "unit":{"type":"ParametricUnit","name":"hectopascal","conversion_factor":100}}]}}"#;
    let text = projinfo_text("WKT2:2019", object);
    assert!(
        text.contains(r#"PARAMETRICUNIT["hectopascal",100]"#),
        "{text}"
    );
}

/// PROJ writes `123` and `1.`: the first is another code, the second is not JSON (RFC 8259).
#[test]
fn codes_and_versions_are_written_as_valid_json() {
    let system = |id: &str| {
        format!(
            r#"GEOGCRS["a",DATUM["d",ELLIPSOID["e",6378137,298.257223563]],CS[ellipsoidal,2],AXIS["latitude",north],AXIS["longitude",east],ANGLEUNIT["degree",0.0174532925199433],ID["FOO",{id}]]"#
        )
    };
    for (id, code, version) in [
        (r#""0123","1.""#, r#""0123""#, r#""1.""#),
        (r#""0","1.5""#, "0", "1.5"),
        (r#""120","2""#, "120", "2"),
        (r#""12a","nan""#, r#""12a""#, r#""nan""#),
    ] {
        let text: String = projinfo_text("PROJJSON", &system(id))
            .split_whitespace()
            .collect();
        assert!(
            text.contains(&format!(r#""code":{code},"version":{version}}}"#)),
            "{id}: {text}"
        );
    }
}

#[test]
fn a_datum_of_projjson_keeps_its_ellipsoid_and_its_meridian() {
    let object = r#"{"type":"GeographicCRS","name":"a","datum":{"type":"GeodeticReferenceFrame","name":"d",
        "ellipsoid":{"name":"e","semi_major_axis":6378249.2,"semi_minor_axis":6356515},
        "prime_meridian":{"name":"Paris","longitude":{"value":2.5969213,
        "unit":{"type":"AngularUnit","name":"grad","conversion_factor":0.015707963267949}}}},
        "coordinate_system":{"subtype":"ellipsoidal","axis":[
        {"name":"Latitude","abbreviation":"lat","direction":"north","unit":"degree"},
        {"name":"Longitude","abbreviation":"lon","direction":"east","unit":"degree"}]}}"#;
    let text = projinfo_text("WKT2:2019", object);
    assert!(
        text.contains(r#"ELLIPSOID["e",6378249.2,293.466021293627"#),
        "{text}"
    );
    assert!(
        text.contains(r#"PRIMEM["Paris",2.5969213,ANGLEUNIT["grad",0.015707963267949"#),
        "{text}"
    );
}

fn converted(source: &str, target: &str, point: &str) -> String {
    let text = run(
        env!("CARGO_BIN_EXE_cs2cs"),
        &["-f", "%.6f", source, target],
        &format!("{point}\n"),
    );
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

#[test]
fn a_derived_system_with_the_affine_method_in_3d_is_converted() {
    let site = std::fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/data/derived_projected/affine_3d_site.wkt"),
    )
    .expect("the system");
    let site = site.trim();
    assert_eq!(
        converted("EPSG:4326", site, "36.5 4.2 10"),
        "1171234.343132 4013223.899090 18.000000"
    );
    assert_eq!(
        converted(site, "EPSG:4326", "100000 4000000 10"),
        "34.683725 -3.283694 4.666667"
    );
}

fn unnamed_geographic(datum: &str, longitude: &str, unit: &str) -> String {
    format!(
        r#"GEOGCRS["x",DATUM[{datum}],PRIMEM["Greenwich",0],CS[ellipsoidal,2],AXIS["latitude",north,ORDER[1],{unit}],AXIS["longitude",{longitude},ORDER[2],{unit}]]"#
    )
}

const WGS_84: &str = r#""World Geodetic System 1984",ELLIPSOID["WGS 84",6378137,298.257223563]"#;
const NTF: &str = r#""Nouvelle Triangulation Francaise",ELLIPSOID["Clarke 1880 (IGN)",6378249.2,293.466021293627]"#;
const DEGREE: &str = r#"ANGLEUNIT["degree",0.0174532925199433]"#;
const GRAD: &str = r#"ANGLEUNIT["grad",0.015707963267949]"#;

#[test]
fn a_longitude_counted_westwards_changes_sign() {
    let west = unnamed_geographic(WGS_84, "west", DEGREE);
    assert_eq!(
        converted(&west, "OGC:CRS84", "45 -3"),
        "3.000000 45.000000 0.000000"
    );
    assert_eq!(
        converted("OGC:CRS84", &west, "3 45"),
        "45.000000 -3.000000 0.000000"
    );
}

/// The database defines the ellipsoid of NTF by its semi-minor axis, the text by its flattening.
#[test]
fn a_datum_is_found_when_its_ellipsoid_is_written_another_way() {
    assert_eq!(
        converted(
            &unnamed_geographic(NTF, "east", DEGREE),
            "EPSG:4326",
            "47 3"
        ),
        "46.999950 2.999328 0.000000"
    );
}

#[test]
fn a_system_given_as_wkt_is_printed_in_degrees() {
    let grads = unnamed_geographic(WGS_84, "east", GRAD);
    assert_eq!(
        converted("EPSG:4326", &grads, "47 3"),
        "47.000000 3.000000 0.000000"
    );
    let degrees = unnamed_geographic(WGS_84, "east", DEGREE);
    let text = run(
        env!("CARGO_BIN_EXE_cs2cs"),
        &["EPSG:4326", &degrees],
        "47 3\n",
    );
    assert_eq!(text.trim(), "47dN\t3dE 0.000");
}

#[test]
fn the_steps_of_an_operation_keep_every_angular_unit() {
    let source = unnamed_geographic(
        WGS_84,
        "west",
        r#"ANGLEUNIT["arc-second",4.84813681109536E-06]"#,
    );
    let text = run(
        env!("CARGO_BIN_EXE_projinfo"),
        &[
            "-q",
            "-o",
            "PROJ",
            "--single-line",
            "-s",
            &source,
            "-t",
            "EPSG:4978",
        ],
        "",
    );
    assert_eq!(
        text.trim(),
        "+proj=pipeline +step +proj=axisswap +order=-2,1 +step +proj=unitconvert \
         +xy_in=4.84813681109536e-06 +xy_out=rad +step +proj=cart +ellps=WGS84"
    );
}

/// `OperationMethod::getEPSGCode`: a method without identifier has the code of its name.
#[test]
fn a_projection_without_identifier_keeps_its_axes() {
    let system = |method: &str, parameters: &[(&str, &str, &str)], axes: [&str; 2]| {
        let parameters: String = parameters
            .iter()
            .map(|(name, value, unit)| format!(r#",PARAMETER["{name}",{value},{unit}]"#))
            .collect();
        format!(
            r#"PROJCRS["x",BASEGEOGCRS["y",DATUM["World Geodetic System 1984",ELLIPSOID["WGS 84",6378137,298.257223563]]],CONVERSION["z",METHOD["{method}"]{parameters}],CS[Cartesian,2],AXIS["a",{},ORDER[1]],AXIS["b",{},ORDER[2]],LENGTHUNIT["metre",1]]"#,
            axes[0], axes[1]
        )
    };
    let (metre, one) = (r#"LENGTHUNIT["metre",1]"#, r#"SCALEUNIT["unity",1]"#);
    let transverse = [
        ("Latitude of natural origin", "0", DEGREE),
        ("Longitude of natural origin", "25", DEGREE),
        ("Scale factor at natural origin", "1", one),
        ("False easting", "0", metre),
        ("False northing", "0", metre),
    ];
    let krovak = [
        ("Latitude of projection centre", "49.5", DEGREE),
        ("Longitude of origin", "24.8333333333333", DEGREE),
        ("Co-latitude of cone axis", "30.2881397527778", DEGREE),
        ("Latitude of pseudo standard parallel", "78.5", DEGREE),
        ("Scale factor on pseudo standard parallel", "0.9999", one),
        ("False easting", "0", metre),
        ("False northing", "0", metre),
    ];
    for (target, point, expected) in [
        (
            system(
                "Transverse Mercator (South Orientated)",
                &transverse,
                ["west", "south"],
            ),
            "-30 25.5",
            "-48243.448606 3320218.650506 0.000000",
        ),
        (
            system("Krovak", &krovak, ["south", "west"]),
            "50 15",
            "1058219.600826 703105.689937 0.000000",
        ),
        (
            system("Transverse Mercator 3D", &transverse, ["north", "east"]),
            "-30 25.5",
            "-3320218.650506 48243.448606 0.000000",
        ),
    ] {
        assert_eq!(converted("EPSG:4326", &target, point), expected);
    }
}

#[test]
fn a_grid_transformation_without_identifier_keeps_its_method() {
    let height = |name: &str| {
        format!(
            r#"VERTCRS["{name}",VDATUM["{name} datum"],CS[vertical,1],AXIS["gravity-related height",up,LENGTHUNIT["metre",1]]]"#
        )
    };
    let operation = format!(
        r#"COORDINATEOPERATION["t",SOURCECRS[{}],TARGETCRS[{}],METHOD["Vertical Offset by Grid Interpolation (gtx)"],PARAMETERFILE["Vertical offset file","x.gtx"]]"#,
        height("a"),
        height("b")
    );
    assert_eq!(
        projinfo_text("PROJ", &operation).trim(),
        "+proj=vgridshift +grids=x.gtx +multiplier=1"
    );
}

#[test]
fn a_number_that_is_not_finite_is_refused() {
    let wkt = |longitude: &str| {
        format!(
            r#"GEOGCRS["x",DATUM["d",ELLIPSOID["e",6378137,298.257223563]],PRIMEM["g",{longitude},ANGLEUNIT["degree",0.0174532925199433]],CS[ellipsoidal,2],AXIS["lat",north],AXIS["lon",east],ANGLEUNIT["degree",0.0174532925199433]]"#
        )
    };
    let json = |longitude: &str| {
        format!(
            r#"{{"type":"GeographicCRS","name":"x","datum":{{"type":"GeodeticReferenceFrame","name":"d","ellipsoid":{{"name":"e","semi_major_axis":6378137,"inverse_flattening":298.257223563}},"prime_meridian":{{"name":"g","longitude":{longitude}}}}},"coordinate_system":{{"subtype":"ellipsoidal","axis":[{{"name":"a","abbreviation":"b","direction":"north","unit":"degree"}},{{"name":"c","abbreviation":"d","direction":"east","unit":"degree"}}]}}}}"#
        )
    };
    let read = |text: &str| projinfo_text("PROJJSON", text).contains("GeographicCRS");
    assert!(read(&wkt("1E2")) && read(&json("1e2")));
    for longitude in ["1E400", "-1e400", "inf", "nan"] {
        assert!(!read(&wkt(longitude)), "{longitude}");
        assert!(!read(&json(longitude)), "{longitude}");
    }
}

fn operation_text(format: &str, object: &str) -> String {
    run(
        env!("CARGO_BIN_EXE_projinfo"),
        &[
            "-k",
            "operation",
            "-o",
            format,
            "-q",
            "--single-line",
            object,
        ],
        "",
    )
}

/// `EPSG:1035` starts from a local grid, `EPSG:8952` has a reference epoch of 2000.4.
#[test]
fn a_transformation_written_as_projjson_is_read_back() {
    for code in ["EPSG:1035", "EPSG:8952", "EPSG:10813"] {
        let written = operation_text("PROJJSON", code);
        assert!(written.contains("Transformation"), "{code}: {written}");
        assert_eq!(projinfo_text("PROJJSON", written.trim()), written, "{code}");
    }
}

#[test]
fn projinfo_reads_an_operation_given_as_text() {
    let pipeline = operation_text("PROJ", "EPSG:1618");
    assert!(pipeline.contains("+proj=helmert"), "{pipeline}");
    for format in ["WKT2:2019", "PROJJSON"] {
        let text = operation_text(format, "EPSG:1618");
        assert_eq!(
            operation_text("PROJ", text.trim()),
            pipeline,
            "{format}: {text}"
        );
    }
    let urn = "urn:ogc:def:coordinateOperation:EPSG::1618";
    assert_eq!(operation_text("PROJ", urn), pipeline);
    assert_eq!(projinfo_text("PROJ", urn), pipeline);
}

#[test]
fn projinfo_reads_the_urn_of_every_kind_of_object() {
    for (kind, code, name) in [
        ("ellipsoid", "7030", "WGS 84"),
        ("datum", "6171", "Reseau Geodesique Francais 1993 v1"),
        ("ensemble", "6326", "World Geodetic System 1984 ensemble"),
        ("meridian", "8903", "Paris"),
    ] {
        let text = projinfo_text("PROJJSON", &format!("urn:ogc:def:{kind}:EPSG::{code}"));
        assert!(text.contains(&format!(r#""name":"{name}""#)), "{text}");
    }
}

/// `EPSG:3895` ends where `EPSG:1618` starts; `EPSG:1671` does not start where it ends.
#[test]
fn the_operations_of_a_urn_have_to_meet() {
    let joined = |first: u32, second: u32| {
        projinfo_text(
            "PROJ",
            &format!("urn:ogc:def:coordinateOperation,coordinateOperation:EPSG::{first},coordinateOperation:EPSG::{second}"),
        )
    };
    assert!(joined(3895, 1618).contains("+proj=pipeline"));
    assert!(!joined(1671, 1671).contains("+proj"));
}

/// ISO 19111, 9.4: a horizontal CRS comes first and a vertical one second.
#[test]
fn a_compound_system_is_a_horizontal_then_a_vertical_system() {
    let text = |code: &str| projinfo_text("WKT2:2019", code).trim().to_owned();
    let (geographic, projected, first, second, geocentric) = (
        text("EPSG:4326"),
        text("EPSG:32631"),
        text("EPSG:5773"),
        text("EPSG:3855"),
        text("EPSG:4978"),
    );
    let read = |a: &str, b: &str| {
        projinfo_text("WKT2:2019", &format!(r#"COMPOUNDCRS["c",{a},{b}]"#))
            .starts_with("COMPOUNDCRS")
    };
    assert!(read(&geographic, &first) && read(&projected, &second));
    for (a, b) in [
        (&first, &second),
        (&first, &projected),
        (&geocentric, &first),
        (&projected, &geographic),
    ] {
        assert!(!read(a, b), "{a} {b}");
    }
    assert!(!projinfo_text("PROJ", "EPSG:5773+EPSG:3855").contains("+proj"));
}

/// RFC 8259, section 2: the blanks of JSON are space, tab, line feed and carriage return.
#[test]
fn a_form_feed_is_not_a_blank_of_json() {
    let model = |blank: &str| {
        format!(
            r#"{{{blank}"file_type":"triangulation_file","format_version":"1.0","input_crs":"EPSG:2393","output_crs":"EPSG:3067","transformed_components":["horizontal"],"vertices_columns":["source_x","source_y","target_x","target_y"],"triangles_columns":["idx_vertex1","idx_vertex2","idx_vertex3"],"vertices":[[0,0,10,20],[2,0,12,20],[0,2,10,22]],"triangles":[[0,1,2]]}}"#
        )
    };
    let shifted = |blank: &str| {
        let path = std::env::temp_dir().join(format!(
            "proj-rs-tinshift-{}-{}.json",
            std::process::id(),
            blank.len() + usize::from(blank.starts_with('\u{c}'))
        ));
        std::fs::write(&path, model(blank)).expect("the model is written");
        let file = format!("+file={}", path.display());
        let text = run(
            env!("CARGO_BIN_EXE_cct"),
            &["+proj=tinshift", &file],
            "0.5 0.5 0 0\n",
        );
        std::fs::remove_file(&path).expect("the model is removed");
        text.contains("10.5000")
    };
    assert!(shifted("") && shifted(" \t\r\n"));
    assert!(!shifted("\u{c}"));
}

/// `EPSG:16031` is one conversion, however it is named.
#[test]
fn cct_reads_an_operation_by_its_code_its_urn_and_its_name() {
    let point = "2 49 0 0\n";
    let expected = run(
        env!("CARGO_BIN_EXE_cct"),
        &["+proj=utm", "+zone=31", "+ellps=GRS80"],
        point,
    );
    assert!(expected.contains("5427937.5233"), "{expected}");
    for name in [
        "EPSG:16031",
        "urn:ogc:def:coordinateOperation:EPSG::16031",
        "UTM zone 31N",
    ] {
        assert_eq!(
            run(env!("CARGO_BIN_EXE_cct"), &[name], point),
            expected,
            "{name}"
        );
    }
}

/// The name of `EPSG:11215`, as of some 900 other objects of the database, holds square brackets.
#[test]
fn a_name_with_square_brackets_is_not_wkt() {
    let text = projinfo_text("PROJJSON", "ETRS89-BEL [BEREF2011]");
    assert!(
        text.contains(r#""name":"ETRS89-BEL [BEREF2011]""#),
        "{text}"
    );
}

/// `EPSG:10778` ends with the projection TM35FIN run backwards, `EPSG:10146` starts from a compound CRS.
#[test]
fn a_concatenated_operation_names_the_direction_of_its_last_step() {
    let text = |code: &str| {
        run(
            env!("CARGO_BIN_EXE_projinfo"),
            &["-k", "operation", "-o", "WKT2:2019", "-q", code],
            "",
        )
    };
    let finland = text("EPSG:10778");
    assert!(
        finland.contains(r#"CONVERSION["Inverse of TM35FIN""#),
        "{finland}"
    );
    let indonesia = text("EPSG:10146");
    let source = indonesia.split("TARGETCRS").next().unwrap_or_default();
    assert!(source.contains("COMPOUNDCRS["), "{indonesia}");
}

/// Mercury in planetocentric latitudes: `IAU_2015:19987` is a projected CRS on a spherical coordinate system.
#[test]
fn a_projected_crs_on_planetocentric_latitudes_is_written_whole() {
    let json = projinfo_text("PROJJSON", "IAU_2015:19987");
    assert!(json.contains(r#""subtype":"spherical""#), "{json}");
    let wkt = projinfo_text("WKT1:GDAL", "IAU_2015:19987");
    let base = wkt.split("PROJECTION[").next().unwrap_or_default();
    assert!(
        base.contains(r#"UNIT["degree",0.0174532925199433"#),
        "{wkt}"
    );
    let esri = projinfo_text("WKT1:ESRI", "IAU_2015:19987");
    assert!(
        esri.contains(r#"GEOGCS["GCS_Mercury_2015_Ocentric""#),
        "{esri}"
    );
}

/// `EPSG:1193` moves NTF by -168, -60, 320 m; `ESRI:102581` is NTF with a French zone.
#[test]
fn the_shift_of_a_crs_of_esri_is_the_one_of_epsg() {
    let text = projinfo_text("PROJ", "ESRI:102581");
    assert!(text.contains("+towgs84=-168,-60,320,0,0,0,0"), "{text}");
}

/// Axes swapped before Krovak are those of the angles, not of the projected coordinates.
#[test]
fn a_pipeline_that_does_not_end_in_krovak_is_no_projected_crs() {
    let krovak = "+proj=krovak +ellps=bessel";
    let swap = "+proj=axisswap +order=-2,-1";
    let read = |steps: &str| create_crs_from_proj_string(&format!("+proj=pipeline {steps}"));
    assert!(read(&format!("+step {krovak} +step {swap}")).is_ok());
    assert!(read(&format!("+step +inv {krovak}")).is_err());
    assert!(read(&format!("+step {swap} +step {krovak}")).is_err());
}

/// RFC 8259, section 7: `\u` is followed by four hexadecimal digits. An axis has to name its direction.
#[test]
fn projjson_with_a_bad_escape_or_an_axis_without_direction_is_refused() {
    let crs = |name: &str, direction: &str| {
        format!(
            r#"{{"type":"ProjectedCRS","name":"{name}","base_crs":{{"name":"WGS 84","datum":{{"type":"GeodeticReferenceFrame","name":"World Geodetic System 1984","ellipsoid":{{"name":"WGS 84","semi_major_axis":6378137,"inverse_flattening":298.257223563}}}},"coordinate_system":{{"subtype":"ellipsoidal","axis":[{{"name":"Geodetic latitude","abbreviation":"Lat","direction":"north","unit":"degree"}},{{"name":"Geodetic longitude","abbreviation":"Lon","direction":"east","unit":"degree"}}]}}}},"conversion":{{"name":"c","method":{{"name":"Transverse Mercator","id":{{"authority":"EPSG","code":9807}}}},"parameters":[]}},"coordinate_system":{{"subtype":"Cartesian","axis":[{{"name":"Easting","abbreviation":"E"{direction},"unit":"metre"}},{{"name":"Northing","abbreviation":"N","direction":"north","unit":"metre"}}]}}}}"#
        )
    };
    let east = r#","direction":"east""#;
    let read = |text: String| projinfo_text("PROJ", &text).contains("+proj=tmerc");
    assert!(read(crs(r"\u0041", east)));
    assert!(!read(crs(r"\u+041", east)));
    assert!(!read(crs("a", "")));
}

/// The points of the `gie` of PROJ 9.9.1: a pair with an operation by area takes the one of the point, and the first
/// geocentric step has the ellipsoid of the source.
#[test]
fn gie_takes_the_operation_of_the_point_between_two_crs() {
    let file = std::env::temp_dir().join(format!("proj-rs-pairs-{}.gie", std::process::id()));
    std::fs::write(
        &file,
        "<gie-strict>\n\
         crs_src EPSG:4267\ncrs_dst EPSG:4326\ntolerance 1 mm\n\
         accept 50 -100\nexpect 50.000061948209 -100.000330158466\n\
         accept 9 -80\nexpect 9.001275799959 -79.999835703462\n\
         crs_src EPSG:4267\ncrs_dst EPSG:4978\ntolerance 1 mm\n\
         accept 50 -100 0\nexpect -713345.508262410 -4045447.096663803 4862793.466793888\n\
         </gie-strict>\n",
    )
    .expect("a gie file");
    let report = run(
        env!("CARGO_BIN_EXE_gie"),
        &[file.to_str().expect("a UTF-8 path")],
        "",
    );
    std::fs::remove_file(&file).expect("the file written above");
    assert!(
        report.contains("total:  3 tests succeeded,  0 tests skipped,  0 tests failed."),
        "{report}"
    );
}

/// `JSONParser` of PROJ 9.9.1 (io.cpp): every object has a name, an axis an abbreviation, a CRS a coordinate system, a
/// parameter of a conversion a number.
#[test]
fn projjson_without_a_member_proj_asks_for_is_refused() {
    let whole = projinfo_text("PROJJSON", "EPSG:2154");
    let read = |text: &str| projinfo_text("PROJ", text).contains("+proj=lcc");
    assert!(read(&whole), "{whole}");
    for member in [
        r#""name":"ETRS89-FRA [RGF93 v1] / Lambert-93","#,
        r#""name":"Lambert-93","#,
        r#""name":"Lambert Conic Conformal (2SP)","#,
        r#""name":"Latitude of false origin","#,
        r#""name":"GRS 1980","#,
        r#""name":"Easting","#,
        r#""abbreviation":"X","#,
        r#""subtype":"Cartesian","#,
        r#""value":46.5,"#,
    ] {
        assert!(whole.contains(member), "{member} in {whole}");
        assert!(!read(&whole.replacen(member, "", 1)), "{member}");
    }
    assert!(!read(&whole.replacen(
        r#""value":46.5"#,
        r#""value":"46.5""#,
        1
    )));
}

/// An ensemble without `id` in a CRS that has one: the ellipsoid keeps none (`JSONFormatter::ObjectContext`).
#[test]
fn the_ellipsoid_of_an_ensemble_has_no_id_under_a_crs_that_has_one() {
    let whole = projinfo_text("PROJJSON", "EPSG:4326");
    let ensemble = r#","id":{"authority":"EPSG","code":6326}"#;
    assert!(whole.contains(ensemble), "{whole}");
    let text = projinfo_text("PROJJSON", &whole.replacen(ensemble, "", 1));
    assert!(!text.contains("7030"), "{text}");
    assert!(text.contains(r#""code":4326"#), "{text}");
}

/// Strings of `projinfo` 9.9.1. A projected CRS counts the shift after a change of axes; two CRSs that differ by their
/// name alone need no step between them.
#[test]
fn a_null_shift_to_wgs84_is_written() {
    for crs in [
        "IGNF:RGAF09UTM20",
        "IGNF:RGAF09UTM20.GUAD88LS",
        "ESRI:104015",
    ] {
        let text = projinfo_text("PROJ", crs);
        assert!(text.contains("+towgs84=0,0,0,0,0,0,0"), "{crs}: {text}");
    }
    assert!(!projinfo_text("PROJ", "IGNF:RGAF09G").contains("towgs84"));
}

/// `cs2cs` 9.9.1. Esri gives these systems of South Africa a scale of -1, which `+k` refuses.
#[test]
fn a_transverse_mercator_of_scale_minus_one_points_west_and_south() {
    let text = projinfo_text("PROJ", "ESRI:102487");
    assert!(
        text.starts_with("+proj=tmerc +axis=wsu +lat_0=0 +lon_0=29 +k=1 "),
        "{text}"
    );
    let builder = proj_rs::ProjBuilder::new();
    let proj = builder
        .proj_known_crs("OGC:CRS84", "ESRI:102487", None)
        .expect("the operation");
    let (x, y): (f64, f64) = proj.convert((29.5, -25.0)).expect("a point of the zone");
    assert!((x + 50_475.46).abs() < 0.005, "{x}");
    assert!((y - 2_766_147.25).abs() < 0.005, "{y}");
}

/// `cs2cs` 9.9.1. The definition of `ESRI:102066` counts longitudes from Ferro on the datum of a CRS
/// that counts them from Greenwich; that of `ESRI:102096` and `ESRI:102237` names its datum
/// `D_Bab_South`, `D_Pohnpei`; `EPSG:31461` has an extent without a box.
#[test]
fn the_operation_of_a_crs_defined_by_a_text_is_the_one_of_proj() {
    for (target, (lat, lon), (x, y)) in [
        (
            "ESRI:102066",
            (48.131_873_6, 21.106_629_2),
            (-277_092.411_553, -1_304_413.121_530),
        ),
        (
            "ESRI:102096",
            (3.523_182_2, 134.769_755_2),
            (85_211.454_114, -273_539.299_707),
        ),
        (
            "ESRI:102237",
            (1.359_033, 153.985_927_6),
            (-390_991.519_596, -537_842.035_982),
        ),
        (
            "EPSG:31461",
            (9.577_03, -47.001_409_7),
            (-4_792_842.310_702, 1_633_080.505_509),
        ),
        (
            "EPSG:21817",
            (-3.931_663_1, 28.225_650_2),
            (11_760_818.379_465, -18_658_338.271_605),
        ),
    ] {
        let out = run(
            env!("CARGO_BIN_EXE_cs2cs"),
            &["-d", "6", "EPSG:4326", target],
            &format!("{lat} {lon} 50\n"),
        );
        let got: Vec<f64> = out
            .split_whitespace()
            .map(|word| word.parse().expect("a number"))
            .collect();
        assert!(
            (got[0] - x).abs() < 1e-4 && (got[1] - y).abs() < 1e-4,
            "{target}: {out}"
        );
    }
}

/// `projinfo` 9.9.1.
#[test]
fn the_text_of_a_crs_is_the_one_of_proj() {
    let moon = projinfo_text("WKT2:2019", "ESRI:103877");
    assert!(moon.contains("DATUM[\"D_Moon_2000\""), "{moon}");
    assert!(moon.contains("MERIDIAN[90,"), "{moon}");
    let cylinder = projinfo_text("WKT1:GDAL", "EPSG:32663");
    assert!(
        cylinder.contains("PARAMETER[\"central_meridian\",0]"),
        "{cylinder}"
    );
    assert_eq!(projinfo_text("PROJ", "EPSG:5800").trim(), "");
    let miller = projinfo_text("WKT1:GDAL", "IGNF:MILLER");
    assert!(
        miller.contains("EXTENSION[\"PROJ4\",\"+proj=mill +datum=WGS84 +wktext +no_defs\"]"),
        "{miller}"
    );
    let feet = projinfo_text("WKT1:ESRI", "ESRI:115809");
    assert!(
        feet.contains("VDATUM[\"Unknown_height_system_(Intl_feet)\"]"),
        "{feet}"
    );
}

/// `projinfo -o PROJ EPSG:9332` of 9.9.1: a run of nines at the fifteenth digit is rounded.
#[test]
fn a_shift_to_wgs84_is_written_without_a_run_of_nines() {
    let text = projinfo_text("PROJ", "EPSG:9332");
    assert!(
        text.contains("+towgs84=0,0,0,-0.008393,0.000749,-0.010276,0 "),
        "{text}"
    );
}

/// Summaries of `projinfo` 9.9.1.
#[test]
fn projinfo_searches_the_operations_of_the_authority_asked_for() {
    let summary = |authority: &str| {
        run(
            env!("CARGO_BIN_EXE_projinfo"),
            &[
                "-s",
                "IGNF:RGAF09G",
                "-t",
                "EPSG:4326",
                "--authority",
                authority,
                "--summary",
            ],
            "",
        )
    };
    for authority in ["EPSG", "any"] {
        let text = summary(authority);
        assert!(text.contains("RGAF09 to WGS 84 (1), 1 m"), "{text}");
    }
    for authority in ["PROJ", "IGNF", "NOPE"] {
        let text = summary(authority);
        assert!(text.contains("Ballpark geographic offset"), "{text}");
    }
}

/// `init=epsg:` is a CRS, not an operation: PROJ expands it for the programs that follow PROJ 4 only.
#[test]
fn cct_refuses_a_crs_given_by_init() {
    for definition in [
        "+init=epsg:2154",
        "init=IGNF:LAMB93",
        "+proj=pipeline +step +init=EPSG:2154",
    ] {
        let args: Vec<&str> = definition.split(' ').collect();
        let text = run(env!("CARGO_BIN_EXE_cct"), &args, "2 49 0 0\n");
        assert_eq!(text, "", "{definition}");
    }
}

#[test]
fn two_units_of_one_name_and_two_lengths_are_two_units() {
    use proj_rs::unstable::{UnitKind, UnitOfMeasure};
    let foot = |factor: f64| UnitOfMeasure::new("foot", factor, UnitKind::Linear);
    assert!(foot(0.3048) != foot(1200.0 / 3937.0));
    assert!(foot(0.304800609601219) == foot(1200.0 / 3937.0));
    let (short, long) = (
        foot(0.489_602_802_734_585_23),
        foot(0.489_602_802_783_545_5),
    );
    assert_eq!(short == long, long == short);
}

/// `projinfo` 9.9.1. Two CRS of two datums on one ellipsoid, counted from two meridians: the longitude
/// rotation alone is no transformation between them, 299 m away.
#[test]
fn a_longitude_rotation_between_two_datums_is_a_ballpark() {
    let summary = run(
        env!("CARGO_BIN_EXE_projinfo"),
        &["-s", "IGNF:MAYO50UTM38S", "-t", "EPSG:29702", "--summary"],
        "",
    );
    assert!(
        summary.starts_with("Candidate operations found: 2\n"),
        "{summary}"
    );
    assert!(
        !summary.contains("Transformation from Combani"),
        "{summary}"
    );
}

/// `cs2cs` 9.9.1. A geocentric CRS of the IGNF reaches a projected one through the CRS of its datum.
#[test]
fn a_geocentric_crs_goes_through_the_crs_of_its_datum() {
    for (source, target, point, expected) in [
        (
            "IGNF:IGN72",
            "IGNF:RGNCLAM",
            "-5787972.659591 1316743.125233 -2326474.989049\n",
            "522946.234671\t296059.959715 50.000000\n",
        ),
        (
            "IGNF:RGSPM06",
            "IGNF:STPM50UTM21",
            "2422365.158782 -3632183.328259 4634212.438899\n",
            "553076.484708\t5193798.200946 71.603669\n",
        ),
    ] {
        let text = run(
            env!("CARGO_BIN_EXE_cs2cs"),
            &["-d", "6", source, target],
            point,
        );
        assert_eq!(text, expected, "{source} {target}");
    }
}

/// `cs2cs` 9.9.1 without the IGN78C grid. The horizontal parts of two compound CRS reach each other
/// through the CRS of their datums, `WGS 72 to WGS 84 (2)` for the first, not by a ballpark offset.
#[test]
fn the_projected_parts_of_two_compound_crs_go_through_their_datums() {
    for (source, target, point, expected) in [
        (
            "IGNF:WGS72UTM32.IGN78C",
            "EPSG:10500",
            "500000 4650000 100\n",
            "1197652.0480\t6119084.3708 100.0000\n",
        ),
        (
            "EPSG:10500",
            "IGNF:WGS72UTM32.IGN78C",
            "1200000 6100000 100\n",
            "500889.9919\t4630842.0417 100.0000\n",
        ),
        (
            "EPSG:10499",
            "IGNF:ED50UTM31.NGF84",
            "846893.5067 6739325.2980 50\n",
            "647046.9198\t5289237.9909 50.0000\n",
        ),
        (
            "EPSG:5698",
            "IGNF:ED50UTM30.NGF84",
            "291790.7398 6623468.3675 50\n",
            "551013.1352\t5159707.9280 50.0000\n",
        ),
        (
            "EPSG:5698",
            "EPSG:7411",
            "981157.2696 6356469.6689 50\n",
            "934375.2974\t1925525.5421 50.0000\n",
        ),
    ] {
        let text = run(
            env!("CARGO_BIN_EXE_cs2cs"),
            &["-d", "4", source, target],
            point,
        );
        assert_eq!(text, expected, "{source} {target}");
    }
}

/// `cs2cs` 9.9.1. The names of some operations hold both `NTF (Paris) to NTF (1)` and `(2)`: each went
/// before the other, and the sort ran out of its range.
#[test]
fn operations_with_both_ntf_names_are_sorted() {
    let text = run(
        env!("CARGO_BIN_EXE_cs2cs"),
        &["-d", "4", "EPSG:7421", "IGNF:ED50G.IGN69"],
        "196368.5876 1850364.2625 50\n",
    );
    assert_eq!(text, "-2.6522\t43.5410 50.0000\n");
}
