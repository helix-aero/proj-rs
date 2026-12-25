//! What `pj_init` reads for every operation: the ellipsoid, `+axis`, the units, `+geoc`, keys without a
//! value. Expected values from `cct -d 9` of PROJ 9.9.1.

use proj_rs::gie::{run_text, Config};

fn passes(operation: &str, body: &str) {
    let text = format!("<gie-strict>\noperation {operation}\n{body}\n</gie-strict>\n");
    let report = run_text(&text, &Config::default());
    assert_eq!(report.counts.passed, 1, "{operation}: {:?}", report.notes);
}

fn agrees(operation: &str, accept: &str, expect: &str) {
    passes(
        operation,
        &format!("tolerance 0.001 mm\naccept {accept}\nexpect {expect}"),
    );
}

fn refused(operation: &str) {
    passes(operation, "expect failure");
}

/// `ellps=GRS80` is the default unless `no_defs`, a datum, an ellipsoid, a size or a shape is given.
#[test]
fn a_shape_without_a_size_is_refused() {
    for operation in [
        "+proj=robin +no_defs",
        "+proj=robin +no_defs=F",
        "+proj=longlat +no_defs",
        "+proj=eck4 +rf=90",
        "+proj=igh +es=0",
        "+proj=putp5 +f=0.01",
        "+proj=vandg4 +b=6000000",
        "+proj=mil_os +ellps",
        "+proj=mil_os +rf",
    ] {
        refused(operation);
    }
    agrees(
        "+proj=robin",
        "30 40",
        "2612095.954698802 4276351.583838239",
    );
}

#[test]
fn an_operation_that_needs_no_ellipsoid_takes_any() {
    agrees("+proj=noop +f=1.0", "30 40", "30 40");
    agrees("+proj=noop +no_defs", "30 40", "30 40");
    agrees("+proj=helmert +x=1 +ellps=1e3", "10 20 30", "11 20 30");
    agrees("+proj=push +rf=-5", "30 40", "30 40");
    refused("+proj=noop +a=1 +rf=-1");
}

#[test]
fn an_axis_is_three_letters_of_enswud() {
    refused("+proj=unitconvert +xy_in=deg +xy_out=rad +axis=-1");
    refused("+proj=merc +axis=ab");
    agrees("+proj=merc +axis=enu", "30 0", "3339584.723798207 0");
}

/// `pj_atof` of an empty text is 0.
#[test]
fn a_key_without_a_value_is_zero() {
    refused("+proj=utm +zone");
    refused("+proj=sterea +to_meter");
    refused("+proj=merc +k_0");
    agrees("+proj=merc +lon_0 +x_0", "30 0", "3339584.723798207 0");
}

/// PROJ reads `1_000` as 1 and `0x10` as 16. A value that is not a decimal number is refused.
#[test]
fn a_number_has_no_underscore() {
    refused("+proj=putp5 +a=1_000");
    refused("+proj=merc +x_0=1_000");
    refused("+proj=imw_p +lat_1=30 +lat_2=1_000");
    refused("+proj=merc +x_0=0x10");
    refused("+proj=merc +pm=1e400");
}

/// A projection whose setup makes the Earth a sphere reads geocentric latitudes as they are.
#[test]
fn geocentric_latitudes_of_a_spherical_projection() {
    agrees(
        "+proj=robin +geoc",
        "30 40",
        "2612095.954698802 4276351.583838239",
    );
    agrees(
        "+proj=moll +geoc",
        "30 40",
        "2547829.554836900 4789399.149897031",
    );
    agrees("+proj=merc +geoc", "30 0", "3339584.723798207 0");
}
