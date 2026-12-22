//! A PROJ string CRS whose scale factor is not positive, or whose `lat_0` is beyond the pole, is
//! refused at creation: PROJ's `createFromPROJString` instantiates the string (io.cpp:12799) and
//! `pj_init` refuses it (init.cpp:653-678). Expected texts: `projinfo -o PROJ` of PROJ 9.9.1.

use proj_rs::{create_from_user_input, DatabaseContext};

fn refusal(text: &str) -> String {
    let db = DatabaseContext::create().expect("proj.db");
    match create_from_user_input(text, &db) {
        Ok(_) => format!("accepted: {text}"),
        Err(error) => error.to_string(),
    }
}

#[test]
fn a_scale_factor_not_above_zero_is_refused() {
    for (text, step) in [
        ("+proj=tmerc +k=0 +type=crs", "tmerc"),
        ("+proj=tmerc +k_0=-2 +type=crs", "tmerc"),
        ("+proj=utm +zone=31 +k=0 +type=crs", "utm"),
        ("+proj=longlat +k=0 +type=crs", "longlat"),
    ] {
        assert_eq!(
            refusal(text),
            format!(
                "Error 1027 (Invalid value for an argument): {step}: Invalid value for k/k_0: it should be > 0"
            ),
            "{text}"
        );
    }
}

#[test]
fn a_latitude_of_origin_beyond_the_pole_is_refused() {
    assert_eq!(
        refusal("+proj=tmerc +lat_0=100 +type=crs"),
        "Error 1027 (Invalid value for an argument): tmerc: Invalid value for lat_0: |lat_0| should be <= 90°"
    );
}

#[test]
fn a_projection_check_of_lat_0_keeps_its_own_text() {
    // `+proj=omerc +R=1 +alpha=0 +lat_0=90`: omerc refuses `|lat_0| = 90`, not `pj_init`.
    let text = refusal("+proj=omerc +R=1 +alpha=0 +lat_0=90 +type=crs");
    assert!(!text.contains("|lat_0| should be <= 90°"), "{text}");
}

#[test]
fn a_valid_scale_factor_is_kept() {
    let db = DatabaseContext::create().expect("proj.db");
    for text in [
        "+proj=tmerc +k=0.9996 +type=crs",
        "+proj=tmerc +lat_0=90 +type=crs",
        "+proj=longlat +type=crs",
    ] {
        assert!(create_from_user_input(text, &db).is_ok(), "{text}");
    }
}

/// The operation of a CRS string is built whatever the reason it could fail for, but a missing
/// grid is not looked for (`pj_create_internal` and `+disable_grid_presence_check`, create.cpp).
#[test]
fn the_operation_of_a_crs_string_is_checked() {
    for (text, reason) in [
        (
            "+proj=utm +zone=61 +type=crs",
            "utm: Invalid value for zone",
        ),
        ("+proj=utm +zone=a +type=crs", "utm: Invalid value for zone"),
        (
            "+proj=lcc +lat_1=45 +lat_2=-45 +type=crs",
            "lcc: Invalid value for lat_1 and lat_2: |lat_1 + lat_2| should be > 0",
        ),
        (
            "+proj=aea +type=crs",
            "aea: Invalid value for lat_1 and lat_2: |lat_1 + lat_2| should be > 0",
        ),
        ("+proj=geos +type=crs", "geos: Invalid value for h."),
        (
            "+proj=merc +units=foo +type=crs",
            "merc: Invalid value for units",
        ),
        (
            "+proj=longlat +pm=foo +type=crs",
            "longlat: Invalid value for pm",
        ),
        ("+proj=foo +type=crs", "Unknown projection"),
    ] {
        assert_eq!(
            refusal(text),
            format!("Error 1027 (Invalid value for an argument): {reason}"),
            "{text}"
        );
    }
    let without_its_grid = "+proj=longlat +nadgrids=nope.gsb +type=crs";
    assert!(refusal(without_its_grid).starts_with("accepted"));
}

#[test]
fn a_projjson_key_that_is_absent_or_mistyped_is_named() {
    for (text, reason) in [
        (r#"{"type":5}"#, r#"The value of "type" should be a string"#),
        (r#"{"type":"foo"}"#, r#"Unsupported value of "type""#),
        (
            r#"{"type":"GeographicCRS"}"#,
            r#"Missing "datum_ensemble" key"#,
        ),
        (
            r#"{"type":"GeographicCRS","name":"x","datum":4}"#,
            r#"The value of "datum" should be a object"#,
        ),
        (
            r#"{"type":"ProjectedCRS","name":"x"}"#,
            r#"Missing "base_crs" key"#,
        ),
    ] {
        assert_eq!(refusal(text), reason, "{text}");
    }
}
