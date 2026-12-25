//! The boolean keys of PROJ strings (`pj_param` type `b`): `+key`, `+key=T` and `+key=t` are true, `+key=F`
//! and `+key=f` false, another value false or an error. Expected values from `cct -d 6` of PROJ 9.9.1.

use proj_rs::gie::{run_text, Config};

/// `cct` prints six decimals: the point is within half of the last one.
fn agrees(operation: &str, accept: &str, expect: &str) {
    let text = format!("<gie-strict>\noperation {operation}\ntolerance 0.001 mm\naccept {accept}\nexpect {expect}\n</gie-strict>\n");
    let report = run_text(&text, &Config::default());
    assert_eq!(report.counts.passed, 1, "{operation}: {:?}", report.notes);
}

fn refused(operation: &str) {
    let text = format!("<gie-strict>\noperation {operation}\nexpect failure errno invalid_op_illegal_arg_value\n</gie-strict>\n");
    let report = run_text(&text, &Config::default());
    assert_eq!(report.counts.passed, 1, "{operation}: {:?}", report.notes);
}

#[test]
fn south_of_utm() {
    let north = "1048636.648964 18886352.574352";
    let south = "1048636.648964 28886352.574352";
    for value in ["=F", "=f", "=False", "=x"] {
        agrees(
            &format!("+proj=utm +zone=33 +south{value}"),
            "190 10",
            north,
        );
    }
    for value in ["", "=T", "=t", "=true"] {
        agrees(
            &format!("+proj=utm +zone=33 +south{value}"),
            "190 10",
            south,
        );
    }
    refused("+proj=utm +zone=33 +south=x +algo=poder_engsager");
}

#[test]
fn over_and_geoc() {
    agrees(
        "+proj=merc +over=F +lon_0=170",
        "-190 40",
        "0 4838471.397927",
    );
    agrees(
        "+proj=merc +over=x +lon_0=170",
        "-170 40",
        "2226389.815865 4838471.397927",
    );
    agrees(
        "+proj=merc +geoc=F",
        "30 40",
        "3339584.723798 4838471.397927",
    );
    agrees(
        "+proj=merc +geoc=x",
        "30 40",
        "3339584.723798 4838471.397927",
    );
    refused("+proj=pipeline +over=x +step +proj=laea");
    refused("+proj=pipeline +geoc=x +step +proj=laea");
}

#[test]
fn keys_of_one_projection() {
    agrees(
        "+proj=tmerc +approx=F +lon_0=9",
        "30 40",
        "1799625.505999 4646854.658156",
    );
    agrees(
        "+proj=tmerc +approx=x +lon_0=9",
        "30 40",
        "1799625.505999 4646854.658156",
    );
    refused("+proj=tmerc +approx=x +algo=poder_engsager");
    agrees(
        "+proj=dsea +dual=F",
        "30 40",
        "2494804.286464 1827285.878834",
    );
    agrees(
        "+proj=tsea +dual=F",
        "30 40",
        "-9684495.125099 7952145.101589",
    );
    agrees(
        "+proj=isea +dual=F",
        "30 40",
        "6515513.363754 7545109.644072",
    );
    agrees(
        "+proj=aeqd +lat_0=13 +lon_0=144 +guam=F",
        "144.7 13.5",
        "75785.288995 55421.772194",
    );
    agrees(
        "+proj=omerc +alpha=20 +lonc=3 +lat_0=40 +no_rot=F",
        "5 42",
        "165705.381542 224013.118226",
    );
    agrees(
        "+proj=bipc +ns=F",
        "-90 40",
        "2815066.373395 -742499.907191",
    );
    agrees(
        "+proj=ups +south=F",
        "30 40",
        "4959156.992490 -3125410.258566",
    );
    agrees(
        "+proj=leac +lat_1=30 +south=F",
        "30 40",
        "2385774.775542 4644710.480625",
    );
    for operation in [
        "+proj=dsea +dual=x",
        "+proj=tsea +dual=x",
        "+proj=isea +dual=x",
        "+proj=aeqd +lat_0=13 +lon_0=144 +guam=x",
        "+proj=airy +lat_b=30 +no_cut=x",
        "+proj=omerc +alpha=20 +lonc=3 +lat_0=40 +no_rot=x",
        "+proj=bipc +ns=x",
        "+proj=ups +south=x",
        "+proj=leac +lat_1=30 +south=x",
    ] {
        refused(operation);
    }
}

#[test]
fn omitted_steps_of_a_pipeline() {
    let pipeline = |key: &str| {
        format!("+proj=pipeline +step +proj=helmert +x=1 +{key} +step +proj=helmert +y=5")
    };
    agrees(&pipeline("omit_fwd=F"), "10 20 30", "11 25 30");
    agrees(&pipeline("omit_fwd=T"), "10 20 30", "10 25 30");
    refused(&pipeline("omit_fwd=x"));
    refused(&pipeline("omit_inv=x"));
}

/// `pj_param` type `i` takes digits only.
#[test]
fn a_signed_integer_is_refused() {
    refused("+proj=utm +zone=+33");
    refused("+proj=misrsom +path=+1");
    refused("+proj=lsat +lsat=+1 +path=1");
}
