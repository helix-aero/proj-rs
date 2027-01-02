//! `a` is equivalent to `b` exactly when `b` is equivalent to `a`. PROJ 9.9.1 breaks it: some tolerances are
//! taken from the first value, and the retries on swapped axes or on another method convert the first
//! CRS only. The proofs are in `formal/lean/ProjProofs/Iso/Z2Symmetric.lean`, over the reals.

use proj_rs::iso19111::{
    create_crs_from_proj_string, AuthorityFactory, Conversion, Crs, Equivalence,
};
use proj_rs::DatabaseContext;

const CRITERIA: [Equivalence; 3] = [
    Equivalence::Strict,
    Equivalence::Equivalent,
    Equivalence::ExceptAxisOrder,
];

const CODES: [&str; 46] = [
    "2056", "2100", "2154", "21781", "25831", "25832", "26910", "27561", "27572", "27700", "2950",
    "2992", "3003", "3031", "3034", "3035", "31287", "31300", "31370", "31467", "32631", "32662",
    "3395", "3812", "3832", "3857", "3942", "3994", "4171", "4258", "4267", "4269", "4275", "4277",
    "4283", "4326", "4937", "4978", "4979", "5514", "5703", "5773", "5972", "7405", "7844", "9707",
];

const TEXTS: [&str; 12] = [
    "+proj=longlat +datum=WGS84 +type=crs",
    "+proj=longlat +datum=WGS84 +over +type=crs",
    "+proj=latlong +datum=WGS84 +axis=neu +type=crs",
    "+proj=latlong +datum=WGS84 +axis=neu +lon_wrap=180 +type=crs",
    "+proj=longlat +ellps=GRS80 +towgs84=0,0,0 +type=crs",
    "+proj=merc +k=0.997 +lon_0=110 +x_0=3900000 +y_0=900000 +ellps=bessel +type=crs",
    "+proj=merc +lat_ts=4.45405154589751 +lon_0=110 +x_0=3900000 +y_0=900000 +ellps=bessel +type=crs",
    "+proj=lcc +lat_1=49 +lat_2=44 +lat_0=46.5 +lon_0=3 +x_0=700000 +y_0=6600000 +ellps=GRS80 +type=crs",
    "+proj=lcc +lat_1=44 +lat_2=49 +lat_0=46.5 +lon_0=3 +x_0=700000 +y_0=6600000 +ellps=GRS80 +type=crs",
    "+proj=lcc +lat_1=46.8 +lat_0=46.8 +k_0=0.99987742 +lon_0=0 +x_0=600000 +y_0=2200000 +a=6378249.2 +b=6356515 +type=crs",
    "+proj=utm +zone=31 +datum=WGS84 +over +type=crs",
    "+proj=geocent +datum=WGS84 +type=crs",
];

#[test]
fn the_order_of_two_crs_does_not_count() {
    let db = DatabaseContext::create().expect("proj.db");
    let epsg = AuthorityFactory::create(&db, "EPSG");
    let all: Vec<(&str, Crs)> = CODES
        .iter()
        .map(|code| {
            (
                *code,
                epsg.create_coordinate_reference_system(code).expect(code),
            )
        })
        .chain(
            TEXTS
                .iter()
                .map(|text| (*text, create_crs_from_proj_string(text).expect(text))),
        )
        .collect();
    let mut equivalent = 0;
    for (i, (left_name, left)) in all.iter().enumerate() {
        for (right_name, right) in &all[i + 1..] {
            for criterion in CRITERIA {
                let answer = left.is_equivalent_to_with(right, criterion);
                equivalent += usize::from(answer);
                assert_eq!(
                    answer,
                    right.is_equivalent_to_with(left, criterion),
                    "{left_name} and {right_name}, {criterion:?}"
                );
            }
            assert_eq!(
                left.is_equivalent_to_db(right, &db),
                right.is_equivalent_to_db(left, &db),
                "{left_name} and {right_name}, with the database"
            );
        }
    }
    assert!(equivalent >= 10, "{equivalent} pairs compared equal");
}

/// Two cones with their parallels exchanged, whose values differ by a little more than the tolerance
/// of one and a little less than that of the other.
#[test]
fn the_edge_of_a_tolerance_is_the_same_from_both_sides() {
    let cone = |first: f64, second: f64| {
        let text = format!(
            "+proj=lcc +lat_1={first:.17} +lat_2={second:.17} +lat_0=46.5 +lon_0=3 +ellps=GRS80 +type=crs"
        );
        match create_crs_from_proj_string(&text).expect("a cone") {
            Crs::Projected(crs) => crs.deriving_conversion().clone(),
            _ => panic!("not projected"),
        }
    };
    let same = |left: &Conversion, right: &Conversion| {
        left.is_equivalent_to_with(right, Equivalence::Equivalent)
    };
    let reference = cone(49.0, 44.0);
    let (mut yes, mut no) = (0, 0);
    for step in -64_i32..64 {
        let other = cone(44.0, 49.0 * (1.0 + 2e-10 + f64::from(step) * 1e-15));
        let answer = same(&reference, &other);
        assert_eq!(answer, same(&other, &reference), "step {step}");
        if answer {
            yes += 1;
        } else {
            no += 1;
        }
    }
    assert!(yes > 0 && no > 0, "{yes} yes, {no} no");
}
