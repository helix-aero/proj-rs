//! PROJ values for the modified stereographic family (`src/projections/mod_ster.cpp`).
//!
//! `mil_os`, `lee_os` and `gs48` are projections of a sphere. The values are the output of `proj` with
//! `+R=`: with an ellipsoid, PROJ keeps the eccentricity and is up to 20 km off. The inverses of `alsk`
//! and `gs50` are the points PROJ projected: its own inverse divides by another semi-major axis.
//! Points are the parity corpus inputs (`tests/parity/cases.jsonl`).

use proj_rs::{Operation, Xyzt};

/// Tolerance for a projected value: 1 micrometre, or 1e-11 relative for large values.
fn assert_metres(got: f64, want: f64, what: &str) {
    let tol = 1e-6 + 1e-11 * want.abs();
    assert!(
        (got - want).abs() <= tol,
        "{what}: got {got}, want {want}, tolerance {tol}"
    );
}

/// Tolerance for an angle in degrees: 1e-9 degree.
fn assert_degrees(got: f64, want: f64, what: &str) {
    assert!(
        (got - want).abs() <= 1e-9,
        "{what}: got {got}, want {want} degrees"
    );
}

fn forward(definition: &str, lon_deg: f64, lat_deg: f64) -> Xyzt {
    Operation::create(definition)
        .expect("create")
        .forward(Xyzt::xy(lon_deg.to_radians(), lat_deg.to_radians()))
        .expect("forward")
}

fn inverse(definition: &str, x: f64, y: f64) -> Xyzt {
    Operation::create(definition)
        .expect("create")
        .inverse(Xyzt::xy(x, y))
        .expect("inverse")
}

#[test]
fn mil_os_forward_and_inverse() {
    let definition = "+proj=mil_os +ellps=WGS84";
    let forward_points = [
        (
            15.613033565,
            -47.434144328,
            -386658.699766987,
            -7320238.940863861,
        ),
        (
            -14.951904487,
            -45.345574306,
            -3229767.327627967,
            -7500314.073738927,
        ),
        (
            -14.880519927,
            42.964183262,
            -2735926.084728734,
            3088017.4885250884,
        ),
        (
            -126.674335762,
            58.080274043,
            -2820093.214581092,
            12217687.818538487,
        ),
        (
            -88.392414844,
            -49.159453424,
            -9833006.843450923,
            -16113931.074295226,
        ),
        (
            69.541522039,
            15.442790898,
            5238346.966834572,
            441931.3157272427,
        ),
    ];
    for (lon, lat, x, y) in forward_points {
        let got = forward(definition, lon, lat);
        assert_metres(got.x, x, "x");
        assert_metres(got.y, y, "y");
    }
    let inverse_points = [
        (
            -386658.699766987,
            -7320238.940863861,
            15.613033565,
            -47.434144328,
        ),
        (
            -3229767.327627967,
            -7500314.073738927,
            -14.951904487,
            -45.345574306,
        ),
        (
            -2735926.084728734,
            3088017.4885250884,
            -14.880519927,
            42.964183262,
        ),
        (
            -2820093.214581092,
            12217687.818538487,
            -126.674335762,
            58.080274043,
        ),
        (
            -9833006.843450923,
            -16113931.074295226,
            -88.392414844,
            -49.159453424,
        ),
        (
            5238346.966834572,
            441931.3157272427,
            69.541522039,
            15.442790898,
        ),
    ];
    for (x, y, lon, lat) in inverse_points {
        let got = inverse(definition, x, y);
        assert_degrees(got.x.to_degrees(), lon, "lon");
        assert_degrees(got.y.to_degrees(), lat, "lat");
    }
}

#[test]
fn lee_os_forward_and_inverse() {
    let definition = "+proj=lee_os +ellps=WGS84";
    let forward_points = [
        (
            -14.724623175,
            -23.002781104,
            18053717.598655257,
            -9435237.40608592,
        ),
        (
            -24.713640967,
            -35.743117097,
            11467882.413890067,
            -10415740.295335256,
        ),
        (
            -27.613384988,
            -26.591454310,
            13136975.616378715,
            -8054619.340147738,
        ),
        (
            86.579188789,
            -19.465838292,
            -11040492.237620601,
            -3478113.852438255,
        ),
        (
            107.236418273,
            18.848335538,
            -8335527.499015557,
            2829909.1677410295,
        ),
        (
            12.405543093,
            -62.783333714,
            1127170.4611825105,
            -13543343.071622267,
        ),
    ];
    for (lon, lat, x, y) in forward_points {
        let got = forward(definition, lon, lat);
        assert_metres(got.x, x, "x");
        assert_metres(got.y, y, "y");
    }
    let inverse_points = [
        (
            18053717.598655257,
            -9435237.40608592,
            -14.724623175,
            -23.002781104,
        ),
        (
            11467882.413890067,
            -10415740.295335256,
            -24.713640967,
            -35.743117097,
        ),
        (
            13136975.616378715,
            -8054619.340147738,
            -27.613384988,
            -26.59145431,
        ),
        (
            -11040492.237620601,
            -3478113.852438255,
            86.579188789,
            -19.465838292,
        ),
        (
            -8335527.499015557,
            2829909.1677410295,
            107.236418273,
            18.848335538,
        ),
        (
            1127170.4611825105,
            -13543343.071622267,
            12.405543093,
            -62.783333714,
        ),
    ];
    for (x, y, lon, lat) in inverse_points {
        let got = inverse(definition, x, y);
        assert_degrees(got.x.to_degrees(), lon, "lon");
        assert_degrees(got.y.to_degrees(), lat, "lat");
    }
}

#[test]
fn gs48_forward_and_inverse() {
    let definition = "+proj=gs48 +ellps=WGS84";
    let forward_points = [
        (
            17.533443259,
            -34.114234426,
            70564665.866716,
            -519842718.98638076,
        ),
        (
            -16.504148709,
            36.039741232,
            6002243.657848405,
            3497425.868032533,
        ),
        (
            15.526352587,
            49.651168162,
            5893837.87470572,
            3493263.997349766,
        ),
        (
            -83.613572161,
            -73.484848675,
            41666407.80885465,
            -140125220.92101744,
        ),
        (
            -116.706515167,
            47.010214092,
            -1553936.3672947206,
            1067776.0719798342,
        ),
        (
            -7.785714123,
            73.663413026,
            2901323.236064015,
            5826343.327676191,
        ),
    ];
    for (lon, lat, x, y) in forward_points {
        let got = forward(definition, lon, lat);
        assert_metres(got.x, x, "x");
        assert_metres(got.y, y, "y");
    }
    let inverse_points = [
        (
            6478645.603178534,
            -16715581.005374622,
            -85.193446315371,
            -40.500388088412,
        ),
        (
            7116452.619126545,
            872390.0148178161,
            -29.811604190000,
            23.675382616429,
        ),
        (
            6679730.157305005,
            3030326.835393941,
            -19.567499815860,
            31.466456276486,
        ),
        (
            -76950952.92332587,
            64464132.31011996,
            29.522757809924,
            6.410477389773,
        ),
        (
            -183624.83565927175,
            -8943660.544864757,
            -96.694714197162,
            -21.658511804878,
        ),
    ];
    for (x, y, lon, lat) in inverse_points {
        let got = inverse(definition, x, y);
        assert_degrees(got.x.to_degrees(), lon, "lon");
        assert_degrees(got.y.to_degrees(), lat, "lat");
    }
}

#[test]
fn alsk_forward_and_inverse() {
    let definition = "+proj=alsk +ellps=WGS84";
    let forward_points = [
        (
            21.445286392,
            48.091663163,
            -3500439.3100842256,
            21319702.812195525,
        ),
        (
            14.382573633,
            46.532475949,
            5917116.710544554,
            23447165.757043865,
        ),
        (
            0.133988951,
            -38.969599594,
            -403896104763.16345,
            -314692647692.1299,
        ),
        (
            56.786228500,
            -6.223405849,
            3779570203.386713,
            -1469089383.5834115,
        ),
        (
            -117.918585694,
            -65.812989493,
            -7063156073.712292,
            -23977158044.51613,
        ),
        (
            76.626755636,
            4.117776993,
            81987090.83025995,
            703142290.2929976,
        ),
    ];
    for (lon, lat, x, y) in forward_points {
        let got = forward(definition, lon, lat);
        assert_metres(got.x, x, "x");
        assert_metres(got.y, y, "y");
    }
    let inverse_points = [
        (
            -3500439.3100842256,
            21319702.812195525,
            21.445286392,
            48.091663163,
        ),
        (
            5917116.710544554,
            23447165.757043865,
            14.382573633,
            46.532475949,
        ),
    ];
    for (x, y, lon, lat) in inverse_points {
        let got = inverse(definition, x, y);
        assert_degrees(got.x.to_degrees(), lon, "lon");
        assert_degrees(got.y.to_degrees(), lat, "lat");
    }
}

#[test]
fn gs50_forward_and_inverse() {
    let definition = "+proj=gs50 +ellps=WGS84";
    let forward_points = [
        (
            -6.761967269,
            -8.221634812,
            -26889703373.65039,
            -19532652860.93059,
        ),
        (
            10.240595960,
            32.620163482,
            -340304389.2447726,
            -897308214.8156712,
        ),
        (
            -6.964807799,
            8.087578844,
            3512076166.7391386,
            -1704126061.6659565,
        ),
        (
            36.169181299,
            -52.442590258,
            -5.1600252015847464e+16,
            6.9828643491669576e+16,
        ),
        (
            48.222590270,
            59.202824419,
            -101060132.73753963,
            -5530747.294570852,
        ),
        (
            -145.867686514,
            -63.547695309,
            -23943378616.870907,
            -2288002354.108588,
        ),
    ];
    for (lon, lat, x, y) in forward_points {
        let got = forward(definition, lon, lat);
        assert_metres(got.x, x, "x");
        assert_metres(got.y, y, "y");
    }
    let inverse_points = [
        (0.0, 0.0, -120.0, 45.0),
        (1672352.4021247425, -347454.74772436864, -100.0, 40.0),
        (-641128.7280539884, 1131469.9335915945, -130.0, 55.0),
        (-1478184.8218436693, -1504439.4183410546, -135.0, 30.0),
        (553939.832203789, 1714721.7840343388, -110.0, 60.0),
    ];
    for (x, y, lon, lat) in inverse_points {
        let got = inverse(definition, x, y);
        assert_degrees(got.x.to_degrees(), lon, "lon");
        assert_degrees(got.y.to_degrees(), lat, "lat");
    }
}
