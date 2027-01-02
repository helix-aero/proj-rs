//! Defects of PROJ 9.9.1 that proj-rs corrects (`docs/PROJ-9.9.1-DEFECTS.md`). No expected value
//! here is an output of PROJ: each one is a property of the map (the point comes back, the centre
//! is the origin, an equal-area map keeps areas), a published example, or a formula computed apart.

use proj_rs::{Operation, StepError, Xyzt};
use std::f64::consts::FRAC_PI_2;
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

type Point = [f64; 3];

/// One answer per point, `None` for a refusal.
fn cct(options: &[&str], definition: &str, points: &[Point]) -> Vec<Option<Point>> {
    let args: Vec<&str> = ["-d", "10"]
        .into_iter()
        .chain(options.iter().copied())
        .chain(definition.split_whitespace())
        .collect();
    let input: String = points
        .iter()
        .map(|[x, y, z]| format!("{x:.12} {y:.12} {z:.6} 0\n"))
        .collect();
    let text = run(env!("CARGO_BIN_EXE_cct"), &args, &input);
    let answers: Vec<Option<Point>> = text
        .lines()
        .filter(|line| !line.starts_with(" ("))
        .map(|line| {
            let mut numbers = line.split_whitespace().map(|word| word.parse().ok());
            Some([numbers.next()??, numbers.next()??, numbers.next()??])
        })
        .collect();
    assert_eq!(answers.len(), points.len(), "{definition}: {text}");
    answers
}

fn forward(definition: &str, lon: f64, lat: f64) -> Option<Point> {
    cct(&[], definition, &[[lon, lat, 0.0]])[0]
}

fn cs2cs(source: &str, target: &str, point: &str) -> [f64; 3] {
    let args = ["-f", "%.6f", source, "+to", target]
        .iter()
        .flat_map(|text| {
            if text.starts_with('+') && text.contains(" +") {
                text.split_whitespace().collect::<Vec<_>>()
            } else {
                vec![*text]
            }
        })
        .collect::<Vec<_>>();
    let text = run(env!("CARGO_BIN_EXE_cs2cs"), &args, &format!("{point}\n"));
    let numbers: Vec<f64> = text
        .split_whitespace()
        .map(|word| word.parse().unwrap_or(f64::NAN))
        .collect();
    assert_eq!(numbers.len(), 3, "{source} {target}: {text}");
    [numbers[0], numbers[1], numbers[2]]
}

fn projinfo(args: &[&str]) -> String {
    let args: Vec<&str> = ["-q", "--single-line"]
        .into_iter()
        .chain(args.iter().copied())
        .collect();
    run(env!("CARGO_BIN_EXE_projinfo"), &args, "")
        .trim()
        .to_owned()
}

#[track_caller]
fn near(answer: Option<Point>, expected: [f64; 2], tolerance: f64) {
    let Some([x, y, _]) = answer else {
        panic!("refused, {expected:?} expected");
    };
    assert!(
        (x - expected[0]).abs() <= tolerance && (y - expected[1]).abs() <= tolerance,
        "{x} {y} instead of {expected:?}"
    );
}

#[track_caller]
fn comes_back(definition: &str, points: &[[f64; 2]]) {
    let points: Vec<Point> = points.iter().map(|[lon, lat]| [*lon, *lat, 0.0]).collect();
    let drawn: Vec<Point> = cct(&[], definition, &points)
        .into_iter()
        .map(|point| point.unwrap_or_else(|| panic!("{definition}: refused going forward")))
        .collect();
    for (point, back) in points.iter().zip(cct(&["-I"], definition, &drawn)) {
        let [lon, lat, _] =
            back.unwrap_or_else(|| panic!("{definition}: {point:?} refused coming back"));
        let turn = (lon - point[0] + 180.0).rem_euclid(360.0) - 180.0;
        assert!(
            (turn * point[1].to_radians().cos()).abs() < 1e-6 && (lat - point[1]).abs() < 1e-6,
            "{definition}: {point:?} comes back as {lon} {lat}"
        );
    }
}

/// Meridian and parallel scales, area scale and convergence of `proj -V`.
fn factors(definition: &str, point: &str) -> (f64, f64, f64, String) {
    let args: Vec<&str> = std::iter::once("-V")
        .chain(definition.split_whitespace())
        .collect();
    let text = run(env!("CARGO_BIN_EXE_proj"), &args, &format!("{point}\n"));
    let field = |name: &str| -> String {
        let at = text
            .find(name)
            .unwrap_or_else(|| panic!("{name} in {text}"));
        text[at + name.len()..]
            .trim_start_matches([' ', ':', '='])
            .split_whitespace()
            .next()
            .unwrap_or_default()
            .to_owned()
    };
    let number = |name: &str| field(name).parse().expect(name);
    (
        number("Meridian scale (h)"),
        number("Parallel scale (k)"),
        number("Areal scale (s)"),
        text.lines()
            .find(|line| line.contains("onvergence"))
            .unwrap_or_default()
            .to_owned(),
    )
}

#[test]
fn oblique_azimuthal_maps_keep_the_meridian_at_90_degrees() {
    for name in ["laea", "aeqd"] {
        comes_back(
            &format!("+proj={name} +R=1000000 +lat_0=50"),
            &[[90.0, 56.0], [-90.0, 56.0], [90.0, -20.0], [89.0, 56.0]],
        );
    }
}

#[test]
fn a_cone_of_the_southern_hemisphere_comes_back() {
    comes_back(
        "+proj=ccon +lat_1=-45 +R=6371000",
        &[[10.0, -30.0], [-70.0, -60.0]],
    );
    comes_back(
        "+proj=lcca +lat_0=-40 +ellps=GRS80",
        &[[3.0, -38.0], [-5.0, -45.0]],
    );
}

#[test]
fn ccon_refuses_a_parallel_the_plane_of_the_cone_never_meets() {
    assert_eq!(
        forward("+proj=ccon +lat_1=45 +R=6371000", 10.0, -47.0),
        None
    );
}

#[test]
fn the_far_side_of_a_sphere_is_not_seen_from_orbit() {
    let geos = "+proj=geos +h=35785831 +R=6378137";
    assert_eq!(forward(geos, 120.0, 10.0), None);
    comes_back(geos, &[[60.0, 10.0], [-30.0, -40.0]]);
}

#[test]
fn krovak_is_drawn_on_its_own_ellipsoid_both_ways() {
    comes_back("+proj=krovak +ellps=GRS80", &[[15.0, 50.0], [22.0, 48.0]]);
    let (h, k, ..) = factors("+proj=krovak +R=6377397.155", "15 50");
    // Krovak is conformal: both scales are the same.
    assert!((h - k).abs() < 1e-5, "{h} {k}");
}

#[test]
fn wide_transverse_mercator_zones() {
    let wide = "+proj=tmerczoned +ellps=GRS80 +width=12";
    comes_back(wide, &[[2.0, 40.0], [3.0, 50.0], [6.5, 45.0]]);
    // Two zones overlap: this place of the map belongs to both, and no answer is better.
    let drawn = forward(wide, 97.0057, -34.4993).expect("a point");
    assert_eq!(cct(&["-I"], wide, &[drawn])[0], None);
}

#[test]
fn space_oblique_mercator_never_gives_another_place() {
    let misr = "+proj=misrsom +path=1 +ellps=GRS80";
    comes_back(misr, &[[120.0, 40.0], [31.5, 60.0], [100.0, -5.0]]);
    // The map folds here. The answer is refused, or it is a point drawn at the same place.
    let points = [
        [26.5, -8.0, 0.0],
        [27.5, -7.0, 0.0],
        [28.5, -7.0, 0.0],
        [31.5, -5.0, 0.0],
    ];
    for drawn in cct(&[], misr, &points).into_iter().flatten() {
        if let Some(back) = cct(&["-I"], misr, &[drawn])[0] {
            near(cct(&[], misr, &[back])[0], [drawn[0], drawn[1]], 100.0);
        }
    }
}

#[test]
fn pseudocylindrical_maps_come_back() {
    for definition in [
        "+proj=hammer +M=2 +R=6371000",
        "+proj=hammer +W=0.25 +R=6371000",
        "+proj=weren +R=6371000",
        "+proj=putp4p +R=6371000",
        "+proj=mbt_fps +R=6371000",
        "+proj=hatano +R=6371000",
    ] {
        comes_back(definition, &[[30.0, 60.0], [-120.0, -45.0], [30.0, 89.5]]);
    }
    for definition in ["+proj=moll", "+proj=hammer", "+proj=robin"] {
        comes_back(
            &format!("{definition} +R=6371000"),
            &[[180.0, 30.0], [180.0, -60.0]],
        );
    }
}

#[test]
fn robinson_refuses_a_place_beside_the_pole_line() {
    let robin = "+proj=robin +R=6371000";
    let [edge, top, _] = forward(robin, 180.0, 90.0).expect("the end of the pole line");
    assert_eq!(cct(&["-I"], robin, &[[edge * 1.5, top, 0.0]])[0], None);
}

#[test]
fn the_origin_of_tissot_is_the_origin_of_the_map() {
    for definition in [
        "+proj=tissot +lat_1=20 +lat_2=60 +lat_0=30 +R=6371000",
        "+proj=tissot +lat_1=-20 +lat_2=-60 +lat_0=-30 +R=6371000",
    ] {
        let lat = if definition.contains("-30") {
            -30.0
        } else {
            30.0
        };
        near(forward(definition, 0.0, lat), [0.0, 0.0], 1e-6);
        comes_back(definition, &[[20.0, lat + 5.0], [-15.0, lat - 10.0]]);
    }
}

#[test]
fn polyconic_never_answers_a_latitude_beyond_the_pole() {
    let poly = "+proj=poly +ellps=GRS80";
    comes_back(poly, &[[10.0, 40.0], [-20.0, -70.0]]);
    for x in [-15e6, -8e6, 3e6, 12e6] {
        for y in [-18e6, -9e6, 9e6, 18e6] {
            if let Some([_, lat, _]) = cct(&["-I"], poly, &[[x, y, 0.0]])[0] {
                assert!(lat.abs() <= 90.0, "{x} {y} gives the latitude {lat}");
            }
        }
    }
}

#[test]
fn bipolar_conic_comes_back_over_the_americas() {
    for definition in ["+proj=bipc +R=6371000", "+proj=bipc +ns +R=6371000"] {
        comes_back(
            definition,
            &[
                [-80.0, 9.0],
                [-100.0, 40.0],
                [-60.0, -20.0],
                [-70.0, -45.0],
                [-132.8358, -55.4071],
            ],
        );
        // On the seam of the two cones: this place, or a refusal.
        let seam = [-111.026, -16.102, 0.0];
        let drawn = cct(&[], definition, &[seam])[0].expect("a point");
        if let Some(back) = cct(&["-I"], definition, &[drawn])[0] {
            near(Some(back), [seam[0], seam[1]], 1e-5);
        }
    }
}

#[test]
fn oblique_mercator_centre_is_the_origin() {
    for definition in [
        "+proj=omerc +lat_0=30 +lonc=10 +alpha=-90 +ellps=GRS80",
        "+proj=omerc +lat_0=30 +lonc=10 +alpha=270 +ellps=GRS80",
    ] {
        near(forward(definition, 10.0, 30.0), [0.0, 0.0], 1e-3);
        comes_back(definition, &[[12.0, 31.0], [5.0, 28.0]]);
    }
    let near_equator = "+proj=omerc +lat_0=0.5 +lonc=10 +alpha=90 +ellps=GRS80";
    near(forward(near_equator, 10.0, 0.5), [0.0, 0.0], 1e-3);
}

#[test]
fn two_points_across_the_antimeridian() {
    // On the sphere both control points lie on the axis, half their distance from the middle.
    let (a, b): ([f64; 2], [f64; 2]) = ([170.0, -30.0], [-160.0, -50.0]);
    let [phi1, phi2] = [a[1].to_radians(), b[1].to_radians()];
    let angle =
        (phi1.sin() * phi2.sin() + phi1.cos() * phi2.cos() * 30_f64.to_radians().cos()).acos();
    let half = 0.5 * angle * 6_371_000.0;
    let definition = "+proj=tpeqd +lon_1=170 +lat_1=-30 +lon_2=-160 +lat_2=-50 +R=6371000";
    near(forward(definition, a[0], a[1]), [-half, 0.0], 1e-3);
    near(forward(definition, b[0], b[1]), [half, 0.0], 1e-3);
}

#[test]
fn modified_stereographic_maps_of_the_united_states() {
    near(
        forward("+proj=gs48 +ellps=GRS80", -96.0, 39.0),
        [0.0, 0.0],
        1e-3,
    );
    for (name, points) in [
        ("gs48", [[-121.0, 27.0], [-75.0, 45.0]]),
        ("alsk", [[-150.0, 65.0], [-165.0, 60.0]]),
        ("gs50", [[-150.0, 62.0], [-90.0, 40.0]]),
        ("lee_os", [[-160.0, 5.0], [-150.0, -20.0]]),
        ("mil_os", [[20.0, 10.0], [40.0, -15.0]]),
    ] {
        comes_back(&format!("+proj={name} +ellps=GRS80"), &points);
    }
}

#[test]
fn the_conformal_sphere_is_the_one_of_the_latitude_of_origin() {
    // sqrt(M N) of GRS80 at 45 degrees.
    let (a, rf) = (6_378_137.0_f64, 298.257_222_101_f64);
    let es = (2.0 - 1.0 / rf) / rf;
    let radius = a * (1.0 - es).sqrt() / (1.0 - 0.5 * es);
    let [x, ..] = forward("+proj=merc +ellps=GRS80 +R_C +lat_0=45", 2.0, 45.0).expect("a point");
    assert!((x - radius * 2_f64.to_radians()).abs() < 1e-3, "{x}");
}

#[test]
fn swiss_oblique_mercator_does_not_fold_at_90_degrees() {
    // Around the equator, it is the Mercator projection of the sphere.
    let [x, ..] = forward("+proj=somerc +R=6371000", 170.0, 10.0).expect("a point");
    assert!((x - 170_f64.to_radians() * 6_371_000.0).abs() < 1e-3, "{x}");
    comes_back("+proj=somerc +R=6371000", &[[170.0, 10.0], [-135.0, -40.0]]);
}

#[test]
fn every_point_imw_draws_comes_back() {
    comes_back(
        "+proj=imw_p +lat_1=-4 +lat_2=0 +ellps=GRS80",
        &[[1.0, -2.0], [2.0, -4.0], [1.5, 0.0]],
    );
    comes_back(
        "+proj=imw_p +lat_1=30 +lat_2=34 +ellps=GRS80",
        &[[1.0, 32.0], [2.0, 0.0]],
    );
    // The equator is drawn between its two neighbours.
    let imw = "+proj=imw_p +lat_1=30 +lat_2=34 +ellps=GRS80";
    let y = |lat: f64| forward(imw, 2.0, lat).expect("a point")[1];
    assert!(
        (y(0.0) - 0.5 * (y(-0.01) + y(0.01))).abs() < 0.1,
        "{}",
        y(0.0)
    );
}

#[test]
fn peirce_quincuncial_finds_the_southern_points_again() {
    for shape in ["", "+shape=square "] {
        let points: Vec<[f64; 2]> = (0..12)
            .map(|step| {
                [
                    f64::from(step) * 29.0 - 160.0,
                    -12.0 - f64::from(step) * 5.0,
                ]
            })
            .collect();
        comes_back(&format!("+proj=peirce_q {shape}+R=6371000"), &points);
    }
}

#[test]
fn a_latitude_is_rounded_to_both_poles() {
    for lat in [90.000_000_000_01, -90.000_000_000_01] {
        assert!(forward("+proj=eqc +R=6371000", 2.0, lat).is_some(), "{lat}");
    }
}

#[test]
fn factors_of_an_equal_area_map_and_of_another_meridian() {
    for name in ["healpix", "rhealpix"] {
        let (.., area, _) = factors(&format!("+proj={name} +ellps=GRS80"), "12 20");
        // The map keeps the areas up to a constant of its own, 3 pi / 8.
        let constant = 3.0 * std::f64::consts::PI / 8.0;
        assert!((area - constant).abs() < 1e-7, "{name}: {area}");
    }
    // The meridian of Paris is the axis of the map: its convergence is zero.
    let (.., convergence) = factors("EPSG:27561", "2.33722917 49.5");
    assert!(convergence.contains(": 0d ["), "{convergence}");
}

#[test]
fn molodensky_refuses_the_pole_and_an_inverse_that_divides_by_zero() {
    let shift =
        "+proj=molodensky +a=6378160 +rf=298.25 +da=-23 +df=-8.120449e-8 +dx=-134 +dy=-48 +dz=149";
    assert_eq!(forward(shift, 10.0, 90.0), None);
    let badekas = "+proj=molobadekas +convention=coordinate_frame +x=1 +y=2 +z=3 +s=-1000000 +px=1 +py=1 +pz=1";
    let answer = Command::new(env!("CARGO_BIN_EXE_cct"))
        .args(badekas.split_whitespace())
        .stdin(Stdio::null())
        .output()
        .expect("the program ends");
    assert!(!answer.status.success());
}

#[test]
fn dates_follow_the_gregorian_calendar_on_both_sides_of_1858() {
    // The modified Julian day 0 is 17 November 1858.
    for (date, day) in [
        (18_581_117.0, 0.0),
        (18_000_101.0, -21_504.0),
        (20_000_101.0, 51_544.0),
        (20_230_225.0, 60_000.0),
    ] {
        let to_day = "+proj=unitconvert +t_in=yyyymmdd +t_out=mjd";
        let to_date = "+proj=unitconvert +t_in=mjd +t_out=yyyymmdd";
        let time = |definition: &str, t: f64| -> f64 {
            let args: Vec<&str> = definition.split_whitespace().collect();
            let text = run(env!("CARGO_BIN_EXE_cct"), &args, &format!("0 0 0 {t}\n"));
            text.split_whitespace()
                .nth(3)
                .and_then(|word| word.parse().ok())
                .unwrap_or(f64::NAN)
        };
        assert_eq!(time(to_day, date), day, "{date}");
        assert_eq!(time(to_date, day), date, "{day}");
        assert_eq!(time(to_date, day + 0.6), date, "{day}.6 is the same day");
    }
    let args = ["+proj=unitconvert", "+t_in=decimalyear", "+t_out=mjd"];
    let text = run(env!("CARGO_BIN_EXE_cct"), &args, "0 0 0 1800\n");
    assert!(text.contains("-21504.0000"), "{text}");
}

#[test]
fn belgian_lambert_72_is_turned() {
    // EPSG:31370 is the same grid, written by its authors as an ordinary Lambert projection. Its
    // parameters are rounded, hence the 5 centimetres.
    for point in ["50.6795725 5.8073703", "51.2 3.1", "49.6 5.6"] {
        let turned = cs2cs("EPSG:4313", "EPSG:31300", point);
        let plain = cs2cs("EPSG:4313", "EPSG:31370", point);
        for axis in 0..2 {
            assert!(
                (turned[axis] - plain[axis]).abs() < 0.05,
                "{turned:?} {plain:?}"
            );
        }
    }
    let text = projinfo(&["-o", "PROJ", "EPSG:31300"]);
    let [x, y, _] = cs2cs("+proj=longlat +ellps=intl", &text, "5.8073703 50.6795725");
    assert!(
        (x - 251_763.204).abs() < 0.005 && (y - 153_034.133).abs() < 0.005,
        "{x} {y}"
    );
}

#[test]
fn vertical_perspective_of_the_guidance_note() {
    // EPSG guidance note 7-2, `Vertical Perspective`, method 9838.
    let example = "+proj=nsper +ellipsoidal +ellps=WGS84 +lat_0=55 +lon_0=5 +h_0=200 +h=5900000";
    let point = [
        2.0 + 7.0 / 60.0 + 46.38 / 3600.0,
        53.0 + 48.0 / 60.0 + 33.82 / 3600.0,
        73.0,
    ];
    let drawn = cct(&[], example, &[point])[0].expect("a point");
    assert!((drawn[0] + 188_878.767).abs() < 1e-3, "{drawn:?}");
    assert!((drawn[1] + 128_550.090).abs() < 1e-3, "{drawn:?}");
    let back = cct(&["-I"], example, &[drawn])[0].expect("a point");
    assert!(
        (0..2).all(|axis| (back[axis] - point[axis]).abs() < 1e-9),
        "{back:?}"
    );
    assert_eq!(forward(example, 5.0, -40.0), None, "behind the horizon");
}

#[test]
fn an_equal_area_map_of_the_sphere_survives_wkt1() {
    // The Lambert azimuthal projection of a sphere of the same area, by its closed formula.
    let text = projinfo(&["-o", "WKT1_GDAL", "EPSG:9311"]);
    assert!(text.contains("+R_A"), "{text}");
    let [x, y, _] = cs2cs("EPSG:4267", &text, "40 -90");
    let es = 0.006_768_657_997_291_f64;
    let radius = 6_378_206.4 * (1.0 - es * (1.0 / 6.0 + es * (17.0 / 360.0 + es * 67.0 / 3024.0)));
    let (phi, phi0, lam) = (
        40_f64.to_radians(),
        45_f64.to_radians(),
        10_f64.to_radians(),
    );
    let scale =
        radius * (2.0 / (1.0 + phi0.sin() * phi.sin() + phi0.cos() * phi.cos() * lam.cos())).sqrt();
    let east = scale * phi.cos() * lam.sin();
    let north = scale * (phi0.cos() * phi.sin() - phi0.sin() * phi.cos() * lam.cos());
    assert!(
        (x - east).abs() < 0.01 && (y - north).abs() < 0.01,
        "{x} {y}, {east} {north}"
    );
    assert_eq!(
        projinfo(&["-o", "WKT1_ESRI", "EPSG:9311"]),
        "",
        "it has no such projection"
    );
}

#[test]
fn axes_to_the_south_and_the_west_survive_the_export() {
    let direct = cs2cs("EPSG:8042", "EPSG:8044", "48 31.7");
    // South and west of the origin, 48.0384638888889 31.8041805555556.
    assert!(direct[0] > 0.0 && direct[1] > 0.0, "{direct:?}");
    let wkt = projinfo(&["-o", "WKT1_GDAL", "EPSG:8044"]);
    assert_eq!(cs2cs("EPSG:8042", &wkt, "48 31.7"), direct);
    let text = projinfo(&["-o", "PROJ", "EPSG:8044"]);
    assert!(text.contains("+axis=swu"), "{text}");
    let base = "+proj=longlat +a=6376045 +rf=310 +pm=ferro";
    let read = cs2cs(base, &text, "31.7 48");
    assert!(
        (0..2).all(|axis| (read[axis] - direct[axis]).abs() < 1e-3),
        "{read:?} {direct:?}"
    );
}

#[test]
fn a_height_becomes_a_depth() {
    // The Caspian datum is 28 m below the Baltic one: 100 m above the first is a depth of -128 m.
    let depth = |code: &str| cct(&[], code, &[[2.0, 48.0, 100.0]])[0].expect(code)[2];
    assert_eq!(depth("EPSG:5400"), -128.0);
    assert_eq!(
        depth("EPSG:5441"),
        -72.0,
        "the way back, from a depth of 100 m"
    );
    assert_eq!(depth("EPSG:5442"), -100.0, "the same datum");
    // The current operations between two heights are not touched.
    assert_eq!(depth("EPSG:5438"), 128.0);
}

#[test]
fn cct_runs_an_operation_that_is_not_a_helmert_shift() {
    let answer = cct(&[], "EPSG:5438", &[[2.0, 48.0, 100.0]])[0];
    assert_ne!(answer, Some([2.0, 48.0, 100.0]));
}

#[test]
fn a_flattening_beside_a_named_ellipsoid_is_read() {
    for shape in ["+ellps=GRS80 +f=0.01", "+ellps=clrk66 +rf=100"] {
        let merc = format!("+proj=merc {shape}");
        let operation = forward(&merc, 0.0, 45.0).expect("a point");
        let system = cs2cs(&format!("+proj=longlat {shape}"), &merc, "0 45");
        assert!(
            (operation[1] - system[1]).abs() < 1e-5,
            "{operation:?} {system:?}"
        );
    }
}

#[test]
fn a_projection_and_an_inverse_are_not_an_axis_swap() {
    let chain = "+proj=pipeline +step +proj=tmerc +axis=swu +ellps=GRS80 +step +inv +proj=tmerc +ellps=GRS80";
    let text = projinfo(&["-o", "PROJ", chain]);
    assert!(text.contains("+proj=tmerc"), "{text}");
}

/// A 3 by 3 GeoTIFF grid of `bands` 32-bit samples over 0 to 2 degrees of longitude and latitude. `value`
/// takes the band, the column and the row from the north; -9999 is a node without data.
fn grid_file(
    name: &str,
    metadata: &str,
    bands: u16,
    value: impl Fn(u16, u16, u16) -> f32,
) -> String {
    const ASCII: u16 = 2;
    const SHORT: u16 = 3;
    const LONG: u16 = 4;
    const DOUBLE: u16 = 12;
    let shorts =
        |values: &[u16]| -> Vec<u8> { values.iter().flat_map(|v| v.to_le_bytes()).collect() };
    let doubles =
        |values: &[f64]| -> Vec<u8> { values.iter().flat_map(|v| v.to_le_bytes()).collect() };
    let text = |value: &str| -> Vec<u8> { [value.as_bytes(), &[0]].concat() };
    let mut pixels = Vec::new();
    for row in 0..3 {
        for column in 0..3 {
            for band in 0..bands {
                pixels.extend(value(band, column, row).to_le_bytes());
            }
        }
    }
    let per_band = usize::from(bands);
    let pixel_bytes = u32::try_from(pixels.len()).expect("a small grid");
    let tags: Vec<(u16, u16, Vec<u8>)> = vec![
        (256, SHORT, shorts(&[3])),
        (257, SHORT, shorts(&[3])),
        (258, SHORT, shorts(&vec![32; per_band])),
        (259, SHORT, shorts(&[1])),
        (262, SHORT, shorts(&[1])),
        (273, LONG, 8_u32.to_le_bytes().to_vec()),
        (277, SHORT, shorts(&[bands])),
        (278, SHORT, shorts(&[3])),
        (279, LONG, pixel_bytes.to_le_bytes().to_vec()),
        (284, SHORT, shorts(&[1])),
        (339, SHORT, shorts(&vec![3; per_band])),
        (33550, DOUBLE, doubles(&[1.0, 1.0, 0.0])),
        (33922, DOUBLE, doubles(&[0.0, 0.0, 0.0, 0.0, 2.0, 0.0])),
        // Geographic, one point per node, EPSG:4326.
        (
            34735,
            SHORT,
            shorts(&[1, 1, 0, 3, 1024, 0, 1, 2, 1025, 0, 1, 2, 2048, 0, 1, 4326]),
        ),
        (42112, ASCII, text(metadata)),
        (42113, ASCII, text("-9999")),
    ];
    let mut file = b"II\x2a\x00".to_vec();
    file.extend((8 + pixel_bytes).to_le_bytes());
    file.extend(&pixels);
    file.extend(u16::try_from(tags.len()).expect("a few tags").to_le_bytes());
    let mut after = file.len() + 12 * tags.len() + 4;
    let mut outside: Vec<u8> = Vec::new();
    for (tag, kind, bytes) in &tags {
        let size = match *kind {
            ASCII => 1,
            SHORT => 2,
            LONG => 4,
            _ => 8,
        };
        file.extend(tag.to_le_bytes());
        file.extend(kind.to_le_bytes());
        file.extend(
            u32::try_from(bytes.len() / size)
                .expect("a count")
                .to_le_bytes(),
        );
        if bytes.len() <= 4 {
            let mut inline = bytes.clone();
            inline.resize(4, 0);
            file.extend(inline);
        } else {
            file.extend(u32::try_from(after).expect("an offset").to_le_bytes());
            after += bytes.len();
            outside.extend(bytes);
        }
    }
    file.extend([0; 4]);
    file.extend(outside);
    write_grid(name, &file)
}

fn write_grid(name: &str, bytes: &[u8]) -> String {
    let path = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    std::fs::write(&path, bytes).expect("write the grid");
    path.to_str().expect("a UTF-8 path").to_owned()
}

/// The south-west node has no data. PROJ took it for a shift of -9999 seconds.
#[test]
fn a_horizontal_node_without_data_is_not_a_shift() {
    let metadata = "<GDALMetadata><Item name=\"TYPE\">HORIZONTAL_OFFSET</Item>\
        <Item name=\"DESCRIPTION\" sample=\"0\" role=\"description\">latitude_offset</Item>\
        <Item name=\"UNITTYPE\" sample=\"0\" role=\"unittype\">arc-second</Item>\
        <Item name=\"DESCRIPTION\" sample=\"1\" role=\"description\">longitude_offset</Item>\
        <Item name=\"UNITTYPE\" sample=\"1\" role=\"unittype\">arc-second</Item></GDALMetadata>";
    let grid = grid_file("defects_horizontal.tif", metadata, 2, |_, column, row| {
        if (column, row) == (0, 2) {
            -9999.0
        } else {
            3.6
        }
    });
    let shift = format!("+proj=hgridshift +grids={grid}");
    near(forward(&shift, 1.5, 1.5), [1.501, 1.501], 1e-9);
    assert_eq!(forward(&shift, 0.5, 0.5), None);
}

/// Next to a node without data, `gridshift` left the height as it was, without a word. The other nodes
/// give it, as with `vgridshift`.
#[test]
fn a_height_next_to_a_node_without_data_is_not_left_alone() {
    let metadata = "<GDALMetadata><Item name=\"TYPE\">ELLIPSOIDAL_HEIGHT_OFFSET</Item>\
        <Item name=\"DESCRIPTION\" sample=\"0\" role=\"description\">ellipsoidal_height_offset</Item>\
        <Item name=\"UNITTYPE\" sample=\"0\" role=\"unittype\">metre</Item></GDALMetadata>";
    let grid = grid_file("defects_height.tif", metadata, 1, |_, column, row| {
        if (column, row) == (0, 2) {
            -9999.0
        } else {
            10.0 + f32::from(column)
        }
    });
    let shift = format!("+proj=gridshift +grids={grid}");
    let height = |lon: f64, lat: f64| cct(&[], &shift, &[[lon, lat, 0.0]])[0].map(|out| out[2]);
    let complete = height(1.5, 1.5).expect("inside the grid");
    assert!((complete - 11.5).abs() < 1e-6, "{complete}");
    // Three nodes remain, of equal weights: 10, 11 and 11.
    let partial = height(0.5, 0.5).expect("inside the grid");
    assert!((partial - 32.0 / 3.0).abs() < 1e-4, "{partial}");
}

/// A CTable2 grid with 2 degrees between its columns and 1 between its rows ends at 2 degrees north. PROJ
/// takes the step in longitude for both, and believes that it ends at 4 degrees.
#[test]
fn a_ctable2_grid_ends_at_its_last_row() {
    let mut file = b"CTABLE V2.0     ".to_vec();
    file.resize(96, 0);
    for degrees in [0.0_f64, 0.0, 2.0, 1.0] {
        file.extend(degrees.to_radians().to_le_bytes());
    }
    file.extend(3_i32.to_le_bytes());
    file.extend(3_i32.to_le_bytes());
    file.resize(160, 0);
    for _ in 0..9 {
        file.extend(0.0_f32.to_le_bytes());
        file.extend(1e-3_f32.to_radians().to_le_bytes());
    }
    let shift = format!(
        "+proj=hgridshift +grids={}",
        write_grid("defects.ct2", &file)
    );
    near(forward(&shift, 1.0, 1.5), [1.0, 1.501], 1e-6);
    assert_eq!(forward(&shift, 1.0, 3.0), None);
}

/// On the edge of the last triangle, whatever the order of its vertices.
#[test]
fn a_point_on_the_edge_of_a_triangle_is_inside() {
    for order in ["0,1,2", "1,2,0", "2,0,1", "0,2,1", "2,1,0", "1,0,2"] {
        let model = format!(
            "{{\"file_type\":\"triangulation_file\",\"format_version\":\"1.0\",\
            \"input_crs\":\"EPSG:4326\",\"output_crs\":\"EPSG:4326\",\
            \"transformed_components\":[\"horizontal\"],\
            \"vertices_columns\":[\"source_x\",\"source_y\",\"target_x\",\"target_y\"],\
            \"triangles_columns\":[\"idx_vertex1\",\"idx_vertex2\",\"idx_vertex3\"],\
            \"vertices\":[[0.1,0.1,1.1,0.1],[0.8,0.3,1.8,0.3],[0.4,0.9,1.4,0.9]],\
            \"triangles\":[[{order}]]}}"
        );
        let file = write_grid(
            &format!("defects_{}.json", order.replace(',', "")),
            model.as_bytes(),
        );
        for step in 1..20 {
            let part = f64::from(step) / 20.0;
            for [a, b] in [
                [[0.1, 0.1], [0.8, 0.3]],
                [[0.8, 0.3], [0.4, 0.9]],
                [[0.4, 0.9], [0.1, 0.1]],
            ] {
                let x = a[0] + part * (b[0] - a[0]);
                let y = a[1] + part * (b[1] - a[1]);
                let shift = format!("+proj=tinshift +file={file}");
                near(forward(&shift, x, y), [x + 1.0, y], 1e-9);
            }
        }
    }
}

#[test]
fn the_south_pole_of_an_interrupted_map_comes_back() {
    for definition in ["igh", "igh_o", "imoll", "imoll_o"] {
        let definition = format!("+proj={definition} +R=6371000");
        for latitude in [-90.0, 90.0] {
            let [x, y, z] = forward(&definition, 10.0, latitude).expect("a pole is on the map");
            let back = cct(&["-I"], &definition, &[[x, y, z]])[0].expect("the pole comes back");
            assert!((back[1] - latitude).abs() < 1e-4, "{definition}: {back:?}");
        }
    }
}

/// The abscissa solves `u - sin(u) = 2 PI sin^2(colatitude / 2)` with 40 digits.
#[test]
fn wink2_has_no_jump_next_to_the_poles() {
    let definition = "+proj=wink2 +R=6400000";
    for (latitude, x, y) in [
        (89.95, 10_150_055.410_1, 10_050_070.174_8),
        (89.999, 10_060_240.551_9, 10_053_039.371_8),
        (-89.95, 10_150_055.410_1, -10_050_070.174_8),
    ] {
        let point = forward(definition, 180.0, latitude).expect("on the map");
        near(Some(point), [x, y], 1e-3);
        let back = cct(&["-I"], definition, &[point])[0].expect("it comes back");
        assert!((back[1] - latitude).abs() < 1e-6, "{back:?}");
    }
}

/// The way back must land on the starting point: PROJ adds the miss of each turn instead of taking it off.
#[test]
fn deformation_comes_back_to_its_starting_point() {
    let definition =
        "+proj=deformation +dt=100 +grids=tests/nkgrf03vel_realigned_extract.tif +ellps=GRS80";
    for start in [
        [
            2_701_317.566_858_2,
            1_064_077.287_548_1,
            5_659_978.124_154_3,
        ],
        [2_705_140.0, 1_072_340.0, 5_656_400.0],
    ] {
        let there = cct(&[], definition, &[start])[0].expect("inside the grid");
        let moved = there
            .iter()
            .zip(start)
            .map(|(a, b)| (a - b).powi(2))
            .sum::<f64>()
            .sqrt();
        assert!(moved > 0.5, "{there:?}");
        let back = cct(&["-I"], definition, &[there])[0].expect("inside the grid");
        for (value, expected) in back.iter().zip(start) {
            assert!((value - expected).abs() < 1e-6, "{back:?} {start:?}");
        }
    }
}

/// PROJ reads the grid at the rotated coordinates. The shift is the one of the unrotated system.
#[test]
fn a_rotated_system_is_rotated_back_before_its_grid() {
    let rotation =
        "+proj=ob_tran +o_proj=longlat +o_lon_p=-162 +o_lat_p=39.25 +lon_0=180 +ellps=clrk66";
    let grid = "+nadgrids=tests/ntv1_can.dat";
    let plain = cs2cs(
        &format!("+proj=longlat +ellps=clrk66 {grid}"),
        "EPSG:4326",
        "-111.5 50.25 0",
    );
    let rotated = cs2cs(
        &format!("{rotation} {grid}"),
        "EPSG:4326",
        "-123.33950128183 17.75620247541 0",
    );
    assert!((plain[0] - 50.25).abs() > 1e-5);
    for (value, expected) in rotated.iter().zip(plain) {
        assert!((value - expected).abs() < 1e-7, "{rotated:?} {plain:?}");
    }
}

/// PROJ gives the scope and the extent of the second usage the codes of the first one, and the
/// statements break the primary keys of `scope` and `extent`.
#[test]
fn two_new_usages_are_written_under_two_codes() {
    let system = concat!(
        r#"VERTCRS["my height",VDATUM["my vertical datum"],CS[vertical,1],"#,
        r#"AXIS["gravity-related height (H)",up,LENGTHUNIT["metre",1]],"#,
        r#"USAGE[SCOPE["scope one"],AREA["area one"],BBOX[1,2,3,4]],"#,
        r#"USAGE[SCOPE["scope two"],AREA["area two"],BBOX[5,6,7,8]]]"#
    );
    let text = projinfo(&["-o", "SQL", "--output-id", "HOBU:1", system]);
    for line in [
        "INSERT INTO scope VALUES('HOBU','SCOPE_vertical_crs_1','scope one',0);",
        "INSERT INTO scope VALUES('HOBU','SCOPE_vertical_crs_1_2','scope two',0);",
        "INSERT INTO extent VALUES('HOBU','EXTENT_vertical_crs_1','area one','area one',1,3,2,4,0);",
        "INSERT INTO extent VALUES('HOBU','EXTENT_vertical_crs_1_2','area two','area two',5,7,6,8,0);",
    ] {
        assert!(text.contains(line), "{line}\n{text}");
    }
}

/// EPSG:3954 without its identifiers. The coefficients are the rotation and the scale of its parameters.
#[test]
fn a_similarity_without_identifiers_keeps_its_parameters() {
    let operation = std::fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("tests/data/similarity_without_identifiers.wkt"),
    )
    .expect("the operation");
    let text = projinfo(&["-o", "PROJ", operation.trim()]);
    assert_eq!(
        text.trim(),
        projinfo(&["-o", "PROJ", "-k", "operation", "EPSG:3954"]).trim()
    );
    assert!(text.contains("+xoff=-382.138"), "{text}");
}

/// Snyder, *An Album of Map Projections*: the globular projection shows one hemisphere in a circle.
#[test]
fn nicol_covers_one_hemisphere() {
    let definition = "+proj=nicol +R=1";
    for (lon, lat) in [(90.0, 40.0), (-90.0, -40.0), (89.0, 89.0), (90.0, 0.0)] {
        let [x, y, _] = forward(definition, lon, lat).expect("inside the hemisphere");
        assert!(
            x.hypot(y) < std::f64::consts::FRAC_PI_2 + 1e-9,
            "{lon} {lat}"
        );
    }
    for (lon, lat) in [(120.0, 70.0), (-90.001, 10.0), (179.0, 0.0), (100.0, -89.0)] {
        assert_eq!(forward(definition, lon, lat), None, "{lon} {lat}");
    }
    near(
        forward(definition, 150.0, 90.0),
        [0.0, std::f64::consts::FRAC_PI_2],
        1e-9,
    );
}

/// The registered transformation (IGNF TSG783) turns by up to 2.38 seconds and scales by 11.47 ppm.
/// PROJ joins it to a null one and keeps its three translations alone.
#[test]
fn a_helmert_after_a_null_one_keeps_its_rotations() {
    let (lat, lon) = (-17.231_025_6, -149.186_760_1);
    let wgs84 = cs2cs("EPSG:4326", "EPSG:4978", &format!("{lat} {lon} 50"));
    let [x, y, z] = cs2cs("EPSG:4326", "IGNF:TAHI79", &format!("{lat} {lon} 50"));
    let second = std::f64::consts::PI / 648_000.0;
    let (rx, ry, rz) = (2.3847 * second, 1.3896 * second, 0.877 * second);
    let scale = 1.0 + 11.4741e-6;
    let back = [
        221.525 + scale * (x - rz * y + ry * z),
        152.948 + scale * (rz * x + y - rx * z),
        176.768 + scale * (-ry * x + rx * y + z),
    ];
    for (got, want) in back.iter().zip(wgs84) {
        assert!((got - want).abs() < 0.01, "{back:?} {wgs84:?}");
    }
}

/// `d` is an axis that points down: a point 100 m up is at -100 on it, and -100 on it is 100 m up.
#[test]
fn a_third_axis_down_changes_the_sign_of_the_height() {
    let height = |source: &str, target: &str| -> f64 {
        let args: Vec<&str> = ["-f", "%.6f"]
            .into_iter()
            .chain(source.split(' '))
            .chain(["+to"])
            .chain(target.split(' '))
            .collect();
        let text = run(env!("CARGO_BIN_EXE_cs2cs"), &args, "500000 5400000 100\n");
        text.split_whitespace()
            .last()
            .and_then(|z| z.parse().ok())
            .expect("a height")
    };
    let up = "+proj=utm +zone=31 +datum=WGS84 +axis=enu";
    let foot = 1200.0 / 3937.0;
    for (down, factor) in [
        ("+proj=utm +zone=31 +datum=WGS84 +axis=end", 1.0),
        ("+proj=utm +zone=31 +datum=WGS84 +axis=ned +type=crs", 1.0),
        ("+proj=utm +zone=31 +datum=WGS84 +approx +axis=end", 1.0),
        ("+proj=longlat +datum=WGS84 +axis=wsd", 1.0),
        (
            "+proj=utm +zone=31 +datum=WGS84 +vunits=us-ft +axis=end",
            foot,
        ),
    ] {
        assert!((height(up, down) + 100.0 / factor).abs() < 1e-5, "{down}");
    }
    let down = "+proj=utm +zone=31 +datum=WGS84 +axis=end";
    assert!((height(down, up) + 100.0).abs() < 1e-6);
    assert!((height(down, down) - 100.0).abs() < 1e-6);
}

/// `gie` ends with the number of failed tests, of which a process keeps the last eight bits (POSIX
/// `exit`): 256 failures were a success. The number is the count of the lines written here.
#[test]
fn a_gie_run_with_256_failures_is_not_a_success() {
    let mut text = String::from("<gie>\noperation +proj=noop\ntolerance 1 mm\n");
    for _ in 0..256 {
        text.push_str("accept 0 0\nexpect 1 1\n");
    }
    text.push_str("</gie>\n");
    let file = std::env::temp_dir().join(format!("proj-rs-gie-256-{}.gie", std::process::id()));
    std::fs::write(&file, text).expect("write the gie file");
    let status = std::process::Command::new(env!("CARGO_BIN_EXE_gie"))
        .args([std::ffi::OsStr::new("-q"), file.as_os_str()])
        .status()
        .expect("run gie");
    let _removed = std::fs::remove_file(&file);
    assert_eq!(status.code(), Some(255));
}

/// Two boxes that only touch along a meridian do not intersect. PROJ says they do when the meridian
/// is the antimeridian and the boxes are written `170..-180` and `180..-170`.
#[test]
fn boxes_that_touch_at_the_antimeridian_do_not_intersect() {
    let area = |west, east| proj_rs::BoundingBox::new(west, -10.0, east, 10.0);
    for (west_side, east_side) in [
        (area(170.0, -180.0), area(180.0, -170.0)),
        (area(170.0, 180.0), area(-180.0, -170.0)),
        (area(170.0, 175.0), area(175.0, 180.0)),
    ] {
        assert!(!west_side.intersects(&east_side));
        assert!(!east_side.intersects(&west_side));
        assert_eq!(west_side.intersection(&east_side), None);
    }
    let across = area(170.0, -170.0);
    for other in [
        area(170.0, -180.0),
        area(180.0, -170.0),
        area(-180.0, 180.0),
        area(175.0, -175.0),
    ] {
        assert!(across.intersects(&other));
        assert!(other.intersects(&across));
    }
    let (west_of_50, east_of_0) = (area(180.0, 50.0), area(0.0, -180.0));
    assert!(west_of_50.intersects(&east_of_0));
    assert_eq!(west_of_50.intersection(&east_of_0), Some(area(0.0, 50.0)));
    assert_eq!(east_of_0.intersection(&west_of_50), Some(area(0.0, 50.0)));
}

/// The library reads the third letter of `+axis=` as `cs2cs` does, and says so in the definition it
/// gives back.
#[test]
fn a_crs_with_a_downward_axis_takes_depths_in_the_library() {
    let up = "+proj=utm +zone=31 +datum=WGS84";
    let down = "+proj=utm +zone=31 +datum=WGS84 +axis=end";
    let geographic = "+proj=longlat +datum=WGS84";
    let height = |from: &str, to: &str, x: f64, y: f64| {
        let pair = proj_rs::Proj::new_known_crs(from, to, None).expect("a transform");
        let direct = pair.convert_xyz(x, y, 100.0).expect("a point");
        let written = proj_rs::Proj::new(&pair.def().expect("a definition")).expect("a pipeline");
        let read = written.convert_xyz(x, y, 100.0).expect("a point");
        assert!((read.0 - direct.0).abs() < 1e-6 && (read.1 - direct.1).abs() < 1e-6);
        assert_eq!(read.2, direct.2);
        direct.2
    };
    assert_eq!(height(geographic, up, 2.0, 49.0), 100.0);
    assert_eq!(height(geographic, down, 2.0, 49.0), -100.0);
    assert_eq!(height(down, geographic, 5e5, 5.4e6), -100.0);
    assert_eq!(height(up, down, 5e5, 5.4e6), -100.0);
    assert_eq!(height(down, down, 5e5, 5.4e6), 100.0);
}

/// EPSG 9830, Polar Stereographic (variant C): the example of the guidance note 7-2, 3.3.1.
#[test]
fn a_polar_stereographic_with_its_origin_on_a_parallel() {
    let [x, y, _] = cs2cs(
        "EPSG:4636",
        "EPSG:2985",
        "66d36'18.820\"S 140d04'17.040\"E 0",
    );
    assert!((x - 303_169.52).abs() < 0.01, "{x}");
    assert!((y - 244_055.72).abs() < 0.01, "{y}");
    let [lat, lon, _] = cs2cs("EPSG:2985", "EPSG:4636", "303169.522 244055.721 0");
    assert!((lat + 66.605_227_78).abs() < 1e-6, "{lat}");
    assert!((lon - 140.071_4).abs() < 1e-6, "{lon}");
}

/// EPSG 9817, Lambert Conic Near-Conformal: the example of the guidance note 7-2, 3.1.1.6.
#[test]
fn a_near_conformal_conic() {
    let [x, y, _] = cs2cs(
        "EPSG:4227",
        "EPSG:22700",
        "37d31'17.625\"N 34d08'11.291\"E 0",
    );
    assert!((x - 15_707.96).abs() < 0.01, "{x}");
    assert!((y - 623_165.96).abs() < 0.01, "{y}");
}

/// EPSG 9826 and 9828 count their first axis to the west: `W = FE - r sin(theta)`, and 9828 the
/// second to the south: `S = FN - (a mO / sin(phiO) - rho cos(T))` (guidance note 7-2, 3.1.1.3 and
/// 3.1.4.1). The maps to the east are those of `+proj=lcc` and `+proj=bonne`.
#[test]
fn maps_counted_to_the_west() {
    let near = |got: [f64; 3], want: [f64; 2]| {
        assert!((got[0] - want[0]).abs() < 1e-4, "{got:?} {want:?}");
        assert!((got[1] - want[1]).abs() < 1e-4, "{got:?} {want:?}");
    };
    let conic = "+proj=lcc +lat_1=65 +lat_0=65 +lon_0=-18 +k_0=1 +ellps=intl";
    let [east, north, _] = forward(conic, -19.0, 66.0).expect("a point");
    let iceland = [500_000.0 - east, 500_000.0 + north];
    near(cs2cs("EPSG:4658", "EPSG:3053", "66 -19 0"), iceland);
    let back = format!("{:.6} {:.6} 0", iceland[0], iceland[1]);
    near(cs2cs("EPSG:3053", "EPSG:4658", &back), [66.0, -19.0]);
    let conic = "+proj=lcc +lat_1=62 +lat_0=62 +lon_0=-9 +k_0=1 +ellps=intl";
    let [east, north, _] = forward(conic, -10.0, 63.0).expect("a point");
    let faroe = [500_000.0 + north, 500_000.0 - east];
    near(cs2cs("EPSG:4741", "EPSG:3144", "63 -10 0"), faroe);
    let bonne = "+proj=bonne +lat_1=39.6666666666666667 +lon_0=-8.13190611111111 +ellps=bessel";
    let [east, north, _] = forward(bonne, -9.0, 39.0).expect("a point");
    near(cs2cs("EPSG:4666", "EPSG:5017", "39 -9 0"), [-north, -east]);
}

/// A latitude past a pole by the last bits of a rounding is the pole, in the south as in the
/// north; one 1e-9 degree past it is refused, on both sides.
#[test]
fn both_poles_take_the_same_rounding() {
    for map in ["+proj=s2", "+proj=nzmg", "+proj=eqc", "+proj=moll"] {
        for side in [1.0, -1.0] {
            let at = |past: f64| {
                let text = format!("+proj=pipeline +step {map} +ellps=GRS80");
                let line = format!("0.1 {:.13} 0 0\n", side * (90.0 + past));
                let args: Vec<&str> = ["-d", "6"]
                    .into_iter()
                    .chain(text.split_whitespace())
                    .collect();
                run(env!("CARGO_BIN_EXE_cct"), &args, &line)
            };
            assert_eq!(at(3e-11), at(0.0), "{map} {side}");
            assert!(at(1e-9).contains("Invalid"), "{map} {side}: {}", at(1e-9));
        }
    }
}

/// Wagner V: `2t + sin 2t = 3.00896 sin(0.8855 phi)`, `x = 0.90977 lambda cos t`, `y = 1.65014 sin t` (Snyder
/// and Voxland, An Album of Map Projections). The pole is half as long as the equator, the map twice as wide as high, and
/// the scale of the areas, 1 on the equator, is 1.2 at 60 degrees.
#[test]
fn wagner_v_shortens_the_latitude() {
    let place = |lon: f64, lat: f64| forward("+proj=wag5 +R=1", lon, lat).expect("a point");
    let near = |got: f64, want: f64, by: f64| assert!((got - want).abs() < by, "{got} {want}");
    let away = |x: f64, y: f64| cct(&["-I"], "+proj=wag5 +R=1", &[[x, y, 0.0]])[0];
    let [x, y, _] = place(10.0, 40.0);
    near(x, 0.141_650_329, 1e-8);
    near(y, 0.745_628_978, 1e-8);
    let (equator, pole) = (place(180.0, 0.0), place(180.0, 90.0));
    near(pole[0] / equator[0], 0.5, 1e-5);
    near(equator[0] / pole[1], 2.0, 1e-4);
    let area = |lat: f64| {
        let step = 1e-4_f64;
        let high = place(0.0, lat + step)[1] - place(0.0, lat - step)[1];
        high / (2.0 * step.to_radians()) * place(1.0, lat)[0]
            / (1.0_f64.to_radians() * lat.to_radians().cos())
    };
    near(area(0.0), 1.0, 2e-5);
    near(area(60.0), 1.2, 2e-5);
    for (lon, lat) in [(10.0, 40.0), (-170.0, -85.0), (180.0, 90.0), (0.0, -90.0)] {
        let [x, y, _] = place(lon, lat);
        let back = away(x, y).expect("a place");
        near(back[0], lon, 1e-6);
        near(back[1], lat, 1e-6);
    }
    assert!(away(0.0, pole[1] + 1e-4).is_none());
}

/// The slope of a vertical offset counts the longitude from `+lon_0`, the short way round: a second of arc over three
/// degrees of the parallel 17 is `nu cos(17) * 3 deg * 1"`, 1.549 m, in both directions and in any turn.
#[test]
fn a_vertical_offset_takes_the_short_way_round() {
    let sine = 17.0_f64.to_radians().sin();
    let nu = 6_378_137.0 / (1.0 - 0.006_694_380_022_9 * sine * sine).sqrt();
    let second = (1.0_f64 / 3600.0).to_radians();
    let height = nu * 17.0_f64.to_radians().cos() * 3.0_f64.to_radians() * second;
    let offset = "+proj=vertoffset +lat_0=-17 +lon_0=178 +slope_lon=1 +ellps=GRS80";
    for wrap in ["", " +lon_wrap=0", " +lon_wrap=180", " +lon_wrap=-180"] {
        let definition = format!("{offset}{wrap}");
        let [lon, lat, up] = forward(&definition, -179.0, -17.0).expect("a point");
        assert!((up - height).abs() < 1e-6, "{up} {height}");
        for turn in [0.0, 360.0, -360.0] {
            let [back, _, z] =
                cct(&["-I"], &definition, &[[lon + turn, lat, up]])[0].expect("a place");
            assert!((back + 179.0).abs() < 1e-9, "{definition}: {back}");
            assert!(z.abs() < 1e-6, "{definition}: {z}");
        }
    }
    let over = format!("{offset} +over +lon_wrap=180");
    let [lon, lat, up] = forward(&over, -179.0, -17.0).expect("a point");
    assert!((lon - 181.0).abs() < 1e-9, "{lon}");
    assert!((up - height).abs() < 1e-6, "{up} {height}");
    let [back, _, z] = cct(&["-I"], &over, &[[lon, lat, up]])[0].expect("a place");
    assert!((back - 181.0).abs() < 1e-9, "{back}");
    assert!(z.abs() < 1e-6, "{z}");
}

#[test]
fn an_affine_determinant_that_overflows_has_no_inverse() {
    let scale = Operation::create("+proj=affine +s11=1e200 +s22=1e200").expect("a step");
    assert_eq!(
        scale.inverse(Xyzt::xy(1e200, 1e200)),
        Err(StepError::NoInverse)
    );
}

#[test]
fn a_missing_time_stays_missing() {
    for units in [
        "+t_in=decimalyear +t_out=mjd",
        "+t_in=mjd +t_out=decimalyear",
        "+t_in=yyyymmdd +t_out=mjd",
        "+t_in=mjd +t_out=yyyymmdd",
    ] {
        let step = Operation::create(&format!("+proj=unitconvert {units}")).expect("a step");
        for time in [f64::INFINITY, f64::NAN] {
            let point = Xyzt {
                x: 1.0,
                y: 2.0,
                z: 3.0,
                t: time,
            };
            for answer in [step.forward(point), step.inverse(point)] {
                assert!(!answer.expect("a point").t.is_finite(), "{units} {time}");
            }
        }
    }
}

/// A plane coordinate without a finite value is no place. PROJ refuses `HUGE_VAL` (`inv.cpp`, `fwd.cpp`) and lets `-HUGE_VAL` through:
/// its `merc` and `lcc` give the south pole for a northing of minus infinity, without an error.
#[test]
fn an_infinite_coordinate_is_no_place() {
    for definition in [
        "+proj=merc +ellps=WGS84",
        "+proj=webmerc +datum=WGS84",
        "+proj=lcc +lat_1=40 +lat_2=50 +ellps=WGS84",
        "+proj=utm +zone=31 +ellps=WGS84",
        "+proj=tmerc +approx +ellps=WGS84",
        "+proj=laea +lat_0=52 +ellps=GRS80",
        "+proj=stere +lat_0=90 +ellps=WGS84",
        "+proj=eqc +ellps=WGS84",
        "+proj=kav7 +ellps=WGS84",
        "+proj=ob_tran +o_proj=merc +o_lat_p=40 +o_lon_p=10 +ellps=WGS84",
    ] {
        let step = Operation::create(definition).expect("a projection");
        let drawn = Xyzt {
            z: 5.0,
            ..Xyzt::xy(1_000.0, 2_000.0)
        };
        let place = Xyzt {
            z: 5.0,
            ..Xyzt::xy(0.05, 0.9)
        };
        assert!(step.inverse(drawn).is_ok(), "{definition}");
        assert!(step.forward(place).is_ok(), "{definition}");
        for infinity in [f64::INFINITY, f64::NEG_INFINITY] {
            for axis in 0..3 {
                let put = |mut point: Xyzt| {
                    *[&mut point.x, &mut point.y, &mut point.z][axis] = infinity;
                    point
                };
                let back = step.inverse(put(drawn));
                assert!(back.is_err(), "{definition} {axis} {infinity}: {back:?}");
                let there = step.forward(put(place));
                assert!(there.is_err(), "{definition} {axis} {infinity}: {there:?}");
            }
        }
    }
}

/// The same rule for what is not a projection (`fwd.cpp`, `inv.cpp`). PROJ gives `1.57 nan nan` or `inf` for minus infinity.
#[test]
fn an_infinite_coordinate_is_no_place_for_any_operation() {
    for definition in [
        "+proj=longlat +ellps=WGS84",
        "+proj=longlat +geoc +ellps=WGS84",
        "+proj=cart +ellps=WGS84",
        "+proj=geocent +ellps=WGS84",
        "+proj=geoc +ellps=WGS84",
        "+proj=affine +xoff=1",
        "+proj=geogoffset +dlon=1",
        "+proj=vertoffset +lat_0=46 +lon_0=8 +dh=-0.2 +slope_lon=-0.03 +ellps=GRS80",
        "+proj=helmert +x=1",
        "+proj=helmert +x=1 +rx=1 +s=2 +convention=position_vector",
        "+proj=molodensky +a=6378160 +rf=298.25 +da=-23 +df=-8.120449e-8 +dx=-134 +dy=-48 +dz=149",
        "+proj=topocentric +ellps=WGS84 +lat_0=40 +lon_0=3",
        "+proj=noop",
        "+proj=set +v_1=3",
        "+proj=sch +plat_0=30 +plon_0=45 +phdg_0=-12 +ellps=WGS84",
        "+proj=s2 +ellps=WGS84",
        "+proj=pipeline +step +proj=unitconvert +xy_in=km +xy_out=m +step +inv +proj=cart +ellps=WGS84",
        "+proj=pipeline +step +proj=push +v_3 +step +proj=cart +ellps=WGS84 +step +inv +proj=cart +ellps=WGS84 +step +proj=pop +v_3",
    ] {
        let step = Operation::create(definition).expect("an operation");
        let point = Xyzt {
            z: 5.0,
            ..Xyzt::xy(0.1, 0.2)
        };
        for infinity in [f64::INFINITY, f64::NEG_INFINITY] {
            for axis in 0..3 {
                let mut point = point;
                *[&mut point.x, &mut point.y, &mut point.z][axis] = infinity;
                let there = step.forward(point);
                assert!(there.is_err(), "{definition} {axis} {infinity}: {there:?}");
                let back = step.inverse(point);
                assert!(back.is_err(), "{definition} {axis} {infinity}: {back:?}");
            }
        }
    }
}

/// A place in the air is seen beyond its own horizon, as long as the earth does not come between: on a sphere, up to the sum of
/// the angles at which each of the two sees the ground end.
#[test]
fn a_place_in_the_air_is_drawn_when_it_is_seen() {
    let (r, eye) = (6_371_000.0_f64, 1_000_000.0_f64);
    let step = Operation::create("+proj=nsper +ellipsoidal +R=6371000 +h=1000000").expect("nsper");
    let drawn = |degrees: f64, z: f64| {
        let angle = degrees.to_radians();
        let point = step
            .forward(Xyzt {
                x: angle,
                y: 0.0,
                z,
                t: 0.0,
            })
            .ok()?;
        let expected = eye * (r + z) * angle.sin() / (r + eye - (r + z) * angle.cos());
        assert!(
            (point.x - expected).abs() < 1e-6,
            "{degrees} {z}: {} {expected}",
            point.x
        );
        Some(point)
    };
    let end = |z: f64| ((r / (r + eye)).acos() + (r / (r + z)).acos()).to_degrees();
    for z in [0.0, 1000.0, 200_000.0, 999_999.0, 2_000_000.0] {
        assert!(drawn(end(z) - 0.01, z).is_some(), "{z}: seen");
        assert!(drawn(end(z) + 0.01, z).is_none(), "{z}: hidden");
    }
    assert!(drawn(20.0, 2_000_000.0).is_none(), "above the eye");

    let satellite = drawn(60.0, 2_000_000.0).expect("higher than the eye, and seen");
    let back = step
        .inverse(satellite)
        .expect("the only place of that height");
    assert!((back.x - 60_f64.to_radians()).abs() < 1e-12, "{back:?}");
    assert!(
        step.inverse(Xyzt {
            x: 1000.0,
            ..satellite
        })
        .is_err(),
        "behind the earth"
    );

    let far = drawn(40.0, 200_000.0).expect("beyond its own horizon");
    let near = step.inverse(far).expect("the nearer of the two places");
    assert!(near.x < 20_f64.to_radians());
    let again = step.forward(near).expect("seen");
    assert!((again.x - far.x).abs() < 1e-6);
}

/// PROJ gives the year 0, or a year of another date, for a time out of its calendar: `20000` in `decimalyear` is the day 0. It never
/// answers for a day of 1e300.
#[test]
fn a_date_out_of_the_calendar_is_refused() {
    let at = |t: f64| Xyzt {
        x: 1.0,
        y: 2.0,
        z: 3.0,
        t,
    };
    for (units, refused, kept) in [
        (
            "+t_in=decimalyear +t_out=mjd",
            vec![10_000.5, 20_000.0, -10_001.0, 1e300],
            vec![10_000.0, -10_000.0, 2020.5],
        ),
        (
            "+t_in=mjd +t_out=decimalyear",
            vec![1.1e8, -1.1e8, 1e300],
            vec![1e8, -1e8, 0.0],
        ),
        (
            "+t_in=mjd +t_out=yyyymmdd",
            vec![1e8, 1.1e8, -1.1e8, -1e300],
            vec![9.9e7, 51_544.0],
        ),
        (
            "+t_in=yyyymmdd +t_out=mjd",
            vec![-2e8, 1.1e10, 1e300],
            vec![20_000_101.0, 18_581_117.0, 1e10],
        ),
        (
            "+t_in=gps_week +t_out=decimalyear",
            vec![2e7, -2e7],
            vec![2000.0],
        ),
    ] {
        let step = Operation::create(&format!("+proj=unitconvert {units}")).expect("a step");
        let back = units
            .replace("t_in", "t")
            .replace("t_out", "t_in")
            .replace("+t=", "+t_out=");
        let back = Operation::create(&format!("+proj=unitconvert {back}")).expect("a step");
        for t in refused {
            assert!(step.forward(at(t)).is_err(), "{units} {t}");
            assert!(back.inverse(at(t)).is_err(), "inverse {units} {t}");
        }
        for t in kept {
            let there = step.forward(at(t)).expect("a date");
            assert!((there.x, there.y, there.z) == (1.0, 2.0, 3.0));
            let same = back.inverse(at(t)).expect("a date");
            assert!(same.t.to_bits() == there.t.to_bits(), "{units} {t}");
        }
        for missing in [f64::INFINITY, f64::NAN] {
            let there = step.forward(at(missing)).expect("no date is no error");
            assert!(!there.t.is_finite());
        }
    }
}

/// PROJ gives a latitude of 1718 degrees for `0 30` in `eqc` on the unit sphere, without an error, and its own forward refuses it.
/// 42 of its projections have such answers.
#[test]
fn an_inverse_gives_a_latitude_or_refuses() {
    let two = "+lat_1=40 +lat_2=50";
    let with = [
        ("aitoff", ""),
        ("bonne", "+lat_1=45"),
        ("cass", "+lat_0=10"),
        ("ccon", "+lat_1=45"),
        ("cea", ""),
        ("collg", ""),
        ("col_urban", ""),
        ("comill", ""),
        ("crast", ""),
        ("eck1", ""),
        ("eck2", ""),
        ("eck3", ""),
        ("eck4", ""),
        ("eck5", ""),
        ("eck6", ""),
        ("eqc", ""),
        ("eqc", "+lat_ts=30"),
        ("eqdc", two),
        ("eqearth", ""),
        ("euler", two),
        ("fahey", ""),
        ("fouc", ""),
        ("fouc_s", "+n=0.5"),
        ("gall", ""),
        ("gn_sinu", "+m=2 +n=3"),
        ("goode", ""),
        ("hatano", ""),
        ("igh", ""),
        ("imw_p", two),
        ("kav5", ""),
        ("kav7", ""),
        ("labrd", "+lat_0=-18 +azi=18"),
        ("laea", ""),
        ("lcca", "+lat_0=45"),
        ("loxim", "+lat_1=40"),
        ("mbt_fps", ""),
        ("mbt_s", ""),
        ("mbtfpp", ""),
        ("mbtfpq", ""),
        ("mbtfps", ""),
        ("mill", ""),
        ("moll", ""),
        ("murd1", two),
        ("murd2", two),
        ("murd3", two),
        ("natearth", ""),
        ("natearth2", ""),
        ("nell", ""),
        ("nell_h", ""),
        ("ob_tran", "+o_proj=mill +o_lat_p=40 +o_lon_p=10"),
        ("patterson", ""),
        ("pconic", two),
        ("poly", ""),
        ("putp1", ""),
        ("putp2", ""),
        ("putp3", ""),
        ("putp3p", ""),
        ("putp4p", ""),
        ("putp5", ""),
        ("putp5p", ""),
        ("putp6", ""),
        ("putp6p", ""),
        ("qua_aut", ""),
        ("robin", ""),
        ("rouss", ""),
        ("sinu", ""),
        ("sterea", "+lat_0=45"),
        ("times", ""),
        ("tissot", two),
        ("tmerc", ""),
        ("tobmerc", ""),
        ("urmfps", "+n=0.5"),
        ("vandg", ""),
        ("vitk1", two),
        ("wag1", ""),
        ("wag2", ""),
        ("wag3", ""),
        ("wag4", ""),
        ("wag5", ""),
        ("wag6", ""),
        ("weren", ""),
        ("wink1", "+lat_ts=30"),
        ("wink2", "+lat_1=30"),
        ("wintri", ""),
    ];
    for (name, keys) in with {
        for figure in ["+R=1", "+a=1 +rf=298.25"] {
            let Ok(step) = Operation::create(&format!("+proj={name} {keys} {figure}")) else {
                continue;
            };
            let mut answers = 0;
            for column in -12..=12 {
                for row in -60..=60 {
                    let point = Xyzt::xy(0.25 * f64::from(column), 0.1 * f64::from(row) + 0.003);
                    if let Ok(back) = step.inverse(point) {
                        answers += 1;
                        assert!(
                            back.y.is_nan() || back.y.abs() <= FRAC_PI_2,
                            "{name} {figure} {point:?}: {back:?}"
                        );
                    }
                }
            }
            assert!(answers > 0, "{name} {figure}");
        }
    }
}

/// Six millimetres beyond the pole is the pole: a height of a map rounded to the centimetre.
#[test]
fn the_edge_of_the_map_is_the_pole() {
    let step = Operation::create("+proj=eqc +ellps=sphere +a=6378137 +b=6378137").expect("eqc");
    let pole = step.inverse(Xyzt::xy(0.0, 10_018_754.18)).err();
    assert!(pole.is_some(), "8.6 mm beyond");
    let pole = step
        .inverse(Xyzt::xy(0.0, 10_018_754.175))
        .expect("3.6 mm beyond");
    assert_eq!(pole.y, FRAC_PI_2);
}

/// `HUGE_VAL` is a missing height: units and axes pass it on, as `skip_fwd_prepare` lets them.
#[test]
fn a_missing_height_passes_through_units_and_axes() {
    for definition in [
        "+proj=unitconvert +xy_in=deg +xy_out=rad",
        "+proj=axisswap +order=2,1",
        "+proj=pipeline +step +proj=unitconvert +xy_in=deg +xy_out=rad +step +proj=axisswap +order=2,1",
    ] {
        let step = Operation::create(definition).expect("an operation");
        let missing = Xyzt {
            z: f64::INFINITY,
            ..Xyzt::xy(2.0, 49.0)
        };
        for got in [step.forward(missing), step.inverse(missing)] {
            assert_eq!(got.expect("a point").z, f64::INFINITY, "{definition}");
        }
        assert!(step.forward(Xyzt::xy(f64::INFINITY, 1.0)).is_err());
        assert!(step.forward(Xyzt::xy(1.0, f64::INFINITY)).is_err());
    }
}

/// The meridian opposite `+lon_0` is -180 or 180 degrees away. PROJ takes the slope of one name on the way out and of the other on the
/// way back: 194 m lost for a slope of one arc second.
#[test]
fn vertoffset_keeps_the_height_opposite_its_origin() {
    for (definition, longitudes) in [
        (
            "+proj=vertoffset +ellps=GRS80 +slope_lon=1 +lon_wrap=180",
            [-180.0_f64, 180.0],
        ),
        (
            "+proj=vertoffset +ellps=GRS80 +slope_lon=1 +lon_wrap=0",
            [-180.0, 180.0],
        ),
        (
            "+proj=vertoffset +ellps=GRS80 +lon_0=8 +slope_lon=1 +lon_wrap=180",
            [-172.0, 188.0],
        ),
        (
            "+proj=vertoffset +ellps=GRS80 +lon_0=8 +slope_lon=1 +lon_wrap=-90",
            [-172.0, 188.0],
        ),
        (
            "+proj=vertoffset +ellps=GRS80 +lon_0=8 +slope_lon=1 +over +lon_wrap=180",
            [-172.0, 188.0],
        ),
    ] {
        let step = Operation::create(definition).expect("vertoffset");
        let mut heights = Vec::new();
        for longitude in longitudes {
            for off in [0.0, 1e-9, -1e-9] {
                let point = Xyzt {
                    z: 100.0,
                    ..Xyzt::xy((longitude + off).to_radians(), 0.3)
                };
                let there = step.forward(point).expect("there");
                let back = step.inverse(there).expect("back");
                assert!(
                    (back.z - 100.0).abs() < 1e-6,
                    "{definition} {longitude} {off}: {back:?}"
                );
                if off == 0.0 {
                    heights.push(there.z);
                }
            }
        }
        assert!(
            (heights[0] - heights[1]).abs() < 1e-6,
            "{definition}: {heights:?}"
        );
    }
}

/// `kav7` and `wag6` above their last parallel: there is no longitude to give.
#[test]
fn a_northing_above_the_map_of_kavrayskiy_is_refused() {
    for name in ["kav7", "wag6"] {
        let step = Operation::create(&format!("+proj={name} +R=1")).expect("a projection");
        for y in [3.0, -3.0] {
            assert!(step.inverse(Xyzt::xy(0.5, y)).is_err(), "{name} {y}");
        }
    }
}

/// The inverse of `tmerc +approx` has the whole term of degree 6 in latitude: checked with the exact algorithm, six degrees from the central
/// meridian, where the missing part was 7.7e-11 rad.
#[test]
fn the_approximate_tmerc_comes_back_to_the_latitude() {
    let exact = Operation::create("+proj=tmerc +algo=poder_engsager +ellps=WGS84").expect("exact");
    let approximate = Operation::create("+proj=tmerc +approx +ellps=WGS84").expect("approximate");
    for latitude in [-70.0_f64, -52.0, -40.0, 40.0, 52.0, 70.0] {
        let place = Xyzt::xy(6.0_f64.to_radians(), latitude.to_radians());
        let drawn = exact.forward(place).expect("there");
        let back = approximate.inverse(drawn).expect("back");
        let gap = (back.y - place.y).abs();
        assert!(gap < 1.2e-11, "{latitude}: {gap:e}");
    }
}

/// `ortho` on an ellipsoid, oblique: the inverse is a formula, and answers for every place drawn, up to the limb.
#[test]
fn ortho_on_an_ellipsoid_comes_back_up_to_the_limb() {
    for origin in [-60.0_f64, 1e-6, 37.0, 89.0] {
        let step =
            Operation::create(&format!("+proj=ortho +ellps=WGS84 +lat_0={origin}")).expect("ortho");
        let (sin0, cos0) = origin.to_radians().sin_cos();
        for azimuth in 0..36 {
            for height in [89.0_f64, 45.0, 1.0, 0.01] {
                let (cosc, sinc) = height.to_radians().sin_cos();
                let (sina, cosa) = (f64::from(azimuth) * 10.0 + 3.0).to_radians().sin_cos();
                let latitude = (sin0 * cosc + cos0 * sinc * cosa).asin();
                let longitude = (sinc * sina).atan2(cosc * cos0 - sinc * sin0 * cosa);
                let drawn = step.forward(Xyzt::xy(longitude, latitude)).expect("there");
                let back = step.inverse(drawn).expect("back");
                let gap = (back.y - latitude).hypot((back.x - longitude).sin() * latitude.cos());
                assert!(
                    gap * height.to_radians().sin() < 2e-15,
                    "{origin} {azimuth} {height}: {gap:e}"
                );
            }
        }
    }
}

/// `nsper +ellipsoidal` seen from a million kilometres: the search of the inverse gave up on places well in view.
#[test]
fn a_place_seen_from_far_away_comes_back() {
    let step =
        Operation::create("+proj=nsper +ellipsoidal +lat_0=48 +h=1e9 +ellps=WGS84").expect("nsper");
    for longitude in [-60.0_f64, -20.0, 0.0, 7.0, 45.0, 60.0] {
        for latitude in [0.0_f64, 30.0, 47.0, 70.0] {
            let place = Xyzt {
                z: 9000.0,
                ..Xyzt::xy(longitude.to_radians(), latitude.to_radians())
            };
            let back = step
                .inverse(step.forward(place).expect("there"))
                .expect("back");
            assert!(
                (back.x - place.x).abs() < 1e-9 && (back.y - place.y).abs() < 1e-9,
                "{longitude} {latitude}: {back:?}"
            );
        }
    }
}
