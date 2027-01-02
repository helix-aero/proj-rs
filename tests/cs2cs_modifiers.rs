//! What `cct` of PROJ 9.9.1 gives for the parameters that `create.cpp`, `fwd.cpp` and `inv.cpp` handle
//! around the kernel of any operation: `+inv`, the datum shift, the axis order, the origin and the
//! units. Every number is an output of `cct -d 9` for the point `2.5 45 1 2010`; `None` is a point or a
//! direction that it refuses.

use proj_rs::{Direction, Operation, Xyzt};

mod common;

type Row = [f64; 3];

/// The reference comes from x86-64 Linux. The `sin`, `cos` and `acos` of the other C libraries differ in
/// the last bit, which these definitions carry to the ninth decimal.
const TOLERANCE: f64 = if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
    2e-9
} else {
    1e-8
};

fn run(operation: &Operation, way: Direction) -> Option<Row> {
    let inverse = way == Direction::Inverse;
    let angle = |yes: bool, value: f64, turn: fn(f64) -> f64| if yes { turn(value) } else { value };
    let input = operation.angular_input(inverse);
    let point = Xyzt {
        x: angle(input, 2.5, f64::to_radians),
        y: angle(input, 45.0, f64::to_radians),
        z: 1.0,
        t: 2010.0,
    };
    let out = if inverse {
        operation.inverse(point)
    } else {
        operation.forward(point)
    }
    .ok()?;
    let output = operation.angular_output(inverse);
    Some([
        angle(output, out.x, f64::to_degrees),
        angle(output, out.y, f64::to_degrees),
        out.z,
    ])
}

fn check(definition: &str, forward: Option<Row>, inverse: Option<Row>) {
    common::use_fixture_search_path();
    let operation = Operation::create(definition).expect(definition);
    for (way, want) in [(Direction::Forward, forward), (Direction::Inverse, inverse)] {
        let got = run(&operation, way);
        let same = match (got, want) {
            (Some(got), Some(want)) => got
                .iter()
                .zip(&want)
                .all(|(got, want)| (got - want).abs() <= TOLERANCE.max(want.abs() * 4e-15)),
            (got, want) => got.is_none() && want.is_none(),
        };
        assert!(same, "{definition}, {way:?}: {got:?}, PROJ {want:?}");
    }
}

#[test]
fn a_single_operation_with_inv_runs_backwards() {
    check(
        "+proj=merc +inv",
        Some([2.2458e-05, 0.000406966, 1.0]),
        Some([278298.726983184, 5591295.918405316, 1.0]),
    );
    check(
        "+proj=utm +zone=31 +inv",
        Some([-1.488721487, 0.000405872, 1.0]),
        Some([460592.350982755, 4983071.987472713, 1.0]),
    );
    check(
        "+proj=ups +inv",
        Some([-45.000608775, 64.916701125, 1.0]),
        Some([2229412.406248085, -3254407.966607601, 1.0]),
    );
    check(
        "+proj=helmert +x=1 +inv",
        Some([1.5, 45.0, 1.0]),
        Some([3.5, 45.0, 1.0]),
    );
    check(
        "+proj=cart +inv",
        Some([86.82016988, 90.0, -6356751.314140356]),
        Some([4513291.839819306, 197054.577347804, 4487349.115861581]),
    );
    check(
        "+proj=robin +inv +x_0=500",
        Some([-0.00526584, 0.00042075, 1.0]),
        Some([212175.386831946, 4805073.646653474, 1.0]),
    );
}

#[test]
fn a_datum_shift_goes_around_any_operation() {
    check(
        "+proj=cart +ellps=clrk66 +towgs84=100,0,0",
        Some([4513191.839782219, 197054.577346185, 4487349.1159727]),
        Some([0.0, 90.0, -6356751.314245179]),
    );
    check(
        "+proj=cart +towgs84=0,0,0 +ellps=bessel",
        Some([4513291.839782218, 197054.577346185, 4487349.115972706]),
        Some([86.82016988, 90.0, -6356751.314245179]),
    );
    check(
        "+proj=molodensky +dx=1 +dy=2 +dz=3 +da=1 +df=0.0001 +towgs84=1,2,3",
        Some([2.5, 45.005739264, 318.372477585]),
        Some([2.499999999, 44.994260742, -316.372749561]),
    );
    check(
        "+proj=geoc +towgs84=100,0,0",
        Some([2.500055323, 44.808212449, -69.642931527]),
        Some([2.499944493, 45.191785441, 71.406072545]),
    );
    check(
        "+proj=cart +nadgrids=ntf_r93.gsb",
        Some([4513287.229552976, 197107.192625396, 4487351.426384438]),
        None,
    );
    check(
        "+proj=cart +geoidgrids=egm96_15.gtx",
        Some([4513255.54883449, 197052.992849188, 4487312.790302881]),
        None,
    );
    check(
        "+proj=hgridshift +grids=ntf_r93.gsb +nadgrids=ntf_r93.gsb",
        Some([2.5, 45.0, 1.0]),
        Some([2.5, 45.0, 1.0]),
    );
    check(
        "+proj=vgridshift +grids=egm96_15.gtx +geoidgrids=egm96_15.gtx",
        Some([2.5, 45.0, -101.744195547]),
        Some([2.5, 45.0, 103.744195547]),
    );
    check(
        "+proj=helmert +towgs84=100,0,0",
        Some([2.5, 45.0, 1.0]),
        Some([-97.5, 45.0, 1.0]),
    );
    check(
        "+proj=helmert +x=5 +towgs84=100,0,0 +nadgrids=@none",
        Some([2.5, 45.0, 1.0]),
        Some([2.5, 45.0, 1.0]),
    );
    check(
        "+proj=topocentric +X_0=4e6 +Y_0=1e5 +Z_0=4e6 +towgs84=100,0,0",
        Some([47.422682727, 21453.43716699, -5657764.820078427]),
        Some([3999968.716920156, 100001.718704132, 4000032.413962602]),
    );
    check(
        "+proj=merc +geoc +towgs84=100,200,300",
        Some([278021.850234992, 5621348.159670657, -288.392495463]),
        Some([0.00181906, 0.003099138, 101.012447675]),
    );
    check(
        "+proj=affine +towgs84=100,0,0",
        Some([2.5, 45.0, 1.0]),
        Some([2.5, 45.0, 1.0]),
    );
}

#[test]
fn an_axis_order_goes_around_any_operation() {
    check(
        "+proj=noop +axis=neu",
        Some([45.0, 2.5, 1.0]),
        Some([45.0, 2.5, 1.0]),
    );
    check(
        "+proj=cart +axis=neu",
        Some([197054.577347804, 4513291.839819306, 4487349.115861581]),
        Some([3.17983012, 90.0, -6356751.314140356]),
    );
    check(
        "+proj=unitconvert +xy_in=deg +xy_out=rad +axis=neu",
        Some([45.0, 2.5, 1.0]),
        Some([2.5, 45.0, 1.0]),
    );
    check(
        "+proj=molodensky +dx=1 +dy=2 +dz=3 +da=1 +df=0.0001 +axis=wsu",
        Some([-2.500024788, -45.005751437, 321.262002488]),
        Some([-2.500025895, -44.994285629, -314.895987543]),
    );
    check(
        "+proj=set +v_3=9 +axis=end",
        Some([2.5, 45.0, -9.0]),
        Some([2.5, 45.0, 9.0]),
    );
}

#[test]
fn a_grid_shift_has_an_origin_and_units() {
    check(
        "+proj=hgridshift +grids=ntf_r93.gsb +lon_0=3",
        Some([-0.500795742, 44.999946352, 1.0]),
        Some([5.500669226, 45.000029403, 1.0]),
    );
    check(
        "+proj=hgridshift +grids=ntf_r93.gsb +pm=paris",
        Some([0.162001491, 44.999947311, 1.0]),
        Some([4.837898392, 45.000029403, 1.0]),
    );
    check(
        "+proj=hgridshift +grids=ntf_r93.gsb +geoc",
        Some([2.499327275, 45.192391218, 1.0]),
        Some([2.500669226, 44.807606185, 1.0]),
    );
    check(
        "+proj=vgridshift +grids=egm96_15.gtx +vto_meter=3",
        Some([2.5, 45.0, -16.790699258]),
        Some([2.5, 45.0, 54.372097773]),
    );
    check(
        "+proj=vgridshift +grids=egm96_15.gtx +z_0=7",
        Some([2.5, 45.0, -43.372097773]),
        Some([2.5, 45.0, 45.372097773]),
    );
    check(
        "+proj=hgridshift +grids=ntf_r93.gsb +lon_wrap=180",
        Some([2.499330749, 44.999970594, 1.0]),
        Some([2.500669226, 45.000029403, 1.0]),
    );
    check(
        "+proj=topocentric +lon_0=5 +lat_0=45 +to_meter=2",
        Some([22.305436029, 10690.414248802, -3183724.196519203]),
        Some([4500337.657304878, 393733.546152179, 4487413.462578668]),
    );
    check(
        "+proj=s2 +geoc",
        Some([0.531738382, 1.000357193, 1.0]),
        Some([82.874983651, 89.828892961, 1.0]),
    );
    check(
        "+proj=boggs +pm=0.5r",
        Some([-2087629.587473859, 5167669.759442677, 1.0]),
        None,
    );
}

#[test]
fn an_oblique_projection_calls_the_bare_kernel() {
    check(
        "+proj=ob_tran +o_proj=longlat +o_lon_p=10 +o_lat_p=40",
        Some([0.205497858, -0.08674895, 1.0]),
        Some([156.571474508, 15.740025402, 1.0]),
    );
    check(
        "+proj=ob_tran +o_proj=latlong +o_lon_p=10 +o_lat_p=40 +lon_0=3 +axis=neu",
        Some([-0.087245759, 0.168338734, 1.0]),
        Some([-140.242945681, -1.345916316, 1.0]),
    );
    check(
        "+proj=ob_tran +o_proj=merc +o_lon_p=10 +o_lat_p=40 +axis=neu",
        Some([-550292.562210297, 1310693.489542587, 1.0]),
        Some([-15.339218416, 48.973642689, 1.0]),
    );
    check(
        "+proj=ob_tran +o_proj=merc +o_lon_p=10 +o_lat_p=40 +towgs84=100,200,300",
        Some([1310502.297446001, -550434.173969745, -287.939644489]),
        Some([-15.336910778, 48.975417042, 255.901278208]),
    );
    check(
        "+proj=ob_tran +o_proj=merc +o_lon_p=10 +o_lat_p=40 +geoc",
        Some([1309972.532441771, -528949.249743221, 1.0]),
        Some([-15.339906639, 48.783278302, 1.0]),
    );
    check(
        "+proj=ob_tran +o_proj=merc +o_lon_p=10 +o_lat_p=40 +z_0=7 +vto_meter=2",
        Some([1310693.489542587, -550292.562210297, 4.0]),
        Some([-15.339906639, 48.973941703, -5.0]),
    );
    check(
        "+proj=ob_tran +o_proj=utm +zone=31 +o_lon_p=10 +o_lat_p=40",
        Some([1314481.060868903, -561215.159872695, 1.0]),
        Some([-15.339906676, 48.973941864, 1.0]),
    );
    check(
        "+proj=ob_tran +o_proj=ups +o_lon_p=10 +o_lat_p=40",
        Some([2811067.589449915, -13486203.210688328, 1.0]),
        Some([179.999879174, 39.999604749, 1.0]),
    );
    check(
        "+proj=ob_tran +o_proj=nzmg +o_lon_p=10 +o_lat_p=40",
        Some([520700.154776371, 5413868.557477115, 1.0]),
        Some([-7.614477339, 8.491239333, 1.0]),
    );
    check(
        "+proj=ob_tran +o_proj=lcc +lat_1=45 +o_lon_p=10 +o_lat_p=40",
        Some([1827629.23161066, -6100055.770584861, 1.0]),
        Some([-127.456044907, 81.101875172, 1.0]),
    );
    check("+proj=ob_tran +o_proj=tpeqd +lat_1=30 +lon_1=5 +lat_2=50 +lon_2=20 +o_lon_p=10 +o_lat_p=40", Some([-3565753.944514645, -3761606.68970695, 1.0]), Some([-95.183031981, 81.501445143, 1.0]));
    check(
        "+proj=ob_tran +o_proj=s2 +o_lon_p=10 +o_lat_p=40",
        Some([4065681.825800318, 2791710.780282827, 1.0]),
        Some([-41.867439098, -0.849037671, 1.0]),
    );
    check(
        "+proj=ob_tran +o_proj=calcofi +o_lon_p=10 +o_lat_p=40",
        Some([3476453270.618467, -7544702793.446106, 1.0]),
        Some([-153.491676715, 7.769733966, 1.0]),
    );
}

#[test]
fn a_projection_replaces_the_central_meridian() {
    check(
        "+proj=ups +lon_0=3",
        Some([2229412.406248085, -3254407.966607601, 1.0]),
        Some([-45.000608775, 64.916701125, 1.0]),
    );
    check(
        "+proj=omerc +lat_0=45 +alpha=30 +lonc=3 +lon_0=20",
        Some([-39423.356634143, 121.526737695, 1.0]),
        Some([3.000031707, 45.000404925, 1.0]),
    );
    check(
        "+proj=tpeqd +lat_1=30 +lon_1=5 +lat_2=50 +lon_2=20 +lon_0=7",
        Some([157736.712062578, 879628.961996105, 1.0]),
        Some([11.383637734, 40.237437194, 1.0]),
    );
    check(
        "+proj=ocea +alpha=30 +lonc=5 +lon_0=7",
        Some([15562634.257839337, -2425380.359737891, 1.0]),
        Some([-175.000361313, -0.000182672, 1.0]),
    );
    check(
        "+proj=krovak +pm=3",
        Some([-1969195.83512105, -1328753.883928225, 1.0]),
        // PROJ answers 27.833328365 59.757923065, a few millimetres off: its inverse divides by the
        // semi-major axis of the ellipsoid as written, not by the one of Krovak.
        Some([27.833328363957, 59.757923103182, 1.0]),
    );
    check(
        "+proj=spilhaus",
        Some([-4359305.885988851, 5044413.644719036, 1.0]),
        Some([66.949666279, -49.562906662, 1.0]),
    );
    check(
        "+proj=som +asc_lon=5 +inc_angle=80 +ps_rev=0.07 +lon_0=9",
        Some([4816032.656092859, 1350407.977663967, 1.0]),
        Some([4.999613248, 0.00012055, 1.0]),
    );
    check(
        "+proj=ups +x_0=5",
        Some([2229412.406248085, -3254407.966607601, 1.0]),
        Some([-45.000608775, 64.916701125, 1.0]),
    );
}
