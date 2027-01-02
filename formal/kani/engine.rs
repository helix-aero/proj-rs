use super::*;
use crate::kani_support::never_panics;

const HALF_TURN: f64 = PI + 1e-12;
const TURNS: f64 = 4.0 * PI;

impl kani::Arbitrary for Coord {
    fn any() -> Self {
        Self {
            x: kani::any(),
            y: kani::any(),
            z: kani::any(),
            t: kani::any(),
        }
    }
}

impl kani::Arbitrary for Frame {
    fn any() -> Self {
        Self {
            earth: kani::any(),
            factor_es: kani::any(),
            factor_one_es: kani::any(),
            lam0: kani::any(),
            phi0: kani::any(),
            x0: kani::any(),
            y0: kani::any(),
            z0: kani::any(),
            k0: kani::any(),
            to_meter: kani::any(),
            fr_meter: kani::any(),
            vto_meter: kani::any(),
            vfr_meter: kani::any(),
            over: kani::any(),
            geoc: kani::any(),
            from_greenwich: kani::any(),
            lon_wrap: kani::any(),
            prepare: if kani::any() {
                Prepare::Run
            } else {
                Prepare::Skip
            },
        }
    }
}

impl PipelineStack {
    pub(crate) fn default_for_proof() -> Self {
        Self::new()
    }
}

fn number_within(limit: f64) -> f64 {
    kani::any_where(|value: &f64| value.abs() <= limit)
}

fn turned(lon: f64) -> f64 {
    assert!(lon.abs() <= 100.0);
    number_within(HALF_TURN)
}

fn placed_frame() -> Frame {
    Frame {
        lam0: number_within(TURNS),
        from_greenwich: number_within(TURNS),
        geoc: false,
        prepare: Prepare::Run,
        ..kani::any()
    }
}

struct AnyKernel;

impl Kernel for AnyKernel {
    fn forward(&self, _: f64, _: f64) -> Result<(f64, f64), TransformError> {
        if kani::any() {
            Ok(kani::any())
        } else {
            Err(TransformError::OutsideDomain)
        }
    }

    fn inverse(&self, x: f64, y: f64) -> Result<(f64, f64), TransformError> {
        Kernel::forward(self, x, y)
    }
}

struct AnyStep;

impl Step for AnyStep {
    fn forward(&self, _: Coord) -> Result<Coord, TransformError> {
        if kani::any() {
            Ok(kani::any())
        } else {
            Err(TransformError::NoInverse)
        }
    }

    fn inverse(&self, coord: Coord) -> Result<Coord, TransformError> {
        self.forward(coord)
    }

    fn input_kind(&self) -> IoKind {
        IoKind::Any
    }

    fn output_kind(&self) -> IoKind {
        IoKind::Any
    }

    fn distance_ellipsoid(&self) -> (f64, f64) {
        (1.0, 0.0)
    }
}

fn any_operation() -> Operation {
    Operation {
        step: std::sync::Arc::new(AnyStep),
        name: std::sync::Arc::from("any"),
        context: std::sync::Arc::new(Context::for_proof()),
        parameters: std::sync::Arc::from([]),
        reads_height: kani::any(),
    }
}

fn is_no_place(operation: &Operation, point: Coord) -> bool {
    point.x.is_infinite()
        || point.y.is_infinite()
        || (operation.reads_height && point.z.is_infinite())
}

fn any_projected() -> Result<Projected, ProjectionError> {
    if kani::any() {
        Ok(Projected {
            east: kani::any(),
            north: kani::any(),
        })
    } else {
        Err(ProjectionError::OutsideDomain)
    }
}

fn any_geographic() -> Result<Geographic, ProjectionError> {
    if kani::any() {
        Ok(Geographic {
            lon_deg: kani::any(),
            lat_deg: kani::any(),
        })
    } else {
        Err(ProjectionError::OutsideDomain)
    }
}

fn same(left: f64, right: f64) -> bool {
    left == right || left.is_nan() && right.is_nan()
}

fn assert_nan_is_kept(point: Coord, answer: Result<Coord, TransformError>) {
    if point.x.is_nan() || point.y.is_nan() {
        let answer = answer.unwrap();
        assert!(answer.x.is_nan() && answer.y.is_nan());
        assert!(same(answer.z, point.z) && same(answer.t, point.t));
    }
}

fn assert_infinity_is_refused(point: Coord, answer: Result<Coord, TransformError>) {
    let infinite = point.x.is_infinite() || point.y.is_infinite() || point.z.is_infinite();
    if infinite && !point.x.is_nan() && !point.y.is_nan() {
        assert!(answer.is_err());
    }
}

#[kani::proof]
fn latitude_gate_lets_latitudes_only_through() {
    let lat: f64 = kani::any();
    kani::assume(!lat.is_nan());
    match latitude_gate(lat) {
        Ok(gated) => {
            assert!(gated.abs() <= FRAC_PI_2);
            assert!(lat.abs() <= FRAC_PI_2 + 1.000_1e-12);
            assert!(lat.abs() > FRAC_PI_2 || gated.to_bits() == lat.to_bits());
        }
        Err(error) => {
            assert!(error == TransformError::InvalidCoord);
            assert!(lat.abs() > FRAC_PI_2 + 0.999_9e-12);
        }
    }
    kani::cover!(lat.is_infinite());
    kani::cover!(lat > FRAC_PI_2 && latitude_gate(lat).is_ok());
}

#[kani::proof]
fn prepare_forward_refuses_what_is_not_a_place() {
    let (lon, lat): (f64, f64) = (kani::any(), kani::any());
    let mut frame = placed_frame();
    frame.lam0 = 0.0;
    frame.from_greenwich = 0.0;
    let answer = prepare_forward(&frame, lon, lat);
    let refused = answer.is_err();
    assert!(refused || lon.abs() <= 10.0 && lat.abs() <= FRAC_PI_2 + 1.000_1e-12);
    assert!(!refused || !(lon.abs() <= 10.0 && lat.abs() <= FRAC_PI_2));
    kani::cover!(refused && lon.is_nan());
    kani::cover!(!refused && lon > 9.0);
}

#[kani::proof]
#[kani::stub(adjlon, turned)]
fn prepare_forward_gives_a_point_of_the_map() {
    let (lon, lat): (f64, f64) = (kani::any(), kani::any());
    let mut frame = placed_frame();
    frame.over = false;
    if let Ok((lam, phi)) = prepare_forward(&frame, lon, lat) {
        assert!(lam.abs() <= HALF_TURN && phi.abs() <= FRAC_PI_2);
    }
    kani::cover!(prepare_forward(&frame, lon, lat).is_ok());
}

#[kani::proof]
fn prepare_forward_skipped_keeps_the_bits_of_numbers() {
    let (lon, lat): (f64, f64) = (kani::any(), kani::any());
    let mut frame: Frame = kani::any();
    frame.prepare = Prepare::Skip;
    match prepare_forward(&frame, lon, lat) {
        Ok((lam, phi)) => {
            assert!(lon.is_finite() && lat.is_finite());
            assert!(lam.to_bits() == lon.to_bits() && phi.to_bits() == lat.to_bits());
        }
        Err(_) => assert!(!lon.is_finite() || !lat.is_finite()),
    }
}

#[kani::proof]
fn wrap_longitude_keeps_what_it_does_not_wrap() {
    let lam: f64 = kani::any();
    assert!(wrap_longitude(None, lam).to_bits() == lam.to_bits());
    let center = number_within(20.0 * PI);
    if !lam.is_finite() {
        assert!(same(wrap_longitude(Some(center), lam), lam));
    }
}

#[kani::proof]
#[kani::stub(adjlon, turned)]
fn wrap_longitude_lands_around_its_center() {
    let center = number_within(20.0 * PI);
    let lam = number_within(20.0);
    let wrapped = wrap_longitude(Some(center), lam);
    assert!((wrapped - center).abs() <= PI + 1e-11);
}

#[kani::proof]
#[kani::solver(cadical)]
fn lon_wrap_180_twice_is_lon_wrap_180_once() {
    let once = PI + number_within(PI + 1.0e-13);
    assert!(wrap_longitude(Some(PI), once) == once);
}

#[kani::proof]
fn finish_angular_lands_within_a_turn() {
    let mut frame = placed_frame();
    frame.over = false;
    let (lam, phi) = (number_within(TURNS), kani::any());
    let (lon, lat) = finish_angular(&frame, lam, phi);
    assert!(lon.abs() <= HALF_TURN);
    assert!(same(lat, phi));
}

#[kani::proof]
#[kani::stub(f64::tan, crate::kani_support::tangent)]
#[kani::stub(f64::atan, crate::kani_support::arc_tangent)]
fn geocentric_latitudes_are_latitudes() {
    let phi: f64 = kani::any();
    let one_es = kani::any_where(|one_es: &f64| *one_es > 0.0 && *one_es <= 1.0);
    for answer in [
        geographic_to_geocentric(phi, one_es),
        geocentric_to_geographic(phi, one_es),
    ] {
        assert!(answer.is_nan() == phi.is_nan());
        assert!(!(phi.abs() <= FRAC_PI_2) || answer.abs() <= FRAC_PI_2);
    }
    kani::cover!(phi.is_infinite());
}

never_panics! {
    frame_never_panics_every_f64 => {
        let frame: Frame = kani::any();
        let _ = prepare_forward(&frame, kani::any(), kani::any());
        let _ = finish_angular(&frame, kani::any(), kani::any());
        let _ = wrap_longitude(kani::any(), kani::any());
    };
    classic_keeps_nan_and_refuses_infinity_every_f64 => {
        let step = Classic::new(kani::any(), AnyKernel);
        let point = kani::any();
        assert_nan_is_kept(point, step.forward(point));
        assert_nan_is_kept(point, step.inverse(point));
        assert_infinity_is_refused(point, step.forward(point));
        assert_infinity_is_refused(point, step.inverse(point));
        kani::cover!(point.x.is_nan());
        kani::cover!(step.forward(point).is_ok_and(|answer| answer.x == 1.0));
    };
    native_projection_keeps_nan_and_refuses_infinity_every_f64 => {
        let step = NativeProjected::new(
            &kani::any(),
            |_, _| any_projected(),
            |_| any_geographic(),
        );
        let point = kani::any();
        assert_nan_is_kept(point, step.forward(point));
        assert_infinity_is_refused(point, step.forward(point));
        if point.x.is_infinite() || point.y.is_infinite() || point.z.is_infinite() {
            assert!(step.inverse(point).is_err());
        }
        kani::cover!(point.y.is_nan());
    };
    longlat_makes_no_number_of_nan_every_f64 => {
        let step = LongLat { frame: kani::any() };
        let point: Coord = kani::any();
        if !point.x.is_finite() || !point.y.is_finite() {
            assert!(step.forward(point).is_err());
        }
        let back = step.inverse(point).unwrap();
        assert!(!point.x.is_nan() || back.x.is_nan());
        assert!(step.frame.geoc || same(back.y, point.y));
    };
    geocent_makes_no_number_of_nan_every_f64 => {
        let step = GeocentIdentity { frame: kani::any() };
        let point: Coord = kani::any();
        if !point.x.is_finite() || !point.y.is_finite() {
            assert!(step.forward(point).is_err());
        }
        let back = step.inverse(point).unwrap();
        assert!(!point.x.is_nan() || back.x.is_nan());
    };
    cart_refuses_what_is_not_a_place_every_f64 => {
        let step = CartStep { frame: kani::any() };
        let point: Coord = kani::any();
        if !point.x.is_finite() || !point.y.is_finite() {
            assert!(step.forward(point).is_err());
        }
        let _ = step.forward(point);
        let _ = step.inverse(point);
    };
    any_operation_refuses_infinity_every_f64 => {
        let operation = any_operation();
        let point = kani::any();
        if is_no_place(&operation, point) {
            assert!(operation.forward(point) == Err(TransformError::OutsideDomain));
            assert!(operation.inverse(point) == Err(TransformError::OutsideDomain));
        }
        kani::cover!(point.z.is_infinite() && operation.forward(point).is_ok());
    };
    any_operation_refuses_infinity_in_a_batch_every_f64 => {
        let operation = any_operation();
        let points: [Coord; 2] = [kani::any(), kani::any()];
        for inverse in [false, true] {
            let mut coords = points;
            let mut failed = [None, kani::any::<bool>().then_some(TransformError::NonFinite)];
            let before = failed.clone();
            if inverse {
                operation.inverse_batch(&mut coords, &mut failed);
            } else {
                operation.forward_batch(&mut coords, &mut failed);
            }
            for index in 0..2 {
                if before[index].is_some() {
                    assert!(failed[index] == before[index]);
                } else if is_no_place(&operation, points[index]) {
                    assert!(failed[index] == Some(TransformError::OutsideDomain));
                }
            }
        }
    };
    distances_never_panic_every_f64 => {
        let (left, right): (Coord, Coord) = (kani::any(), kani::any());
        let _ = lpz_dist(kani::any(), kani::any(), left, right);
        let _ = xyz_dist(left, right);
    };
}

#[kani::proof]
fn pipeline_stack_gives_back_the_last_value() {
    let mut stack = PipelineStack::new();
    let (first, second): (f64, f64) = (kani::any(), kani::any());
    assert!(stack.pop_axis(2).is_none());
    stack.push_axis(2, first);
    stack.push_axis(2, second);
    assert!(stack.pop_axis(1).is_none());
    assert!(stack.pop_axis(2).unwrap().to_bits() == second.to_bits());
    assert!(stack.pop_axis(2).unwrap().to_bits() == first.to_bits());
    assert!(stack.pop_axis(2).is_none());
}

crate::kani_support::kernels_never_panic! {
    #[kani::stub(adjlon, crate::kani_support::any_of_one)]
    sphere_tmerc_never_panics_every_f64 => {
        let sphere = SphereTmerc {
            a: kani::any(),
            k0: kani::any(),
            lam0: kani::any(),
            phi0: kani::any(),
            x0: kani::any(),
            y0: kani::any(),
        };
        let _ = sphere_tmerc_forward(&sphere, kani::any(), kani::any());
        let _ = sphere_tmerc_inverse(
            &sphere,
            Projected {
                east: kani::any(),
                north: kani::any(),
            },
        );
    };
}

fn not_a_place(x: f64, y: f64) -> bool {
    !x.is_finite() || !y.is_finite()
}

#[kani::proof]
#[kani::stub(f64::tan, crate::kani_support::tangent)]
#[kani::stub(f64::atan, crate::kani_support::arc_tangent)]
fn angles_make_no_number_of_infinity_every_f64() {
    let point: Coord = kani::any();
    kani::assume(not_a_place(point.x, point.y));
    let back = LongLat { frame: kani::any() }.inverse(point).unwrap();
    assert!(not_a_place(back.x, back.y));
    let back = GeocentIdentity { frame: kani::any() }
        .inverse(point)
        .unwrap();
    assert!(not_a_place(back.x, back.y));
}

#[kani::proof]
#[kani::solver(cadical)]
#[kani::stub(f64::asin, crate::kani_support::arc_sine)]
#[kani::stub(f64::tan, crate::kani_support::tangent)]
#[kani::stub(f64::atan, crate::kani_support::arc_tangent)]
#[kani::stub(f64::atan2, crate::kani_support::arc_tangent_of_two)]
fn cart_inverse_makes_no_place_of_infinity_every_f64() {
    let (x, y, z): (f64, f64, f64) = (kani::any(), kani::any(), kani::any());
    kani::assume(not_a_place(x, y) || !z.is_finite());
    let (lam, phi, height) = cartesian_to_geodetic(Ellipsoid::grs80(), x, y, z);
    assert!(not_a_place(lam, phi) || !height.is_finite());
}
