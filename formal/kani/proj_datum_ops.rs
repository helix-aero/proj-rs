use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic, never_panics};

fn any_convention() -> Convention {
    if kani::any() {
        Convention::PositionVector
    } else {
        Convention::CoordinateFrame
    }
}

fn any_spatial(angles: AngleLaw) -> SpatialNow {
    SpatialNow {
        tx: kani::any(),
        ty: kani::any(),
        tz: kani::any(),
        ppm: kani::any(),
        rx: kani::any(),
        ry: kani::any(),
        rz: kani::any(),
        px: kani::any(),
        py: kani::any(),
        pz: kani::any(),
        angles,
        convention: any_convention(),
    }
}

fn any_planar() -> PlanarNow {
    PlanarNow {
        tx: kani::any(),
        ty: kani::any(),
        scale: kani::any(),
        theta: kani::any(),
    }
}

fn any_sense() -> Sense {
    if kani::any() {
        Sense::Forward
    } else {
        Sense::Inverse
    }
}

#[kani::proof]
fn helmert_without_a_shift_keeps_the_point() {
    let now = SpatialNow {
        tx: 0.0,
        ty: 0.0,
        tz: 0.0,
        ppm: 0.0,
        rx: 0.0,
        ry: 0.0,
        rz: 0.0,
        px: 0.0,
        py: 0.0,
        pz: 0.0,
        angles: AngleLaw::Linear,
        convention: any_convention(),
    };
    let z: f64 = kani::any();
    kani::assume(z.is_finite());
    assert!(spatial_kernel(now, 0.0, 0.0, z, any_sense()) == (0.0, 0.0, z));
}

never_panics! {
    helmert_keeps_a_nan_every_f64 => {
        let mut point = [1.0, 2.0, 3.0];
        point[kani::any_where(|axis: &usize| *axis < 3)] = f64::NAN;
        let matrix: [[f64; 3]; 3] = kani::any();
        let (x, y, z) = matvec(matrix, point[0], point[1], point[2]);
        assert!(x.is_nan() && y.is_nan() && z.is_nan());
    };
    helmert_never_panics_every_f64 => {
        let angles = if kani::any() { AngleLaw::Exact } else { AngleLaw::Linear };
        let _ = spatial_kernel(any_spatial(angles), kani::any(), kani::any(), kani::any(), any_sense());
    };
    planar_helmert_never_panics_every_f64 => {
        let (x, y): (f64, f64) = kani::any();
        let answer = planar_kernel(any_planar(), x, y, kani::any(), any_sense());
        assert!(!(x.is_nan() || y.is_nan()) || answer.0.is_nan() && answer.1.is_nan());
    };
}

kernels_never_panic! {
    molodensky_never_panics_every_f64 => {
        let step = Molodensky {
            frame: kani::any(),
            dx: kani::any(),
            dy: kani::any(),
            dz: kani::any(),
            da: kani::any(),
            df: kani::any(),
            form: if kani::any() {
                MolodenskyForm::Standard
            } else {
                MolodenskyForm::Abridged
            },
        };
        let _ = step.forward(kani::any());
        let _ = step.inverse(kani::any());
    };
    web_merc_forward_never_panics_every_f64 => any_forward(&WebMerc);
    web_merc_inverse_never_panics_every_f64 => any_inverse(&WebMerc);
}

fn any_shift(law: Law) -> EpochShift {
    EpochShift {
        frame: kani::any(),
        tx: kani::any(),
        ty: kani::any(),
        tz: kani::any(),
        dtx: kani::any(),
        dty: kani::any(),
        dtz: kani::any(),
        t_epoch: kani::any(),
        law,
        fixed: None,
    }
}

never_panics! {
    a_time_that_is_not_a_number_is_the_epoch_every_f64 => {
        let mut shift = any_shift(Law::Planar {
            scale: kani::any(),
            dscale: kani::any(),
            theta: kani::any(),
            dtheta: kani::any(),
        });
        shift.t_epoch = kani::any_where(|epoch: &f64| epoch.is_finite());
        let time: f64 = kani::any();
        if !time.is_finite() {
            assert!(shift.observed_dt(time) == 0.0);
        }
        let _ = shift.forward(kani::any());
        let _ = shift.inverse(kani::any());
    };
    a_moving_helmert_never_panics_every_f64 => {
        let law = Law::Spatial {
            angles: if kani::any() { AngleLaw::Linear } else { AngleLaw::Exact },
            convention: any_convention(),
            ppm: kani::any(),
            dppm: kani::any(),
            rx: kani::any(),
            ry: kani::any(),
            rz: kani::any(),
            drx: kani::any(),
            dry: kani::any(),
            drz: kani::any(),
            px: kani::any(),
            py: kani::any(),
            pz: kani::any(),
        };
        let shift = any_shift(law);
        let _ = shift.forward(kani::any());
        let _ = shift.inverse(kani::any());
    };
}

never_panics! {
    helmert_makes_no_number_of_infinity_every_f64 => {
        let (x, y, z): (f64, f64, f64) = (kani::any(), kani::any(), kani::any());
        kani::assume(x.is_infinite() || y.is_infinite() || z.is_infinite());
        let (x, y, z) = spatial_kernel(any_spatial(AngleLaw::Linear), x, y, z, any_sense());
        assert!(!x.is_finite() && !y.is_finite() && !z.is_finite());
    };
}
