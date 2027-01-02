use super::*;
use crate::kani_support::kernels_never_panic;

impl kani::Arbitrary for Tmerc {
    fn any() -> Self {
        Self {
            a: kani::any(),
            ra: kani::any(),
            lam0: kani::any(),
            x0: kani::any(),
            y0: kani::any(),
            qn: kani::any(),
            zb: kani::any(),
            cgb: kani::any(),
            cbg: kani::any(),
            utg: kani::any(),
            gtu: kani::any(),
        }
    }
}

kernels_never_panic! {
    #[kani::unwind(7)]
    tmerc_forward_never_panics_every_f64 => {
        let tmerc: Tmerc = kani::any();
        let _ = tmerc.forward_rad(kani::any(), kani::any());
    };
    #[kani::unwind(7)]
    tmerc_inverse_never_panics_every_f64 => {
        let tmerc: Tmerc = kani::any();
        let _ = tmerc.inverse(Projected {
            east: kani::any(),
            north: kani::any(),
        });
    };
}

fn any_projected(_: &Tmerc, _: f64, _: f64) -> Result<Projected, ProjectionError> {
    if kani::any() {
        Ok(Projected {
            east: kani::any(),
            north: kani::any(),
        })
    } else {
        Err(ProjectionError::NonFinite)
    }
}

fn any_sum(_: &[f64; ORDER], _: f64, _: f64, _: f64, _: f64) -> (f64, f64) {
    kani::any()
}

kernels_never_panic! {
    #[kani::unwind(6)]
    #[kani::stub(Tmerc::forward, any_projected)]
    #[kani::stub(clenshaw_complex, any_sum)]
    #[kani::stub(crate::angle::adjlon, crate::kani_support::any_of_one)]
    tmerc_packets_of_four_stay_in_their_points_every_f64 => {
        let tmerc: Tmerc = kani::any();
        let (lon, lat): ([f64; 5], [f64; 5]) = kani::any();
        let (mut east, mut north) = ([0.0; 5], [0.0; 5]);
        let count: usize = kani::any_where(|count| *count <= 5);
        tmerc.forward_batch_portable(&lon[..count], &lat[..count], &mut east[..count], &mut north[..count]);
    };
}

kernels_never_panic! {
    #[kani::unwind(7)]
    tmerc_refuses_what_is_not_finite_every_f64 => {
        let tmerc: Tmerc = kani::any();
        let (x, y): (f64, f64) = (kani::any(), kani::any());
        kani::assume(!x.is_finite() || !y.is_finite());
        assert!(tmerc.forward_rad(x, y).is_err());
        assert!(tmerc.inverse(Projected { east: x, north: y }).is_err());
    };
}
