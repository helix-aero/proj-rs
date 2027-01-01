use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};
use crate::Geographic;

#[kani::proof]
fn whole_zone_has_a_zone_on_each_side() {
    let quotient: f64 = kani::any();
    match whole_zone(quotient) {
        Ok(zone) => {
            assert!(zone.checked_add(1).is_some() && zone.checked_sub(1).is_some());
            assert!((f64::from(zone) - quotient).abs() < 1.0);
        }
        Err(_) => assert!(!(quotient.abs() < 2_147_483_647.0)),
    }
    kani::cover!(quotient.is_nan());
    kani::cover!(whole_zone(quotient) == Ok(-2_147_483_646));
}

impl kani::Arbitrary for Zoned {
    fn any() -> Self {
        Self {
            tmerc: kani::any(),
            zone_width: kani::any(),
            offset: kani::any(),
            ra: kani::any(),
            overlap: kani::any(),
        }
    }
}

fn any_projected(_: &Tmerc, _: f64, _: f64) -> Result<Projected, ProjectionError> {
    if kani::any() {
        Ok(Projected {
            east: kani::any(),
            north: kani::any(),
        })
    } else {
        Err(ProjectionError::OutsideDomain)
    }
}

fn any_geographic(_: &Tmerc, _: Projected) -> Result<Geographic, ProjectionError> {
    if kani::any() {
        Ok(Geographic {
            lon_deg: kani::any(),
            lat_deg: kani::any(),
        })
    } else {
        Err(ProjectionError::OutsideDomain)
    }
}

kernels_never_panic! {
    #[kani::stub(Tmerc::forward_rad, any_projected)]
    #[kani::stub(Tmerc::inverse, any_geographic)]
    #[kani::unwind(7)]
    tmerczoned_forward_never_panics_every_f64 => any_forward(&kani::any::<Zoned>());
    #[kani::stub(Tmerc::forward_rad, any_projected)]
    #[kani::stub(Tmerc::inverse, any_geographic)]
    #[kani::unwind(7)]
    tmerczoned_inverse_never_panics_every_f64 => any_inverse(&kani::any::<Zoned>());
}
