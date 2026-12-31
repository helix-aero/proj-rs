use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};

fn any_pair(_: f64, _: f64) -> (f64, f64) {
    kani::any()
}

impl kani::Arbitrary for Igh {
    fn any() -> Self {
        Self {
            zones: kani::any(),
            dy0: kani::any(),
        }
    }
}

impl kani::Arbitrary for Zone {
    fn any() -> Self {
        Self {
            moll: kani::any(),
            lam0: kani::any(),
            x0: kani::any(),
            y0: kani::any(),
        }
    }
}

impl kani::Arbitrary for IghO {
    fn any() -> Self {
        Self {
            zones: kani::any(),
            dy0: kani::any(),
        }
    }
}

impl kani::Arbitrary for Imoll {
    fn any() -> Self {
        Self {
            zones: kani::any(),
            boundary12: kani::any(),
            boundary34: kani::any(),
            boundary45: kani::any(),
            boundary56: kani::any(),
        }
    }
}

impl kani::Arbitrary for ImollO {
    fn any() -> Self {
        Self {
            zones: kani::any(),
            boundary12: kani::any(),
            boundary23: kani::any(),
            boundary45: kani::any(),
            boundary56: kani::any(),
        }
    }
}

kernels_never_panic! {
    #[kani::stub(crate::projections::sphere2::mollweide_forward, any_pair)]
    #[kani::unwind(101)]
    interrupt_forward_never_panics_every_f64 => {
        any_forward(&kani::any::<Igh>());
        any_forward(&kani::any::<IghO>());
        any_forward(&kani::any::<Imoll>());
        any_forward(&kani::any::<ImollO>());
    };
    #[kani::unwind(101)]
    interrupt_inverse_never_panics_every_f64 => {
        any_inverse(&kani::any::<Igh>());
        any_inverse(&kani::any::<IghO>());
        any_inverse(&kani::any::<Imoll>());
        any_inverse(&kani::any::<ImollO>());
    };
}

kernels_never_panic! {
    #[kani::stub(crate::projections::sphere2::mollweide_forward, any_pair)]
    #[kani::unwind(13)]
    the_lobes_are_set_inside_their_list_every_f64 => {
        let _ = (Igh::new(), IghO::new(), Imoll::new(), ImollO::new());
    };
}
