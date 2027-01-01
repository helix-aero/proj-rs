use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};

impl kani::Arbitrary for Vandg {
    fn any() -> Self {
        Self { over: kani::any() }
    }
}

impl kani::Arbitrary for Poly {
    fn any() -> Self {
        Self {
            ml0: kani::any(),
            phi0: kani::any(),
            es: kani::any(),
            one_es: kani::any(),
            meridian: kani::any(),
        }
    }
}

impl kani::Arbitrary for Vandg23 {
    fn any() -> Self {
        Self { third: kani::any() }
    }
}

impl kani::Arbitrary for Urm5 {
    fn any() -> Self {
        Self {
            m: kani::any(),
            rmn: kani::any(),
            q3: kani::any(),
            n: kani::any(),
        }
    }
}

impl kani::Arbitrary for Rpoly {
    fn any() -> Self {
        Self {
            phi0: kani::any(),
            mode: kani::any(),
            fxa: kani::any(),
            fxb: kani::any(),
        }
    }
}

kernels_never_panic! {
    #[kani::unwind(22)]
    more_a_forward_never_panics_every_f64 => {
        any_forward(&kani::any::<Vandg>());
        any_forward(&NatEarth);
        any_forward(&NatEarth2);
        any_forward(&kani::any::<Poly>());
        any_forward(&kani::any::<Vandg23>());
        any_forward(&Vandg4);
    };
    #[kani::unwind(22)]
    vandg_inverse_never_panics_every_f64 => any_inverse(&kani::any::<Vandg>());
    #[kani::unwind(22)]
    polyconic_inverse_never_panics_every_f64 => any_inverse(&kani::any::<Poly>());
    #[kani::unwind(22)]
    more_b_forward_never_panics_every_f64 => {
        any_forward(&Nicol);
        any_forward(&kani::any::<Urm5>());
        any_forward(&kani::any::<Rpoly>());
    };
    #[kani::unwind(22)]
    more_b_inverse_never_panics_every_f64 => {
        any_inverse(&Nicol);
        any_inverse(&kani::any::<Urm5>());
        any_inverse(&kani::any::<Rpoly>());
    };
}

kernels_never_panic! {
    #[kani::unwind(101)]
    natearth_inverse_never_panics_every_f64 => any_inverse(&NatEarth);
    #[kani::unwind(101)]
    natearth2_inverse_never_panics_every_f64 => any_inverse(&NatEarth2);
}
