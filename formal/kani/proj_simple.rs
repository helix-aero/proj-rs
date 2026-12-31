use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};

impl kani::Arbitrary for Tcea {
    fn any() -> Self {
        Self {
            k0: kani::any(),
            phi0: kani::any(),
        }
    }
}

impl kani::Arbitrary for FoucS {
    fn any() -> Self {
        Self {
            n: kani::any(),
            n1: kani::any(),
        }
    }
}

impl kani::Arbitrary for EckFamily {
    fn any() -> Self {
        Self {
            cx: kani::any(),
            cy: kani::any(),
            a: kani::any(),
            b: kani::any(),
        }
    }
}

impl kani::Arbitrary for Wag3 {
    fn any() -> Self {
        Self { cx: kani::any() }
    }
}

impl kani::Arbitrary for Wink1 {
    fn any() -> Self {
        Self {
            cosphi1: kani::any(),
        }
    }
}

impl kani::Arbitrary for Eck4 {
    fn any() -> Self {
        Self { over: kani::any() }
    }
}

kernels_never_panic! {
    #[kani::unwind(101)]
    simple_a_forward_never_panics_every_f64 => {
        any_forward(&Mill);
        any_forward(&Gall);
        any_forward(&Eck1);
        any_forward(&Eck2);
        any_forward(&Eck5);
        any_forward(&Cc);
    };
    #[kani::unwind(101)]
    simple_a_inverse_never_panics_every_f64 => {
        any_inverse(&Mill);
        any_inverse(&Gall);
        any_inverse(&Eck1);
        any_inverse(&Eck2);
        any_inverse(&Eck5);
        any_inverse(&Cc);
    };
    #[kani::unwind(101)]
    simple_b_forward_never_panics_every_f64 => {
        any_forward(&Tcc);
        any_forward(&kani::any::<Tcea>());
        any_forward(&Collg);
        any_forward(&Crast);
        any_forward(&Fahey);
        any_forward(&kani::any::<FoucS>());
    };
    #[kani::unwind(101)]
    simple_b_inverse_never_panics_every_f64 => {
        any_inverse(&Tcc);
        any_inverse(&kani::any::<Tcea>());
        any_inverse(&Collg);
        any_inverse(&Crast);
        any_inverse(&Fahey);
        any_inverse(&kani::any::<FoucS>());
    };
    #[kani::unwind(101)]
    simple_c_forward_never_panics_every_f64 => {
        any_forward(&kani::any::<EckFamily>());
        any_forward(&kani::any::<Wag3>());
        any_forward(&kani::any::<Wink1>());
        any_forward(&Wag2);
        any_forward(&kani::any::<Eck4>());
        any_forward(&Comill);
    };
    #[kani::unwind(101)]
    simple_c_inverse_never_panics_every_f64 => {
        any_inverse(&kani::any::<EckFamily>());
        any_inverse(&kani::any::<Wag3>());
        any_inverse(&kani::any::<Wink1>());
        any_inverse(&Wag2);
        any_inverse(&kani::any::<Eck4>());
        any_inverse(&Comill);
    };
}
