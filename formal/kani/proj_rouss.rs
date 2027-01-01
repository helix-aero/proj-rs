use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};

impl kani::Arbitrary for Rouss {
    fn any() -> Self {
        Self {
            s0: kani::any(),
            a1: kani::any(),
            a2: kani::any(),
            a3: kani::any(),
            a4: kani::any(),
            a5: kani::any(),
            a6: kani::any(),
            b1: kani::any(),
            b2: kani::any(),
            b3: kani::any(),
            b4: kani::any(),
            b5: kani::any(),
            b6: kani::any(),
            b7: kani::any(),
            b8: kani::any(),
            c1: kani::any(),
            c2: kani::any(),
            c3: kani::any(),
            c4: kani::any(),
            c5: kani::any(),
            c6: kani::any(),
            c7: kani::any(),
            c8: kani::any(),
            d1: kani::any(),
            d2: kani::any(),
            d3: kani::any(),
            d4: kani::any(),
            d5: kani::any(),
            d6: kani::any(),
            d7: kani::any(),
            d8: kani::any(),
            d9: kani::any(),
            d10: kani::any(),
            d11: kani::any(),
            es: kani::any(),
            k0: kani::any(),
            meridian: kani::any(),
        }
    }
}

impl kani::Arbitrary for Mdist {
    fn any() -> Self {
        Self {
            es: kani::any(),
            big_e: kani::any(),
            coeff: vec![kani::any(); 1],
        }
    }
}

kernels_never_panic! {
    #[kani::unwind(21)]
    rouss_forward_never_panics_every_f64 => any_forward(&kani::any::<Rouss>());
}

kernels_never_panic! {
    #[kani::unwind(21)]
    mdist_never_panics_every_f64 => {
        let meridian = Mdist::new(kani::any());
        let _ = meridian.forward(kani::any());
    };
}

fn any_distance(_: &Mdist, _: f64) -> f64 {
    kani::any()
}

kernels_never_panic! {
    #[kani::stub(Mdist::forward, any_distance)]
    #[kani::unwind(21)]
    rouss_inverse_never_panics_every_f64 => any_inverse(&kani::any::<Rouss>());
}
