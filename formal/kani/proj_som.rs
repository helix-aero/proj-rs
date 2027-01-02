use super::*;
use crate::kani_support::{any_forward, kernels_never_panic};

impl kani::Arbitrary for Som {
    fn any() -> Self {
        Self {
            a2: kani::any(),
            a4: kani::any(),
            b: kani::any(),
            c1: kani::any(),
            c3: kani::any(),
            q: kani::any(),
            t: kani::any(),
            u: kani::any(),
            w: kani::any(),
            p22: kani::any(),
            sa: kani::any(),
            ca: kani::any(),
            xj: kani::any(),
            rlm: kani::any(),
            rlm2: kani::any(),
            one_es: kani::any(),
            es: kani::any(),
            rone_es: kani::any(),
        }
    }
}

kernels_never_panic! {
    som_place_never_panics_every_f64 => {
        let som: Som = kani::any();
        let _ = som.place(kani::any(), kani::any(), kani::any());
    };
    #[kani::unwind(6)]
    som_new_never_panics_every_f64 => {
        let _ = Som::new(kani::any(), kani::any(), kani::any(), &kani::any());
    };
}

fn any_placed(_: &Som, _: f64, _: f64, _: f64) -> Result<(f64, f64), TransformError> {
    if kani::any() {
        Ok(kani::any())
    } else {
        Err(TransformError::OutsideDomain)
    }
}

kernels_never_panic! {
    #[kani::stub(Som::place, any_placed)]
    #[kani::unwind(52)]
    som_forward_never_panics_every_f64 => any_forward(&kani::any::<Som>());
}

fn any_seen(_: &Som, _: f64, _: f64) -> Result<(f64, f64), TransformError> {
    if kani::any() {
        Ok(kani::any())
    } else {
        Err(TransformError::OutsideDomain)
    }
}

kernels_never_panic! {
    #[kani::stub(Som::place, any_placed)]
    #[kani::stub(<Som as Kernel>::forward, any_seen)]
    #[kani::stub(f64::sin, crate::kani_support::any_of_one)]
    #[kani::stub(f64::cos, crate::kani_support::any_of_one)]
    #[kani::stub(f64::sqrt, crate::kani_support::any_of_one)]
    #[kani::stub(f64::abs, crate::kani_support::any_of_one)]
    #[kani::stub(f64::exp, crate::kani_support::any_of_one)]
    som_inverse_never_panics_by_contract_every_f64 => {
        let found = kani::any::<Som>().inverse(kani::any(), kani::any());
        kani::cover!(found.is_ok());
        kani::cover!(found.is_err());
    };
}
