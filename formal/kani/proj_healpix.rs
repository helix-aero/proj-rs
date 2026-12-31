use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};

fn any_square() -> i32 {
    kani::any_where(|square: &i32| (0..=3).contains(square))
}

fn any_healpix(rhealpix: bool) -> Healpix {
    Healpix {
        rhealpix,
        north_square: any_square(),
        south_square: any_square(),
        rot: kani::any(),
        ellipsoidal: kani::any(),
        n: kani::any(),
        e: kani::any(),
        es: kani::any(),
        one_es: kani::any(),
        qp: kani::any(),
        radius: kani::any(),
    }
}

kernels_never_panic! {
    #[kani::unwind(20)]
    healpix_forward_never_panics_every_f64 => any_forward(&any_healpix(false));
    #[kani::unwind(20)]
    healpix_inverse_never_panics_every_f64 => any_inverse(&any_healpix(false));
    #[kani::unwind(20)]
    rhealpix_forward_never_panics_every_f64 => any_forward(&any_healpix(true));
    #[kani::unwind(20)]
    rhealpix_inverse_never_panics_every_f64 => any_inverse(&any_healpix(true));
}
