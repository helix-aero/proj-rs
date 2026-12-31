use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};

fn any_tri() -> Tri {
    Tri {
        sph: kani::any(),
        face: kani::any(),
    }
}

fn two_triangles() -> Poly {
    Poly {
        tris: vec![any_tri(), any_tri()],
        orient: kani::any(),
        orient_inv: kani::any(),
        x_off: kani::any(),
        y_off: kani::any(),
        rq: kani::any(),
        ellipsoidal: kani::any(),
        n: kani::any(),
        e: kani::any(),
        es: kani::any(),
        one_es: kani::any(),
        qp: kani::any(),
    }
}

kernels_never_panic! {
    #[kani::unwind(4)]
    polyhedral_forward_never_panics_every_f64 => any_forward(&two_triangles());
    #[kani::unwind(4)]
    polyhedral_inverse_never_panics_every_f64 => any_inverse(&two_triangles());
}
