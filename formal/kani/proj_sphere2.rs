use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};

impl kani::Arbitrary for Sts {
    fn any() -> Self {
        Self {
            c_x: kani::any(),
            c_y: kani::any(),
            c_p: kani::any(),
            tan_mode: kani::any(),
        }
    }
}

impl kani::Arbitrary for Moll {
    fn any() -> Self {
        Self {
            c_x: kani::any(),
            c_y: kani::any(),
            c_p: kani::any(),
        }
    }
}

impl kani::Arbitrary for Tobmerc {
    fn any() -> Self {
        Self { k0: kani::any() }
    }
}

impl kani::Arbitrary for Hammer {
    fn any() -> Self {
        Self {
            w: kani::any(),
            m: kani::any(),
            rm: kani::any(),
        }
    }
}

impl kani::Arbitrary for Wink2 {
    fn any() -> Self {
        Self {
            cosphi1: kani::any(),
        }
    }
}

impl kani::Arbitrary for Loxim {
    fn any() -> Self {
        Self {
            phi1: kani::any(),
            cosphi1: kani::any(),
            tanphi1: kani::any(),
        }
    }
}

impl kani::Arbitrary for Putp3 {
    fn any() -> Self {
        Self { a: kani::any() }
    }
}

impl kani::Arbitrary for Putp4 {
    fn any() -> Self {
        Self {
            c_x: kani::any(),
            c_y: kani::any(),
        }
    }
}

impl kani::Arbitrary for Putp5 {
    fn any() -> Self {
        Self {
            a: kani::any(),
            b: kani::any(),
        }
    }
}

impl kani::Arbitrary for Putp6 {
    fn any() -> Self {
        Self {
            c_x: kani::any(),
            c_y: kani::any(),
            a: kani::any(),
            b: kani::any(),
            d: kani::any(),
        }
    }
}

impl kani::Arbitrary for GnSinu {
    fn any() -> Self {
        Self { kind: kani::any() }
    }
}

impl kani::Arbitrary for GnKind {
    fn any() -> Self {
        match kani::any::<u8>() {
            0 => Self::Sphere {
                m: kani::any(),
                n: kani::any(),
                c_x: kani::any(),
                c_y: kani::any(),
            },
            _ => Self::Ellipsoid {
                es: kani::any(),
                meridian: kani::any(),
            },
        }
    }
}

impl kani::Arbitrary for Bacon {
    fn any() -> Self {
        Self {
            bacn: kani::any(),
            ortl: kani::any(),
        }
    }
}

impl kani::Arbitrary for Urmfps {
    fn any() -> Self {
        Self {
            n: kani::any(),
            c_y: kani::any(),
        }
    }
}

impl kani::Arbitrary for Goode {
    fn any() -> Self {
        Self {
            sinu: kani::any(),
            moll: kani::any(),
        }
    }
}

kernels_never_panic! {
    #[kani::unwind(101)]
    sphere2_a_forward_never_panics_every_f64 => {
        any_forward(&kani::any::<Sts>());
        any_forward(&kani::any::<Moll>());
        any_forward(&kani::any::<Tobmerc>());
        any_forward(&kani::any::<Hammer>());
        any_forward(&kani::any::<Wink2>());
        any_forward(&kani::any::<Loxim>());
    };
    #[kani::stub(crate::projections::generic_inverse::generic_inverse_2d, crate::kani_support::any_place)]
    #[kani::unwind(101)]
    sphere2_a_inverse_never_panics_every_f64 => {
        any_inverse(&kani::any::<Sts>());
        any_inverse(&kani::any::<Moll>());
        any_inverse(&kani::any::<Tobmerc>());
        any_inverse(&kani::any::<Hammer>());
        any_inverse(&kani::any::<Wink2>());
        any_inverse(&kani::any::<Loxim>());
    };
    #[kani::unwind(101)]
    sphere2_b_forward_never_panics_every_f64 => {
        any_forward(&kani::any::<Putp3>());
        any_forward(&kani::any::<Putp4>());
        any_forward(&kani::any::<Putp5>());
        any_forward(&kani::any::<Putp6>());
        any_forward(&kani::any::<GnSinu>());
        any_forward(&Hatano);
    };
    #[kani::unwind(101)]
    sphere2_b_inverse_never_panics_every_f64 => {
        any_inverse(&kani::any::<Putp3>());
        any_inverse(&kani::any::<Putp4>());
        any_inverse(&kani::any::<Putp5>());
        any_inverse(&kani::any::<Putp6>());
        any_inverse(&kani::any::<GnSinu>());
        any_inverse(&Hatano);
    };
    #[kani::unwind(101)]
    sphere2_c_forward_never_panics_every_f64 => {
        any_forward(&MbtFps);
        any_forward(&NellH);
        any_forward(&Mbtfpp);
        any_forward(&Mbtfpq);
        any_forward(&kani::any::<Bacon>());
        any_forward(&Times);
    };
    #[kani::unwind(101)]
    mbt_fps_inverse_never_panics_every_f64 => any_inverse(&MbtFps);
    #[kani::unwind(101)]
    nell_h_inverse_never_panics_every_f64 => any_inverse(&NellH);
    #[kani::unwind(101)]
    mbtfpp_inverse_never_panics_every_f64 => any_inverse(&Mbtfpp);
    #[kani::unwind(101)]
    mbtfpq_inverse_never_panics_every_f64 => any_inverse(&Mbtfpq);
    #[kani::unwind(101)]
    bacon_inverse_never_panics_every_f64 => any_inverse(&kani::any::<Bacon>());
    #[kani::unwind(101)]
    times_inverse_never_panics_every_f64 => any_inverse(&Times);
    #[kani::unwind(101)]
    sphere2_d_forward_never_panics_every_f64 => {
        any_forward(&kani::any::<Urmfps>());
        any_forward(&kani::any::<Goode>());
        any_forward(&Gins8);
    };
    #[kani::unwind(101)]
    urmfps_inverse_never_panics_every_f64 => any_inverse(&kani::any::<Urmfps>());
    #[kani::unwind(101)]
    goode_inverse_never_panics_every_f64 => any_inverse(&kani::any::<Goode>());
    #[kani::unwind(101)]
    gins8_inverse_never_panics_every_f64 => any_inverse(&Gins8);
}

kernels_never_panic! {
    #[kani::unwind(101)]
    wagner_v_never_panics_every_f64 => {
        let map = WagnerV { moll: kani::any() };
        any_forward(&map);
        any_inverse(&map);
    };
}
