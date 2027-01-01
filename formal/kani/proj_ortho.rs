use super::*;
use crate::kani_support::{any_forward, any_inverse, kernels_never_panic};

impl kani::Arbitrary for Ortho {
    fn any() -> Self {
        Self {
            mode: kani::any(),
            sinph0: kani::any(),
            cosph0: kani::any(),
            phi0: kani::any(),
            k0: kani::any(),
            sinalpha: kani::any(),
            cosalpha: kani::any(),
            es: kani::any(),
            one_es: kani::any(),
            nu0: kani::any(),
            y_shift: kani::any(),
            y_scale: kani::any(),
            ellips: kani::any(),
        }
    }
}

impl kani::Arbitrary for Mode {
    fn any() -> Self {
        match kani::any::<u8>() {
            0 => Self::North,
            1 => Self::South,
            2 => Self::Equator,
            _ => Self::Oblique,
        }
    }
}

kernels_never_panic! {
    #[kani::unwind(21)]
    ortho_forward_never_panics_every_f64 => any_forward(&kani::any::<Ortho>());
}

kernels_never_panic! {
    #[kani::stub(adjlon, crate::kani_support::any_of_one)]
    #[kani::stub(f64::sqrt, crate::kani_support::any_of_one)]
    #[kani::unwind(21)]
    ortho_oblique_inverse_never_panics_every_f64 => any_inverse(&Ortho {
        mode: Mode::Oblique,
        ..kani::any()
    });
    #[kani::unwind(4)]
    ortho_upright_inverse_never_panics_every_f64 => {
        let map: Ortho = kani::any();
        kani::assume(!matches!(map.mode, Mode::Oblique));
        any_inverse(&map);
    };
}
