use super::*;

impl kani::Arbitrary for Ellipsoid {
    fn any() -> Self {
        Self {
            a: kani::any(),
            f: kani::any(),
            es: kani::any(),
            e: kani::any(),
            n: kani::any(),
            ra: kani::any(),
        }
    }
}

crate::kani_support::never_panics! {
    an_ellipsoid_is_made_of_usable_numbers_only_every_f64 => {
        let (a, es): (f64, f64) = (kani::any(), kani::any());
        let usable = a.is_finite() && a > 0.0 && (0.0..1.0).contains(&es);
        match Ellipsoid::try_from_a_es(a, es) {
            Ok(earth) => assert!(usable && earth.a == a && earth.es == es),
            Err(_) => assert!(!usable),
        }
        kani::cover!(usable && es > 0.0);
    };
}
