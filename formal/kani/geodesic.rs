use super::*;

fn any_geodesic() -> Geodesic {
    Geodesic {
        a: kani::any(),
        f: kani::any(),
        f1: kani::any(),
        ep2: kani::any(),
        n: kani::any(),
        b: kani::any(),
        e2: kani::any(),
        c2: kani::any(),
        etol2: kani::any(),
        a3x: kani::any(),
        c3x: kani::any(),
        c4x: kani::any(),
    }
}

#[kani::proof]
#[kani::unwind(9)]
fn the_coefficients_are_read_inside_their_tables_every_f64() {
    let mut geodesic = any_geodesic();
    geodesic.a3_coefficients();
    geodesic.c3_coefficients();
    geodesic.c4_coefficients();
}

#[kani::proof]
#[kani::unwind(9)]
fn the_series_of_a_line_are_read_inside_their_tables_every_f64() {
    let geodesic = any_geodesic();
    let eps = kani::any();
    let _ = geodesic.a3f(eps);
    let mut c3 = [0.0; N_SERIES];
    geodesic.c3f(eps, &mut c3);
    let mut c4 = [0.0; N_SERIES];
    geodesic.c4f(eps, &mut c4);
    let mut c = [0.0; N_SERIES + 1];
    c1f(eps, &mut c);
    c1pf(eps, &mut c);
    c2f(eps, &mut c);
    let n: usize = if kani::any() { N_SERIES } else { N_SERIES - 1 };
    let _ = sin_series(kani::any(), kani::any(), &c, n);
    let _ = cos_series(kani::any(), kani::any(), &c4, N_SERIES);
}

fn any_sum(_: f64, _: f64, _: &[f64], _: usize) -> f64 {
    kani::any()
}

fn any_sigma() -> Sig {
    Sig {
        s: kani::any(),
        c: kani::any(),
        dn: kani::any(),
    }
}

#[kani::proof]
#[kani::unwind(9)]
#[kani::stub(sin_series, any_sum)]
fn the_lengths_are_read_inside_their_tables_every_f64() {
    let mut series = [0.0; NC];
    let _ = any_geodesic().lengths(
        kani::any(),
        kani::any(),
        any_sigma(),
        any_sigma(),
        kani::any(),
        kani::any(),
        &mut series,
    );
}
