use super::*;
use crate::kani_support::never_panics;

impl kani::Arbitrary for TimeUnit {
    fn any() -> Self {
        match kani::any::<u8>() {
            0 => Self::Mjd,
            1 => Self::DecimalYear,
            2 => Self::GpsWeek,
            _ => Self::Yyyymmdd,
        }
    }
}

impl kani::Arbitrary for Horizontal {
    fn any() -> Self {
        match kani::any::<u8>() {
            0 => Self::Whatever,
            1 => Self::Radians,
            _ => Self::Degrees,
        }
    }
}

fn any_unit_convert() -> UnitConvert {
    UnitConvert {
        xy_factor: kani::any(),
        z_factor: kani::any(),
        t_in: kani::any(),
        t_out: kani::any(),
        left: kani::any(),
        right: kani::any(),
        lam0: kani::any(),
        from_greenwich: kani::any(),
        z0: kani::any(),
        vfr_meter: kani::any(),
        over: kani::any(),
        geoc: kani::any(),
        lon_wrap: kani::any(),
        a: kani::any(),
        es: kani::any(),
    }
}

fn same(left: f64, right: f64) -> bool {
    left == right || left.is_nan() && right.is_nan()
}

#[kani::proof]
fn a_day_comes_back_from_its_date() {
    let mjd = kani::any_where(|mjd: &i32| (-100_000..=100_000).contains(mjd));
    let (year, month, day) = mjd_to_civil(mjd);
    assert!((1..=12).contains(&month));
    assert!((1..=days_in_month(year, month)).contains(&day));
    assert!(civil_to_mjd(year, month, day) == f64::from(mjd));
    kani::cover!(month == 2 && day == 29);
}

#[kani::proof]
fn a_date_comes_back_from_its_day() {
    let year = kani::any_where(|year: &i32| (1600..=2100).contains(year));
    let month = kani::any_where(|month: &i32| (1..=12).contains(month));
    let day = kani::any_where(|day: &i32| *day >= 1 && *day <= days_in_month(year, month));
    let mjd = floor_i32(civil_to_mjd(year, month, day));
    assert!(mjd_to_civil(mjd) == (year, month, day));
}

#[kani::proof]
fn a_day_of_the_calendar_never_overflows() {
    let year = kani::any_where(|year: &i32| (-10_000..=1_000_000).contains(year));
    let start = civil_to_mjd(year, kani::any(), kani::any());
    assert!(start.is_finite());
    let _ = mjd_to_civil(kani::any_where(|mjd: &i32| {
        (-100_000_000..=100_000_000).contains(mjd)
    }));
}

#[kani::proof]
fn floor_i32_never_wraps() {
    let value: f64 = kani::any();
    let floored = floor_i32(value);
    let fits = value >= -2_147_483_648.0 && value < 2_147_483_648.0;
    if fits {
        assert!(f64::from(floored) <= value && value < f64::from(floored) + 1.0);
    } else {
        assert!(floored == 0);
    }
    kani::cover!(value.is_nan());
    kani::cover!(value == -2_147_483_648.0);
}

never_panics! {
    a_time_to_a_day_never_panics_every_f64 => {
        let _ = kani::any::<TimeUnit>().to_mjd(kani::any());
    };
    a_day_to_a_time_never_panics_every_f64 => {
        let _ = kani::any::<TimeUnit>().leave_mjd(kani::any());
    };
    #[kani::unwind(13)]
    a_missing_time_stays_missing_every_f64 => {
        let (from, to) = (kani::any(), kani::any());
        for time in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
            assert!(convert_time(time, from, to).is_ok_and(|kept| same(kept, time)));
            assert!(convert_time_inverse(time, from, to).is_ok_and(|kept| same(kept, time)));
        }
        kani::cover!(from == Some(TimeUnit::DecimalYear));
    };
    unitconvert_never_panics_every_f64 => {
        let step = UnitConvert {
            t_in: None,
            t_out: None,
            ..any_unit_convert()
        };
        let _ = step.forward(kani::any());
        let _ = step.inverse(kani::any());
    };
    unitconvert_makes_no_number_of_nan_every_f64 => {
        let step = UnitConvert {
            t_in: None,
            t_out: None,
            ..any_unit_convert()
        };
        let point = Coord {
            x: f64::NAN,
            y: kani::any(),
            z: f64::NAN,
            t: 0.0,
        };
        let there = step.forward(point).unwrap();
        assert!(there.x.is_nan() && there.z.is_nan());
        let back = step.inverse(point).unwrap();
        assert!(back.x.is_nan() && back.z.is_nan());
    };
}

#[kani::proof]
#[kani::unwind(5)]
fn push_then_pop_gives_the_point_back() {
    let axes: [bool; 4] = kani::any();
    let (saved, other): (Coord, Coord) = (kani::any(), kani::any());
    let mut stack = PipelineStack::default_for_proof();
    let kept = apply_stack(axes, saved, &mut stack, StackAct::Push);
    assert!(same(kept.x, saved.x) && same(kept.t, saved.t));
    let back = apply_stack(axes, other, &mut stack, StackAct::Pop);
    assert!(same(back.x, if axes[0] { saved.x } else { other.x }));
    assert!(same(back.y, if axes[1] { saved.y } else { other.y }));
    assert!(same(back.z, if axes[2] { saved.z } else { other.z }));
    assert!(same(back.t, if axes[3] { saved.t } else { other.t }));
}

#[kani::proof]
fn set_replaces_the_given_axes_only() {
    let step = Set {
        values: kani::any(),
    };
    let point: Coord = kani::any();
    let set = step.apply(point);
    let expected = |given: Option<f64>, was: f64| given.unwrap_or(was);
    assert!(same(set.x, expected(step.values[0], point.x)));
    assert!(same(set.y, expected(step.values[1], point.y)));
    assert!(same(set.z, expected(step.values[2], point.z)));
    assert!(same(set.t, expected(step.values[3], point.t)));
}

never_panics! {
    a_step_that_computes_nothing_keeps_nan_and_infinity_every_f64 => {
        let point: Coord = kani::any();
        let same_point = |answer: Result<Coord, TransformError>| {
            let answer = answer.unwrap();
            assert!(same(answer.x, point.x) && same(answer.y, point.y));
            assert!(same(answer.z, point.z) && same(answer.t, point.t));
        };
        same_point(Noop.forward(point));
        same_point(Noop.inverse(point));
        let unset = Set { values: [None; 4] };
        same_point(unset.forward(point));
        same_point(unset.inverse(point));
    };
}

never_panics! {
    unitconvert_makes_no_number_of_infinity_every_f64 => {
        let step = UnitConvert {
            t_in: None,
            t_out: None,
            ..any_unit_convert()
        };
        let point: Coord = kani::any();
        kani::assume(point.x.is_infinite() && point.z.is_infinite());
        let there = step.forward(point).unwrap();
        assert!(!there.x.is_finite() && !there.z.is_finite());
        let back = step.inverse(point).unwrap();
        assert!(!back.x.is_finite() && !back.z.is_finite());
    };
}
