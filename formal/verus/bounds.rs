use vstd::prelude::*;

verus! {

#[verifier::external_body]
exec const HUGE: f64 = f64::INFINITY;

#[verifier::external_body]
fn minus(value: f64) -> f64 {
    -value
}

// verus-mirror:start bounds_find_previous_index
// prod: fn find_previous_index(index: usize, data: &[f64]) -> usize {
// verus-begin
fn find_previous_index(index: usize, data: &[f64]) -> (found: usize)
    requires
        index < data@.len(),
    ensures
        found < data@.len(),
{
// verus-end
    let last = data.len() - 1;
    let mut previous = if index == 0 { last } else { index - 1 };
    while data[previous] == HUGE && previous != index
        // verus-begin
        invariant
            index < data@.len(),
            previous < data@.len(),
            last == data@.len() - 1,
        decreases (if previous >= index { previous - index } else { previous + data@.len() - index }),
        // verus-end
    {
        previous = if previous == 0 { last } else { previous - 1 };
    }
    previous
}
// verus-mirror:end bounds_find_previous_index

// verus-mirror:start bounds_antimeridian_min
// prod: fn antimeridian_min(data: &[f64]) -> f64 {
// verus-begin
fn antimeridian_min(data: &[f64]) -> f64
    requires
        data@.len() <= i32::MAX,
{
// verus-end
    let mut positive_min = HUGE;
    let mut min_value = HUGE;
    // prod: let mut crossed = 0;
    let mut crossed: i32 = 0; // verus
    let mut positive_meridian = false;
    for index in 0..data.len()
        // verus-begin
        invariant
            data@.len() <= i32::MAX,
            0 <= crossed <= index,
        // verus-end
    {
        if data[index] == HUGE {
            continue;
        }
        let previous = find_previous_index(index, data);
        let delta = data[previous] - data[index];
        if delta >= 200.0 && delta != HUGE {
            if crossed == 0 {
                positive_min = min_value;
            }
            crossed += 1;
            positive_meridian = false;
        // prod: } else if delta <= -200.0 && delta != HUGE {
        } else if delta <= minus(200.0) && delta != HUGE { // verus
            if crossed == 0 {
                positive_min = data[index];
            }
            crossed += 1;
            positive_meridian = true;
        }
        if positive_meridian && data[index] < positive_min {
            positive_min = data[index];
        }
        if data[index] < min_value {
            min_value = data[index];
        }
    }
    if crossed == 2 {
        positive_min
    } else if crossed == 4 {
        // prod: -180.0
        minus(180.0) // verus
    } else {
        min_value
    }
}
// verus-mirror:end bounds_antimeridian_min

// verus-mirror:start bounds_antimeridian_max
// prod: fn antimeridian_max(data: &[f64]) -> f64 {
// verus-begin
fn antimeridian_max(data: &[f64]) -> f64
    requires
        data@.len() <= i32::MAX,
{
// verus-end
    // prod: let mut negative_max = -HUGE;
    let mut negative_max = minus(HUGE); // verus
    // prod: let mut max_value = -HUGE;
    let mut max_value = minus(HUGE); // verus
    let mut negative_meridian = false;
    // prod: let mut crossed = 0;
    let mut crossed: i32 = 0; // verus
    for index in 0..data.len()
        // verus-begin
        invariant
            data@.len() <= i32::MAX,
            0 <= crossed <= index,
        // verus-end
    {
        if data[index] == HUGE {
            continue;
        }
        let previous = find_previous_index(index, data);
        let delta = data[previous] - data[index];
        if delta >= 200.0 && delta != HUGE {
            if crossed == 0 {
                negative_max = data[index];
            }
            crossed += 1;
            negative_meridian = true;
        // prod: } else if delta <= -200.0 && delta != HUGE {
        } else if delta <= minus(200.0) && delta != HUGE { // verus
            if crossed == 0 {
                negative_max = max_value;
            }
            negative_meridian = false;
            crossed += 1;
        }
        if negative_meridian
            && (data[index] > negative_max || negative_max == HUGE)
            && data[index] != HUGE
        {
            negative_max = data[index];
        }
        if (data[index] > max_value || max_value == HUGE) && data[index] != HUGE {
            max_value = data[index];
        }
    }
    if crossed == 2 {
        negative_max
    } else if crossed == 4 {
        180.0
    } else {
        max_value
    }
}
// verus-mirror:end bounds_antimeridian_max

} // verus!

fn main() {}
