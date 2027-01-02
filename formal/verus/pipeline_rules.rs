use vstd::prelude::*;

verus! {

global size_of usize == 8;

pub assume_specification<T, F: FnOnce(T) -> bool>[ Option::<T>::is_some_and ](option: Option<T>, test: F) -> (result: bool)
    requires
        option matches Some(value) ==> call_requires(test, (value,)),
    ensures
        option is None ==> !result,
        option matches Some(value) ==> call_ensures(test, (value,), result),
;

struct Param {
    key: String,
    value: String,
}

impl Param {
    #[verifier::external_body]
    fn is(&self, key: &str, value: &str) -> bool {
        self.key == key && self.value == value
    }

    #[verifier::external_body]
    fn keyed(&self, key: &str) -> bool {
        self.key == key
    }
}

struct Step {
    name: String,
    inverted: bool,
    params: Vec<Param>,
}

impl Step {
    #[verifier::external_body]
    fn copied(&self) -> (same: Step)
        ensures
            same.name@ == self.name@,
            same.params@.len() == self.params@.len(),
    {
        unimplemented!()
    }
}

spec fn one_grid(step: Step) -> bool {
    step.name@ == "hgridshift"@ && step.params@.len() == 1
}

spec fn grids(steps: Seq<Step>) -> nat
    decreases steps.len(),
{
    if steps.len() == 0 {
        0
    } else {
        grids(steps.drop_last()) + if one_grid(steps.last()) { 1nat } else { 0nat }
    }
}

spec fn sound(steps: Seq<Step>) -> bool {
    &&& forall|i: int| 0 <= i < steps.len() ==> (#[trigger] steps[i]).params@.len() <= isize::MAX
    &&& steps.len() + grids(steps) <= isize::MAX
}

spec fn nearer(after: Seq<Step>, before: Seq<Step>) -> bool {
    &&& sound(after)
    &&& grids(after) < grids(before) || (grids(after) == grids(before) && after.len() < before.len())
}

proof fn grids_of_two_parts(left: Seq<Step>, right: Seq<Step>)
    ensures
        grids(left + right) == grids(left) + grids(right),
    decreases right.len(),
{
    if right.len() == 0 {
        assert(left + right =~= left);
    } else {
        assert((left + right).drop_last() =~= left + right.drop_last());
        grids_of_two_parts(left, right.drop_last());
    }
}

proof fn grids_of_one(step: Step)
    ensures
        grids(seq![step]) == if one_grid(step) { 1nat } else { 0nat },
{
    assert(seq![step].drop_last() =~= Seq::empty());
    assert(grids(Seq::empty()) == 0);
}

proof fn grids_cut(steps: Seq<Step>, at: int)
    requires
        0 <= at <= steps.len(),
    ensures
        grids(steps) == grids(steps.subrange(0, at)) + grids(steps.subrange(at, steps.len() as int)),
{
    assert(steps =~= steps.subrange(0, at) + steps.subrange(at, steps.len() as int));
    grids_of_two_parts(steps.subrange(0, at), steps.subrange(at, steps.len() as int));
}

proof fn grids_cut_one(steps: Seq<Step>, at: int)
    requires
        0 <= at < steps.len(),
    ensures
        grids(steps) == grids(steps.subrange(0, at)) + (if one_grid(steps[at]) { 1nat } else { 0nat }) + grids(
            steps.subrange(at + 1, steps.len() as int),
        ),
{
    grids_cut(steps, at);
    let rest = steps.subrange(at, steps.len() as int);
    grids_cut(rest, 1);
    assert(rest.subrange(0, 1) =~= seq![steps[at]]);
    grids_of_one(steps[at]);
    assert(rest.subrange(1, rest.len() as int) =~= steps.subrange(at + 1, steps.len() as int));
}

proof fn grids_without_one(steps: Seq<Step>, at: int)
    requires
        0 <= at < steps.len(),
    ensures
        grids(steps.remove(at)) + (if one_grid(steps[at]) { 1nat } else { 0nat }) == grids(steps),
{
    grids_cut_one(steps, at);
    assert(steps.remove(at) =~= steps.subrange(0, at) + steps.subrange(at + 1, steps.len() as int));
    grids_of_two_parts(steps.subrange(0, at), steps.subrange(at + 1, steps.len() as int));
}

proof fn grids_with_one(steps: Seq<Step>, at: int, step: Step)
    requires
        0 <= at <= steps.len(),
    ensures
        grids(steps.insert(at, step)) == grids(steps) + (if one_grid(step) { 1nat } else { 0nat }),
{
    let more = steps.insert(at, step);
    grids_without_one(more, at);
    assert(more.remove(at) =~= steps);
}

proof fn grids_changed(steps: Seq<Step>, at: int, step: Step)
    requires
        0 <= at < steps.len(),
    ensures
        grids(steps.update(at, step)) + (if one_grid(steps[at]) { 1nat } else { 0nat }) == grids(steps) + (if one_grid(
            step,
        ) { 1nat } else { 0nat }),
{
    let after = steps.update(at, step);
    grids_without_one(after, at);
    grids_without_one(steps, at);
    assert(after.remove(at) =~= steps.remove(at));
}

proof fn grids_without_a_part(steps: Seq<Step>, from: int, to: int)
    requires
        0 <= from <= to <= steps.len(),
    ensures
        grids(steps.subrange(0, from) + steps.subrange(to, steps.len() as int)) + grids(steps.subrange(from, to))
            == grids(steps),
{
    grids_cut(steps, to);
    let head = steps.subrange(0, to);
    grids_cut(head, from);
    assert(head.subrange(0, from) =~= steps.subrange(0, from));
    assert(head.subrange(from, to) =~= steps.subrange(from, to));
    grids_of_two_parts(steps.subrange(0, from), steps.subrange(to, steps.len() as int));
}

proof fn names_apart()
    ensures
        "hgridshift"@ != "axisswap"@,
        "hgridshift"@ != "push"@,
        "hgridshift"@ != "pop"@,
        "hgridshift"@ != "vgridshift"@,
{
    reveal_strlit("hgridshift");
    reveal_strlit("axisswap");
    reveal_strlit("push");
    reveal_strlit("pop");
    reveal_strlit("vgridshift");
    assert("hgridshift"@[0] == 'h');
    assert("vgridshift"@[0] == 'v');
}

#[verifier::external_body]
fn named(name: &str, expected: &str) -> (same: bool)
    ensures
        same == (name@ == expected@),
{
    name == expected
}

#[verifier::external_body]
fn take_out(steps: &mut Vec<Step>, from: usize, to: usize)
    requires
        from <= to <= old(steps)@.len(),
    ensures
        final(steps)@ == old(steps)@.subrange(0, from as int) + old(steps)@.subrange(to as int, old(steps)@.len() as int),
{
    steps.drain(from..to);
}

#[verifier::external_body]
fn pattern_step(name: &str, flags: &[&str]) -> (step: Step)
    ensures
        step.name@ == name@,
        step.params@.len() == flags@.len(),
{
    unimplemented!()
}

#[verifier::external_body]
fn flag(key: &str) -> Param {
    unimplemented!()
}

#[verifier::external_body]
fn minus(value: f64) -> f64 {
    -value
}

#[verifier::external_body]
fn value_of(step: &Step, key: &str) -> Option<f64> {
    unimplemented!()
}

#[verifier::external_body]
fn g15(value: f64) -> String {
    unimplemented!()
}

#[verifier::external_body]
fn is_zero(sum: &[f64; 3]) -> bool {
    *sum == [0.0, 0.0, 0.0]
}

#[verifier::external_body]
fn same_param(left: &Param, right: &Param) -> bool {
    unimplemented!()
}

#[verifier::external_body]
fn values_differ(left: &[Param], right: &[Param]) -> bool {
    left.iter().zip(right).any(|(a, b)| !same_param(a, b))
}

#[verifier::external_body]
fn values_of(params: &Vec<Param>) -> (values: Vec<String>)
    ensures
        values@.len() == params@.len(),
{
    params.iter().map(|p| p.value.clone()).collect()
}

#[verifier::external_body]
fn swap_values(params: &mut Vec<Param>)
    requires
        old(params)@.len() == 2,
    ensures
        final(params)@.len() == 2,
{
    unimplemented!()
}

#[verifier::external_body]
fn same_keys(p: &Step, c: &Step) -> bool {
    unimplemented!()
}

#[verifier::external_body]
fn same_params(p: &Step, c: &Step) -> bool {
    unimplemented!()
}

#[verifier::external_body]
fn rotations_cancel_same_direction(p: &Step, c: &Step) -> bool {
    unimplemented!()
}

#[verifier::external_body]
fn rotations_cancel_opposite_direction(p: &Step, c: &Step) -> bool {
    unimplemented!()
}

// verus-mirror:start pipeline_zero_helmert
// prod: fn zero_helmert(params: &[Param]) -> bool {
// verus-begin
fn zero_helmert(params: &[Param]) -> (result: bool)
{
// verus-end
    let count = params.len();
    if count != 3 && count != 8 {
        return false;
    }
    params[0].is("x", "0")
        && params[1].is("y", "0")
        && params[2].is("z", "0")
        && (count == 3
            || (params[3].is("rx", "0")
                && params[4].is("ry", "0")
                && params[5].is("rz", "0")
                && params[6].is("s", "0")
                && params[7].keyed("convention")))
}
// verus-mirror:end pipeline_zero_helmert

// verus-mirror:start pipeline_identity_unitconvert
// prod: fn identity_unitconvert(step: &Step) -> bool {
// verus-begin
fn identity_unitconvert(step: &Step) -> (result: bool)
{
// verus-end
    step.name == "unitconvert"
        && step.params.len() == 2
        && step.params[0].keyed("xy_in")
        && step.params[1].keyed("xy_out")
        && step.params[0].value == step.params[1].value
}
// verus-mirror:end pipeline_identity_unitconvert

// verus-mirror:start pipeline_normalize_inverse
// prod: fn normalize_inverse(step: &mut Step) {
// verus-begin
fn normalize_inverse(step: &mut Step)
    ensures
        final(step).params@.len() == old(step).params@.len(),
{
// verus-end
    let count = step.params.len();
    match step.name.as_str() {
        // prod: "axisswap" if count == 1 => {
        name if named(name, "axisswap") && count == 1 => { // verus
            let param = &step.params[0];
            if param.is("order", "2,1") || param.is("order", "1,-2") || param.is("order", "1,2,-3")
            {
                step.inverted = false;
            } else if param.is("order", "2,-1") {
                step.inverted = false;
                step.params[0].value = "-2,1".to_owned();
            }
        }
        // prod: "unitconvert" if count == 2 => {
        name if named(name, "unitconvert") && count == 2 => { // verus
            let swappable = (step.params[0].keyed("xy_in") && step.params[1].keyed("xy_out"))
                || (step.params[0].keyed("z_in") && step.params[1].keyed("z_out"));
            if swappable {
                // prod: let (head, tail) = step.params.split_at_mut(1);
                // prod: std::mem::swap(&mut head[0].value, &mut tail[0].value);
                swap_values(&mut step.params); // verus
                step.inverted = false;
            }
        }
        // prod: "unitconvert" if count == 4 && unitconvert_xyz_keys(&step.params) => {
        name if named(name, "unitconvert") && count == 4 && unitconvert_xyz_keys(&step.params) => { // verus
            // prod: let values: Vec<String> = step.params.iter().map(|p| p.value.clone()).collect();
            let values = values_of(&step.params); // verus
            step.params[0].value = values[2].clone();
            step.params[2].value = values[0].clone();
            step.params[1].value = values[3].clone();
            step.params[3].value = values[1].clone();
            step.inverted = false;
        }
        // prod: "set" => step.inverted = false,
        name if named(name, "set") => step.inverted = false, // verus
        _ => {}
    }
}
// verus-mirror:end pipeline_normalize_inverse

// verus-mirror:start pipeline_unitconvert_xyz_keys
// prod: fn unitconvert_xyz_keys(params: &[Param]) -> bool {
// verus-begin
fn unitconvert_xyz_keys(params: &[Param]) -> (result: bool)
    requires
        params@.len() >= 4,
{
// verus-end
    params[0].keyed("xy_in")
        && params[1].keyed("z_in")
        && params[2].keyed("xy_out")
        && params[3].keyed("z_out")
}
// verus-mirror:end pipeline_unitconvert_xyz_keys

// verus-mirror:start pipeline_rewrite_krovak_swu
// prod: fn rewrite_krovak_swu(steps: &mut Vec<Step>, cur: usize) -> bool {
// verus-begin
fn rewrite_krovak_swu(steps: &mut Vec<Step>, cur: usize) -> (result: bool)
    requires
        1 <= cur < old(steps)@.len() <= isize::MAX,
        old(steps)@[cur - 1].params@.len() <= isize::MAX,
        old(steps)@[cur as int].params@.len() <= isize::MAX,
    ensures
        !result ==> *final(steps) == *old(steps),
        result && sound(old(steps)@) ==> nearer(final(steps)@, old(steps)@),
{
// verus-end
    let prev = cur - 1;
    let (p, c) = (&steps[prev], &steps[cur]);
    // From one projected CRS to the other. The other way round, the projection comes first and the
    // two steps are not a swap of axes.
    if !p.inverted || c.inverted || p.name != c.name {
        return false;
    }
    let (sw, en) = if p.params.len() == c.params.len() + 1 {
        (p, c)
    } else if c.params.len() == p.params.len() + 1 {
        (c, p)
    } else {
        return false;
    };
    // prod: let leading_swu = sw
    // prod: .params
    // prod: .first()
    // prod: .is_some_and(|param| param.is("axis", "swu"));
    let leading_swu = sw.params.len() > 0 && sw.params[0].is("axis", "swu"); // verus
    // prod: if !leading_swu || en.params.iter().zip(&sw.params[1..]).any(|(a, b)| a != b) {
    if !leading_swu || values_differ(en.params.as_slice(), &sw.params[1..]) { // verus
        return false;
    }
    steps[cur] = Step {
        name: "axisswap".to_owned(),
        inverted: false,
        params: vec![Param {
            key: "order".to_owned(),
            value: "-2,-1".to_owned(),
        }],
    };
    let ghost swapped = steps@; // verus
    steps.remove(prev);
    // verus-begin
    proof {
        names_apart();
        grids_changed(old(steps)@, cur as int, swapped[cur as int]);
        assert(swapped =~= old(steps)@.update(cur as int, swapped[cur as int]));
        grids_without_one(swapped, prev as int);
    }
    // verus-end
    true
}
// verus-mirror:end pipeline_rewrite_krovak_swu

// verus-mirror:start pipeline_rewrite_grid_push_pop
// prod: fn rewrite_grid_push_pop(steps: &mut Vec<Step>, cur: usize) -> bool {
// verus-begin
fn rewrite_grid_push_pop(steps: &mut Vec<Step>, cur: usize) -> (result: bool)
    requires
        1 <= cur < old(steps)@.len() <= isize::MAX,
    ensures
        !result ==> *final(steps) == *old(steps),
        result && sound(old(steps)@) ==> nearer(final(steps)@, old(steps)@),
{
// verus-end
    let (Some(prev), Some(next)) = (cur.checked_sub(1), steps.get(cur + 1)) else {
        return false;
    };
    let p = &steps[prev];
    // prod: if p.name != "hgridshift"
    if !named(p.name.as_str(), "hgridshift") // verus
        || p.params.len() != 1
        || steps[cur].name != "vgridshift"
        // prod: || next.name != "hgridshift"
        || !named(next.name.as_str(), "hgridshift") // verus
        || next.inverted == p.inverted
        || next.params.len() != 1
        // prod: || next.params[0] != p.params[0]
        || !same_param(&next.params[0], &p.params[0]) // verus
    {
        return false;
    }
    let next = cur + 1;
    steps[prev].params.push(flag("omit_inv"));
    let ghost first = steps@; // verus
    steps[next].params.push(flag("omit_fwd"));
    let ghost second = steps@; // verus
    steps.insert(next + 1, pattern_step("pop", &["v_1", "v_2"]));
    let ghost third = steps@; // verus
    steps.insert(prev, pattern_step("push", &["v_1", "v_2"]));
    // verus-begin
    proof {
        names_apart();
        assert(first =~= old(steps)@.update(prev as int, first[prev as int]));
        grids_changed(old(steps)@, prev as int, first[prev as int]);
        assert(second =~= first.update(next as int, second[next as int]));
        grids_changed(first, next as int, second[next as int]);
        grids_with_one(second, next + 1, third[next + 1]);
        grids_with_one(third, prev as int, steps@[prev as int]);
    }
    // verus-end
    true
}
// verus-mirror:end pipeline_rewrite_grid_push_pop

// verus-mirror:start pipeline_rewrite_push_axes_units
// prod: fn rewrite_push_axes_units(steps: &mut Vec<Step>, cur: usize) -> bool {
// verus-begin
fn rewrite_push_axes_units(steps: &mut Vec<Step>, cur: usize) -> (result: bool)
    requires
        1 <= cur < old(steps)@.len() <= isize::MAX,
    ensures
        !result ==> *final(steps) == *old(steps),
        result && sound(old(steps)@) ==> nearer(final(steps)@, old(steps)@),
{
// verus-end
    let Some(prev) = cur.checked_sub(1) else {
        return false;
    };
    let at = |index: usize, name: &str| steps.get(index).is_some_and(|s| s.name == name);
    let swap21 = |index: usize| {
        steps.get(index).is_some_and(|s| {
            s.name == "axisswap" && s.params.len() == 1 && s.params[0].is("order", "2,1")
        })
    };
    // prod: let unit = |index: usize, from: &str, to: &str| {
    // verus-begin
    let unit = |index: usize, from: &str, to: &str| -> (held: bool)
        ensures held ==> index < steps@.len(),
    {
    // verus-end
        steps.get(index).is_some_and(|s| {
            s.name == "unitconvert"
                && !s.inverted
                && s.params.len() == 2
                && s.params[0].is("xy_in", from)
                && s.params[1].is("xy_out", to)
        })
    };
    // prod: let pop_at = |index: usize| {
    // verus-begin
    let pop_at = |index: usize| -> (held: bool)
        ensures held ==> index < steps@.len(),
    {
    // verus-end
        steps.get(index).is_some_and(|s| {
            s.name == "pop"
                && s.params.len() == 2
                && s.params[0].keyed("v_1")
                && s.params[1].keyed("v_2")
        })
    };
    let push_at = |index: usize| {
        steps.get(index).is_some_and(|s| {
            s.name == "push"
                && s.params.len() == 2
                && s.params[0].keyed("v_1")
                && s.params[1].keyed("v_2")
        })
    };
    // unitconvert rad->deg, axisswap, push, axisswap, unitconvert deg->rad, vgridshift,
    // unitconvert rad->deg, axisswap, pop: the whole wrapper goes, the vgridshift stays.
    if steps[prev].name == "unitconvert"
        && steps[prev].params.len() == 2
        && steps[prev].params[0].is("xy_in", "rad")
        && steps[prev].params[1].is("xy_out", "deg")
        && swap21(cur)
        && push_at(cur + 1)
        && swap21(cur + 2)
        && unit(cur + 3, "deg", "rad")
        && at(cur + 4, "vgridshift")
        && unit(cur + 5, "rad", "deg")
        && swap21(cur + 6)
        && pop_at(cur + 7)
    {
        steps.remove(cur + 7);
        // prod: steps.drain(prev..cur + 4);
        let ghost whole = steps@; // verus
        take_out(steps, prev, cur + 4); // verus
        // verus-begin
        proof {
            grids_without_one(old(steps)@, cur + 7);
            grids_without_a_part(whole, prev as int, cur + 4);
        }
        // verus-end
        return true;
    }
    // axisswap, unitconvert deg->rad, vgridshift, unitconvert rad->deg, axisswap, push,
    // axisswap, unitconvert deg->rad: the push moves in front, the vgridshift follows.
    if swap21(prev)
        && unit(cur, "deg", "rad")
        && at(cur + 1, "vgridshift")
        && unit(cur + 2, "rad", "deg")
        && swap21(cur + 3)
        && push_at(cur + 4)
        && swap21(cur + 5)
        && unit(cur + 6, "deg", "rad")
    {
        // prod: let vgridshift = steps[cur + 1].clone();
        let vgridshift = steps[cur + 1].copied(); // verus
        // prod: steps.drain(prev..cur + 4);
        take_out(steps, prev, cur + 4); // verus
        let ghost less = steps@; // verus
        steps.insert(prev + 3, vgridshift);
        // verus-begin
        proof {
            let gone = old(steps)@.subrange(prev as int, cur + 4);
            grids_without_a_part(old(steps)@, prev as int, cur + 4);
            grids_cut_one(gone, 2);
            assert(gone[2] == old(steps)@[cur + 1]);
            grids_with_one(less, prev + 3, vgridshift);
        }
        // verus-end
        return true;
    }
    false
}
// verus-mirror:end pipeline_rewrite_push_axes_units

// verus-mirror:start pipeline_rewrite_once
// prod: fn rewrite_once(steps: &mut Vec<Step>) -> bool {
// verus-begin
fn rewrite_once(steps: &mut Vec<Step>) -> (result: bool)
    requires
        sound(old(steps)@),
    ensures
        !result ==> *final(steps) == *old(steps),
        result ==> nearer(final(steps)@, old(steps)@),
{
// verus-end
    // prod: (1..steps.len()).any(|cur| {
    // verus-begin
    let length = steps.len();
    for cur in 1..length
        invariant
            *steps == *old(steps),
            length == steps@.len(),
            sound(steps@),
    {
        let applied =
    // verus-end
        rewrite_krovak_swu(steps, cur)
            || rewrite_grid_push_pop(steps, cur)
            || rewrite_push_axes_units(steps, cur)
        ; if applied { return true; } // verus
    // prod: })
    } false // verus
}
// verus-mirror:end pipeline_rewrite_once

// verus-mirror:start pipeline_adjacent_rule
// prod: fn adjacent_rule(steps: &mut Vec<Step>, cur: usize) -> Option<usize> {
// verus-begin
fn adjacent_rule(steps: &mut Vec<Step>, cur: usize) -> (result: Option<usize>)
    requires
        1 <= cur < old(steps)@.len() <= isize::MAX,
    ensures
        result matches Some(next) ==> 1 <= next && (final(steps)@.len() < old(steps)@.len() || final(steps)@.len()
            == old(steps)@.len() && next == cur + 1),
        result is None ==> *final(steps) == *old(steps),
{
// verus-end
    let prev = cur - 1;
    let len = steps.len();
    let is_last = cur + 1 == len;

    if !is_last
        && steps[cur].name == "longlat"
        && steps[cur].params.len() == 1
        && steps[cur].params[0].keyed("ellps")
    {
        steps.remove(cur);
        return Some(cur);
    }

    if let Some(next) = unitconvert_rewrite(steps, cur) {
        return Some(next);
    }

    let (p, c) = (&steps[prev], &steps[cur]);
    let plain = !p.inverted && !c.inverted;

    if c.name == "pop" && p.name == "push" && plain && one_param_same_key(p, c) {
        return Some(delete_pair(steps, prev));
    }
    if c.name == "push" && p.name == "pop" && plain && one_param_same_key(p, c) {
        return Some(delete_pair(steps, prev));
    }

    if !is_last
        && p.name == "unitconvert"
        && c.name == "axisswap"
        && is_order(c, "2,1")
        && steps[cur + 1].name == "unitconvert"
    {
        steps.swap(prev, cur);
        return Some(cur + 1);
    }

    if c.name == "axisswap" && p.name == "axisswap" && c.params.len() == 1 && p.params.len() == 1 {
        let (pp, cp) = (&p.params[0], &c.params[0]);
        if pp.is("order", "2,1") && cp.is("order", "2,1") {
            return Some(delete_pair(steps, prev));
        }
        if !p.inverted && !c.inverted && pp.is("order", "2,-1") && cp.is("order", "-2,1") {
            return Some(delete_pair(steps, prev));
        }
        if !p.inverted && !c.inverted && pp.is("order", "2,-1") && cp.is("order", "1,-2") {
            steps[prev].inverted = false;
            steps[prev].params[0].value = "2,1".to_owned();
            steps.remove(cur);
            return Some(cur);
        }
        let fold_to_1_minus_2 = (pp.is("order", "2,1") && !c.inverted && cp.is("order", "2,-1"))
            || (pp.is("order", "-2,1") && !p.inverted && cp.is("order", "2,1"));
        if fold_to_1_minus_2 {
            steps[prev].inverted = false;
            steps[prev].params[0].value = "1,-2".to_owned();
            steps.remove(cur);
            return Some(cur);
        }
    }

    if !is_last
        && p.name == "axisswap"
        && p.params.len() == 1
        && p.params[0].is("order", "2,1")
        && c.name == "unitconvert"
        && steps[cur + 1].name == "axisswap"
        && steps[cur + 1].params.len() == 1
        && steps[cur + 1].params[0].is("order", "2,1")
    {
        steps.remove(cur + 1);
        steps.remove(prev);
        return Some(back_up(prev));
    }

    // "set v_4=X" followed by "set v_4=X omit_fwd" is "set v_4=X"; "set v_4=X omit_inv" followed
    // by "set v_4=X" is "set v_4=X" (io.cpp:9461-9487).
    if plain && p.name == "set" && c.name == "set" && epoch_then_omit_fwd(p, c) {
        steps.remove(cur);
        return Some(cur);
    }
    if plain && p.name == "set" && c.name == "set" && omit_inv_then_epoch(p, c) {
        steps.remove(prev);
        return Some(prev.max(1));
    }

    if p.name == "cart"
        && c.name == "cart"
        && c.inverted != p.inverted
        && one_param_only(p)
        && one_param_only(c)
        && ((c.params[0].is("ellps", "WGS84") && p.params[0].is("ellps", "GRS80"))
            || (c.params[0].is("ellps", "GRS80") && p.params[0].is("ellps", "WGS84")))
    {
        return Some(delete_pair(steps, prev));
    }

    if p.name == "helmert" && c.name == "helmert" && p.params.len() == 3 && c.params.len() == 3 {
        if let Some(sum) = helmert_sum(p, c) {
            // prod: if sum == [0.0, 0.0, 0.0] {
            if is_zero(&sum) { // verus
                return Some(delete_pair(steps, prev));
            }
            let (left, values) = (&mut steps[prev], sum);
            left.inverted = false;
            // prod: for (index, (key, value)) in [("x", values[0]), ("y", values[1]), ("z", values[2])]
            // prod: .into_iter()
            // prod: .enumerate()
            // prod: {
            // verus-begin
            let named = [("x", values[0]), ("y", values[1]), ("z", values[2])];
            for index in 0..3
                invariant
                    left.params@.len() == 3,
                    named@.len() == 3,
            {
                let (key, value) = named[index];
            // verus-end
                left.params[index] = Param {
                    key: key.to_owned(),
                    value: g15(value),
                };
            }
            steps.remove(cur);
            return Some(cur);
        }
    }

    if p.name == "helmert"
        && c.name == "helmert"
        && c.inverted == p.inverted
        && same_keys(p, c)
        && rotations_cancel_same_direction(p, c)
    {
        return Some(delete_pair(steps, prev));
    }

    if p.name == "helmert"
        && c.name == "helmert"
        && c.inverted != p.inverted
        && same_keys(p, c)
        && rotations_cancel_opposite_direction(p, c)
    {
        return Some(delete_pair(steps, prev));
    }

    if p.name == c.name && c.inverted != p.inverted && same_params(p, c) {
        return Some(delete_pair(steps, prev));
    }

    None
}
// verus-mirror:end pipeline_adjacent_rule

// verus-mirror:start pipeline_unitconvert_rewrite
// prod: fn unitconvert_rewrite(steps: &mut Vec<Step>, cur: usize) -> Option<usize> {
// verus-begin
fn unitconvert_rewrite(steps: &mut Vec<Step>, cur: usize) -> (result: Option<usize>)
    requires
        1 <= cur < old(steps)@.len() <= isize::MAX,
    ensures
        result matches Some(next) ==> 1 <= next && final(steps)@.len() < old(steps)@.len(),
        result is None ==> *final(steps) == *old(steps),
{
// verus-end
    let prev = cur - 1;
    let (p, c) = (&steps[prev], &steps[cur]);
    if p.name != "unitconvert" || c.name != "unitconvert" || p.inverted || c.inverted {
        return None;
    }
    if xy_pair_cancels(p, c, "xy_in", "xy_out") || xy_pair_cancels(p, c, "z_in", "z_out") {
        return Some(delete_pair(steps, prev));
    }
    if p.params.len() == 4 && c.params.len() == 4 && xyz_pair_cancels(p, c) {
        return Some(delete_pair(steps, prev));
    }
    unitconvert_merge(steps, cur)
}
// verus-mirror:end pipeline_unitconvert_rewrite

// verus-mirror:start pipeline_unitconvert_merge
// prod: fn unitconvert_merge(steps: &mut Vec<Step>, cur: usize) -> Option<usize> {
// verus-begin
fn unitconvert_merge(steps: &mut Vec<Step>, cur: usize) -> (result: Option<usize>)
    requires
        1 <= cur < old(steps)@.len() <= isize::MAX,
    ensures
        result matches Some(next) ==> 1 <= next && final(steps)@.len() < old(steps)@.len(),
        result is None ==> *final(steps) == *old(steps),
{
// verus-end
    let prev = cur - 1;
    let (p, c) = (&steps[prev], &steps[cur]);
    // prod: let is_xy =
    // prod: |s: &Step| s.params.len() == 2 && s.params[0].keyed("xy_in") && s.params[1].keyed("xy_out");
    // verus-begin
    let is_xy = |s: &Step| -> (kept: bool)
        ensures kept ==> s.params@.len() == 2,
        { s.params.len() == 2 && s.params[0].keyed("xy_in") && s.params[1].keyed("xy_out") };
    // verus-end
    // prod: let is_z =
    // prod: |s: &Step| s.params.len() == 2 && s.params[0].keyed("z_in") && s.params[1].keyed("z_out");
    // verus-begin
    let is_z = |s: &Step| -> (kept: bool)
        ensures kept ==> s.params@.len() == 2,
        { s.params.len() == 2 && s.params[0].keyed("z_in") && s.params[1].keyed("z_out") };
    // verus-end
    // prod: let is_xyz = |s: &Step| s.params.len() == 4 && unitconvert_xyz_keys(&s.params);
    // verus-begin
    let is_xyz = |s: &Step| -> (kept: bool)
        ensures kept ==> s.params@.len() == 4,
        { s.params.len() == 4 && unitconvert_xyz_keys(&s.params) };
    // verus-end
    // prod: let value = |s: &Step, index: usize| s.params[index].value.clone();
    // verus-begin
    let value = |s: &Step, index: usize| -> String
        requires index < s.params@.len(),
        { s.params[index].value.clone() };
    // verus-end
    let pair = |key: &str, value: String| Param {
        key: key.to_owned(),
        value,
    };

    if is_z(c) && is_xy(p) {
        let merged = vec![
            pair("xy_in", value(p, 0)),
            pair("z_in", value(c, 0)),
            pair("xy_out", value(p, 1)),
            pair("z_out", value(c, 1)),
        ];
        return Some(merge_into_cur(steps, prev, merged));
    }
    if is_z(p) && is_xy(c) {
        let merged = vec![
            pair("xy_in", value(c, 0)),
            pair("z_in", value(p, 0)),
            pair("xy_out", value(c, 1)),
            pair("z_out", value(p, 1)),
        ];
        return Some(merge_into_cur(steps, prev, merged));
    }

    if is_xyz(c) && is_xy(p) && value(c, 0) == value(p, 1) && value(c, 2) == value(p, 0) {
        return Some(keep_z_only(steps, prev, value(c, 1), value(c, 3)));
    }
    if is_xyz(p) && is_xy(c) && value(p, 0) == value(c, 1) && value(p, 2) == value(c, 0) {
        return Some(keep_z_only(steps, prev, value(p, 1), value(p, 3)));
    }

    if is_xyz(p) && is_z(c) && value(p, 3) == value(c, 0) {
        let merged = vec![
            pair("xy_in", value(p, 0)),
            pair("z_in", value(p, 1)),
            pair("xy_out", value(p, 2)),
            pair("z_out", value(c, 1)),
        ];
        return Some(merge_into_cur(steps, prev, merged));
    }
    if is_z(p) && is_xyz(c) && value(p, 1) == value(c, 1) {
        let merged = vec![
            pair("xy_in", value(c, 0)),
            pair("z_in", value(p, 0)),
            pair("xy_out", value(c, 2)),
            pair("z_out", value(c, 3)),
        ];
        return Some(merge_into_cur(steps, prev, merged));
    }
    if is_xyz(p) && is_xy(c) && value(p, 2) == value(c, 0) {
        let merged = vec![
            pair("xy_in", value(p, 0)),
            pair("z_in", value(p, 1)),
            pair("xy_out", value(c, 1)),
            pair("z_out", value(p, 3)),
        ];
        return Some(merge_into_cur(steps, prev, merged));
    }
    if is_xyz(p) && is_xyz(c) && value(p, 2) == value(c, 0) && value(c, 1) == value(c, 3) {
        let merged = vec![
            pair("xy_in", value(p, 0)),
            pair("z_in", value(p, 1)),
            pair("xy_out", value(c, 2)),
            pair("z_out", value(p, 3)),
        ];
        return Some(merge_into_cur(steps, prev, merged));
    }
    if is_xyz(p) && is_xyz(c) && value(p, 1) == value(p, 3) && value(c, 0) == value(p, 2) {
        let merged = vec![
            pair("xy_in", value(p, 0)),
            pair("z_in", value(c, 1)),
            pair("xy_out", value(c, 2)),
            pair("z_out", value(c, 3)),
        ];
        return Some(merge_into_cur(steps, prev, merged));
    }
    None
}
// verus-mirror:end pipeline_unitconvert_merge

// verus-mirror:start pipeline_merge_into_cur
// prod: fn merge_into_cur(steps: &mut Vec<Step>, prev: usize, merged: Vec<Param>) -> usize {
// verus-begin
fn merge_into_cur(steps: &mut Vec<Step>, prev: usize, merged: Vec<Param>) -> (result: usize)
    requires
        prev + 1 < old(steps)@.len() <= isize::MAX,
    ensures
        1 <= result,
        final(steps)@.len() < old(steps)@.len(),
{
// verus-end
    steps[prev + 1].params = merged;
    steps.remove(prev);
    back_up(prev)
}
// verus-mirror:end pipeline_merge_into_cur

// verus-mirror:start pipeline_keep_z_only
// prod: fn keep_z_only(steps: &mut Vec<Step>, prev: usize, z_in: String, z_out: String) -> usize {
// verus-begin
fn keep_z_only(steps: &mut Vec<Step>, prev: usize, z_in: String, z_out: String) -> (result: usize)
    requires
        prev + 1 < old(steps)@.len() <= isize::MAX,
    ensures
        1 <= result,
        final(steps)@.len() < old(steps)@.len(),
{
// verus-end
    if z_in == z_out {
        return delete_pair(steps, prev);
    }
    let merged = vec![
        Param {
            key: "z_in".to_owned(),
            value: z_in,
        },
        Param {
            key: "z_out".to_owned(),
            value: z_out,
        },
    ];
    merge_into_cur(steps, prev, merged)
}
// verus-mirror:end pipeline_keep_z_only

// verus-mirror:start pipeline_delete_pair
// prod: fn delete_pair(steps: &mut Vec<Step>, prev: usize) -> usize {
// verus-begin
fn delete_pair(steps: &mut Vec<Step>, prev: usize) -> (result: usize)
    requires
        prev + 1 < old(steps)@.len() <= isize::MAX,
    ensures
        1 <= result,
        final(steps)@.len() < old(steps)@.len(),
{
// verus-end
    // prod: steps.drain(prev..=prev + 1);
    take_out(steps, prev, prev + 2); // verus
    back_up(prev)
}
// verus-mirror:end pipeline_delete_pair

// verus-mirror:start pipeline_back_up
// prod: fn back_up(position: usize) -> usize {
// verus-begin
fn back_up(position: usize) -> (result: usize)
    ensures
        1 <= result <= position + 1,
{
// verus-end
    // prod: position.saturating_sub(1).max(1)
    if position <= 1 { 1 } else { position - 1 } // verus
}
// verus-mirror:end pipeline_back_up

// verus-mirror:start pipeline_one_param_only
// prod: fn one_param_only(step: &Step) -> bool {
// verus-begin
fn one_param_only(step: &Step) -> (result: bool)
    ensures
        result ==> step.params@.len() == 1,
{
// verus-end
    step.params.len() == 1
}
// verus-mirror:end pipeline_one_param_only

// verus-mirror:start pipeline_epoch_then_omit_fwd
// prod: fn epoch_then_omit_fwd(p: &Step, c: &Step) -> bool {
// verus-begin
fn epoch_then_omit_fwd(p: &Step, c: &Step) -> (result: bool)
{
// verus-end
    p.params.len() == 1
        && c.params.len() == 2
        && p.params[0].keyed("v_4")
        && c.params[0].keyed("v_4")
        && c.params[1].is("omit_fwd", "")
        && p.params[0].value == c.params[0].value
}
// verus-mirror:end pipeline_epoch_then_omit_fwd

// verus-mirror:start pipeline_omit_inv_then_epoch
// prod: fn omit_inv_then_epoch(p: &Step, c: &Step) -> bool {
// verus-begin
fn omit_inv_then_epoch(p: &Step, c: &Step) -> (result: bool)
{
// verus-end
    p.params.len() == 2
        && c.params.len() == 1
        && p.params[0].keyed("v_4")
        && c.params[0].keyed("v_4")
        && p.params[1].is("omit_inv", "")
        && p.params[0].value == c.params[0].value
}
// verus-mirror:end pipeline_omit_inv_then_epoch

// verus-mirror:start pipeline_one_param_same_key
// prod: fn one_param_same_key(p: &Step, c: &Step) -> bool {
// verus-begin
fn one_param_same_key(p: &Step, c: &Step) -> (result: bool)
{
// verus-end
    p.params.len() == 1 && c.params.len() == 1 && p.params[0].key == c.params[0].key
}
// verus-mirror:end pipeline_one_param_same_key

// verus-mirror:start pipeline_is_order
// prod: fn is_order(step: &Step, order: &str) -> bool {
// verus-begin
fn is_order(step: &Step, order: &str) -> (result: bool)
{
// verus-end
    step.name == "axisswap" && step.params.len() == 1 && step.params[0].is("order", order)
}
// verus-mirror:end pipeline_is_order

// verus-mirror:start pipeline_xy_pair_cancels
// prod: fn xy_pair_cancels(p: &Step, c: &Step, in_key: &str, out_key: &str) -> bool {
// verus-begin
fn xy_pair_cancels(p: &Step, c: &Step, in_key: &str, out_key: &str) -> (result: bool)
{
// verus-end
    p.params.len() == 2
        && c.params.len() == 2
        && c.params[0].keyed(in_key)
        && p.params[0].keyed(in_key)
        && c.params[1].keyed(out_key)
        && p.params[1].keyed(out_key)
        && c.params[0].value == p.params[1].value
        && c.params[1].value == p.params[0].value
}
// verus-mirror:end pipeline_xy_pair_cancels

// verus-mirror:start pipeline_xyz_pair_cancels
// prod: fn xyz_pair_cancels(p: &Step, c: &Step) -> bool {
// verus-begin
fn xyz_pair_cancels(p: &Step, c: &Step) -> (result: bool)
    requires
        p.params@.len() == 4,
        c.params@.len() == 4,
{
// verus-end
    p.params[0].keyed("xy_in")
        && c.params[0].keyed("xy_in")
        && p.params[1].keyed("z_in")
        && c.params[1].keyed("z_in")
        && p.params[2].keyed("xy_out")
        && c.params[2].keyed("xy_out")
        && p.params[3].keyed("z_out")
        && c.params[3].keyed("z_out")
        && c.params[0].value == p.params[2].value
        && c.params[1].value == p.params[3].value
        && c.params[2].value == p.params[0].value
        && c.params[3].value == p.params[1].value
}
// verus-mirror:end pipeline_xyz_pair_cancels

// verus-mirror:start pipeline_helmert_sum
// prod: fn helmert_sum(p: &Step, c: &Step) -> Option<[f64; 3]> {
// verus-begin
fn helmert_sum(p: &Step, c: &Step) -> (result: Option<[f64; 3]>)
{
// verus-end
    // prod: let sign_p = if p.inverted { -1.0 } else { 1.0 };
    let sign_p = if p.inverted { minus(1.0) } else { 1.0 }; // verus
    // prod: let sign_c = if c.inverted { -1.0 } else { 1.0 };
    let sign_c = if c.inverted { minus(1.0) } else { 1.0 }; // verus
    let mut sum = [0.0; 3];
    // prod: for (slot, key) in ["x", "y", "z"].into_iter().enumerate() {
    // verus-begin
    let keys = ["x", "y", "z"];
    for slot in 0..3
        invariant
            keys@.len() == 3,
    {
        let key = keys[slot];
    // verus-end
        let left = value_of(p, key)?;
        let right = value_of(c, key)?;
        sum[slot] = sign_p * left + sign_c * right;
    }
    Some(sum)
}
// verus-mirror:end pipeline_helmert_sum

struct PipelineFormatter {
    steps: Vec<Step>,
    optimize_units: bool,
    inversions: Vec<usize>,
}

#[verifier::external_body]
fn swap_omitted_directions(step: &mut Step) {
    unimplemented!()
}

#[verifier::external_body]
fn reverse_from(steps: &mut Vec<Step>, start: usize)
    requires
        start <= old(steps)@.len(),
    ensures
        final(steps)@.len() == old(steps)@.len(),
{
    steps[start..].reverse();
}

impl PipelineFormatter {
    spec fn wf(self) -> bool {
        forall|i: int| 0 <= i < self.inversions@.len() ==> (#[trigger] self.inversions@[i]) <= self.steps@.len()
    }

    // verus-mirror:start pipeline_start_inversion
    // prod: pub(crate) fn start_inversion(&mut self) {
    // verus-begin
    fn start_inversion(&mut self)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
    {
    // verus-end
        self.inversions.push(self.steps.len());
    }
    // verus-mirror:end pipeline_start_inversion

    // verus-mirror:start pipeline_stop_inversion
    // prod: pub(crate) fn stop_inversion(&mut self) {
    // verus-begin
    fn stop_inversion(&mut self)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
    {
    // verus-end
        let Some(start) = self.inversions.pop() else {
            return;
        };
        // prod: for step in &mut self.steps[start..] {
        // verus-begin
        let length = self.steps.len();
        for at in start..length
            invariant
                length == self.steps@.len(),
                self.wf(),
        {
            let step = &mut self.steps[at];
        // verus-end
            step.inverted = !step.inverted;
            swap_omitted_directions(step);
        }
        // prod: self.steps[start..].reverse();
        reverse_from(&mut self.steps, start); // verus
    }
    // verus-mirror:end pipeline_stop_inversion

    // verus-mirror:start pipeline_drop_noops
    // prod: fn drop_noops(&mut self) {
    // verus-begin
    fn drop_noops(&mut self)
        requires
            old(self).steps@.len() <= isize::MAX,
    {
    // verus-end
        let mut index = 0;
        while index < self.steps.len()
            // verus-begin
            invariant
                index <= self.steps@.len() <= isize::MAX,
            decreases self.steps@.len() - index,
            // verus-end
        {
            let len = self.steps.len();
            let step = &self.steps[index];
            let remove = (step.name == "helmert" && zero_helmert(&step.params))
                || (self.optimize_units && identity_unitconvert(step))
                || (step.name == "noop" && len > 1);
            if remove {
                self.steps.remove(index);
                continue;
            }
            let step = &mut self.steps[index];
            if step.inverted && step.name == "push" {
                step.name = "pop".to_owned();
                step.inverted = false;
            } else if step.inverted && step.name == "pop" {
                step.name = "push".to_owned();
                step.inverted = false;
            }
            index += 1;
        }
    }
    // verus-mirror:end pipeline_drop_noops

    // verus-mirror:start pipeline_rewrite_patterns
    // prod: fn rewrite_patterns(&mut self) {
    // verus-begin
    fn rewrite_patterns(&mut self)
        requires
            sound(old(self).steps@),
    {
    // verus-end
        // prod: while rewrite_once(&mut self.steps) {}
        // verus-begin
        loop
            invariant
                sound(self.steps@),
            decreases grids(self.steps@), self.steps@.len(),
        {
            if !rewrite_once(&mut self.steps) {
                break;
            }
        }
        // verus-end
    }
    // verus-mirror:end pipeline_rewrite_patterns

    // verus-mirror:start pipeline_merge_adjacent
    // prod: fn merge_adjacent(&mut self) {
    // verus-begin
    fn merge_adjacent(&mut self)
        requires
            old(self).steps@.len() <= isize::MAX,
    {
    // verus-end
        let mut cur = 1;
        while cur < self.steps.len()
            // verus-begin
            invariant
                1 <= cur,
                self.steps@.len() <= isize::MAX,
            decreases self.steps@.len(), self.steps@.len() - cur,
            // verus-end
        {
            cur = match adjacent_rule(&mut self.steps, cur) {
                Some(next) => next,
                None => cur + 1,
            };
        }
    }
    // verus-mirror:end pipeline_merge_adjacent
}

} // verus!

fn main() {}
