use vstd::prelude::*;

verus! {

// verus-mirror:start threshold
const THRESHOLD: usize = 16;
// verus-mirror:end threshold

broadcast use vstd::seq_lib::group_to_multiset_ensures;

pub assume_specification[ <usize>::ilog2 ](n: usize) -> (r: u32)
    requires
        n > 0,
    ensures
        r < usize::BITS,
;

spec fn counting(len: nat) -> Seq<usize> {
    Seq::new(len, |i: int| i as usize)
}

#[verifier::external_body]
fn every_index(len: usize) -> (order: Vec<usize>)
    ensures
        order@ == counting(len as nat),
{
    (0..len).collect()
}

#[verifier::prophetic]
spec fn never_less<F: Fn(usize, usize) -> bool>(less: F, a: usize, b: usize) -> bool {
    !call_ensures(less, (a, b), true)
}

#[verifier::prophetic]
spec fn fair<F: Fn(usize, usize) -> bool>(less: F) -> bool {
    forall|a: usize, b: usize|
        #![trigger call_ensures(less, (a, b), true)]
        !(call_ensures(less, (a, b), true) && (call_ensures(less, (a, b), false) || call_ensures(less, (b, a), true)))
}

#[verifier::prophetic]
spec fn sound<F: Fn(usize, usize) -> bool>(less: F, s: Seq<usize>) -> bool {
    &&& fair(less)
    &&& forall|a: usize, b: usize| a < s.len() && b < s.len() ==> #[trigger] call_requires(less, (a, b))
    &&& forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] < s.len()
}

spec fn moved(a: Seq<usize>, b: Seq<usize>, first: int, last: int) -> bool {
    &&& 0 <= first <= last <= a.len()
    &&& a.len() == b.len()
    &&& forall|i: int| 0 <= i < a.len() && !(first <= i < last) ==> a[i] == #[trigger] b[i]
    &&& a.subrange(first, last).to_multiset() == b.subrange(first, last).to_multiset()
}

#[verifier::prophetic]
spec fn stopped<F: Fn(usize, usize) -> bool>(less: F, s: Seq<usize>, first: int, i: int) -> bool {
    exists|j: int| first <= j < i && never_less(less, s[i], #[trigger] s[j])
}

#[verifier::prophetic]
spec fn guarded<F: Fn(usize, usize) -> bool>(less: F, s: Seq<usize>, first: int, from: int, last: int) -> bool {
    forall|i: int| from <= i < last ==> #[trigger] stopped(less, s, first, i)
}

#[verifier::prophetic]
spec fn root_beaten<F: Fn(usize, usize) -> bool>(less: F, s: Seq<usize>, first: int, last: int) -> bool {
    exists|j: int| first < j < last && never_less(less, s[first], #[trigger] s[j])
}

proof fn moved_find(a: Seq<usize>, b: Seq<usize>, first: int, last: int, i: int) -> (j: int)
    requires
        moved(a, b, first, last),
        first <= i < last,
    ensures
        first <= j < last,
        b[j] == a[i],
{
    let sa = a.subrange(first, last);
    let sb = b.subrange(first, last);
    assert(sa[i - first] == a[i]);
    assert(sa.contains(a[i]));
    assert(sa.to_multiset().count(a[i]) > 0);
    assert(sb.contains(a[i]));
    let k = choose|k: int| 0 <= k < sb.len() && sb[k] == a[i];
    k + first
}

proof fn moved_sym(a: Seq<usize>, b: Seq<usize>, first: int, last: int)
    requires
        moved(a, b, first, last),
    ensures
        moved(b, a, first, last),
{
    assert forall|i: int| 0 <= i < b.len() && !(first <= i < last) implies b[i] == #[trigger] a[i] by {
        assert(a[i] == b[i]);
    }
}

proof fn moved_sound<F: Fn(usize, usize) -> bool>(less: F, a: Seq<usize>, b: Seq<usize>, first: int, last: int)
    requires
        moved(a, b, first, last),
        sound(less, a),
    ensures
        sound(less, b),
{
    moved_sym(a, b, first, last);
    assert forall|i: int| 0 <= i < b.len() implies #[trigger] b[i] < b.len() by {
        if first <= i < last {
            let j = moved_find(b, a, first, last, i);
            assert(a[j] < a.len());
        } else {
            assert(a[i] < a.len());
        }
    }
}

proof fn moved_trans(a: Seq<usize>, b: Seq<usize>, c: Seq<usize>, first: int, last: int)
    requires
        moved(a, b, first, last),
        moved(b, c, first, last),
    ensures
        moved(a, c, first, last),
{
    assert forall|i: int| 0 <= i < a.len() && !(first <= i < last) implies a[i] == #[trigger] c[i] by {
        assert(a[i] == b[i]);
    }
}

proof fn moved_widen(a: Seq<usize>, b: Seq<usize>, first: int, last: int, low: int, high: int)
    requires
        moved(a, b, first, last),
        0 <= low <= first,
        last <= high <= a.len(),
    ensures
        moved(a, b, low, high),
{
    let pre = a.subrange(low, first);
    let post = a.subrange(last, high);
    let ma = a.subrange(first, last);
    let mb = b.subrange(first, last);
    assert(pre =~= b.subrange(low, first));
    assert(post =~= b.subrange(last, high));
    assert(a.subrange(low, high) =~= pre + ma + post);
    assert(b.subrange(low, high) =~= pre + mb + post);
    vstd::seq_lib::lemma_multiset_commutative(pre, ma);
    vstd::seq_lib::lemma_multiset_commutative(pre, mb);
    vstd::seq_lib::lemma_multiset_commutative(pre + ma, post);
    vstd::seq_lib::lemma_multiset_commutative(pre + mb, post);
}

proof fn moved_swap(a: Seq<usize>, i: int, j: int, first: int, last: int)
    requires
        0 <= first <= i < last,
        first <= j < last <= a.len(),
    ensures
        moved(a, a.update(i, a[j]).update(j, a[i]), first, last),
{
    let b = a.update(i, a[j]).update(j, a[i]);
    let sa = a.subrange(first, last);
    let step = sa.update(i - first, sa[j - first]);
    assert(b.subrange(first, last) =~= step.update(j - first, sa[i - first]));
    vstd::seq_lib::to_multiset_update(sa, i - first, sa[j - first]);
    vstd::seq_lib::to_multiset_update(step, j - first, sa[i - first]);
    assert(b.subrange(first, last).to_multiset() =~= sa.to_multiset());
}

proof fn hole_moves(a: Seq<usize>, hole: int, next: int, value: usize, first: int, last: int)
    requires
        0 <= first <= hole < last,
        first <= next < last <= a.len(),
    ensures
        moved(a.update(hole, value), a.update(hole, a[next]).update(next, value), first, last),
{
    let s = a.update(hole, value);
    moved_swap(s, hole, next, first, last);
    if hole != next {
        assert(s.update(hole, s[next]).update(next, s[hole]) =~= a.update(hole, a[next]).update(next, value));
    } else {
        assert(s.update(hole, s[next]).update(next, s[hole]) =~= a.update(hole, a[next]).update(next, value));
    }
}

proof fn guarded_moved<F: Fn(usize, usize) -> bool>(
    less: F,
    a: Seq<usize>,
    b: Seq<usize>,
    first: int,
    middle: int,
    from: int,
    last: int,
)
    requires
        moved(a, b, first, middle),
        middle <= from,
        last <= a.len(),
        guarded(less, a, first, from, last),
    ensures
        guarded(less, b, first, from, last),
{
    assert forall|i: int| from <= i < last implies #[trigger] stopped(less, b, first, i) by {
        assert(stopped(less, a, first, i));
        let j = choose|j: int| first <= j < i && never_less(less, a[i], #[trigger] a[j]);
        assert(a[i] == b[i]);
        if j < middle {
            let k = moved_find(a, b, first, middle, j);
            assert(never_less(less, b[i], b[k]));
        } else {
            assert(a[j] == b[j]);
            assert(never_less(less, b[i], b[j]));
        }
    }
}

#[verifier::prophetic]
spec fn spare<F: Fn(usize, usize) -> bool>(less: F, s: Seq<usize>, first: int, len: int, hole: int) -> bool {
    exists|w: int| 0 < w < len && w != hole && never_less(less, s[first], #[trigger] s[first + w])
}

proof fn filled<F: Fn(usize, usize) -> bool>(
    less: F,
    start: Seq<usize>,
    done: Seq<usize>,
    first: int,
    len: int,
    hole: int,
    next: int,
    value: usize,
    goal: Seq<usize>,
)
    requires
        0 <= first,
        first + len <= start.len(),
        0 <= hole < len,
        0 <= next < len,
        hole != next,
        done == start.update(first + hole, start[first + next]),
        sound(less, start),
        moved(goal, start.update(first + hole, value), first, first + len),
    ensures
        sound(less, done),
        moved(goal, done.update(first + next, value), first, first + len),
        hole > 0 && next > 0 && spare(less, start, first, len, hole) ==> spare(less, done, first, len, next),
{
    hole_moves(start, first + hole, first + next, value, first, first + len);
    moved_trans(goal, start.update(first + hole, value), done.update(first + next, value), first, first + len);
    assert(start[first + next] < start.len());
    if hole > 0 && next > 0 && spare(less, start, first, len, hole) {
        let w = choose|w: int| 0 < w < len && w != hole && never_less(less, start[first], #[trigger] start[first + w]);
        let v = if w == next { hole } else { w };
        assert(done[first] == start[first]);
        assert(done[first + v] == start[first + w]);
    }
}

proof fn rotated(a: Seq<usize>, b: Seq<usize>, index: int)
    requires
        0 <= index < a.len(),
        b.len() == a.len(),
        b[0] == a[index],
        forall|i: int| 0 < i <= index ==> #[trigger] b[i] == a[i - 1],
        forall|i: int| index < i < a.len() ==> #[trigger] b[i] == a[i],
    ensures
        moved(a, b, 0, index + 1),
{
    let x = seq![a[index]];
    let rest = a.subrange(0, index);
    assert(a.subrange(0, index + 1) =~= rest + x);
    assert(b.subrange(0, index + 1) =~= x + rest);
    vstd::seq_lib::lemma_multiset_commutative(rest, x);
    vstd::seq_lib::lemma_multiset_commutative(x, rest);
    assert(a.subrange(0, index + 1).to_multiset() =~= b.subrange(0, index + 1).to_multiset());
}

// verus-mirror:start sorted_indices
pub(crate) fn sorted_indices(len: usize, less: impl Fn(usize, usize) -> bool) -> (result: Vec<usize>) // verus
    // prod: pub(crate) fn sorted_indices(len: usize, less: impl Fn(usize, usize) -> bool) -> Vec<usize>
    // verus-begin
    requires
        fair(less),
        forall|a: usize, b: usize| a < len && b < len ==> #[trigger] call_requires(less, (a, b)),
    ensures
        result@.len() == len,
        result@.to_multiset() == counting(len as nat).to_multiset(),
        forall|index: usize| index < len ==> #[trigger] result@.contains(index),
        result@.no_duplicates(),
    // verus-end
{
    // prod: let mut order: Vec<usize> = (0..len).collect();
    let mut order: Vec<usize> = every_index(len); // verus
    if len > 1 {
        let depth = usize::try_from(2 * len.ilog2()).unwrap_or(usize::MAX);
        let mut sorter = Sorter {
            order: &mut order,
            less: &less,
        };
        sorter.introsort_loop(0, len, depth);
        sorter.final_insertion_sort(len);
        // verus-begin
        proof {
            let whole = counting(len as nat);
            let done = sorter.order@;
            assert(whole.subrange(0, len as int) =~= whole);
            assert(done.subrange(0, len as int) =~= done);
        }
        // verus-end
    }
    // verus-begin
    proof {
        let whole = counting(len as nat);
        assert(order@.to_multiset() == whole.to_multiset());
        assert forall|index: usize| index < len implies #[trigger] order@.contains(index) by {
            assert(whole[index as int] == index);
            assert(whole.contains(index));
            assert(whole.to_multiset().count(index) > 0);
        }
        assert(whole.no_duplicates());
        whole.lemma_multiset_has_no_duplicates();
        order@.lemma_multiset_has_no_duplicates_conv();
    }
    // verus-end
    order
}
// verus-mirror:end sorted_indices

// verus-mirror:start sorter
struct Sorter<'a, F: Fn(usize, usize) -> bool> {
    order: &'a mut [usize],
    less: &'a F,
}

impl<F: Fn(usize, usize) -> bool> Sorter<'_, F> {
    // verus-begin
    spec fn elements(self) -> Seq<usize> {
        self.order@
    }

    #[verifier::prophetic]
    spec fn wf(self) -> bool {
        sound(*self.less, self.order@)
    }
    // verus-end

    // prod: fn lt(&self, left: usize, right: usize) -> bool {
    // verus-begin
    fn lt(&self, left: usize, right: usize) -> (result: bool)
        requires
            self.wf(),
            left < self.elements().len(),
            right < self.elements().len(),
        ensures
            result == !never_less(*self.less, self.elements()[left as int], self.elements()[right as int]),
            result ==> never_less(*self.less, self.elements()[right as int], self.elements()[left as int]),
    {
    // verus-end
        (self.less)(self.order[left], self.order[right])
    }

    #[verifier::loop_isolation(false)] // verus
    fn introsort_loop(&mut self, first: usize, mut last: usize, mut depth: usize)
        // verus-begin
        requires
            old(self).wf(),
            first <= last <= old(self).elements().len(),
        ensures
            final(self).wf(),
            final(self).less == old(self).less,
            final(final(self).order)@ == final(old(self).order)@,
            moved(old(self).elements(), final(self).elements(), first as int, last as int),
            guarded(*final(self).less, final(self).elements(), first as int, first + 16, last as int),
        decreases depth,
        // verus-end
    {
        let ghost end = last; // verus
        let ghost allowed = depth; // verus
        let ghost before = self.elements(); // verus
        while last - first > THRESHOLD
            // verus-begin
            invariant
                self.wf(),
                self.less == old(self).less,
                final(self.order)@ == final(old(self).order)@,
                before == old(self).elements(),
                first <= last <= end <= self.elements().len(),
                depth <= allowed,
                moved(before, self.elements(), first as int, end as int),
                guarded(*self.less, self.elements(), first as int, last as int, end as int),
            decreases last,
            // verus-end
        {
            let ghost start = self.elements(); // verus
            if depth == 0 {
                self.partial_sort(first, last);
                // verus-begin
                proof {
                    let done = self.elements();
                    guarded_moved(*self.less, start, done, first as int, last as int, last as int, end as int);
                    moved_widen(start, done, first as int, last as int, first as int, end as int);
                    moved_trans(before, start, done, first as int, end as int);
                }
                // verus-end
                return;
            }
            depth -= 1;
            let cut = self.unguarded_partition_pivot(first, last);
            let ghost split = self.elements(); // verus
            self.introsort_loop(cut, last, depth);
            // verus-begin
            proof {
                let done = self.elements();
                let less = *self.less;
                moved_sym(split, done, cut as int, last as int);
                assert forall|i: int| cut <= i < last implies #[trigger] stopped(less, done, first as int, i) by {
                    let j = moved_find(done, split, cut as int, last as int, i);
                    assert(done[first as int] == split[first as int]);
                    assert(never_less(less, split[j], split[first as int]));
                    assert(never_less(less, done[i], done[first as int]));
                }
                moved_widen(split, done, cut as int, last as int, first as int, last as int);
                moved_trans(start, split, done, first as int, last as int);
                guarded_moved(less, start, done, first as int, last as int, last as int, end as int);
                moved_widen(start, done, first as int, last as int, first as int, end as int);
                moved_trans(before, start, done, first as int, end as int);
            }
            // verus-end
            last = cut;
        }
    }

    // prod: fn unguarded_partition_pivot(&mut self, first: usize, last: usize) -> usize {
    // verus-begin
    fn unguarded_partition_pivot(&mut self, first: usize, last: usize) -> (cut: usize)
        requires
            old(self).wf(),
            first + 16 < last <= old(self).elements().len(),
        ensures
            final(self).wf(),
            final(self).less == old(self).less,
            final(final(self).order)@ == final(old(self).order)@,
            first < cut < last,
            moved(old(self).elements(), final(self).elements(), first as int, last as int),
            forall|i: int| cut <= i < last ==>
                never_less(*final(self).less, #[trigger] final(self).elements()[i], final(self).elements()[first as int]),
    {
    // verus-end
        let ghost before = self.elements(); // verus
        let mid = first + (last - first) / 2;
        self.move_median_to_first(first, first + 1, mid, last - 1);
        // verus-begin
        let ghost ready = self.elements();
        let cut =
        // verus-end
        self.unguarded_partition(first + 1, last, first)
        // verus-begin
        ;
        proof {
            let done = self.elements();
            moved_widen(ready, done, first + 1, last as int, first as int, last as int);
            moved_trans(before, ready, done, first as int, last as int);
        }
        cut
        // verus-end
    }

    fn move_median_to_first(&mut self, result: usize, a: usize, b: usize, c: usize)
        // verus-begin
        requires
            old(self).wf(),
            result < a < b < c < old(self).elements().len(),
        ensures
            final(self).wf(),
            final(self).less == old(self).less,
            final(final(self).order)@ == final(old(self).order)@,
            moved(old(self).elements(), final(self).elements(), result as int, c + 1),
            exists|g: int| a <= g <= c
                && never_less(*final(self).less, #[trigger] final(self).elements()[g], final(self).elements()[result as int]),
            exists|h: int| a <= h <= c
                && never_less(*final(self).less, final(self).elements()[result as int], #[trigger] final(self).elements()[h]),
        // verus-end
    {
        // verus-begin
        let ghost s = self.elements();
        let ghost less = *self.less;
        proof {
            moved_swap(s, result as int, a as int, result as int, c + 1);
            moved_swap(s, result as int, b as int, result as int, c + 1);
            moved_swap(s, result as int, c as int, result as int, c + 1);
        }
        // verus-end
        if self.lt(a, b) {
            if self.lt(b, c) {
                self.order.swap(result, b);
                assert(self.elements()[a as int] == s[a as int] && self.elements()[c as int] == s[c as int]); // verus
            } else if self.lt(a, c) {
                self.order.swap(result, c);
                assert(self.elements()[a as int] == s[a as int] && self.elements()[b as int] == s[b as int]); // verus
            } else {
                self.order.swap(result, a);
                assert(self.elements()[b as int] == s[b as int] && self.elements()[c as int] == s[c as int]); // verus
            }
        } else if self.lt(a, c) {
            self.order.swap(result, a);
            assert(self.elements()[b as int] == s[b as int] && self.elements()[c as int] == s[c as int]); // verus
        } else if self.lt(b, c) {
            self.order.swap(result, c);
            assert(self.elements()[a as int] == s[a as int] && self.elements()[b as int] == s[b as int]); // verus
        } else {
            self.order.swap(result, b);
            assert(self.elements()[a as int] == s[a as int] && self.elements()[c as int] == s[c as int]); // verus
        }
        proof { moved_sound(less, s, self.elements(), result as int, c + 1); } // verus
    }

    // prod: fn unguarded_partition(&mut self, mut first: usize, mut last: usize, pivot: usize) -> usize {
    // verus-begin
    fn unguarded_partition(&mut self, mut first: usize, mut last: usize, pivot: usize) -> (cut: usize)
        requires
            old(self).wf(),
            pivot < first < last <= old(self).elements().len(),
            exists|g: int| first <= g < last
                && never_less(*old(self).less, #[trigger] old(self).elements()[g], old(self).elements()[pivot as int]),
            exists|h: int| first <= h < last
                && never_less(*old(self).less, old(self).elements()[pivot as int], #[trigger] old(self).elements()[h]),
        ensures
            final(self).wf(),
            final(self).less == old(self).less,
            final(final(self).order)@ == final(old(self).order)@,
            first <= cut < last,
            moved(old(self).elements(), final(self).elements(), first as int, last as int),
            forall|i: int| cut <= i < last ==>
                never_less(*final(self).less, #[trigger] final(self).elements()[i], final(self).elements()[pivot as int]),
    {
        let ghost less = *self.less;
        let ghost before = self.elements();
        let ghost low = first;
        let ghost high = last;
        let ghost mark = before[pivot as int];
        let ghost mut g = choose|g: int| first <= g < last && never_less(less, #[trigger] before[g], mark);
        let ghost mut h = choose|h: int| first <= h < last && never_less(less, mark, #[trigger] before[h]);
        // verus-end
        #[verifier::loop_isolation(false)] // verus
        loop
            // verus-begin
            invariant
                self.wf(),
                less == *self.less,
                self.less == old(self).less,
                final(self.order)@ == final(old(self).order)@,
                before == old(self).elements(),
                pivot < low <= first <= last <= high <= self.elements().len(),
                self.elements()[pivot as int] == mark,
                moved(before, self.elements(), low as int, high as int),
                first <= g < high,
                low <= h < last,
                never_less(less, self.elements()[g], mark),
                never_less(less, mark, self.elements()[h]),
                forall|i: int| last <= i < high ==> never_less(less, #[trigger] self.elements()[i], mark),
            decreases last,
            // verus-end
        {
            while self.lt(first, pivot)
                // verus-begin
                invariant
                    self.wf(),
                    pivot < low <= first <= g < high <= self.elements().len(),
                    less == *self.less,
                    never_less(less, self.elements()[g], mark),
                    self.elements()[pivot as int] == mark,
                ensures
                    never_less(less, self.elements()[first as int], mark),
                decreases high - first,
                // verus-end
            {
                first += 1;
            }
            last -= 1;
            let ghost reach = last; // verus
            while self.lt(pivot, last)
                // verus-begin
                invariant
                    self.wf(),
                    pivot < low <= h <= last <= reach < high <= self.elements().len(),
                    less == *self.less,
                    never_less(less, mark, self.elements()[h]),
                    self.elements()[pivot as int] == mark,
                    forall|i: int| last < i < high ==> never_less(less, #[trigger] self.elements()[i], mark),
                ensures
                    never_less(less, mark, self.elements()[last as int]),
                decreases last,
                // verus-end
            {
                last -= 1;
            }
            if first >= last {
                return first;
            }
            // verus-begin
            let ghost held = self.elements();
            proof {
                moved_swap(held, first as int, last as int, low as int, high as int);
            }
            // verus-end
            self.order.swap(first, last);
            // verus-begin
            proof {
                moved_trans(before, held, self.elements(), low as int, high as int);
                moved_sound(less, held, self.elements(), low as int, high as int);
                g = last as int;
                h = first as int;
            }
            // verus-end
            first += 1;
        }
    }

    fn final_insertion_sort(&mut self, last: usize)
        // verus-begin
        requires
            old(self).wf(),
            0 < last <= old(self).elements().len(),
            guarded(*old(self).less, old(self).elements(), 0, 16, last as int),
        ensures
            final(self).wf(),
            final(self).less == old(self).less,
            final(final(self).order)@ == final(old(self).order)@,
            moved(old(self).elements(), final(self).elements(), 0, last as int),
        // verus-end
    {
        let ghost before = self.elements(); // verus
        if last > THRESHOLD {
            self.insertion_sort(0, THRESHOLD);
            // verus-begin
            proof {
                guarded_moved(*self.less, before, self.elements(), 0, 16, 16, last as int);
                moved_widen(before, self.elements(), 0, 16, 0, last as int);
            }
            // verus-end
            for index in THRESHOLD..last
                // verus-begin
                invariant
                    self.wf(),
                    self.less == old(self).less,
                    final(self.order)@ == final(old(self).order)@,
                    16 < last <= self.elements().len(),
                    moved(before, self.elements(), 0, last as int),
                    guarded(*self.less, self.elements(), 0, index as int, last as int),
                // verus-end
            {
                let ghost start = self.elements(); // verus
                assert(stopped(*self.less, start, 0, index as int)); // verus
                self.unguarded_linear_insert(index);
                // verus-begin
                proof {
                    guarded_moved(*self.less, start, self.elements(), 0, index + 1, index + 1, last as int);
                    moved_widen(start, self.elements(), 0, index + 1, 0, last as int);
                    moved_trans(before, start, self.elements(), 0, last as int);
                }
                // verus-end
            }
        } else {
            self.insertion_sort(0, last);
        }
    }

    fn insertion_sort(&mut self, first: usize, last: usize)
        // verus-begin
        requires
            old(self).wf(),
            first == 0 < last <= old(self).elements().len(),
        ensures
            final(self).wf(),
            final(self).less == old(self).less,
            final(final(self).order)@ == final(old(self).order)@,
            moved(old(self).elements(), final(self).elements(), first as int, last as int),
        // verus-end
    {
        let ghost before = self.elements(); // verus
        for index in first + 1..last
            // verus-begin
            invariant
                self.wf(),
                self.less == old(self).less,
                final(self.order)@ == final(old(self).order)@,
                first == 0 < last <= self.elements().len(),
                moved(before, self.elements(), 0, last as int),
            // verus-end
        {
            let ghost start = self.elements(); // verus
            if self.lt(index, first) {
                self.order[first..=index].rotate_right(1);
                proof { rotated(start, self.elements(), index as int); } // verus
            } else {
                assert(never_less(*self.less, start[index as int], start[first as int])); // verus
                assert(stopped(*self.less, start, 0, index as int)); // verus
                self.unguarded_linear_insert(index);
            }
            // verus-begin
            proof {
                moved_sound(*self.less, start, self.elements(), 0, index + 1);
                moved_widen(start, self.elements(), 0, index + 1, 0, last as int);
                moved_trans(before, start, self.elements(), 0, last as int);
            }
            // verus-end
        }
    }

    fn unguarded_linear_insert(&mut self, mut index: usize)
        // verus-begin
        requires
            old(self).wf(),
            index < old(self).elements().len(),
            stopped(*old(self).less, old(self).elements(), 0, index as int),
        ensures
            final(self).wf(),
            final(self).less == old(self).less,
            final(final(self).order)@ == final(old(self).order)@,
            moved(old(self).elements(), final(self).elements(), 0, index + 1),
        // verus-end
    {
        // verus-begin
        let ghost before = self.elements();
        let ghost less = *self.less;
        let ghost end = index + 1;
        let ghost stop = choose|j: int| 0 <= j < index && never_less(less, before[index as int], #[trigger] before[j]);
        // verus-end
        while self.lt(index, index - 1)
            // verus-begin
            invariant
                self.wf(),
                less == *self.less,
                self.less == old(self).less,
                final(self.order)@ == final(old(self).order)@,
                0 <= stop < index < end <= self.elements().len(),
                never_less(less, self.elements()[index as int], self.elements()[stop]),
                moved(before, self.elements(), 0, end as int),
            decreases index,
            // verus-end
        {
            // verus-begin
            let ghost held = self.elements();
            proof {
                moved_swap(held, index as int, index - 1, 0, end as int);
            }
            // verus-end
            self.order.swap(index, index - 1);
            // verus-begin
            proof {
                moved_trans(before, held, self.elements(), 0, end as int);
                moved_sound(less, held, self.elements(), 0, end as int);
            }
            // verus-end
            index -= 1;
        }
    }

    fn partial_sort(&mut self, first: usize, last: usize)
        // verus-begin
        requires
            old(self).wf(),
            first < last <= old(self).elements().len(),
        ensures
            final(self).wf(),
            final(self).less == old(self).less,
            final(final(self).order)@ == final(old(self).order)@,
            moved(old(self).elements(), final(self).elements(), first as int, last as int),
            guarded(*final(self).less, final(self).elements(), first as int, first + 1, last as int),
        // verus-end
    {
        let ghost before = self.elements(); // verus
        let ghost less = *self.less; // verus
        self.make_heap(first, last);
        let mut end = last;
        while end - first > 1
            // verus-begin
            invariant
                self.wf(),
                less == *self.less,
                self.less == old(self).less,
                final(self.order)@ == final(old(self).order)@,
                first < end <= last <= self.elements().len(),
                moved(before, self.elements(), first as int, last as int),
                guarded(less, self.elements(), first as int, end as int, last as int),
                end - first >= 2 ==> root_beaten(less, self.elements(), first as int, end as int),
            decreases end,
            // verus-end
        {
            let ghost start = self.elements(); // verus
            end -= 1;
            let value = self.order[end];
            self.order[end] = self.order[first];
            let ghost held = self.elements(); // verus
            // verus-begin
            proof {
                moved_swap(start, end as int, first as int, first as int, end + 1);
                assert(held.update(first as int, value) =~= start.update(end as int, start[first as int]).update(
                    first as int,
                    start[end as int],
                ));
                moved_sound(less, start, held.update(first as int, value), first as int, end + 1);
            }
            // verus-end
            self.adjust_heap(first, 0, end - first, value);
            // verus-begin
            proof {
                let put = held.update(first as int, value);
                let done = self.elements();
                moved_widen(put, done, first as int, end as int, first as int, end + 1);
                moved_trans(start, put, done, first as int, end + 1);
                moved_widen(start, done, first as int, end + 1, first as int, last as int);
                moved_trans(before, start, done, first as int, last as int);
                guarded_moved(less, start, done, first as int, end + 1, end + 1, last as int);
                let w = choose|j: int|
                    first < j < end + 1 && never_less(less, start[first as int], #[trigger] start[j]);
                let at = if w == end { first as int } else { w };
                assert(put[at] == start[w]);
                let k = moved_find(put, done, first as int, end as int, at);
                assert(done[end as int] == put[end as int]);
                assert(never_less(less, done[end as int], done[k]));
                assert(stopped(less, done, first as int, end as int));
            }
            // verus-end
        }
    }

    fn make_heap(&mut self, first: usize, last: usize)
        // verus-begin
        requires
            old(self).wf(),
            first <= last <= old(self).elements().len(),
        ensures
            final(self).wf(),
            final(self).less == old(self).less,
            final(final(self).order)@ == final(old(self).order)@,
            moved(old(self).elements(), final(self).elements(), first as int, last as int),
            last - first >= 2 ==> root_beaten(*final(self).less, final(self).elements(), first as int, last as int),
        // verus-end
    {
        let ghost before = self.elements(); // verus
        let len = last - first;
        if len < 2 {
            return;
        }
        let mut parent = (len - 2) / 2;
        loop
            // verus-begin
            invariant
                self.wf(),
                self.less == old(self).less,
                final(self.order)@ == final(old(self).order)@,
                2 <= len == last - first,
                before == old(self).elements(),
                first <= last <= self.elements().len(),
                parent < len,
                moved(before, self.elements(), first as int, last as int),
            decreases parent,
            // verus-end
        {
            let ghost start = self.elements(); // verus
            let value = self.order[first + parent];
            assert(start.update(first + parent, value) =~= start); // verus
            self.adjust_heap(first, parent, len, value);
            proof { moved_trans(before, start, self.elements(), first as int, last as int); } // verus
            if parent == 0 {
                return;
            }
            parent -= 1;
        }
    }

    fn adjust_heap(&mut self, first: usize, hole: usize, len: usize, value: usize)
        // verus-begin
        requires
            sound(*old(self).less, old(self).elements().update(first + hole, value)),
            old(self).wf(),
            hole < len,
            first + len <= old(self).elements().len(),
        ensures
            final(self).wf(),
            final(self).less == old(self).less,
            final(final(self).order)@ == final(old(self).order)@,
            moved(old(self).elements().update(first + hole, value), final(self).elements(), first as int, first + len),
            hole == 0 && len >= 2 ==> root_beaten(
                *final(self).less,
                final(self).elements(),
                first as int,
                first + len,
            ),
        // verus-end
    {
        // verus-begin
        let ghost less = *self.less;
        let ghost goal = self.elements().update(first + hole, value);
        let ghost end = first + len;
        assert(vstd::slice::spec_slice_len(&*self.order) == self.elements().len());
        assert(value < self.elements().len()) by {
            assert(goal[first + hole] == value);
        }
        // verus-end
        let top = hole;
        let mut hole = hole;
        let mut child = hole;
        // verus-begin
        proof {
            assert(goal =~= self.elements().update(first + hole, value));
        }
        // verus-end
        while child < len.saturating_sub(1) / 2
            // verus-begin
            invariant
                self.wf(),
                less == *self.less,
                self.less == old(self).less,
                final(self.order)@ == final(old(self).order)@,
                end == first + len <= self.elements().len() <= usize::MAX,
                child == hole,
                top <= hole < len,
                value < self.elements().len(),
                moved(goal, self.elements().update(first + hole, value), first as int, end),
                top == 0 && hole > 0 ==> spare(less, self.elements(), first as int, len as int, hole as int),
                top == 0 && hole == 0 ==> child == 0,
            decreases len - child,
            // verus-end
        {
            let ghost start = self.elements(); // verus
            child = 2 * (child + 1);
            // verus-begin
            let ghost other = child - 1;
            let ghost right = child;
            // verus-end
            if self.lt(first + child, first + child - 1) {
                child -= 1;
            }
            // verus-begin
            let ghost mate = if child == right { right - 1 } else { right as int };
            assert(never_less(less, start[first + child], start[first + mate]));
            // verus-end
            self.order[first + hole] = self.order[first + child];
            // verus-begin
            proof {
                filled(less, start, self.elements(), first as int, len as int, hole as int, child as int, value, goal);
                if hole == 0 {
                    assert(self.elements()[first + mate] == start[first + mate]);
                    assert(self.elements()[first as int] == start[first + child]);
                }
            }
            // verus-end
            hole = child;
        }
        if len.is_multiple_of(2) && child == (len - 2) / 2 {
            child = 2 * (child + 1);
            let ghost start = self.elements(); // verus
            self.order[first + hole] = self.order[first + child - 1];
            // verus-begin
            proof {
                filled(less, start, self.elements(), first as int, len as int, hole as int, child - 1, value, goal);
            }
            // verus-end
            hole = child - 1;
        }
        let mut parent = hole.saturating_sub(1) / 2;
        while hole > top && (self.less)(self.order[first + parent], value)
            // verus-begin
            invariant
                self.wf(),
                less == *self.less,
                self.less == old(self).less,
                final(self.order)@ == final(old(self).order)@,
                end == first + len <= self.elements().len() <= usize::MAX,
                hole < len,
                hole > 0 ==> parent < hole,
                parent == (if hole > 0 { (hole - 1) / 2 } else { 0 }),
                value < self.elements().len(),
                moved(goal, self.elements().update(first + hole, value), first as int, end),
                top == 0 && hole > 0 ==> len == 2 || spare(less, self.elements(), first as int, len as int, hole as int),
                top == 0 && hole == 0 && len >= 2 ==> exists|w: int|
                    0 < w < len && never_less(less, value, #[trigger] self.elements()[first + w]),
            ensures
                hole > top ==> never_less(less, self.elements()[first + parent], value),
            decreases hole,
            // verus-end
        {
            let ghost start = self.elements(); // verus
            self.order[first + hole] = self.order[first + parent];
            // verus-begin
            proof {
                filled(less, start, self.elements(), first as int, len as int, hole as int, parent as int, value, goal);
                if parent == 0 {
                    assert(self.elements()[first + hole] == start[first as int]);
                }
            }
            // verus-end
            hole = parent;
            parent = hole.saturating_sub(1) / 2;
        }
        let ghost start = self.elements(); // verus
        self.order[first + hole] = value;
        // verus-begin
        proof {
            let done = self.elements();
            moved_sound(less, goal, done, first as int, end);
            if top == 0 && len >= 2 {
                if hole == 0 {
                    let w = choose|w: int| 0 < w < len && never_less(less, value, #[trigger] start[first + w]);
                    assert(done[first + w] == start[first + w]);
                } else if len == 2 {
                    assert(done[first + hole] == value);
                    assert(done[first as int] == start[first as int]);
                } else {
                    let w = choose|w: int|
                        0 < w < len && w != hole && never_less(less, start[first as int], #[trigger] start[first + w]);
                    assert(done[first + w] == start[first + w]);
                    assert(done[first as int] == start[first as int]);
                }
            }
        }
        // verus-end
    }
}
// verus-mirror:end sorter

} // verus!

fn main() {}
