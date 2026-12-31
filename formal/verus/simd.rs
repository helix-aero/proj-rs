use vstd::prelude::*;
use vstd::std_specs::iter::IteratorSpec;

verus! {

pub assume_specification<T, const N: usize>[ <[T]>::as_chunks ](slice: &[T]) -> (parts: (&[[T; N]], &[T]))
    requires
        N > 0,
    ensures
        parts.0@.len() == slice@.len() as int / N as int,
        parts.1@ == slice@.skip(slice@.len() as int / N as int * N),
        forall|j: int, k: int| 0 <= j < parts.0@.len() && 0 <= k < N ==> #[trigger] parts.0@[j]@[k] == slice@[j * N + k],
;

pub assume_specification<T, const N: usize>[ <[T]>::as_chunks_mut ](slice: &mut [T]) -> (parts: (
    &mut [[T; N]],
    &mut [T],
))
    requires
        N > 0,
    ensures
        parts.0@.len() == old(slice)@.len() as int / N as int,
        parts.1@ == old(slice)@.skip(old(slice)@.len() as int / N as int * N),
        final(slice)@.len() == old(slice)@.len(),
        forall|j: int, k: int| 0 <= j < final(parts.0)@.len() && 0 <= k < N ==>
            #[trigger] final(parts.0)@[j]@[k] == final(slice)@[j * N + k],
;

pub assume_specification<'a, T>[ <&'a mut [T] as core::iter::IntoIterator>::into_iter ](slice: &'a mut [T]) -> (iter:
    core::slice::IterMut<'a, T>)
    ensures
        IteratorSpec::remaining(&iter).len() == old(slice)@.len() == final(slice)@.len(),
        IteratorSpec::remaining(&iter).len() == old(slice).len(),
        forall|i: int|
            #![trigger IteratorSpec::remaining(&iter)[i]]
            0 <= i < old(slice)@.len() ==> *(IteratorSpec::remaining(&iter)[i]) == old(slice)@[i],
        forall|i: int|
            #![trigger IteratorSpec::remaining(&iter)[i]]
            #![trigger final(slice)@[i]]
            0 <= i < old(slice)@.len() ==> *final(IteratorSpec::remaining(&iter)[i]) == final(slice)@[i],
        IteratorSpec::obeys_prophetic_iter_laws(&iter),
        IteratorSpec::produces(&iter).all(|p: bool| p),
        IteratorSpec::decrease(&iter) is Some,
;

trait Vector<const N: usize>: Copy {
    type Token: Copy;

    spec fn lane(self, k: int) -> f64;

    fn load(tok: Self::Token, lanes: &[f64; N]) -> (loaded: Self)
        ensures
            forall|k: int| 0 <= k < N ==> #[trigger] loaded.lane(k) == lanes@[k],
    ;

    fn store(self, lanes: &mut [f64; N])
        ensures
            forall|k: int| 0 <= k < N ==> #[trigger] final(lanes)@[k] == self.lane(k),
    ;
}

trait Lanes {
    spec fn gives(self, a: f64, b: f64, x: f64, y: f64) -> bool;

    fn point(&self, a: f64, b: f64) -> (answer: (f64, f64))
        ensures
            self.gives(a, b, answer.0, answer.1),
    ;

    fn lanes<V: Vector<N>, const N: usize>(&self, tok: V::Token, a: V, b: V) -> (answer: Option<(V, V)>)
        ensures
            answer matches Some((x, y)) ==> forall|k: int|
                #![trigger x.lane(k)]
                #![trigger y.lane(k)]
                0 <= k < N ==> self.gives(a.lane(k), b.lane(k), x.lane(k), y.lane(k)),
    ;
}

spec fn answered<K: Lanes>(kernel: K, a: Seq<f64>, b: Seq<f64>, x: Seq<f64>, y: Seq<f64>, group: int, by: int) -> bool {
    forall|k: int| 0 <= k < by ==>
        #[trigger] kernel.gives(a[group * by + k], b[group * by + k], x[group * by + k], y[group * by + k])
}

#[verifier::prophetic]
spec fn linked<const N: usize>(
    item: (((&[f64; N], &[f64; N]), &mut [f64; N]), &mut [f64; N]),
    a: Seq<f64>,
    b: Seq<f64>,
    x: Seq<f64>,
    y: Seq<f64>,
    group: int,
) -> bool {
    &&& forall|k: int| 0 <= k < N ==> #[trigger] item.0.0.0@[k] == a[group * N + k]
    &&& forall|k: int| 0 <= k < N ==> #[trigger] item.0.0.1@[k] == b[group * N + k]
    &&& forall|k: int| 0 <= k < N ==> #[trigger] final(item.0.1)@[k] == x[group * N + k]
    &&& forall|k: int| 0 <= k < N ==> #[trigger] final(item.1)@[k] == y[group * N + k]
}

trait Lanes3 {
    spec fn gives(self, a: f64, b: f64, c: f64, x: f64, y: f64, z: f64) -> bool;

    fn point(&self, a: f64, b: f64, c: f64) -> (answer: (f64, f64, f64))
        ensures
            self.gives(a, b, c, answer.0, answer.1, answer.2),
    ;

    fn lanes<V: Vector<N>, const N: usize>(&self, tok: V::Token, a: V, b: V, c: V) -> (answer: Option<(V, V, V)>)
        ensures
            answer matches Some((x, y, z)) ==> forall|k: int|
                #![trigger x.lane(k)]
                #![trigger y.lane(k)]
                #![trigger z.lane(k)]
                0 <= k < N ==> self.gives(a.lane(k), b.lane(k), c.lane(k), x.lane(k), y.lane(k), z.lane(k)),
    ;
}

spec fn answered3<K: Lanes3>(
    kernel: K,
    a: Seq<f64>,
    b: Seq<f64>,
    c: Seq<f64>,
    x: Seq<f64>,
    y: Seq<f64>,
    z: Seq<f64>,
    group: int,
    by: int,
) -> bool {
    forall|k: int| 0 <= k < by ==> #[trigger] kernel.gives(
        a[group * by + k],
        b[group * by + k],
        c[group * by + k],
        x[group * by + k],
        y[group * by + k],
        z[group * by + k],
    )
}

#[verifier::prophetic]
spec fn linked3<const N: usize>(
    item: (((((&[f64; N], &[f64; N]), &[f64; N]), &mut [f64; N]), &mut [f64; N]), &mut [f64; N]),
    a: Seq<f64>,
    b: Seq<f64>,
    c: Seq<f64>,
    x: Seq<f64>,
    y: Seq<f64>,
    z: Seq<f64>,
    group: int,
) -> bool {
    &&& forall|k: int| 0 <= k < N ==> #[trigger] item.0.0.0.0.0@[k] == a[group * N + k]
    &&& forall|k: int| 0 <= k < N ==> #[trigger] item.0.0.0.0.1@[k] == b[group * N + k]
    &&& forall|k: int| 0 <= k < N ==> #[trigger] item.0.0.0.1@[k] == c[group * N + k]
    &&& forall|k: int| 0 <= k < N ==> #[trigger] final(item.0.0.1)@[k] == x[group * N + k]
    &&& forall|k: int| 0 <= k < N ==> #[trigger] final(item.0.1)@[k] == y[group * N + k]
    &&& forall|k: int| 0 <= k < N ==> #[trigger] final(item.1)@[k] == z[group * N + k]
}

proof fn place(group: int, slot: int, by: int, head: int)
    requires
        0 < by,
        0 <= slot < by,
        head % by == 0,
        0 <= group < head / by,
    ensures
        0 <= group * by + slot < head,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(head, by);
    assert(0 <= group * by) by (nonlinear_arith) requires 0 <= group, 0 < by;
    assert(group * by + by <= by * (head / by)) by (nonlinear_arith) requires group + 1 <= head / by, 0 < by;
}

proof fn whole_groups(len: usize, by: usize)
    requires
        by == 2 || by == 4 || by == 8,
    ensures
        len & !((by - 1) as usize) <= len,
        (len & !((by - 1) as usize)) as int % by as int == 0,
{
    assert(len & !1usize <= len && (len & !1usize) % 2 == 0) by (bit_vector);
    assert(len & !3usize <= len && (len & !3usize) % 4 == 0) by (bit_vector);
    assert(len & !7usize <= len && (len & !7usize) % 8 == 0) by (bit_vector);
}

// verus-mirror:start simd_groups
fn groups<V: Vector<N>, K: Lanes, const N: usize>(
    tok: V::Token,
    kernel: &K,
    in_a: &[f64],
    in_b: &[f64],
    out_a: &mut [f64],
    out_b: &mut [f64],
)
    // verus-begin
    requires
        N == 2 || N == 4 || N == 8,
        in_b@.len() == in_a@.len(),
        old(out_a)@.len() == in_a@.len(),
        old(out_b)@.len() == in_a@.len(),
    ensures
        final(out_a)@.len() == in_a@.len(),
        final(out_b)@.len() == in_a@.len(),
        forall|i: int| 0 <= i < in_a@.len() ==>
            #[trigger] kernel.gives(in_a@[i], in_b@[i], final(out_a)@[i], final(out_b)@[i]),
    // verus-end
{
    // verus-begin
    let ghost end_a = final(out_a)@;
    let ghost end_b = final(out_b)@;
    proof { whole_groups(in_a.len(), N); }
    // verus-end
    let head = in_a.len() & !(N - 1);
    let (a_head, a_tail) = in_a.split_at(head);
    let (b_head, b_tail) = in_b.split_at(head);
    let (oa_head, oa_tail) = out_a.split_at_mut(head);
    let (ob_head, ob_tail) = out_b.split_at_mut(head);
    let a4 = a_head.as_chunks::<N>().0.iter();
    let b4 = b_head.as_chunks::<N>().0.iter();
    let oa4 = oa_head.as_chunks_mut::<N>().0.iter_mut();
    let ob4 = ob_head.as_chunks_mut::<N>().0.iter_mut();
    // prod: for (((a, b), oa), ob) in a4.zip(b4).zip(oa4).zip(ob4) {
    // verus-begin
    proof {
        assert forall|j: int, k: int| 0 <= j < head / N && 0 <= k < N implies
            #[trigger] a4.remaining()[j]@[k] == in_a@[j * N + k] by { place(j, k, N as int, head as int); }
        assert forall|j: int, k: int| 0 <= j < head / N && 0 <= k < N implies
            #[trigger] b4.remaining()[j]@[k] == in_b@[j * N + k] by { place(j, k, N as int, head as int); }
        assert forall|j: int, k: int| 0 <= j < head / N && 0 <= k < N implies
            #[trigger] final(oa4.remaining()[j])@[k] == end_a[j * N + k] by { place(j, k, N as int, head as int); }
        assert forall|j: int, k: int| 0 <= j < head / N && 0 <= k < N implies
            #[trigger] final(ob4.remaining()[j])@[k] == end_b[j * N + k] by { place(j, k, N as int, head as int); }
    }
    for (((a, b), oa), ob) in it: a4.zip(b4).zip(oa4).zip(ob4)
        invariant
            it.seq().len() == head / N,
            forall|j: int| 0 <= j < head / N ==>
                linked::<N>(#[trigger] it.seq()[j], in_a@, in_b@, end_a, end_b, j),
            forall|j: int| 0 <= j < it.index() ==> #[trigger] answered(*kernel, in_a@, in_b@, end_a, end_b, j, N as int),
    {
    // verus-end
        if let Some((x, y)) = kernel.lanes::<V, N>(tok, V::load(tok, a), V::load(tok, b)) {
            x.store(oa);
            y.store(ob);
        } else {
            for lane in 0..N
                // verus-begin
                invariant
                    forall|k: int| 0 <= k < lane ==> #[trigger] kernel.gives(a@[k], b@[k], oa@[k], ob@[k]),
                // verus-end
            {
                (oa[lane], ob[lane]) = kernel.point(a[lane], b[lane]);
            }
        }
        // verus-begin
        proof {
            let j = it.index();
            assert(linked::<N>(it.seq()[j], in_a@, in_b@, end_a, end_b, j));
            assert forall|k: int| 0 <= k < N implies #[trigger] kernel.gives(
                in_a@[j * N + k],
                in_b@[j * N + k],
                end_a[j * N + k],
                end_b[j * N + k],
            ) by {
                assert(kernel.gives(a@[k], b@[k], oa@[k], ob@[k]));
                assert(oa@[k] == final(oa)@[k] && ob@[k] == final(ob)@[k]);
            }
        }
        // verus-end
    }
    scalar(kernel, a_tail, b_tail, oa_tail, ob_tail);
    // verus-begin
    proof {
        assert forall|i: int| 0 <= i < in_a@.len() implies
            #[trigger] kernel.gives(in_a@[i], in_b@[i], end_a[i], end_b[i]) by {
            if i < head {
                let j = i / N as int;
                let k = i % N as int;
                vstd::arithmetic::div_mod::lemma_fundamental_div_mod(i, N as int);
                vstd::arithmetic::div_mod::lemma_fundamental_div_mod(head as int, N as int);
                assert(j < head as int / N as int && 0 <= j) by (nonlinear_arith)
                    requires i == N * j + k, 0 <= k < N, 0 <= i < head, head == N * (head as int / N as int), N > 0;
                assert(answered(*kernel, in_a@, in_b@, end_a, end_b, j, N as int));
                assert(j * N == N * j) by (nonlinear_arith);
                assert(i == j * N + k);
            } else {
                let t = i - head;
                assert(a_tail@[t] == in_a@[i] && b_tail@[t] == in_b@[i]);
            }
        }
    }
    // verus-end
}
// verus-mirror:end simd_groups

// verus-mirror:start simd_scalar
fn scalar<K: Lanes>(kernel: &K, in_a: &[f64], in_b: &[f64], out_a: &mut [f64], out_b: &mut [f64])
    // verus-begin
    requires
        in_b@.len() == in_a@.len(),
        old(out_a)@.len() == in_a@.len(),
        old(out_b)@.len() == in_a@.len(),
    ensures
        final(out_a)@.len() == in_a@.len(),
        final(out_b)@.len() == in_a@.len(),
        forall|i: int| 0 <= i < in_a@.len() ==>
            #[trigger] kernel.gives(in_a@[i], in_b@[i], final(out_a)@[i], final(out_b)@[i]),
    // verus-end
{
    let ghost end_a = final(out_a)@; // verus
    let ghost end_b = final(out_b)@; // verus
    // prod: for (((a, b), oa), ob) in in_a.iter().zip(in_b).zip(out_a).zip(out_b) {
    // verus-begin
    for (((a, b), oa), ob) in it: in_a.iter().zip(in_b).zip(out_a).zip(out_b)
        invariant
            it.seq().len() == in_a@.len(),
            forall|j: int| 0 <= j < in_a@.len() ==> {
                let item = #[trigger] it.seq()[j];
                *item.0.0.0 == in_a@[j] && *item.0.0.1 == in_b@[j] && *final(item.0.1) == end_a[j]
                    && *final(item.1) == end_b[j]
            },
            forall|j: int| 0 <= j < it.index() ==> #[trigger] kernel.gives(in_a@[j], in_b@[j], end_a[j], end_b[j]),
    {
    // verus-end
        (*oa, *ob) = kernel.point(*a, *b);
    }
}
// verus-mirror:end simd_scalar

// verus-mirror:start simd_groups3
fn groups3<V: Vector<N>, K: Lanes3, const N: usize>(
    tok: V::Token,
    kernel: &K,
    input: [&[f64]; 3],
    output: [&mut [f64]; 3],
)
    // verus-begin
    requires
        N == 2 || N == 4 || N == 8,
        input@[1]@.len() == input@[0]@.len(),
        input@[2]@.len() == input@[0]@.len(),
        forall|lane: int| 0 <= lane < 3 ==> #[trigger] output@[lane]@.len() == input@[0]@.len(),
    ensures
        final(output@[0])@.len() == input@[0]@.len(),
        final(output@[1])@.len() == input@[0]@.len(),
        final(output@[2])@.len() == input@[0]@.len(),
        forall|i: int| 0 <= i < input@[0]@.len() ==> #[trigger] kernel.gives(
            input@[0]@[i],
            input@[1]@[i],
            input@[2]@[i],
            final(output@[0])@[i],
            final(output@[1])@[i],
            final(output@[2])@[i],
        ),
    // verus-end
{
    // verus-begin
    proof { whole_groups(input[0].len(), N); }
    let ghost all_a = input@[0]@;
    let ghost all_b = input@[1]@;
    let ghost all_c = input@[2]@;
    let ghost end_a = final(output@[0])@;
    let ghost end_b = final(output@[1])@;
    let ghost end_c = final(output@[2])@;
    // verus-end
    let head = input[0].len() & !(N - 1);
    let [ia, ib, ic] = input;
    let [oa, ob, oc] = output;
    let ((ia_head, ia_tail), (ib_head, ib_tail), (ic_head, ic_tail)) =
        (ia.split_at(head), ib.split_at(head), ic.split_at(head));
    let ((oa_head, oa_tail), (ob_head, ob_tail), (oc_head, oc_tail)) = (
        oa.split_at_mut(head),
        ob.split_at_mut(head),
        oc.split_at_mut(head),
    );
    let ia4 = ia_head.as_chunks::<N>().0.iter();
    let ib4 = ib_head.as_chunks::<N>().0.iter();
    let ic4 = ic_head.as_chunks::<N>().0.iter();
    let oa4 = oa_head.as_chunks_mut::<N>().0.iter_mut();
    let ob4 = ob_head.as_chunks_mut::<N>().0.iter_mut();
    let oc4 = oc_head.as_chunks_mut::<N>().0.iter_mut();
    // prod: for (((((a, b), c), oa), ob), oc) in ia4.zip(ib4).zip(ic4).zip(oa4).zip(ob4).zip(oc4) {
    // verus-begin
    proof {
        assert forall|j: int, k: int| 0 <= j < head / N && 0 <= k < N implies
            #[trigger] ia4.remaining()[j]@[k] == all_a[j * N + k] by { place(j, k, N as int, head as int); }
        assert forall|j: int, k: int| 0 <= j < head / N && 0 <= k < N implies
            #[trigger] ib4.remaining()[j]@[k] == all_b[j * N + k] by { place(j, k, N as int, head as int); }
        assert forall|j: int, k: int| 0 <= j < head / N && 0 <= k < N implies
            #[trigger] ic4.remaining()[j]@[k] == all_c[j * N + k] by { place(j, k, N as int, head as int); }
        assert forall|j: int, k: int| 0 <= j < head / N && 0 <= k < N implies
            #[trigger] final(oa4.remaining()[j])@[k] == end_a[j * N + k] by { place(j, k, N as int, head as int); }
        assert forall|j: int, k: int| 0 <= j < head / N && 0 <= k < N implies
            #[trigger] final(ob4.remaining()[j])@[k] == end_b[j * N + k] by { place(j, k, N as int, head as int); }
        assert forall|j: int, k: int| 0 <= j < head / N && 0 <= k < N implies
            #[trigger] final(oc4.remaining()[j])@[k] == end_c[j * N + k] by { place(j, k, N as int, head as int); }
    }
    for (((((a, b), c), oa), ob), oc) in it: ia4.zip(ib4).zip(ic4).zip(oa4).zip(ob4).zip(oc4)
        invariant
            it.seq().len() == head / N,
            forall|j: int| 0 <= j < head / N ==>
                linked3::<N>(#[trigger] it.seq()[j], all_a, all_b, all_c, end_a, end_b, end_c, j),
            forall|j: int| 0 <= j < it.index() ==>
                #[trigger] answered3(*kernel, all_a, all_b, all_c, end_a, end_b, end_c, j, N as int),
    {
    // verus-end
        let loaded = (V::load(tok, a), V::load(tok, b), V::load(tok, c));
        if let Some((x, y, z)) = kernel.lanes::<V, N>(tok, loaded.0, loaded.1, loaded.2) {
            x.store(oa);
            y.store(ob);
            z.store(oc);
        } else {
            for lane in 0..N
                // verus-begin
                invariant
                    forall|k: int| 0 <= k < lane ==>
                        #[trigger] kernel.gives(a@[k], b@[k], c@[k], oa@[k], ob@[k], oc@[k]),
                // verus-end
            {
                (oa[lane], ob[lane], oc[lane]) = kernel.point(a[lane], b[lane], c[lane]);
            }
        }
        // verus-begin
        proof {
            let j = it.index();
            assert(linked3::<N>(it.seq()[j], all_a, all_b, all_c, end_a, end_b, end_c, j));
            assert forall|k: int| 0 <= k < N implies #[trigger] kernel.gives(
                all_a[j * N + k],
                all_b[j * N + k],
                all_c[j * N + k],
                end_a[j * N + k],
                end_b[j * N + k],
                end_c[j * N + k],
            ) by {
                assert(kernel.gives(a@[k], b@[k], c@[k], oa@[k], ob@[k], oc@[k]));
                assert(oa@[k] == final(oa)@[k] && ob@[k] == final(ob)@[k] && oc@[k] == final(oc)@[k]);
            }
        }
        // verus-end
    }
    // verus-begin
    let ghost last_a = final(oa_tail)@;
    let ghost last_b = final(ob_tail)@;
    let ghost last_c = final(oc_tail)@;
    // verus-end
    scalar3(
        kernel,
        [ia_tail, ib_tail, ic_tail],
        [oa_tail, ob_tail, oc_tail],
    );
    // verus-begin
    proof {
        assert forall|i: int| 0 <= i < all_a.len() implies
            #[trigger] kernel.gives(all_a[i], all_b[i], all_c[i], end_a[i], end_b[i], end_c[i]) by {
            if i < head {
                let j = i / N as int;
                let k = i % N as int;
                vstd::arithmetic::div_mod::lemma_fundamental_div_mod(i, N as int);
                vstd::arithmetic::div_mod::lemma_fundamental_div_mod(head as int, N as int);
                assert(j < head as int / N as int && 0 <= j) by (nonlinear_arith)
                    requires i == N * j + k, 0 <= k < N, 0 <= i < head, head == N * (head as int / N as int), N > 0;
                assert(answered3(*kernel, all_a, all_b, all_c, end_a, end_b, end_c, j, N as int));
                assert(j * N == N * j) by (nonlinear_arith);
                assert(i == j * N + k);
            } else {
                let t = i - head;
                assert(ia_tail@[t] == all_a[i] && ib_tail@[t] == all_b[i] && ic_tail@[t] == all_c[i]);
                assert(last_a[t] == end_a[i] && last_b[t] == end_b[i] && last_c[t] == end_c[i]);
                assert(kernel.gives(ia_tail@[t], ib_tail@[t], ic_tail@[t], last_a[t], last_b[t], last_c[t]));
            }
        }
    }
    // verus-end
}
// verus-mirror:end simd_groups3

// verus-mirror:start simd_scalar3
fn scalar3<K: Lanes3>(kernel: &K, input: [&[f64]; 3], output: [&mut [f64]; 3])
    // verus-begin
    requires
        input@[1]@.len() == input@[0]@.len(),
        input@[2]@.len() == input@[0]@.len(),
        forall|lane: int| 0 <= lane < 3 ==> #[trigger] output@[lane]@.len() == input@[0]@.len(),
    ensures
        final(output@[0])@.len() == input@[0]@.len(),
        final(output@[1])@.len() == input@[0]@.len(),
        final(output@[2])@.len() == input@[0]@.len(),
        forall|i: int| 0 <= i < input@[0]@.len() ==> #[trigger] kernel.gives(
            input@[0]@[i],
            input@[1]@[i],
            input@[2]@[i],
            final(output@[0])@[i],
            final(output@[1])@[i],
            final(output@[2])@[i],
        ),
    // verus-end
{
    // verus-begin
    let ghost all_a = input@[0]@;
    let ghost all_b = input@[1]@;
    let ghost all_c = input@[2]@;
    let ghost end_a = final(output@[0])@;
    let ghost end_b = final(output@[1])@;
    let ghost end_c = final(output@[2])@;
    // verus-end
    let [oa, ob, oc] = output;
    // prod: for (slot, ((oa, ob), oc)) in oa
    // verus-begin
    for (slot, ((oa, ob), oc)) in it: oa
    // verus-end
        .iter_mut()
        .zip(ob.iter_mut())
        .zip(oc.iter_mut())
        .enumerate()
        // verus-begin
        invariant
            all_a == input@[0]@,
            all_b == input@[1]@,
            all_c == input@[2]@,
            all_b.len() == all_a.len(),
            all_c.len() == all_a.len(),
            it.seq().len() == all_a.len(),
            forall|j: int| 0 <= j < all_a.len() ==> {
                let item = #[trigger] it.seq()[j];
                item.0 == j && *final(item.1.0.0) == end_a[j] && *final(item.1.0.1) == end_b[j]
                    && *final(item.1.1) == end_c[j]
            },
            forall|j: int| 0 <= j < it.index() ==>
                #[trigger] kernel.gives(all_a[j], all_b[j], all_c[j], end_a[j], end_b[j], end_c[j]),
        // verus-end
    {
        (*oa, *ob, *oc) = kernel.point(input[0][slot], input[1][slot], input[2][slot]);
    }
}
// verus-mirror:end simd_scalar3

} // verus!

fn main() {}
