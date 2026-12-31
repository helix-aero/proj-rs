use vstd::prelude::*;

verus! {

pub assume_specification<T: Clone>[ <[T]>::fill ](slice: &mut [T], value: T)
    ensures
        final(slice)@.len() == old(slice)@.len(),
;

struct Node {
    width: i32,
}

impl Node {
    #[verifier::external_body]
    fn value(&self, sample: usize, x: i32, y: i32) -> Option<f32> {
        unimplemented!()
    }

    #[verifier::external_body]
    fn nodata_value(&self, value: f32) -> bool {
        unimplemented!()
    }
}

#[verifier::external_body]
fn read_samples<T>(run: impl FnOnce() -> Option<T>) -> Option<T>
    requires
        call_requires(run, ()),
{
    unimplemented!()
}

enum Nodata {
    Absent,
    Found,
}

struct Grid {
    id: Option<Node>,
}

impl Grid {
    fn node(&self) -> (node: Option<&Node>)
        ensures
            node is Some <==> self.id is Some,
    {
        self.id.as_ref()
    }

    // verus-mirror:start public_value_at
    // prod: pub fn value_at(&self, x: usize, y: usize, sample: usize) -> Option<f32> {
    // verus-begin
    fn value_at(&self, x: usize, y: usize, sample: usize) -> (result: Option<f32>)
        ensures
            result is Some && self.id is Some ==> x <= i32::MAX && y <= i32::MAX,
    {
    // verus-end
        let Some(node) = self.node() else {
            return Some(0.0);
        };
        let x = i32::try_from(x).ok()?;
        let y = i32::try_from(y).ok()?;
        // prod: read_samples(|| node.value(sample, x, y))
        read_samples(|| -> Option<f32> { node.value(sample, x, y) }) // verus
    }
    // verus-mirror:end public_value_at

    // verus-mirror:start public_values_at
    // prod: pub fn values_at(
    fn values_at( // verus
        &self,
        x_start: usize,
        y_start: usize,
        x_count: usize,
        y_count: usize,
        samples: &[usize],
        out: &mut [f32],
    // prod: ) -> Option<Nodata> {
    // verus-begin
    ) -> (result: Option<Nodata>)
        ensures
            final(out)@.len() == old(out)@.len(),
            result is Some ==> x_count * y_count * samples@.len() <= old(out)@.len(),
            forall|i: int| x_count * y_count * samples@.len() <= i < old(out)@.len() ==> #[trigger] final(out)@[i] == old(out)@[i],
            result is Some && x_count > 0 && y_count > 0 && samples@.len() > 0 && self.id is Some ==>
                x_start + x_count <= i32::MAX + 1 && y_start + y_count <= i32::MAX + 1,
    {
    // verus-end
        let needed = x_count.checked_mul(y_count)?.checked_mul(samples.len())?;
        let ghost before = out@; // verus
        if out.len() < needed {
            return None;
        }
        let Some(node) = self.node() else {
            out[..needed].fill(0.0);
            return Some(Nodata::Absent);
        };
        let mut nodata = Nodata::Absent;
        if needed == 0 {
            // verus-begin
            assert(x_count > 0 && y_count > 0 && samples@.len() > 0 ==> x_count * y_count * samples@.len() > 0) by {
                if x_count > 0 && y_count > 0 && samples@.len() > 0 {
                    assert(x_count * y_count > 0) by (nonlinear_arith) requires x_count > 0, y_count > 0;
                    let pixels = x_count * y_count;
                    assert(pixels * samples@.len() > 0) by (nonlinear_arith) requires pixels > 0, samples@.len() > 0;
                }
            }
            // verus-end
            return Some(nodata);
        }
        let mut index = 0;
        // prod: for dy in 0..y_count {
        // verus-begin
        for dy in it: 0..y_count
            invariant
                index == it.index() * (x_count * samples@.len()),
                it.seq().len() == y_count,
                needed == x_count * y_count * samples@.len(),
                needed <= out@.len(),
                out@.len() == before.len(),
                before == old(out)@,
                out@.len() <= usize::MAX,
                self.id is Some,
                forall|i: int| needed <= i < out@.len() ==> #[trigger] out@[i] == before[i],
                y_count > 0 && it.index() > 0 && x_count > 0 && samples@.len() > 0 ==>
                    x_start + x_count <= i32::MAX + 1 && y_start + it.index() <= i32::MAX + 1,
        {
            let ghost row = index as int;
            proof {
                let width = x_count * samples@.len();
                assert((dy + 1) * width == dy * width + width) by (nonlinear_arith);
                assert((dy + 1) * width <= y_count * width) by (nonlinear_arith)
                    requires dy < y_count, 0 <= width;
                assert(y_count * width == x_count * y_count * samples@.len()) by (nonlinear_arith)
                    requires width == x_count * samples@.len();
            }
        // verus-end
            // prod: for dx in 0..x_count {
            // verus-begin
            for dx in column: 0..x_count
                invariant
                    dy < y_count,
                    index == row + column.index() * samples@.len(),
                    row + x_count * samples@.len() <= needed,
                    column.seq().len() == x_count,
                    column.index() > 0 && samples@.len() > 0 ==>
                        x_start + column.index() <= i32::MAX + 1 && y_start + dy < i32::MAX + 1,
                    needed == x_count * y_count * samples@.len(),
                    needed <= out@.len(),
                    out@.len() == before.len(),
                    before == old(out)@,
                    out@.len() <= usize::MAX,
                    self.id is Some,
                    forall|i: int| needed <= i < out@.len() ==> #[trigger] out@[i] == before[i],
                    y_count > 0 && dy > 0 && x_count > 0 && samples@.len() > 0 ==>
                        x_start + x_count <= i32::MAX + 1 && y_start + dy <= i32::MAX + 1,
            {
                let ghost pixel = index as int;
                proof {
                    assert((dx + 1) * samples@.len() == dx * samples@.len() + samples@.len()) by (nonlinear_arith);
                    assert((dx + 1) * samples@.len() <= x_count * samples@.len()) by (nonlinear_arith)
                        requires dx < x_count, 0 <= samples@.len();
                }
            // verus-end
                // prod: for &sample in samples {
                // verus-begin
                for &sample in band: samples
                    invariant
                        dy < y_count,
                        dx < x_count,
                        index == pixel + band.index(),
                        band.seq().len() == samples@.len(),
                        pixel + samples@.len() <= needed,
                        dx > 0 && samples@.len() > 0 ==> x_start + dx <= i32::MAX + 1 && y_start + dy < i32::MAX + 1,
                        dy > 0 && samples@.len() > 0 ==> y_start + dy <= i32::MAX + 1,
                        band.index() > 0 ==> x_start + dx <= i32::MAX && y_start + dy <= i32::MAX,
                        needed == x_count * y_count * samples@.len(),
                        needed <= out@.len(),
                        out@.len() == before.len(),
                        before == old(out)@,
                        out@.len() <= usize::MAX,
                        self.id is Some,
                        forall|i: int| needed <= i < out@.len() ==> #[trigger] out@[i] == before[i],
                        y_count > 0 && dy > 0 && x_count > 0 && samples@.len() > 0 ==>
                            x_start + x_count <= i32::MAX + 1 && y_start + dy <= i32::MAX + 1,
                {
                // verus-end
                    let value = self.value_at(x_start + dx, y_start + dy, sample)?;
                    if node.nodata_value(value) {
                        nodata = Nodata::Found;
                    }
                    out[index] = value;
                    index += 1;
                }
            }
        }
        Some(nodata)
    }
    // verus-mirror:end public_values_at
}

} // verus!

fn main() {}
