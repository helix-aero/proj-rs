use vstd::prelude::*;

verus! {

global size_of usize == 8;

const SMALL_BATCH: usize = 8;

const BLOCK: usize = 1024;

struct ProjError {
    code: u32,
}

struct Point {
    x: f64,
    y: f64,
}

impl Point {
    fn x(&self) -> f64 {
        self.x
    }

    fn y(&self) -> f64 {
        self.y
    }
}

struct Proj {
    code: u32,
}

impl Proj {
    #[verifier::external_body]
    fn convert(&self, point: Point) -> Result<Point, ProjError> {
        unimplemented!()
    }
}

struct Source {
    left: Ghost<nat>,
}

impl Source {
    #[verifier::external_body]
    fn next(&mut self) -> (point: Option<Point>)
        ensures
            point is Some ==> final(self).left@ + 1 == old(self).left@,
            point is None ==> final(self).left@ == old(self).left@,
    {
        unimplemented!()
    }
}

struct Ready {
    left: Ghost<nat>,
}

impl Ready {
    #[verifier::external_body]
    fn next(&mut self) -> (item: Option<Result<Point, ProjError>>)
        ensures
            item is Some ==> final(self).left@ + 1 == old(self).left@,
            item is None ==> final(self).left@ == old(self).left@,
    {
        unimplemented!()
    }
}

#[verifier::external_body]
fn take(slot: &mut Option<Point>) -> (point: Option<Point>)
    ensures
        point == *old(slot),
        *final(slot) is None,
{
    slot.take()
}

struct ConvertIter<'a> {
    proj: &'a Proj,
    points: Source,
    block: Vec<Point>,
    originals: Vec<(f64, f64)>,
    out: Ready,
    small: [Option<Point>; SMALL_BATCH],
    small_next: usize,
    small_len: usize,
}

impl ConvertIter<'_> {
    #[verifier::external_body]
    fn convert_block(&mut self)
        ensures
            final(self).small_next == old(self).small_next,
            final(self).small_len == old(self).small_len,
            final(self).points.left@ <= old(self).points.left@,
    {
        unimplemented!()
    }

    // verus-mirror:start convert_iter_next
    // prod: fn next(&mut self) -> Option<Self::Item> {
    // verus-begin
    fn next(&mut self) -> (result: Option<Result<Point, ProjError>>)
        requires
            old(self).small_len <= SMALL_BATCH,
        ensures
            final(self).small_len <= SMALL_BATCH,
    {
    // verus-end
        loop
            // verus-begin
            invariant
                self.small_len <= SMALL_BATCH,
            decreases self.points.left@, self.small_len - self.small_next,
            // verus-end
        {
            if let Some(item) = self.out.next() {
                return Some(item);
            }
            // A short input is converted point by point, as it is asked for.
            if self.small_next < self.small_len {
                // prod: let point = self.small[self.small_next].take();
                let point = take(&mut self.small[self.small_next]); // verus
                self.small_next += 1;
                if let Some(point) = point {
                    return Some(self.proj.convert(point));
                }
                continue;
            }
            if !self.refill() {
                return None;
            }
        }
    }
    // verus-mirror:end convert_iter_next

    // verus-mirror:start convert_iter_refill
    // prod: fn refill(&mut self) -> bool {
    // verus-begin
    fn refill(&mut self) -> (result: bool)
        ensures
            final(self).small_len <= SMALL_BATCH,
            result ==> final(self).points.left@ < old(self).points.left@,
    {
    // verus-end
        self.small_next = 0;
        self.small_len = 0;
        // prod: for slot in &mut self.small {
        // prod: match self.points.next() {
        // prod: Some(point) => {
        // prod: *slot = Some(point);
        // prod: self.small_len += 1;
        // prod: }
        // verus-begin
        for at in 0..SMALL_BATCH
            invariant
                self.small_len <= at,
                self.small_len == 0 ==> self.points.left@ == old(self).points.left@,
                self.small_len > 0 ==> self.points.left@ < old(self).points.left@,
        {
            match self.points.next() {
                Some(point) => {
                    self.small[at] = Some(point);
                    self.small_len += 1;
                }
        // verus-end
                None => break,
            }
        }
        if self.small_len == 0 {
            return false;
        }
        if self.small_len < SMALL_BATCH {
            // The input ended: too few points for the vector path.
            return true;
        }
        // A small batch and perhaps more: a block, which grows as the points come.
        self.block.clear();
        self.originals.clear();
        // prod: self.small_len = 0;
        // prod: for slot in &mut self.small {
        // prod: if let Some(point) = slot.take() {
        // prod: self.originals.push((point.x(), point.y()));
        // prod: self.block.push(point);
        // prod: }
        // prod: }
        // prod: for point in self.points.by_ref().take(BLOCK - SMALL_BATCH) {
        // prod: self.originals.push((point.x(), point.y()));
        // prod: self.block.push(point);
        // prod: }
        // prod: self.out = if self.proj.convert_array(&mut self.block).is_ok() {
        // prod: self.block.drain(..).map(Ok).collect::<Vec<_>>().into_iter()
        // prod: } else {
        // A failing block is partly converted: each point is converted again on its own,
        // so each item is what `convert` gives for its point, the failing ones included.
        // prod: self.originals
        // prod: .iter()
        // prod: .map(|&(x, y)| self.proj.convert(C::from_xy(x, y)))
        // prod: .collect::<Vec<_>>()
        // prod: .into_iter()
        // prod: };
        // verus-begin
        self.small_len = 0;
        self.convert_block();
        // verus-end
        true
    }
    // verus-mirror:end convert_iter_refill
}

} // verus!

fn main() {}
