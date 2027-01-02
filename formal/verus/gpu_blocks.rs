use vstd::prelude::*;

verus! {

global size_of usize == 8;

const IN_FLIGHT: usize = 2;

struct ProjError {
    code: u32,
}

#[derive(Clone, Copy)]
enum Direction {
    Forward,
    Inverse,
}

enum Fallback {
    Device(String),
    Flagged,
}

struct GpuReport {
    gpu_points: usize,
    cpu_points: usize,
    fallback: Option<Fallback>,
}

enum Block {
    Done,
    Flagged,
}

struct Flight {
    submission: u64,
}

#[verifier::external_body]
#[verifier::reject_recursive_types(T)]
struct VecDeque<T> {
    items: std::collections::VecDeque<T>,
}

impl<T> View for VecDeque<T> {
    type V = Seq<T>;

    uninterp spec fn view(&self) -> Seq<T>;
}

impl<T> VecDeque<T> {
    #[verifier::external_body]
    fn with_capacity(count: usize) -> (queue: Self)
        ensures
            queue@ == Seq::<T>::empty(),
    {
        unimplemented!()
    }

    #[verifier::external_body]
    fn push_back(&mut self, item: T)
        ensures
            final(self)@ == old(self)@.push(item),
    {
        unimplemented!()
    }

    #[verifier::external_body]
    fn pop_front(&mut self) -> (first: Option<T>)
        ensures
            old(self)@.len() == 0 ==> first is None && final(self)@ == old(self)@,
            old(self)@.len() > 0 ==> first == Some(old(self)@[0]) && final(self)@ == old(self)@.subrange(1, old(self)@.len() as int),
    {
        unimplemented!()
    }
}

struct Session {
    free: Vec<u32>,
    capacity: usize,
}

impl Session {
    fn capacity(&self) -> (capacity: usize)
        ensures
            capacity == self.capacity,
    {
        self.capacity
    }

    fn has_room(&self) -> (room: bool)
        ensures
            room == (self.free@.len() > 0),
    {
        self.free.len() > 0
    }

    #[verifier::external_body]
    fn send<C>(&mut self, block: &[C], count: usize) -> (sent: Result<Flight, String>)
        requires
            count <= block@.len(),
        ensures
            final(self).capacity == old(self).capacity,
            sent is Ok ==> final(self).free@.len() == old(self).free@.len() - 1,
    {
        unimplemented!()
    }

    #[verifier::external_body]
    fn receive_in<C>(&mut self, flight: Flight, window: &mut [C], narrowing: &mut Option<ProjError>) -> (landed: Result<
        Block,
        String,
    >)
        ensures
            final(window)@.len() == old(window)@.len(),
            final(self).capacity == old(self).capacity,
            landed is Ok ==> final(self).free@.len() == old(self).free@.len() + 1,
    {
        unimplemented!()
    }
}

struct Proj {
    code: u32,
}

#[verifier::external_body]
fn cpu_block<C>(proj: &Proj, window: &mut [C], direction: Direction, narrowing: &mut Option<ProjError>) -> (done: Result<
    (),
    ProjError,
>)
    ensures
        final(window)@.len() == old(window)@.len(),
{
    unimplemented!()
}

#[verifier::external_body]
fn first_reason(fallback: &mut Option<Fallback>, why: Fallback) {
    fallback.get_or_insert(why);
}

spec fn least(a: int, b: int) -> int {
    if a <= b { a } else { b }
}

spec fn in_line(flights: Seq<(usize, Flight)>, settled: int, chunk: int, total: int, next: int) -> bool {
    &&& forall|i: int| 0 <= i < flights.len() ==> (#[trigger] flights[i]).0 == settled + i * chunk && flights[i].0 < total
    &&& next == least(settled + flights.len() * chunk, total)
}

impl Proj {
    fn blocks<C>(
        &self,
        points: &mut [C],
        direction: Direction,
        mut session: Session,
        mut report: GpuReport,
    ) -> (result: Result<GpuReport, ProjError>)
        requires
            old(points)@.len() <= isize::MAX,
            0 < session.capacity <= isize::MAX,
            old(points)@.len() > 0 ==> session.free@.len() > 0,
            report.gpu_points == 0,
            report.cpu_points == 0,
        ensures
            result matches Ok(report) ==> report.gpu_points + report.cpu_points == old(points)@.len(),
    {
        let total = points.len();
        let ghost slots = session.free@.len();
        // verus-mirror:start gpu_array_blocks
        let chunk = session.capacity();
        // Blocks on the device, oldest first, with where each starts. The next one is written
        // while the device computes these.
        let mut flights: VecDeque<(usize, Flight)> = VecDeque::with_capacity(IN_FLIGHT);
        let mut narrowing = None;
        // Where the points nobody answered for yet start.
        let mut settled = 0;
        let mut next = 0;
        // prod: let failed = loop {
        // verus-begin
        let mut failed: Option<String> = None;
        assert(flights@.len() * chunk == 0) by (nonlinear_arith)
            requires
                flights@.len() == 0,
        ;
        loop
            invariant_except_break
                failed is None,
                in_line(flights@, settled as int, chunk as int, total as int, next as int),
                session.free@.len() + flights@.len() == slots,
            invariant
                points@.len() == total <= isize::MAX,
                0 < chunk <= isize::MAX,
                chunk == session.capacity,
                settled <= next <= total,
                report.gpu_points + report.cpu_points == settled,
                total > 0 ==> slots > 0,
            ensures
                failed is None ==> settled == total,
            decreases 2 * total - settled - next,
        {
        // verus-end
            if next < total && session.has_room() {
                let end = (next + chunk).min(total);
                let block = &points[next..end];
                // Checked above: every coordinate is an `f64`.
                // prod: let source = |i: usize| {
                // prod: let point = &block[i];
                // prod: [
                // prod: point.x().into_f64().unwrap_or(f64::NAN),
                // prod: point.y().into_f64().unwrap_or(f64::NAN),
                // prod: ]
                // prod: };
                // prod: match session.send(&source, end - next) {
                // verus-begin
                proof {
                    let count = flights@.len() as int;
                    assert((count + 1) * chunk == count * chunk + chunk) by (nonlinear_arith);
                }
                match session.send(block, end - next) {
                // verus-end
                    Ok(flight) => flights.push_back((next, flight)),
                    // prod: Err(why) => break Some(why),
                    // verus-begin
                    Err(why) => {
                        failed = Some(why);
                        break;
                    }
                    // verus-end
                }
                next = end;
                continue;
            }
            let ghost queue = flights@; // verus
            let Some((start, flight)) = flights.pop_front() else {
                // prod: break None;
                break; // verus
            };
            proof { assert(queue[0].0 == settled + 0 * chunk); } // verus
            let end = (start + chunk).min(total);
            let window = &mut points[start..end];
            // prod: let precision = session.precision();
            // prod: let share = share(gpu.threads(), window.len());
            // prod: let landed = session.receive(flight, |bytes| {
            // prod: if let Some(error) = land(window, bytes, precision, share) {
            // prod: narrowing.get_or_insert(error);
            // prod: }
            // prod: });
            let landed = session.receive_in(flight, window, &mut narrowing); // verus
            match landed {
                Ok(Block::Done) => report.gpu_points += end - start,
                Ok(Block::Flagged) => {
                    cpu_block(self, &mut points[start..end], direction, &mut narrowing)?;
                    report.cpu_points += end - start;
                    // prod: report.fallback.get_or_insert(Fallback::Flagged);
                    first_reason(&mut report.fallback, Fallback::Flagged); // verus
                }
                // prod: Err(why) => break Some(why),
                // verus-begin
                Err(why) => {
                    failed = Some(why);
                    break;
                }
                // verus-end
            }
            settled = end;
            // verus-begin
            proof {
                let ahead = flights@;
                assert forall|i: int| 0 <= i < ahead.len() implies (#[trigger] ahead[i]).0 == settled + i * chunk
                    && ahead[i].0 < total by {
                    assert(ahead[i] == queue[i + 1]);
                    assert((i + 1) * chunk == i * chunk + chunk) by (nonlinear_arith);
                }
                let count = ahead.len() as int;
                assert((count + 1) * chunk == count * chunk + chunk) by (nonlinear_arith);
                if count > 0 {
                    assert(queue[1].0 == start + 1 * chunk);
                }
                assert(count * chunk >= 0) by (nonlinear_arith)
                    requires
                        count >= 0,
                        chunk > 0,
                ;
                if count == 0 {
                    assert(count * chunk == 0) by (nonlinear_arith)
                        requires
                            count == 0,
                    ;
                }
            }
            // verus-end
        // prod: };
        } // verus
        if let Some(why) = failed {
            // The device is not trusted for the rest of the call. The blocks still on it were
            // not written back: their points are as the caller gave them.
            // prod: drop(flights);
            // prod: drop(session);
            cpu_block(self, &mut points[settled..], direction, &mut narrowing)?;
            report.cpu_points += total - settled;
            // prod: report.fallback.get_or_insert(Fallback::Device(why));
            first_reason(&mut report.fallback, Fallback::Device(why)); // verus
        }
        // verus-mirror:end gpu_array_blocks
        Ok(report)
    }
}

} // verus!

fn main() {}
