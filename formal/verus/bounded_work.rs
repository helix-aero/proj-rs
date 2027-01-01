use vstd::prelude::*;

verus! {

pub assume_specification[ <f64>::max ](a: f64, b: f64) -> f64;

mod network {
    use super::*;

    const MIN_RETRY_DELAY_MS: f64 = 500.0;

    struct Headers;

    struct Reply {
        status: u16,
        headers: Headers,
        body: Vec<u8>,
    }

    uninterp spec fn waits_left(delay: f64) -> nat;

    uninterp spec fn is_500_ms_or_more(delay: f64) -> bool;

    #[verifier::external_body]
    fn first_wait() -> (delay: f64)
        ensures
            is_500_ms_or_more(delay),
    {
        MIN_RETRY_DELAY_MS
    }

    #[verifier::external_body]
    fn next_delay(last: f64) -> (delay: Option<f64>)
        requires
            is_500_ms_or_more(last),
        ensures
            delay matches Some(delay) ==> is_500_ms_or_more(delay) && waits_left(delay) < waits_left(last),
    {
        unimplemented!()
    }

    #[verifier::external_body]
    fn bytes_asked(size: usize) -> Option<u64> {
        u64::try_from(size).ok()
    }

    #[verifier::external_body]
    fn range_asked(offset: u64, last: u64) -> String {
        format!("bytes={offset}-{last}")
    }

    #[verifier::external_body]
    fn http_fetch(url: &str, range: Option<&String>) -> Option<Reply> {
        unimplemented!()
    }

    #[verifier::external_body]
    fn transient_reply(reply: &Reply) -> bool {
        unimplemented!()
    }

    #[verifier::external_body]
    fn last_fetch_transient() -> bool {
        unimplemented!()
    }

    #[verifier::external_body]
    fn range_start(reply: &Reply) -> Option<u64> {
        unimplemented!()
    }

    #[verifier::external_body]
    fn wait(delay: f64) {
    }

    #[verifier::loop_isolation(false)]
        // verus-mirror:start network_builtin_get
        fn get(url: &str, offset: u64, size_to_read: usize) -> Option<(Vec<u8>, Headers)> {
            // prod: let last = offset.saturating_add(u64::try_from(size_to_read).ok()?.saturating_sub(1));
            let last = offset.saturating_add(bytes_asked(size_to_read)?.saturating_sub(1)); // verus
            let range = format!("bytes={offset}-{last}");
            // prod: let mut delay = MIN_RETRY_DELAY_MS;
            let mut delay = first_wait(); // verus
            let mut reply = loop
                // verus-begin
                invariant
                    is_500_ms_or_more(delay),
                decreases waits_left(delay),
                // verus-end
            {
                delay = match http_fetch(url, Some(&range)) {
                    Some(reply) if reply.status < 300 => break reply,
                    Some(reply) if reply.status == 416 && offset > 0 => {
                        return Some((Vec::new(), reply.headers));
                    }
                    Some(reply) if transient_reply(&reply) => next_delay(delay)?,
                    None if last_fetch_transient() => next_delay(delay)?,
                    _ => return None,
                };
                // prod: std::thread::sleep(Duration::from_secs_f64(delay / 1000.0));
                wait(delay); // verus
            };
            if offset > 0 && range_start(&reply) != Some(offset) {
                return None;
            }
            reply.body.truncate(size_to_read);
            Some((reply.body, reply.headers))
        }
        // verus-mirror:end network_builtin_get

    struct TcpStream;

    impl TcpStream {
        #[verifier::external_body]
        fn read(&mut self, byte: &mut [u8; 1]) -> Result<usize, ()> {
            unimplemented!()
        }
    }

    #[verifier::external_body]
    fn io_step<T>(result: Result<T, ()>) -> Option<T> {
        result.ok()
    }

    #[verifier::external_body]
    fn note_transient() {
    }

    #[verifier::external_body]
    fn ended(head: &Vec<u8>) -> bool {
        head.ends_with(b"

")
    }

    fn open_tunnel(mut stream: TcpStream) -> Option<Vec<u8>> {
        // verus-mirror:start network_open_tunnel_loop
        let mut head = Vec::new();
        let mut byte = [0_u8; 1];
        // prod: while !head.ends_with(b"\r\n\r\n") {
        // verus-begin
        while !ended(&head)
            invariant
                head@.len() <= 16_385,
            decreases 16_385 - head@.len(),
        {
        // verus-end
            if head.len() > 16_384 {
                return None;
            }
            if io_step(stream.read(&mut byte))? == 0 {
                note_transient();
                return None;
            }
            head.push(byte[0]);
        }
        // verus-mirror:end network_open_tunnel_loop
        Some(head)
    }
}

mod gpu {
    use super::*;

    struct Encoded;

    struct Pipeline;

    struct Link;

    #[derive(Clone, Copy)]
    struct Room;

    struct Slot;

    impl Slot {
        #[verifier::external_body]
        fn new(link: &Link, pipeline: &Pipeline, need: Room) -> Result<Slot, String> {
            unimplemented!()
        }

        #[verifier::external_body]
        fn load(&mut self, link: &Link, program: &Encoded) {
        }
    }

    #[verifier::external_body]
    fn first_that_holds(kept: &Vec<Slot>, need: Room) -> (at: Option<usize>)
        ensures
            at matches Some(at) ==> at < kept@.len(),
    {
        unimplemented!()
    }

    struct GpuContext {
        link: Link,
        pipeline: Pipeline,
    }

    impl GpuContext {
        #[verifier::external_body]
        fn taken_pool(&self) -> Vec<Slot> {
            unimplemented!()
        }

        fn session(&self, program: &Encoded, need: Room, slots: usize) -> (result: Result<Vec<Slot>, String>)
            ensures
                result matches Ok(taken) ==> taken@.len() == slots,
        {
            // verus-mirror:start gpu_session_loop
            // prod: let mut kept = std::mem::take(&mut *self.pool());
            let mut kept = self.taken_pool(); // verus
            let mut taken = Vec::with_capacity(slots);
            while taken.len() < slots
                // verus-begin
                invariant
                    taken@.len() <= slots,
                ensures
                    taken@.len() == slots,
                decreases slots - taken@.len(),
                // verus-end
            {
                // prod: let slot = match kept.iter().position(|slot| slot.room.holds(need)) {
                let slot = match first_that_holds(&kept, need) { // verus
                    Some(at) => kept.swap_remove(at),
                    None => Slot::new(&self.link, &self.pipeline, need)?,
                };
                let mut slot = slot;
                slot.load(&self.link, program);
                taken.push(slot);
            }
            // verus-mirror:end gpu_session_loop
            Ok(taken)
        }
    }
}

mod wkt_import {
    use super::*;

    struct WktNode {
        children: Vec<WktNode>,
    }

    struct FactoryError;

    #[verifier::external_body]
    fn invalid(message: &str) -> FactoryError {
        unimplemented!()
    }

    #[verifier::external_body]
    fn as_f64(node: &WktNode) -> Result<f64, FactoryError> {
        unimplemented!()
    }

    fn read_towgs84(towgs84: &WktNode) -> (result: Result<Vec<f64>, FactoryError>)
        requires
            towgs84.children@.len() == 3 || towgs84.children@.len() == 7,
        ensures
            result matches Ok(values) ==> values@.len() == 7,
    {
        // verus-mirror:start wkt_import_read_towgs84
        let mut values = Vec::new();
        // prod: for child in &towgs84.children
        for child in iter: &towgs84.children // verus
            // verus-begin
            invariant
                values@.len() == iter.index(),
                iter.seq().len() == towgs84.children@.len(),
            // verus-end
        {
            // prod: values.push(as_f64(child).map_err(|_| invalid("Invalid TOWGS84 node"))?);
            values.push(as_f64(child).map_err(|_error: FactoryError| invalid("Invalid TOWGS84 node"))?); // verus
        }
        while values.len() < 7
            // verus-begin
            invariant
                values@.len() <= 7,
            ensures
                values@.len() == 7,
            decreases 7 - values@.len(),
            // verus-end
        {
            values.push(0.0);
        }
        // verus-mirror:end wkt_import_read_towgs84
        Ok(values)
    }
}

mod georef {
    use super::*;

    fn read_extent(keys: Vec<u16>, mut geographic: bool, mut pixel_is_area: bool) -> Result<(bool, bool), ()>
        requires
            keys@.len() <= isize::MAX,
    {
        // verus-mirror:start georef_read_extent_keys
        if keys.len() < 4 || keys.len() % 4 != 0 || keys[0] != 1 {
            return Err(());
        }
        let mut index = 4;
        while index + 3 < keys.len()
            // verus-begin
            invariant
                keys@.len() <= isize::MAX,
                index <= keys@.len(),
                index % 4 == 0,
                keys@.len() % 4 == 0,
            decreases keys@.len() - index,
            // verus-end
        {
            let key = keys[index];
            let value = keys[index + 3];
            if key == 1024 {
                if value == 1 {
                    geographic = false;
                } else if value != 2 {
                    return Err(());
                }
            } else if key == 1025 && value == 1 {
                pixel_is_area = true;
            }
            index += 4;
        }
        // verus-mirror:end georef_read_extent_keys
        Ok((geographic, pixel_is_area))
    }
}

mod compound {
    use super::*;

    pub(crate) struct CoordinateOperation;

    #[verifier::external_body]
    fn minus_one() -> f64 {
        -1.0
    }

    #[verifier::external_body]
    fn get_accuracy(operation: &CoordinateOperation) -> f64 {
        unimplemented!()
    }

    #[verifier::external_body]
    fn is_etrs89_ensemble_pair(first: &CoordinateOperation, second: &CoordinateOperation, accuracy: f64) -> bool {
        unimplemented!()
    }

    #[verifier::external_body]
    fn is_noop(operation: &CoordinateOperation) -> bool {
        unimplemented!()
    }

    // verus-mirror:start compound_accuracy_of_steps
    pub(crate) fn get_accuracy_of_steps(operations: &[CoordinateOperation]) -> f64 {
        // prod: let mut accuracy = -1.0_f64;
        let mut accuracy = minus_one(); // verus
        let mut index = 0;
        while index < operations.len()
            // verus-begin
            invariant
                index <= operations@.len(),
            decreases operations@.len() - index,
            // verus-end
        {
            let subops_accuracy = get_accuracy(&operations[index]);
            if subops_accuracy < 0.0 {
                // prod: return -1.0;
                return minus_one(); // verus
            }
            if accuracy < 0.0 {
                accuracy = 0.0;
            }
            if subops_accuracy > 0.0 && index + 1 < operations.len() {
                let first = &operations[index];
                let second = &operations[index + 1];
                let next_accuracy = get_accuracy(second);
                let largest = subops_accuracy.max(next_accuracy);
                if next_accuracy > 0.0
                    && is_etrs89_ensemble_pair(first, second, largest)
                    && (is_noop(first) || is_noop(second))
                {
                    accuracy += largest;
                    index += 2;
                    continue;
                }
            }
            accuracy += subops_accuracy;
            index += 1;
        }
        accuracy
    }
    // verus-mirror:end compound_accuracy_of_steps
}

mod niche {
    use super::*;

    #[derive(Clone, Copy, PartialEq, Eq, Structural)]
    enum DerivedKind {
        Vertical,
        Other,
    }

    struct Method;

    impl Method {
        #[verifier::external_body]
        fn epsg_text(&self) -> &str {
            unimplemented!()
        }
    }

    struct Conversion {
        method: Method,
    }

    struct DerivedCRS {
        base: Box<Crs>,
        conversion: Conversion,
        kind: DerivedKind,
    }

    enum Crs {
        Derived(DerivedCRS),
        Other,
    }

    impl DerivedCRS {
        fn base_crs(&self) -> (base: &Crs)
            ensures
                *base == *self.base,
        {
            &self.base
        }

        fn kind(&self) -> DerivedKind {
            self.kind
        }
    }

    // verus-mirror:start wkt_niche_simple_vertical_derivation
    fn simple_vertical_derivation(crs: &DerivedCRS) -> bool {
        let mut current = crs;
        loop
            // verus-begin
            decreases *current,
            // verus-end
        {
            let code = current.conversion.method.epsg_text();
            // prod: if !matches!(code, "1069" | "1104" | "1068") {
            if !(code == "1069" || code == "1104" || code == "1068") { // verus
                return false;
            }
            match current.base_crs() {
                Crs::Derived(next) if next.kind() == DerivedKind::Vertical => current = next,
                _ => return true,
            }
        }
    }
    // verus-mirror:end wkt_niche_simple_vertical_derivation

    fn vertical_view(crs: &DerivedCRS) -> &Crs {
        // verus-mirror:start wkt_niche_vertical_view
        let mut innermost = crs.base_crs();
        while let Crs::Derived(next) = innermost
            // verus-begin
            decreases *innermost,
            // verus-end
        {
            innermost = next.base_crs();
        }
        // verus-mirror:end wkt_niche_vertical_view
        innermost
    }
}

fn main() {
}

} // verus!
