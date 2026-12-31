use vstd::prelude::*;

verus! {

pub assume_specification<T, F: FnOnce(T) -> bool>[ Option::<T>::is_some_and ](option: Option<T>, test: F) -> (result: bool)
    requires
        option matches Some(value) ==> call_requires(test, (value,)),
    ensures
        option matches Some(value) ==> call_ensures(test, (value,), result),
        option is None ==> !result,
;

pub assume_specification<T: Clone>[ <[T]>::to_vec ](slice: &[T]) -> (copy: Vec<T>)
    ensures
        copy@ == slice@,
;

struct NetworkError;

// verus-mirror:start chunk_size
// prod: pub(crate) const CHUNK_SIZE: usize = 16384;
const CHUNK_SIZE: usize = 16384; // verus
// verus-mirror:end chunk_size

// verus-mirror:start max_chunks
const MAX_CHUNKS: u64 = 64;
// verus-mirror:end max_chunks

// verus-mirror:start chunk_bytes
// prod: fn chunk_bytes() -> u64 {
// verus-begin
fn chunk_bytes() -> (result: u64)
    ensures
        result == CHUNK_SIZE,
{
// verus-end
    u64::try_from(CHUNK_SIZE).unwrap_or(u64::MAX)
}
// verus-mirror:end chunk_bytes

// verus-mirror:start len_u64
// prod: fn len_u64(bytes: &[u8]) -> u64 {
// verus-begin
fn len_u64(bytes: &[u8]) -> (result: u64)
    ensures
        result == bytes@.len(),
{
    assert(bytes.len() == bytes@.len());
// verus-end
    u64::try_from(bytes.len()).unwrap_or(u64::MAX)
}
// verus-mirror:end len_u64

spec fn holds(content: Seq<u8>, index: int, piece: Seq<u8>) -> bool {
    &&& piece.len() > 0 ==> index * CHUNK_SIZE + piece.len() <= content.len()
    &&& forall|i: int| 0 <= i < piece.len() ==> #[trigger] piece[i] == content[index * CHUNK_SIZE + i]
}

#[verifier::external_body]
fn no_size() -> NetworkError {
    unimplemented!()
}

#[derive(Clone, Copy)]
struct NetworkHandle(u64);

struct OpenReply {
    handle: NetworkHandle,
    data: Vec<u8>,
}

spec fn served(content: Seq<u8>, offset: int, data: Seq<u8>) -> bool {
    &&& data.len() > 0 ==> offset + data.len() <= content.len()
    &&& forall|i: int| 0 <= i < data.len() ==> #[trigger] data[i] == content[offset + i]
}

struct RemoteFile {
    total: Option<u64>,
    last_downloaded: Option<u64>,
    blocks: u64,
    handle: Option<NetworkHandle>,
    short_replies: u32,
    held: Ghost<Seq<u8>>,
}

impl RemoteFile {
    spec fn content(self) -> Seq<u8> {
        self.held@
    }

    #[verifier::external_body]
    fn load_from_disk(&self, first: u64, last: u64) {
        unimplemented!()
    }

    #[verifier::external_body]
    fn cached(&mut self, index: u64) -> (result: Result<Option<Vec<u8>>, NetworkError>)
        ensures
            final(self).content() == old(self).content(),
            result matches Ok(Some(piece)) ==> holds(old(self).content(), index as int, piece@),
    {
        unimplemented!()
    }

    #[verifier::external_body]
    fn in_memory(&self, index: u64) -> bool {
        unimplemented!()
    }

    fn ends_before(&self, start: u64) -> bool {
        match self.total {
            Some(total) => start >= total,
            None => false,
        }
    }

    #[verifier::external_body]
    fn read_range(&self, handle: NetworkHandle, offset: u64, size: usize) -> (result: Result<Vec<u8>, NetworkError>)
        requires
            size <= MAX_CHUNKS * CHUNK_SIZE,
        ensures
            result matches Ok(data) ==> served(self.content(), offset as int, data@),
    {
        unimplemented!()
    }

    #[verifier::external_body]
    fn open(&self, offset: u64, size: usize) -> (result: Result<OpenReply, NetworkError>)
        requires
            size <= MAX_CHUNKS * CHUNK_SIZE,
        ensures
            result matches Ok(reply) ==> served(self.content(), offset as int, reply.data@),
    {
        unimplemented!()
    }

    #[verifier::external_body]
    fn short_reply(&mut self)
        ensures
            final(self).content() == old(self).content(),
    {
        unimplemented!()
    }

    #[verifier::external_body]
    fn observe(&mut self, handle: NetworkHandle)
        ensures
            final(self).content() == old(self).content(),
    {
        unimplemented!()
    }

    #[verifier::external_body]
    fn release(&mut self)
        ensures
            final(self).content() == old(self).content(),
    {
        unimplemented!()
    }

    #[verifier::external_body]
    fn keep(&self, low: u64, data: &[u8]) {
        unimplemented!()
    }

    // verus-mirror:start remote_fetch
    // prod: fn fetch(&mut self, low: u64, high: u64) -> Result<Vec<u8>, NetworkError> {
    // verus-begin
    fn fetch(&mut self, low: u64, high: u64) -> (result: Result<Vec<u8>, NetworkError>)
        ensures
            final(self).content() == old(self).content(),
            result matches Ok(data) ==> holds(old(self).content(), low as int, data@),
    {
    // verus-end
        let chunk = chunk_bytes();
        let start = low.saturating_mul(chunk);
        // `NetworkFile::read`: a read that starts where the last one ended doubles the request
        // (up to 100 chunks before the cap), any other read asks one chunk; the request covers
        // the range asked for, stops before a chunk already cached, and is capped at 64 chunks;
        // the caller's loop asks the rest.
        if self.last_downloaded == Some(start) {
            if self.blocks < 100 {
                self.blocks *= 2;
            }
        } else {
            self.blocks = 1;
        }
        let needed = high.saturating_sub(low).saturating_add(1);
        self.blocks = self.blocks.max(needed);
        // `gNetworkChunkCache.get` looks in memory, then in `cache.db`.
        // prod: let cached_at = (1..self.blocks.min(MAX_CHUNKS)).find(|&step| {
        // verus-begin
        let cached_at = (1..self.blocks.min(MAX_CHUNKS)).find(|held: &u64| -> (cached: bool) {
            let step = *held;
        // verus-end
            let index = low.saturating_add(step);
            self.load_from_disk(index, index);
            // prod: self.cache().get(&self.url, index).is_some()
            self.in_memory(index) // verus
        });
        if let Some(step) = cached_at {
            self.blocks = step;
        }
        if self.blocks > MAX_CHUNKS {
            self.blocks = MAX_CHUNKS;
        }
        let high = low.saturating_add(self.blocks).saturating_sub(1);
        let stop = high.saturating_add(1).saturating_mul(chunk);
        // prod: if self.total.is_some_and(|total| start >= total) || stop <= start {
        if self.ends_before(start) || stop <= start { // verus
            return Ok(Vec::new());
        }
        let size = usize::try_from(stop - start).unwrap_or(usize::MAX);
        // verus-begin
        proof {
            assert(self.blocks <= MAX_CHUNKS);
            assert(size <= MAX_CHUNKS * CHUNK_SIZE) by (nonlinear_arith)
                requires
                    size <= stop - start,
                    chunk == CHUNK_SIZE,
                    start == (if low * chunk <= u64::MAX { low * chunk } else { u64::MAX as int }),
                    stop <= (low + self.blocks) * chunk,
                    stop > start,
                    self.blocks <= MAX_CHUNKS,
            ;
            assert(start == low * CHUNK_SIZE);
        }
        // verus-end
        let (handle, mut data) = match self.handle {
            Some(handle) => (
                handle,
                // prod: self.callbacks.imp().read_range(handle, start, size)?,
                self.read_range(handle, start, size)?, // verus
            ),
            None => {
                // prod: let reply = self.callbacks.imp().open(&self.url, start, size)?;
                let reply = self.open(start, size)?; // verus
                self.handle = Some(reply.handle);
                (reply.handle, reply.data)
            }
        };
        let first_open = self.total.is_none();
        if let Some(total) = self.total {
            let wanted = (stop - start).min(total.saturating_sub(start));
            if len_u64(&data) < wanted {
                // PROJ takes a reply of one chunk or more, and asks for the rest. The part of a
                // chunk at its end is not kept: it would pass for the last chunk of the file.
                data.truncate(data.len() - data.len() % CHUNK_SIZE);
                if data.is_empty() {
                    self.short_reply();
                    // prod: return Err(short_reply(&self.url, start));
                    return Err(no_size()); // verus
                }
            }
        }
        self.short_replies = 0;
        self.observe(handle);
        if first_open && self.total.is_none() {
            // `NetworkFile::open`: a file whose first reply gives no `Content-Range` size is not
            // opened, and its handle is closed.
            self.release();
            // prod: return Err(NetworkError::Open(format!(
            // prod: "{}: no Content-Range in the reply",
            // prod: self.url
            // prod: )));
            return Err(no_size()); // verus
        }
        if self.total.is_none() && data.len() < size {
            // No `Content-Range`, and the reply ends before the size asked for: the file ends
            // there. With `Content-Range`, the size is that one, whatever the reply holds.
            self.total = Some(start.saturating_add(u64::try_from(data.len()).unwrap_or(0)));
        }
        self.last_downloaded = Some(start.saturating_add(len_u64(&data)));
        self.keep(low, &data);
        Ok(data)
    }
    // verus-mirror:end remote_fetch

    // verus-mirror:start remote_read_at
    // prod: pub(crate) fn read_at(&mut self, offset: u64, len: usize) -> Result<Vec<u8>, NetworkError> {
    // verus-begin
    pub(crate) fn read_at(&mut self, offset: u64, len: usize) -> (result: Result<Vec<u8>, NetworkError>)
        ensures
            result matches Ok(out) ==> {
                &&& out@.len() <= len
                &&& out@.len() > 0 ==> offset + out@.len() <= old(self).content().len()
                &&& forall|i: int| 0 <= i < out@.len() ==> #[trigger] out@[i] == old(self).content()[offset + i]
            },
    {
    // verus-end
        if len == 0 {
            return Ok(Vec::new());
        }
        let mut left = u64::try_from(len)
            .unwrap_or(u64::MAX)
            .min(u64::MAX - offset);
        if let Some(total) = self.total {
            if offset >= total {
                return Ok(Vec::new());
            }
            left = left.min(total - offset);
        }
        // prod: self.cache().trim();
        let chunk = chunk_bytes();
        let mut out = Vec::new();
        let mut at = offset;
        while left > 0
            // verus-begin
            invariant
                chunk == 16384,
                self.content() == old(self).content(),
                at == offset + out@.len(),
                out@.len() + left <= len,
                at + left <= u64::MAX,
                out@.len() > 0 ==> at <= self.content().len(),
                forall|i: int| 0 <= i < out@.len() ==> #[trigger] out@[i] == self.content()[offset + i],
            decreases left,
            // verus-end
        {
            let index = at / chunk;
            self.load_from_disk(index, index);
            assert(index * chunk <= at < index * chunk + chunk); // verus
            let last = (at + left - 1) / chunk;
            let mut region = match self.cached(index)? {
                Some(piece) => piece,
                None => self.fetch(index, last)?,
            };
            let skip = at - index * chunk;
            if self.is_cut(index, &region, skip + left) {
                region = self.fetch(index, last)?;
            }
            let available = len_u64(&region).saturating_sub(skip);
            if available == 0 {
                break;
            }
            let count = left.min(available);
            let (Ok(from), Ok(until)) = (usize::try_from(skip), usize::try_from(skip + count))
            else {
                break;
            };
            out.extend_from_slice(&region[from..until]);
            // verus-begin
            proof {
                assert(region@[skip + count - 1] == self.content()[index * chunk + skip + count - 1]);
            }
            // verus-end
            at += count;
            left -= count;
            if region.len() < CHUNK_SIZE && left != 0 {
                break;
            }
        }
        Ok(out)
    }
    // verus-mirror:end remote_read_at

    // verus-mirror:start remote_is_cut
    // prod: fn is_cut(&self, index: u64, piece: &[u8], until: u64) -> bool {
    // verus-begin
    fn is_cut(&self, index: u64, piece: &[u8], until: u64) -> (result: bool)
        ensures
            result <==> self.total is Some && piece@.len() < until && piece@.len() < CHUNK_SIZE
                && index * CHUNK_SIZE + piece@.len() < self.total->0,
    {
    // verus-end
        let chunk = chunk_bytes();
        // prod: self.total.is_some_and(|total| {
        // verus-begin
        self.total.is_some_and(|total: u64| -> (cut: bool)
            ensures
                cut <==> piece@.len() < until && piece@.len() < CHUNK_SIZE
                    && index * CHUNK_SIZE + piece@.len() < total,
        {
        // verus-end
            let held = total.saturating_sub(index.saturating_mul(chunk)).min(chunk);
            len_u64(piece) < held.min(until)
        })
    }
    // verus-mirror:end remote_is_cut
}

struct RemoteReader {
    position: u64,
    window: Option<(u64, Vec<u8>)>,
}

spec fn window_part(window: (u64, Vec<u8>), position: u64, len: int) -> Seq<u8> {
    let from = position - window.0;
    let bytes = window.1@;
    if from < 0 || from >= bytes.len() {
        Seq::empty()
    } else {
        bytes.subrange(from, if from + len <= bytes.len() { from + len } else { bytes.len() as int })
    }
}

impl RemoteReader {
    #[verifier::external_body]
    fn file_read_at(&self, position: u64, len: usize) -> Result<Vec<u8>, NetworkError> {
        unimplemented!()
    }

    // verus-mirror:start window_read
    // prod: fn window_read(&mut self, len: usize) -> Option<Vec<u8>> {
    // verus-begin
    fn window_read(&mut self, len: usize) -> (result: Option<Vec<u8>>)
        ensures
            *final(self) == *old(self),
            result is Some <==> old(self).window is Some,
            result matches Some(served) ==> served@ == window_part(old(self).window->0, old(self).position, len as int),
    {
    // verus-end
        let (start, bytes) = self.window.as_ref()?;
        let from = self
            .position
            .checked_sub(*start)
            // prod: .and_then(|offset| usize::try_from(offset).ok())
            // verus-begin
            .and_then(|offset: u64| -> (converted: Option<usize>)
                ensures converted == (if offset <= usize::MAX { Some(offset as usize) } else { None }),
                { usize::try_from(offset).ok() })
            // verus-end
            .unwrap_or(usize::MAX);
        let served = bytes
            .get(from..)
            // prod: .map(|rest| rest[..rest.len().min(len)].to_vec())
            // verus-begin
            .map(|rest: &[u8]| -> (copy: Vec<u8>)
                ensures copy@ == rest@.subrange(0, if len <= rest@.len() { len as int } else { rest@.len() as int }),
                { rest[..rest.len().min(len)].to_vec() })
            // verus-end
            .unwrap_or_default();
        // verus-begin
        proof {
            let offset = old(self).position - *start;
            let part = window_part(old(self).window->0, old(self).position, len as int);
            assert(bytes.len() == bytes@.len());
            if offset < 0 || offset >= bytes@.len() {
                assert(served@.len() == 0);
            } else {
                assert(from == offset);
            }
            assert(part =~= served@);
        }
        // verus-end
        Some(served)
    }
    // verus-mirror:end window_read

    // verus-mirror:start reader_read
    // prod: fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
    // verus-begin
    fn read(&mut self, buf: &mut [u8]) -> (result: Result<usize, NetworkError>)
        ensures
            result matches Ok(count) ==> {
                &&& count <= old(buf)@.len()
                &&& final(buf)@.len() == old(buf)@.len()
                &&& final(buf)@.skip(count as int) == old(buf)@.skip(count as int)
                &&& old(self).position + count <= u64::MAX ==> final(self).position == old(self).position + count
                &&& old(self).window matches Some(window) ==>
                    final(buf)@.take(count as int) == window_part(window, old(self).position, old(buf)@.len() as int)
            },
    {
    // verus-end
        if buf.is_empty() {
            return Ok(0);
        }
        if let Some(served) = self.window_read(buf.len()) {
            let count = served.len();
            buf[..count].copy_from_slice(&served);
            self.position = self.position.saturating_add(len_u64(&served));
            return Ok(count);
        }
        // prod: let bytes = self.file().read_at(self.position, buf.len())?;
        let bytes = self.file_read_at(self.position, buf.len())?; // verus
        let count = bytes.len().min(buf.len());
        buf[..count].copy_from_slice(&bytes[..count]);
        self.position = self.position.saturating_add(len_u64(&bytes[..count]));
        Ok(count)
    }
    // verus-mirror:end reader_read
}

} // verus!

fn main() {}
