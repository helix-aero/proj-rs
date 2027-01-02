//! Ranged reads of a remote file through the application's callbacks, as PROJ reads a grid
//! (`NetworkFile`, `DOWNLOAD_CHUNK_SIZE` in `src/filemanager.cpp`).
//!
//! The file is read in chunks of [`CHUNK_SIZE`] bytes. The chunks already read, and the properties
//! of each URL (size, `Last-Modified`, `ETag`), are kept in a cache shared by every file of the
//! same builder. A second creation or a second transform asks the callbacks for nothing it already
//! has, and every reply is compared with the properties of its URL. A range with missing chunks is
//! one call:
//! `open` when no handle is open for the file, `read_range` on the handle otherwise. The handle
//! stays open until the file is released, which is what lets a tile read after creation reuse
//! it. After each call the headers `Content-Range`, `Last-Modified` and `ETag` are asked, in
//! that order, as PROJ asks them.

use std::collections::HashMap;
use std::io::{self, Read, Seek, SeekFrom};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};

use crate::grid_file::GridFile;
use crate::network::{content_range_total, Callbacks, NetworkError, NetworkHandle};

/// Bytes of one chunk, `DOWNLOAD_CHUNK_SIZE` in PROJ 9.9.0.
// verus-mirror:start chunk_size
pub(crate) const CHUNK_SIZE: usize = 16384;
// verus-mirror:end chunk_size

/// The chunks kept for one context, `gridChunkCache.max_size` in PROJ 9.9.0 (300 MB). Past it
/// the cache is emptied before the next read. PROJ evicts by age, which is not reproduced.
const CACHE_MAX_BYTES: usize = 300 * 1024 * 1024;

/// The chunks read so far, by URL and chunk index, and the properties of each URL: the size and the
/// `Last-Modified` and `ETag` of the reply that set them (`gNetworkFileProperties` of PROJ 9.9.0,
/// kept per URL and shared by every `RemoteFile` of the builder). A second `RemoteFile` of the same
/// URL knows where the file ends without a call, and compares its replies with the properties.
#[derive(Default)]
pub(crate) struct ChunkCache {
    chunks: HashMap<String, HashMap<u64, Vec<u8>>>,
    properties: HashMap<String, Validators>,
    bytes: usize,
}

impl ChunkCache {
    fn get(&self, url: &str, index: u64) -> Option<&[u8]> {
        self.chunks.get(url)?.get(&index).map(Vec::as_slice)
    }

    /// The properties of `url` become those of its last reply. The chunks of another version go.
    fn set_properties(&mut self, url: &str, now: &Validators) {
        if self.properties.get(url) == Some(now) {
            return;
        }
        self.forget_chunks(url);
        self.properties.insert(url.to_owned(), now.clone());
    }

    /// Forgets the chunks of `url` when its file changed. PROJ empties every chunk in memory
    /// (`clearMemoryCache`); the chunks of the other URLs are kept here.
    fn forget_chunks(&mut self, url: &str) {
        if let Some(file) = self.chunks.remove(url) {
            let freed: usize = file.values().map(Vec::len).sum();
            self.bytes = self.bytes.saturating_sub(freed);
        }
    }

    /// Stores the chunks of `data`, which starts at chunk `first`.
    fn store(&mut self, url: &str, first: u64, data: &[u8]) {
        let file = self.chunks.entry(url.to_owned()).or_default();
        for (position, piece) in data.chunks(CHUNK_SIZE).enumerate() {
            let Ok(offset) = u64::try_from(position) else {
                break;
            };
            if let Some(old) = file.insert(first.saturating_add(offset), piece.to_vec()) {
                self.bytes = self.bytes.saturating_sub(old.len());
            }
            self.bytes = self.bytes.saturating_add(piece.len());
        }
    }

    /// Empties the cache once it is over its budget. Called before a read, never during one, so
    /// the chunks a read has just looked at are still there.
    fn trim(&mut self) {
        if self.bytes > CACHE_MAX_BYTES {
            self.chunks.clear();
            self.bytes = 0;
        }
    }
}

/// The properties of a file that its replies give: the size from `Content-Range`, and the
/// `Last-Modified` and `ETag` headers (empty when absent). PROJ's `FileProperties`.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Validators {
    size: u64,
    last_modified: String,
    etag: String,
}

/// One remote file read through the callbacks. Dropping it closes its handle.
#[derive(Debug)]
pub(crate) struct RemoteFile {
    url: String,
    callbacks: Callbacks,
    handle: Option<NetworkHandle>,
    /// The size of the file, from `Content-Range`. A reply that ends early also sets it.
    total: Option<u64>,
    /// The version this file reads: the properties of the URL when it was opened, then those of
    /// its last reply. PROJ's `m_props`.
    version: Option<Validators>,
    /// Set once a reply, or the cache, holds another version than `version` (PROJ's
    /// `m_hasChanged`, which does not look at what the cache holds).
    changed: bool,
    /// The chunk database (`cache.db`) of the context, when its cache is on.
    disk: Option<crate::network_cache::Settings>,
    /// The short replies since the last whole one.
    short_replies: u32,
    /// Chunks the next request asks for, doubled on sequential reads (`m_nBlocksToDownload`).
    blocks: u64,
    /// Where the last request ended (`m_lastDownloadedOffset`).
    last_downloaded: Option<u64>,
}

impl From<crate::network_cache::FileProperties> for Validators {
    fn from(props: crate::network_cache::FileProperties) -> Self {
        Self {
            size: props.size,
            last_modified: props.last_modified,
            etag: props.etag,
        }
    }
}

/// The reads of a whole file, when it changes while it is read. PROJ reads it once, and uses the
/// bytes of two versions.
const MAX_WHOLE_READS: usize = 3;

/// The most chunks one request asks for (`MAX_CHUNKS` of PROJ).
// verus-mirror:start max_chunks
const MAX_CHUNKS: u64 = 64;
// verus-mirror:end max_chunks

impl RemoteFile {
    pub(crate) fn new(url: &str, callbacks: Callbacks) -> Self {
        let version = callbacks
            .chunks
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .properties
            .get(url)
            .cloned();
        let ctx = crate::network::context();
        let disk = ctx.chunk_cache();
        let mut file = Self {
            url: url.to_owned(),
            callbacks,
            handle: None,
            total: version.as_ref().map(|known| known.size),
            version,
            changed: false,
            disk,
            short_replies: 0,
            blocks: 1,
            last_downloaded: None,
        };
        if file.total.is_none() {
            file.properties_from_disk();
        }
        file
    }

    /// `NetworkFilePropertiesCache::tryGet`: the properties `cache.db` holds for the URL, when
    /// they were checked less than the time-to-live ago, become the properties in memory.
    fn properties_from_disk(&mut self) {
        let Some(settings) = &self.disk else {
            return;
        };
        let Some(cache) = crate::network_cache::DiskChunkCache::open(&settings.path) else {
            return;
        };
        let Some(props) = cache.properties(&self.url) else {
            return;
        };
        if crate::network_cache::is_expired(&props, settings.ttl_seconds) {
            return;
        }
        let known = Validators::from(props);
        // Another file may have had a reply since the properties in memory were looked at.
        let known = self
            .cache()
            .properties
            .entry(self.url.clone())
            .or_insert(known)
            .clone();
        self.total = Some(known.size);
        self.version = Some(known);
    }

    /// Chunk `index` in memory. When the memory holds another version of the file than this one
    /// reads, the file is marked changed, as when a reply differs, and the read fails before any
    /// request: what it asks for is a place of the old version.
    fn cached(&mut self, index: u64) -> Result<Option<Vec<u8>>, NetworkError> {
        let shared = Arc::clone(&self.callbacks.chunks);
        let cache = shared.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(known) = cache.properties.get(&self.url) {
            if self.version.as_ref() != Some(known) {
                self.total = Some(known.size);
                if self.version.replace(known.clone()).is_some() {
                    self.changed = true;
                    return Err(NetworkError::ReadRange(format!("{}: changed", self.url)));
                }
            }
        }
        Ok(cache.get(&self.url, index).map(<[u8]>::to_vec))
    }

    /// `NetworkChunkCache::get` past the memory: the chunks of `first..=last` that `cache.db`
    /// holds join the memory cache. Only once the URL has properties in memory, from a fresh
    /// entry of the database or from a reply, so a stale entry is checked before it is read.
    fn load_from_disk(&self, first: u64, last: u64) {
        let Some(settings) = &self.disk else {
            return;
        };
        let (known, missing): (Validators, Vec<u64>) = {
            let cache = self.cache();
            let Some(known) = cache.properties.get(&self.url) else {
                return;
            };
            let missing = (first..=last)
                .filter(|&index| cache.get(&self.url, index).is_none())
                .collect();
            (known.clone(), missing)
        };
        if missing.is_empty() {
            return;
        }
        let Some(disk) = crate::network_cache::DiskChunkCache::open(&settings.path) else {
            return;
        };
        // The chunks of the database are of the version of its properties, which another process
        // may have replaced.
        if disk.properties(&self.url).map(Validators::from).as_ref() != Some(&known) {
            return;
        }
        for index in missing {
            if let Some(chunk) = disk.chunk(&self.url, index) {
                let mut cache = self.cache();
                if cache.properties.get(&self.url) == Some(&known) {
                    cache.store(&self.url, index, &chunk);
                }
            }
        }
    }

    /// `NetworkChunkCache::insert` on the disk: each chunk read goes to `cache.db`, when the
    /// database holds the properties of the reply that gave it.
    fn store_on_disk(&self, first: u64, data: &[u8], reply: &Validators) {
        let Some(settings) = &self.disk else {
            return;
        };
        let Some(disk) = crate::network_cache::DiskChunkCache::open(&settings.path) else {
            return;
        };
        if disk.properties(&self.url).map(Validators::from).as_ref() != Some(reply) {
            return;
        }
        for (position, piece) in data.chunks(CHUNK_SIZE).enumerate() {
            let index = first.saturating_add(u64::try_from(position).unwrap_or(u64::MAX));
            let _stored = disk.insert_chunk(&self.url, index, piece, settings.max_bytes);
        }
    }

    /// The size of the file, once a reply has given it.
    pub(crate) fn size(&self) -> Option<u64> {
        self.total
    }

    pub(crate) fn has_changed(&self) -> bool {
        self.changed
    }

    fn cache(&self) -> MutexGuard<'_, ChunkCache> {
        self.callbacks
            .chunks
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
    }

    /// The URL this file reads, as `Cannot open <url>` names it.
    pub(crate) fn url(&self) -> &str {
        &self.url
    }

    /// Up to `len` bytes from `offset`, fewer at the end of the file, as PROJ's
    /// `NetworkFile::read`: chunk after chunk, each from memory, then `cache.db`, else downloaded
    /// with the chunks after it ([`Self::fetch`]); the next chunks then come from the cache.
    // verus-mirror:start remote_read_at
    pub(crate) fn read_at(&mut self, offset: u64, len: usize) -> Result<Vec<u8>, NetworkError> {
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
        self.cache().trim();
        let chunk = chunk_bytes();
        let mut out = Vec::new();
        let mut at = offset;
        while left > 0 {
            let index = at / chunk;
            self.load_from_disk(index, index);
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
            at += count;
            left -= count;
            if region.len() < CHUNK_SIZE && left != 0 {
                break;
            }
        }
        Ok(out)
    }
    // verus-mirror:end remote_read_at

    /// The first chunk, as the open of PROJ takes it: whatever the first reply holds of it.
    pub(crate) fn first_chunk(&mut self) -> Result<Vec<u8>, NetworkError> {
        self.cache().trim();
        self.load_from_disk(0, 0);
        let mut piece = match self.cached(0)? {
            Some(piece) => piece,
            None => self.fetch(0, 0)?,
        };
        piece.truncate(CHUNK_SIZE);
        Ok(piece)
    }

    /// Whether `piece`, the bytes of the chunk `index`, ends before the byte `until` of the chunk
    /// where the file goes on. The first reply can be such a piece: a grid is opened with what it
    /// holds, and PROJ then never asks for the rest.
    // verus-mirror:start remote_is_cut
    fn is_cut(&self, index: u64, piece: &[u8], until: u64) -> bool {
        let chunk = chunk_bytes();
        self.total.is_some_and(|total| {
            let held = total.saturating_sub(index.saturating_mul(chunk)).min(chunk);
            len_u64(piece) < held.min(until)
        })
    }
    // verus-mirror:end remote_is_cut

    /// Asks the callbacks for the chunks `low..=high`, stores them, and returns the bytes read.
    /// The request is whole chunks, past the end of the file too, as PROJ's `NetworkFile::read`
    /// asks it: the callbacks answer with what the file holds. A chunk that starts past the end
    /// is not asked.
    // verus-mirror:start remote_fetch
    fn fetch(&mut self, low: u64, high: u64) -> Result<Vec<u8>, NetworkError> {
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
        let cached_at = (1..self.blocks.min(MAX_CHUNKS)).find(|&step| {
            let index = low.saturating_add(step);
            self.load_from_disk(index, index);
            self.cache().get(&self.url, index).is_some()
        });
        if let Some(step) = cached_at {
            self.blocks = step;
        }
        if self.blocks > MAX_CHUNKS {
            self.blocks = MAX_CHUNKS;
        }
        let high = low.saturating_add(self.blocks).saturating_sub(1);
        let stop = high.saturating_add(1).saturating_mul(chunk);
        if self.total.is_some_and(|total| start >= total) || stop <= start {
            return Ok(Vec::new());
        }
        let size = usize::try_from(stop - start).unwrap_or(usize::MAX);
        let (handle, mut data) = match self.handle {
            Some(handle) => (
                handle,
                self.callbacks.imp().read_range(handle, start, size)?,
            ),
            None => {
                let reply = self.callbacks.imp().open(&self.url, start, size)?;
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
                    return Err(short_reply(&self.url, start));
                }
            }
        }
        self.short_replies = 0;
        self.observe(handle);
        if first_open && self.total.is_none() {
            // `NetworkFile::open`: a file whose first reply gives no `Content-Range` size is not
            // opened, and its handle is closed.
            self.release();
            return Err(NetworkError::Open(format!(
                "{}: no Content-Range in the reply",
                self.url
            )));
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

    /// Counts a short reply. PROJ asks nothing more, and a grid replaced by a shorter file
    /// never works again: its old places are past the end of the new one. Here the second one
    /// in a row marks the file changed and forgets its version, so that the next open asks the
    /// server for it. A server that does not answer is no sign of a change: the grid stays.
    fn short_reply(&mut self) {
        // verus-mirror:start network_short_replies
        self.short_replies += 1;
        if self.short_replies < 2 || self.version.is_none() {
            return;
        }
        // verus-mirror:end network_short_replies
        self.changed = true;
        {
            let mut cache = self.cache();
            if cache.properties.get(&self.url) != self.version.as_ref() {
                return;
            }
            cache.forget_chunks(&self.url);
            cache.properties.remove(&self.url);
        }
        if let Some(settings) = &self.disk {
            if let Some(disk) = crate::network_cache::DiskChunkCache::open(&settings.path) {
                let _expired = disk.expire(&self.url);
            }
        }
    }

    /// The headers after a call, asked in PROJ's order: `Content-Range`, then `Last-Modified` and
    /// `ETag`. PROJ asks them no more once the file has changed; here they still say which version
    /// a reply is of, for the caches. `Content-Range`
    /// gives the size of the file. A reply that gives a size is compared
    /// with the version this file reads (`NetworkFile::read`), which the first reply sets. A reply
    /// that differs means the file changed while it was open: the chunks of
    /// the URL are dropped, the properties become the reply's, and this file is marked changed
    /// (PROJ's `gNetworkFileProperties.insert` and `clearMemoryCache`, then `m_hasChanged`).
    fn observe(&mut self, handle: NetworkHandle) {
        let imp = self.callbacks.imp();
        let total = imp
            .header(handle, "Content-Range")
            .and_then(|value| content_range_total(&value));
        let last_modified = imp.header(handle, "Last-Modified");
        let etag = imp.header(handle, "ETag");
        let Some(size) = total else {
            return;
        };
        self.total = Some(size);
        let now = Validators {
            size,
            last_modified: last_modified.unwrap_or_default(),
            etag: etag.unwrap_or_default(),
        };
        let before = self.version.replace(now.clone());
        if before.as_ref() == Some(&now) {
            return;
        }
        if before.is_some() {
            self.changed = true;
        }
        let new = {
            let mut cache = self.cache();
            let new = cache.properties.get(&self.url) != Some(&now);
            cache.set_properties(&self.url, &now);
            new
        };
        // `NetworkFilePropertiesCache::insert` writes the properties to `cache.db` too, which
        // invalidates the chunks it holds for an older file.
        if new {
            self.properties_to_disk(&now);
        }
    }

    /// Stores the chunks of a reply in the caches, unless they hold another version than the one
    /// this file reads: another file has then seen a change since.
    fn keep(&self, low: u64, data: &[u8]) {
        {
            let mut cache = self.cache();
            if cache.properties.get(&self.url) != self.version.as_ref() {
                return;
            }
            cache.store(&self.url, low, data);
        }
        if let Some(version) = &self.version {
            self.store_on_disk(low, data, version);
        }
    }

    fn properties_to_disk(&self, now: &Validators) {
        let Some(settings) = &self.disk else {
            return;
        };
        let Some(disk) = crate::network_cache::DiskChunkCache::open(&settings.path) else {
            return;
        };
        let _stored = disk.insert_properties(
            &self.url,
            &crate::network_cache::FileProperties {
                size: now.size,
                last_checked: crate::network_cache::unix_now(),
                last_modified: now.last_modified.clone(),
                etag: now.etag.clone(),
            },
        );
    }

    /// The whole file, for the grids and models read whole. The first chunk is read as the open
    /// of PROJ reads it, then the file in one read, as PROJ's readers do (`seek` to the end,
    /// `tell`, one `read`). `None` when the file cannot be read or is larger than `max`.
    pub(crate) fn read_whole(&mut self, max: u64) -> Option<Vec<u8>> {
        for _ in 0..MAX_WHOLE_READS {
            let bytes = self.read_whole_once(max);
            if !self.changed {
                return bytes;
            }
            self.release();
            self.changed = false;
        }
        None
    }

    fn read_whole_once(&mut self, max: u64) -> Option<Vec<u8>> {
        self.first_chunk().ok()?;
        let total = self.total?;
        if total > max {
            return None;
        }
        let bytes = self.read_at(0, usize::try_from(total).ok()?).ok()?;
        (!bytes.is_empty() && len_u64(&bytes) == total).then_some(bytes)
    }

    /// Closes the handle, if one is open. A later read opens the file again.
    pub(crate) fn release(&mut self) {
        if let Some(handle) = self.handle.take() {
            self.callbacks.imp().close(handle);
        }
        // A later read is a new `NetworkFile` in PROJ: no sequential history.
        self.blocks = 1;
        self.last_downloaded = None;
    }
}

impl Drop for RemoteFile {
    fn drop(&mut self) {
        self.release();
    }
}

/// [`CHUNK_SIZE`] as a file offset.
// verus-mirror:start chunk_bytes
fn chunk_bytes() -> u64 {
    u64::try_from(CHUNK_SIZE).unwrap_or(u64::MAX)
}
// verus-mirror:end chunk_bytes

fn short_reply(url: &str, offset: u64) -> NetworkError {
    NetworkError::ReadRange(format!("{url}: short range reply at offset {offset}"))
}

// verus-mirror:start len_u64
fn len_u64(bytes: &[u8]) -> u64 {
    u64::try_from(bytes.len()).unwrap_or(u64::MAX)
}
// verus-mirror:end len_u64

/// `Read` and `Seek` over a [`GridFile`] shared with the grid that reads it, so that the TIFF
/// decoder reads only the ranges it asks for.
///
/// A window (`set_window`) replaces the file for one range that the caller has read already: a
/// read inside it is served from its bytes, and a read past it is the end of the data. A chunk
/// decoded from a window is read once from the callbacks, one `read_range` per strip or tile, as
/// PROJ's measured reads are.
#[derive(Clone, Debug)]
pub(crate) struct RemoteReader {
    file: Arc<Mutex<GridFile>>,
    position: u64,
    /// The file offset of `bytes[0]`, and the bytes of the window.
    window: Option<(u64, Vec<u8>)>,
}

impl RemoteReader {
    pub(crate) fn new(file: Arc<Mutex<GridFile>>) -> Self {
        Self {
            file,
            position: 0,
            window: None,
        }
    }

    /// Serves the reads from `bytes`, which are the file from `start`, instead of the callbacks.
    pub(crate) fn set_window(&mut self, start: u64, bytes: Vec<u8>) {
        self.window = Some((start, bytes));
    }

    fn file(&self) -> MutexGuard<'_, GridFile> {
        self.file.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// The bytes of the window at the position, up to `len`; `None` when there is no window.
    // verus-mirror:start window_read
    fn window_read(&mut self, len: usize) -> Option<Vec<u8>> {
        let (start, bytes) = self.window.as_ref()?;
        let from = self
            .position
            .checked_sub(*start)
            .and_then(|offset| usize::try_from(offset).ok())
            .unwrap_or(usize::MAX);
        let served = bytes
            .get(from..)
            .map(|rest| rest[..rest.len().min(len)].to_vec())
            .unwrap_or_default();
        Some(served)
    }
    // verus-mirror:end window_read
}

impl Read for RemoteReader {
    // verus-mirror:start reader_read
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        if buf.is_empty() {
            return Ok(0);
        }
        if let Some(served) = self.window_read(buf.len()) {
            let count = served.len();
            buf[..count].copy_from_slice(&served);
            self.position = self.position.saturating_add(len_u64(&served));
            return Ok(count);
        }
        let bytes = self.file().read_at(self.position, buf.len())?;
        let count = bytes.len().min(buf.len());
        buf[..count].copy_from_slice(&bytes[..count]);
        self.position = self.position.saturating_add(len_u64(&bytes[..count]));
        Ok(count)
    }
    // verus-mirror:end reader_read
}

impl Seek for RemoteReader {
    fn seek(&mut self, position: SeekFrom) -> io::Result<u64> {
        let next = match position {
            SeekFrom::Start(offset) => Some(offset),
            SeekFrom::Current(delta) => self.position.checked_add_signed(delta),
            SeekFrom::End(delta) => {
                let size = self
                    .file()
                    .size()
                    .ok_or_else(|| io::Error::other("the size of the grid file is unknown"))?;
                size.checked_add_signed(delta)
            }
        };
        let next = next.ok_or_else(|| io::Error::other("seek before the start of the file"))?;
        self.position = next;
        Ok(next)
    }
}

/// The file of a grid that the callbacks serve: `name` is one that
/// [`crate::network::decide_download`] gives a URL for, and callbacks are set. `None` otherwise,
/// and the grid is read as before.
pub(crate) fn callback_file(name: &str) -> Option<RemoteFile> {
    let callbacks = crate::network::context().reading_callbacks()?;
    let download = crate::network::decide_download(name)?;
    Some(RemoteFile::new(&download.url, callbacks))
}
