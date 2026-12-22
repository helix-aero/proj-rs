//! Reads the embedded `proj.db` through a SQLite VFS, one page at a time.
//!
//! A read decompresses the pages it touches (`projdb_pages`); SQLite's own page cache keeps the
//! ones it reuses. Creation pays the decompression once per process; the conversions do not read
//! the database at all.

use std::ffi::{c_char, c_int, c_void, CStr};
use std::ptr;
use std::sync::OnceLock;

use rusqlite::ffi;
use rusqlite::{Connection, OpenFlags};

use crate::projdb_pages::Pages;

const VFS_NAME: &CStr = c"proj-rs-exe";
const FILE_NAME: &CStr = c"proj-rs-embedded";
static SOURCE: OnceLock<Option<Pages>> = OnceLock::new();
static REGISTERED: OnceLock<bool> = OnceLock::new();

/// A connection to the embedded database, or `None` when the VFS cannot be registered.
pub(crate) fn open(pages: &'static [u8]) -> Option<Connection> {
    SOURCE.get_or_init(|| Pages::parse(pages)).as_ref()?;
    if !*REGISTERED.get_or_init(register) {
        return None;
    }
    let flags = OpenFlags::SQLITE_OPEN_READ_ONLY
        | OpenFlags::SQLITE_OPEN_URI
        | OpenFlags::SQLITE_OPEN_NO_MUTEX;
    let uri = "file:proj-rs-embedded?immutable=1&cache=shared";
    let connection = Connection::open_with_flags_and_vfs(uri, flags, "proj-rs-exe").ok()?;
    connection
        .pragma_update(None, "cache_size", -CACHE_KIB)
        .ok()?;
    Some(connection)
}

/// Page cache of one connection, in KiB. The default is 2000. A creation reads about 2 MiB of
/// pages once, so a smaller cache costs few extra decompressions and saves heap: with 500, the
/// peak of `Proj::new_known_crs("EPSG:4326", "EPSG:2154")` is 1.4 MiB lower than with 2000.
const CACHE_KIB: i64 = 500;

fn register() -> bool {
    // SAFETY: `sqlite3_vfs_find(NULL)` returns the default VFS, valid for the process.
    let default = unsafe { ffi::sqlite3_vfs_find(ptr::null()) };
    if default.is_null() {
        return false;
    }
    // SAFETY: `default` is non-null and points to a live `sqlite3_vfs`.
    let default_vfs = unsafe { &*default };
    let (version, file_size, max_path) = (
        default_vfs.iVersion,
        default_vfs.szOsFile,
        default_vfs.mxPathname,
    );
    if version < 1 {
        return false;
    }
    let own_size = c_int::try_from(size_of::<ffi::sqlite3_file>()).unwrap_or(c_int::MAX);
    // SAFETY: an all-zero `sqlite3_vfs` is valid: integers, null pointers and `None`.
    let mut vfs: ffi::sqlite3_vfs = unsafe { std::mem::zeroed() };
    vfs.iVersion = 1;
    vfs.szOsFile = file_size.max(own_size);
    vfs.mxPathname = max_path;
    vfs.zName = VFS_NAME.as_ptr();
    vfs.pAppData = default.cast();
    vfs.xOpen = Some(x_open);
    vfs.xDelete = Some(x_delete);
    vfs.xAccess = Some(x_access);
    vfs.xFullPathname = Some(x_full_pathname);
    vfs.xRandomness = Some(x_randomness);
    vfs.xSleep = Some(x_sleep);
    vfs.xCurrentTime = Some(x_current_time);
    let leaked = Box::into_raw(Box::new(vfs));
    // SAFETY: `leaked` is never freed, as SQLite requires of a registered VFS.
    unsafe { ffi::sqlite3_vfs_register(leaked, 0) == ffi::SQLITE_OK }
}

/// The default VFS that `vfs` stands in front of, as a pointer for the call and as a reference
/// to read its methods.
///
/// # Safety
///
/// `vfs` is the VFS built by [`register`].
unsafe fn inner(vfs: *mut ffi::sqlite3_vfs) -> (*mut ffi::sqlite3_vfs, &'static ffi::sqlite3_vfs) {
    // SAFETY: the caller passes our VFS, whose `pAppData` is the default VFS.
    let app = unsafe { (*vfs).pAppData };
    let raw = app.cast::<ffi::sqlite3_vfs>();
    // SAFETY: the default VFS is never freed or moved, and SQLite does not write to it.
    (raw, unsafe { &*raw })
}

/// Whether `name` is the name of the embedded file.
///
/// # Safety
///
/// `name` is NULL or NUL-terminated.
unsafe fn is_embedded(name: *const c_char) -> bool {
    // SAFETY: the caller promises a NUL-terminated name.
    !name.is_null() && unsafe { CStr::from_ptr(name) } == FILE_NAME
}

unsafe extern "C" fn x_open(
    vfs: *mut ffi::sqlite3_vfs,
    name: *const c_char,
    file: *mut ffi::sqlite3_file,
    flags: c_int,
    out_flags: *mut c_int,
) -> c_int {
    // SAFETY: SQLite passes a NUL-terminated name or NULL.
    if unsafe { is_embedded(name) } {
        if flags & ffi::SQLITE_OPEN_READONLY == 0 {
            return ffi::SQLITE_CANTOPEN;
        }
        // SAFETY: SQLite passes a file of `szOsFile` bytes, which holds a `sqlite3_file`.
        unsafe { (*file).pMethods = &raw const IO_METHODS };
        if !out_flags.is_null() {
            // SAFETY: a non-null `pOutFlags` is a valid output pointer.
            unsafe { *out_flags = ffi::SQLITE_OPEN_READONLY };
        }
        return ffi::SQLITE_OK;
    }
    // SAFETY: SQLite calls this function with the VFS registered by `register`.
    let (raw, default) = unsafe { inner(vfs) };
    match default.xOpen {
        // SAFETY: forwards the arguments SQLite gave, to the default VFS.
        Some(open) => unsafe { open(raw, name, file, flags, out_flags) },
        None => ffi::SQLITE_CANTOPEN,
    }
}

unsafe extern "C" fn x_delete(
    vfs: *mut ffi::sqlite3_vfs,
    name: *const c_char,
    sync: c_int,
) -> c_int {
    // SAFETY: SQLite calls this function with the VFS registered by `register`.
    let (raw, default) = unsafe { inner(vfs) };
    match default.xDelete {
        // SAFETY: forwards the arguments SQLite gave, to the default VFS.
        Some(delete) => unsafe { delete(raw, name, sync) },
        None => ffi::SQLITE_IOERR_DELETE,
    }
}

unsafe extern "C" fn x_access(
    vfs: *mut ffi::sqlite3_vfs,
    name: *const c_char,
    flags: c_int,
    out: *mut c_int,
) -> c_int {
    // SAFETY: SQLite calls this function with the VFS registered by `register`.
    let (raw, default) = unsafe { inner(vfs) };
    match default.xAccess {
        // SAFETY: forwards the arguments SQLite gave, to the default VFS.
        Some(access) => unsafe { access(raw, name, flags, out) },
        None => ffi::SQLITE_IOERR_ACCESS,
    }
}

unsafe extern "C" fn x_full_pathname(
    vfs: *mut ffi::sqlite3_vfs,
    name: *const c_char,
    size: c_int,
    out: *mut c_char,
) -> c_int {
    // SAFETY: SQLite passes a NUL-terminated name or NULL.
    if unsafe { is_embedded(name) } {
        let bytes = FILE_NAME.to_bytes_with_nul();
        if usize::try_from(size).is_ok_and(|room| room >= bytes.len()) {
            // SAFETY: `out` holds `size` bytes, at least `bytes.len()`, and does not overlap.
            unsafe { ptr::copy_nonoverlapping(bytes.as_ptr().cast(), out, bytes.len()) };
            return ffi::SQLITE_OK;
        }
        return ffi::SQLITE_CANTOPEN;
    }
    // SAFETY: SQLite calls this function with the VFS registered by `register`.
    let (raw, default) = unsafe { inner(vfs) };
    match default.xFullPathname {
        // SAFETY: forwards the arguments SQLite gave, to the default VFS.
        Some(full) => unsafe { full(raw, name, size, out) },
        None => ffi::SQLITE_CANTOPEN,
    }
}

unsafe extern "C" fn x_randomness(
    vfs: *mut ffi::sqlite3_vfs,
    size: c_int,
    out: *mut c_char,
) -> c_int {
    // SAFETY: SQLite calls this function with the VFS registered by `register`.
    let (raw, default) = unsafe { inner(vfs) };
    match default.xRandomness {
        // SAFETY: forwards the arguments SQLite gave, to the default VFS.
        Some(random) => unsafe { random(raw, size, out) },
        None => 0,
    }
}

unsafe extern "C" fn x_sleep(vfs: *mut ffi::sqlite3_vfs, micros: c_int) -> c_int {
    // SAFETY: SQLite calls this function with the VFS registered by `register`.
    let (raw, default) = unsafe { inner(vfs) };
    match default.xSleep {
        // SAFETY: forwards the arguments SQLite gave, to the default VFS.
        Some(sleep) => unsafe { sleep(raw, micros) },
        None => 0,
    }
}

unsafe extern "C" fn x_current_time(vfs: *mut ffi::sqlite3_vfs, out: *mut f64) -> c_int {
    // SAFETY: SQLite calls this function with the VFS registered by `register`.
    let (raw, default) = unsafe { inner(vfs) };
    match default.xCurrentTime {
        // SAFETY: forwards the arguments SQLite gave, to the default VFS.
        Some(time) => unsafe { time(raw, out) },
        None => ffi::SQLITE_ERROR,
    }
}

static IO_METHODS: ffi::sqlite3_io_methods = ffi::sqlite3_io_methods {
    iVersion: 1,
    xClose: Some(io_ok),
    xRead: Some(io_read),
    xWrite: Some(io_write),
    xTruncate: Some(io_truncate),
    xSync: Some(io_sync),
    xFileSize: Some(io_size),
    xLock: Some(io_lock),
    xUnlock: Some(io_lock),
    xCheckReservedLock: Some(io_reserved),
    xFileControl: Some(io_control),
    xSectorSize: None,
    xDeviceCharacteristics: Some(io_characteristics),
    xShmMap: None,
    xShmLock: None,
    xShmBarrier: None,
    xShmUnmap: None,
    xFetch: None,
    xUnfetch: None,
};

unsafe extern "C" fn io_ok(_file: *mut ffi::sqlite3_file) -> c_int {
    ffi::SQLITE_OK
}

unsafe extern "C" fn io_read(
    _file: *mut ffi::sqlite3_file,
    buffer: *mut c_void,
    amount: c_int,
    offset: i64,
) -> c_int {
    let (Some(Some(source)), Ok(amount), Ok(offset)) = (
        SOURCE.get(),
        usize::try_from(amount),
        usize::try_from(offset),
    ) else {
        return ffi::SQLITE_IOERR_READ;
    };
    // SAFETY: SQLite gives a buffer of `amount` writable bytes.
    let buffer = unsafe { std::slice::from_raw_parts_mut(buffer.cast::<u8>(), amount) };
    let available = source.len().saturating_sub(offset);
    let count = amount.min(available);
    let (head, tail) = buffer.split_at_mut(count);
    if source.read(offset, head).is_none() {
        return ffi::SQLITE_IOERR_READ;
    }
    if tail.is_empty() {
        return ffi::SQLITE_OK;
    }
    tail.fill(0);
    ffi::SQLITE_IOERR_SHORT_READ
}

unsafe extern "C" fn io_write(
    _file: *mut ffi::sqlite3_file,
    _buffer: *const c_void,
    _amount: c_int,
    _offset: i64,
) -> c_int {
    ffi::SQLITE_IOERR_WRITE
}

unsafe extern "C" fn io_truncate(_file: *mut ffi::sqlite3_file, _size: i64) -> c_int {
    ffi::SQLITE_IOERR_TRUNCATE
}

unsafe extern "C" fn io_sync(_file: *mut ffi::sqlite3_file, _flags: c_int) -> c_int {
    ffi::SQLITE_OK
}

unsafe extern "C" fn io_size(_file: *mut ffi::sqlite3_file, out: *mut i64) -> c_int {
    let Some(Some(source)) = SOURCE.get() else {
        return ffi::SQLITE_IOERR_FSTAT;
    };
    let Ok(len) = i64::try_from(source.len()) else {
        return ffi::SQLITE_IOERR_FSTAT;
    };
    // SAFETY: SQLite gives a valid output pointer.
    unsafe { *out = len };
    ffi::SQLITE_OK
}

unsafe extern "C" fn io_lock(_file: *mut ffi::sqlite3_file, _level: c_int) -> c_int {
    ffi::SQLITE_OK
}

unsafe extern "C" fn io_reserved(_file: *mut ffi::sqlite3_file, out: *mut c_int) -> c_int {
    // SAFETY: SQLite gives a valid output pointer.
    unsafe { *out = 0 };
    ffi::SQLITE_OK
}

unsafe extern "C" fn io_control(
    _file: *mut ffi::sqlite3_file,
    _op: c_int,
    _argument: *mut c_void,
) -> c_int {
    ffi::SQLITE_NOTFOUND
}

unsafe extern "C" fn io_characteristics(_file: *mut ffi::sqlite3_file) -> c_int {
    ffi::SQLITE_IOCAP_IMMUTABLE
}

#[cfg(test)]
mod tests {
    use super::*;

    const WHOLE: &[u8] = include_bytes!("../data/proj.db");
    const PAGES: &[u8] = include_bytes!("../data/proj.pages");

    fn count(connection: &Connection) -> i64 {
        connection
            .query_row("SELECT count(*) FROM geodetic_crs, crs_view", [], |row| {
                row.get(0)
            })
            .expect("count")
    }

    #[test]
    fn reads_the_same_rows_as_the_whole_database() {
        let from_pages = open(PAGES).expect("the VFS opens the pages");
        let mut in_memory = Connection::open_in_memory().expect("memory");
        in_memory
            .deserialize_bytes(rusqlite::MAIN_DB, WHOLE)
            .expect("deserialize");
        assert_eq!(count(&from_pages), count(&in_memory));
        let size: i64 = from_pages
            .query_row("PRAGMA page_count", [], |row| row.get(0))
            .expect("page_count");
        let page: i64 = from_pages
            .query_row("PRAGMA page_size", [], |row| row.get(0))
            .expect("page_size");
        assert_eq!(usize::try_from(size * page).expect("size"), WHOLE.len());
    }

    #[test]
    fn refuses_writes() {
        let from_pages = open(PAGES).expect("open");
        assert!(from_pages
            .execute_batch("CREATE TABLE written (a)")
            .is_err());
    }

    #[test]
    fn threads_read_through_one_file() {
        let threads: Vec<_> = (0..4)
            .map(|_| std::thread::spawn(|| count(&open(PAGES).expect("open"))))
            .collect();
        let counts: Vec<i64> = threads
            .into_iter()
            .map(|thread| thread.join().expect("thread"))
            .collect();
        assert!(counts.windows(2).all(|pair| pair[0] == pair[1]));
    }
}
