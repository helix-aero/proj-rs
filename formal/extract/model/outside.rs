//! What the crate asks of the outside, written in Rust and translated with it: SQLite, files, the environment.
//! The answers of the world (`#[lean = "..."]`) are the constants of `formal/lean/ProjModel/World.lean`.
//! Only the translation reads this file.

#[derive(Clone, Debug, PartialEq)]
pub enum ValueRef {
    Null,
    Integer(i64),
    Real(f64),
    Text(Vec<u8>),
    Blob(Vec<u8>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Type {
    Null,
    Integer,
    Real,
    Text,
    Blob,
}

#[derive(Clone, Debug)]
pub enum SqlError {
    QueryReturnedNoRows,
    InvalidQuery,
    InvalidColumnType(usize, String, Type),
    ToSqlConversionFailure(String),
    SqliteFailure(Failure, Option<String>),
    Other(String),
}

/// `rusqlite::ffi::Error`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Failure {
    pub code: ErrorCode,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ErrorCode {
    DatabaseBusy,
    DatabaseLocked,
    Unknown,
}

impl SqlError {
    pub fn to_string(&self) -> String {
        match self {
            Self::QueryReturnedNoRows => "Query returned no rows".to_owned(),
            Self::InvalidQuery => "Query is not read-only".to_owned(),
            Self::InvalidColumnType(index, name, _) => format!("Invalid column type at index: {index}, name: {name}"),
            Self::ToSqlConversionFailure(text) => text.clone(),
            Self::SqliteFailure(_, text) => match text {
                Some(text) => text.clone(),
                None => "database is locked".to_owned(),
            },
            Self::Other(text) => text.clone(),
        }
    }
}

#[derive(Clone, Debug)]
pub struct NulError {
    pub at: usize,
}

impl fmt::Display for NulError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "nul byte found in provided data at position: {}", self.at)
    }
}

pub struct CString;

impl CString {
    pub fn new(text: &str) -> Result<String, NulError> {
        match text.as_bytes().iter().position(|b| *b == 0) {
            Some(at) => Err(NulError { at }),
            None => Ok(text.to_owned()),
        }
    }
}

#[derive(Clone, Debug)]
pub struct Utf8Error {
    pub text: String,
}

impl fmt::Display for Utf8Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.text)
    }
}

#[derive(Clone)]
pub struct Row {
    cells: Vec<ValueRef>,
}

impl Row {
    pub fn get_ref(&self, index: usize) -> Result<ValueRef, SqlError> {
        self.cells.get(index).cloned().ok_or(SqlError::InvalidQuery)
    }
    pub fn as_ref(&self) -> Row {
        self.clone()
    }
    pub fn column_count(&self) -> usize {
        self.cells.len()
    }
    pub fn get_text(&self, index: usize) -> Result<String, SqlError> {
        match self.get_ref(index)? {
            ValueRef::Text(bytes) => Ok(String::from_utf8_lossy(&bytes)),
            _ => Err(SqlError::InvalidColumnType(index, String::new(), Type::Null)),
        }
    }
    pub fn get_text_opt(&self, index: usize) -> Result<Option<String>, SqlError> {
        match self.get_ref(index)? {
            ValueRef::Null => Ok(None),
            ValueRef::Text(bytes) => Ok(Some(String::from_utf8_lossy(&bytes))),
            _ => Err(SqlError::InvalidColumnType(index, String::new(), Type::Null)),
        }
    }
    pub fn get_int(&self, index: usize) -> Result<i64, SqlError> {
        match self.get_ref(index)? {
            ValueRef::Integer(value) => Ok(value),
            _ => Err(SqlError::InvalidColumnType(index, String::new(), Type::Null)),
        }
    }
    pub fn get_int_opt(&self, index: usize) -> Result<Option<i64>, SqlError> {
        match self.get_ref(index)? {
            ValueRef::Null => Ok(None),
            ValueRef::Integer(value) => Ok(Some(value)),
            _ => Err(SqlError::InvalidColumnType(index, String::new(), Type::Null)),
        }
    }
    pub fn get_real(&self, index: usize) -> Result<f64, SqlError> {
        match self.get_ref(index)? {
            ValueRef::Real(value) => Ok(value),
            ValueRef::Integer(value) => Ok(value as f64),
            _ => Err(SqlError::InvalidColumnType(index, String::new(), Type::Null)),
        }
    }
    pub fn get_real_opt(&self, index: usize) -> Result<Option<f64>, SqlError> {
        match self.get_ref(index)? {
            ValueRef::Null => Ok(None),
            ValueRef::Real(value) => Ok(Some(value)),
            ValueRef::Integer(value) => Ok(Some(value as f64)),
            _ => Err(SqlError::InvalidColumnType(index, String::new(), Type::Null)),
        }
    }
    pub fn get_bytes(&self, index: usize) -> Result<Vec<u8>, SqlError> {
        match self.get_ref(index)? {
            ValueRef::Blob(value) => Ok(value),
            _ => Err(SqlError::InvalidColumnType(index, String::new(), Type::Null)),
        }
    }
    pub fn get_bytes_opt(&self, index: usize) -> Result<Option<Vec<u8>>, SqlError> {
        match self.get_ref(index)? {
            ValueRef::Null => Ok(None),
            ValueRef::Blob(value) => Ok(Some(value)),
            _ => Err(SqlError::InvalidColumnType(index, String::new(), Type::Null)),
        }
    }
}

/// The rows a query still has to give.
#[derive(Clone)]
pub struct Rows {
    left: Vec<Row>,
}

impl Rows {
    pub fn next(&mut self) -> Result<Option<Row>, SqlError> {
        let first: Option<Row> = self.left.first().cloned();
        self.left = self.left.iter().skip(1).cloned().collect();
        Ok(first)
    }
}

/// A database is what it answers to a query.
#[derive(Clone)]
pub struct Connection {
    ask: fn(&str, &[ValueRef]) -> Result<Vec<Row>, SqlError>,
}

/// The flags of `sqlite3_open_v2`.
pub struct OpenFlags;

impl OpenFlags {
    pub const SQLITE_OPEN_READ_ONLY: i32 = 1;
    pub const SQLITE_OPEN_READ_WRITE: i32 = 2;
    pub const SQLITE_OPEN_CREATE: i32 = 4;
    pub const SQLITE_OPEN_URI: i32 = 64;
    pub const SQLITE_OPEN_NO_MUTEX: i32 = 32768;
    pub const SQLITE_OPEN_FULL_MUTEX: i32 = 65536;
    pub fn default() -> i32 {
        2 + 4 + 64 + 32768
    }
}

/// The answers of a database that is not `proj.db`: `source` is its path, or the text that stands for its bytes.
fn database(source: String) -> Connection {
    Connection {
        ask: move |sql, params| match answered(&source, sql, params) {
            Some(rows) => Ok(rows.iter().map(|row| Row { cells: row.iter().map(|cell| cell_of(cell)).collect() }).collect()),
            None => Err(SqlError::Other("the database does not answer".to_owned())),
        },
    }
}

#[lean = "Rs.World.answered source sql (params.map @key_of@)"]
pub fn answered(source: &str, sql: &str, params: &[ValueRef]) -> Option<Vec<Vec<String>>> {}

#[lean = "Rs.World.named bytes"]
pub fn named(bytes: &[u8]) -> String {}

impl Connection {
    /// The database with these bytes as its database `schema`: what the image does not answer, the connection before
    /// does.
    pub fn with_image(&self, schema: &str, bytes: &[u8]) -> Connection {
        let before = self.clone();
        let image = database(format!("{schema}={}", named(bytes)));
        Connection {
            ask: move |sql, params| match (image.ask)(sql, params) {
                Ok(rows) => Ok(rows),
                Err(_) => (before.ask)(sql, params),
            },
        }
    }
    /// `Backup::run_to_completion`: `target` answers as the source once the copy goes through.
    pub fn backup(&self, target: &Connection) -> Result<Connection, SqlError> {
        (target.ask)("backup", &[])?;
        Ok(self.clone())
    }
    /// A file that is missing is made when its place can be written.
    pub fn open(path: &str) -> Result<Connection, SqlError> {
        if !is_file(path) && !writable(path) {
            return Err(SqlError::Other("unable to open database file".to_owned()));
        }
        Ok(database(path.to_owned()))
    }
    pub fn open_in_memory() -> Result<Connection, SqlError> {
        Ok(database(":memory:".to_owned()))
    }
    pub fn open_with_flags(path: &str, flags: i32) -> Result<Connection, SqlError> {
        if path != ":memory:" && (flags / 4) % 2 == 0 && !is_file(path) {
            return Err(SqlError::Other("unable to open database file".to_owned()));
        }
        Ok(database(path.to_owned()))
    }
    pub fn open_with_flags_and_vfs(path: &str, flags: i32, vfs: &str) -> Result<Connection, SqlError> {
        if !has_vfs(vfs) {
            return Err(SqlError::Other(format!("no such vfs: {vfs}")));
        }
        // The VFS of `projdb_exe` serves the image of the crate under this name, and opens it for reading only.
        if vfs == "proj-rs-exe" && path.starts_with("file:proj-rs-embedded?") {
            return if flags % 2 == 1 { Ok(embedded()) } else { Err(SqlError::Other("unable to open database file".to_owned())) };
        }
        Connection::open_with_flags(path, flags)
    }
    /// The database whose file has these bytes.
    pub fn of_bytes(bytes: &[u8]) -> Result<Connection, SqlError> {
        Ok(database(named(bytes)))
    }
    pub fn prepare(&self, sql: &str) -> Result<Statement, SqlError> {
        Ok(Statement { base: self.clone(), sql: sql.to_owned() })
    }
    pub fn prepare_cached(&self, sql: &str) -> Result<Statement, SqlError> {
        self.prepare(sql)
    }
    /// A write is a question like the others: whether it goes through, and the rows it touches. What it leaves in
    /// the file is not in the model.
    pub fn execute(&self, sql: &str, params: &[ValueRef]) -> Result<usize, SqlError> {
        let rows = (self.ask)(sql, params)?;
        Ok(rows.len())
    }
    pub fn execute_batch(&self, sql: &str) -> Result<(), SqlError> {
        self.execute(sql, &[])?;
        Ok(())
    }
    pub fn pragma_update(&self, _schema: Option<String>, name: &str, _value: &str) -> Result<(), SqlError> {
        self.execute(name, &[])?;
        Ok(())
    }
    pub fn last_insert_rowid(&self) -> i64 {
        match (self.ask)("last_insert_rowid", &[]) {
            Ok(rows) => rows.len() as i64,
            Err(_) => 0,
        }
    }
    pub fn query_row<T>(&self, sql: &str, params: &[ValueRef], read: impl Fn(&Row) -> Result<T, SqlError>) -> Result<T, SqlError> {
        let rows = (self.ask)(sql, params)?;
        match rows.first() {
            Some(row) => read(row),
            None => Err(SqlError::QueryReturnedNoRows),
        }
    }
}

#[derive(Clone)]
pub struct Statement {
    base: Connection,
    sql: String,
}

impl Statement {
    pub fn query(&self, params: &[ValueRef]) -> Result<Rows, SqlError> {
        let left = (self.base.ask)(&self.sql, params)?;
        Ok(Rows { left })
    }
    pub fn exists(&self, params: &[ValueRef]) -> Result<bool, SqlError> {
        let left = (self.base.ask)(&self.sql, params)?;
        Ok(!left.is_empty())
    }
    pub fn query_row<T>(&self, params: &[ValueRef], read: impl Fn(&Row) -> Result<T, SqlError>) -> Result<T, SqlError> {
        self.base.query_row(&self.sql, params, read)
    }
    pub fn query_map<T>(&self, params: &[ValueRef], read: impl Fn(&Row) -> Result<T, SqlError>) -> Result<Vec<Result<T, SqlError>>, SqlError> {
        let left = (self.base.ask)(&self.sql, params)?;
        Ok(left.iter().map(|row| read(row)).collect())
    }
}

pub fn optional<T>(result: Result<T, SqlError>) -> Result<Option<T>, SqlError> {
    match result {
        Ok(value) => Ok(Some(value)),
        Err(SqlError::QueryReturnedNoRows) => Ok(None),
        Err(error) => Err(error),
    }
}

#[lean = "Rs.World.hasVfs name"]
pub fn has_vfs(name: &str) -> bool {}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TINFLStatus {
    Done,
    NeedsMoreInput,
    HasMoreOutput,
}

pub const TINFL_FLAG_HAS_MORE_INPUT: u32 = 2;
pub const TINFL_FLAG_USING_NON_WRAPPING_OUTPUT_BUF: u32 = 4;

/// The state of an inflate: the bytes it was given.
#[derive(Clone, Debug, Default)]
pub struct DecompressorOxide {
    fed: Vec<u8>,
}

/// `inflated` says what the whole stream gives after the bytes `before`; `None` when the stream is not whole.
pub fn decompress(decoder: &mut DecompressorOxide, stream: &[u8], out: &mut [u8], from: usize, _flags: u32) -> (TINFLStatus, usize, usize) {
    decoder.fed.extend_from_slice(stream);
    let before = out[..from].to_vec();
    match inflated(&decoder.fed, &before) {
        Some(bytes) => {
            if from + bytes.len() > out.len() {
                return (TINFLStatus::HasMoreOutput, stream.len(), 0);
            }
            for (slot, byte) in bytes.iter().enumerate() {
                out[from + slot] = *byte;
            }
            (TINFLStatus::Done, stream.len(), bytes.len())
        }
        None => (TINFLStatus::NeedsMoreInput, stream.len(), 0),
    }
}

#[lean = "Rs.World.inflated stream before"]
pub fn inflated(stream: &[u8], before: &[u8]) -> Option<Vec<u8>> {}

/// The address of the bytes in the process.
#[lean = "Rs.World.addressOf bytes"]
pub fn address_of(bytes: &[u8]) -> usize {}

#[lean = "Rs.World.inode path"]
pub fn inode(path: &str) -> u64 {}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ErrorKind {
    NotFound,
    PermissionDenied,
    AlreadyExists,
    InvalidData,
    InvalidInput,
    UnexpectedEof,
    Interrupted,
    Other,
    ConnectionReset,
    ConnectionAborted,
    BrokenPipe,
    TimedOut,
    WouldBlock,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IoError {
    code: ErrorKind,
    text: String,
}

impl IoError {
    pub fn new(code: ErrorKind, text: &str) -> IoError {
        IoError { code, text: text.to_owned() }
    }
    pub fn other(text: &str) -> IoError {
        IoError { code: ErrorKind::Other, text: text.to_owned() }
    }
    pub fn raw_os_error(&self) -> Option<i32> {
        match self.code {
            ErrorKind::NotFound => Some(2),
            ErrorKind::PermissionDenied => Some(13),
            ErrorKind::InvalidInput => Some(22),
            _ => None,
        }
    }
    pub fn kind(&self) -> ErrorKind {
        self.code
    }
    pub fn to_string(&self) -> String {
        self.text.clone()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SeekFrom {
    Start(u64),
    End(i64),
    Current(i64),
}

/// An open file: its bytes and where it reads next.
#[derive(Clone, Debug)]
pub struct File {
    bytes: Vec<u8>,
    at: u64,
}

impl File {
    pub fn open(path: &str) -> Result<File, IoError> {
        match file_bytes(path) {
            Some(bytes) => Ok(File { bytes, at: 0 }),
            None => Err(IoError::new(ErrorKind::NotFound, "No such file or directory (os error 2)")),
        }
    }
    /// The file opened to be written from its start.
    pub fn into_sink(self) -> Sink {
        Sink { bytes: self.bytes, open: true }
    }
    pub fn create(path: &str) -> Result<Sink, IoError> {
        if_writable(path)?;
        Ok(Sink { bytes: Vec::new(), open: true })
    }
    pub fn seek(&mut self, to: SeekFrom) -> Result<u64, IoError> {
        let size = self.bytes.len() as i64;
        let next = match to {
            SeekFrom::Start(n) => n as i64,
            SeekFrom::End(n) => size + n,
            SeekFrom::Current(n) => self.at as i64 + n,
        };
        if next < 0 {
            return Err(IoError::new(ErrorKind::InvalidInput, "Invalid argument (os error 22)"));
        }
        self.at = next as u64;
        Ok(self.at)
    }
    /// `take(len).read_to_end`: what is left of the file, `len` bytes at most.
    pub fn read_at_most(&mut self, len: u64) -> Vec<u8> {
        let from = (self.at as usize).min(self.bytes.len());
        let to = from + (len as usize).min(self.bytes.len() - from);
        self.at = to as u64;
        self.bytes[from..to].to_vec()
    }
    pub fn read_exact_at(&self, len: usize, offset: u64) -> Result<Vec<u8>, IoError> {
        let from = offset as usize;
        if from + len > self.bytes.len() {
            return Err(IoError::new(ErrorKind::UnexpectedEof, "failed to fill whole buffer"));
        }
        Ok(self.bytes[from..from + len].to_vec())
    }
    pub fn read_to_end(&mut self, out: &mut Vec<u8>) -> Result<usize, IoError> {
        let from = (self.at as usize).min(self.bytes.len());
        let rest: Vec<u8> = self.bytes[from..].to_vec();
        self.at = self.bytes.len() as u64;
        out.extend(rest);
        Ok(self.bytes.len() - from)
    }
    /// `BufRead::read_until`.
    pub fn read_until(&mut self, last: u8, out: &mut Vec<u8>) -> Result<usize, IoError> {
        let from = (self.at as usize).min(self.bytes.len());
        let mut to = from;
        while to < self.bytes.len() {
            to += 1;
            if self.bytes[to - 1] == last {
                break;
            }
        }
        let read: Vec<u8> = self.bytes[from..to].to_vec();
        self.at = to as u64;
        out.extend(read);
        Ok(to - from)
    }
    /// `BufRead::lines`: each line without its end.
    pub fn lines(&mut self) -> Vec<Result<String, IoError>> {
        let mut lines = Vec::new();
        while (self.at as usize) < self.bytes.len() {
            let mut line = Vec::new();
            let _ = self.read_until(10, &mut line);
            if line.last() == Some(&10) {
                line.pop();
                if line.last() == Some(&13) {
                    line.pop();
                }
            }
            lines.push(match std::str::from_utf8(&line) {
                Ok(text) => Ok(text.to_owned()),
                Err(_) => Err(IoError::new(ErrorKind::InvalidData, "stream did not contain valid UTF-8")),
            });
        }
        lines
    }
    pub fn read_exact_len(&mut self, len: usize) -> Result<Vec<u8>, IoError> {
        let from = self.at as usize;
        if from + len > self.bytes.len() {
            return Err(IoError::new(ErrorKind::UnexpectedEof, "failed to fill whole buffer"));
        }
        let out = self.bytes[from..from + len].to_vec();
        self.at += len as u64;
        Ok(out)
    }
}

/// `fs::read`.
pub fn read(path: &str) -> Result<Vec<u8>, IoError> {
    match file_bytes(path) {
        Some(bytes) => Ok(bytes),
        None => Err(IoError::new(ErrorKind::NotFound, "No such file or directory (os error 2)")),
    }
}

/// `fs::read_to_string`.
/// What `std::io::Write` writes to: the bytes so far, and whether it takes more.
#[derive(Clone, Debug)]
pub struct Sink {
    pub bytes: Vec<u8>,
    pub open: bool,
}

impl Sink {
    pub fn write_all(&mut self, bytes: &[u8]) -> Result<(), IoError> {
        if !self.open {
            return Err(IoError::new(ErrorKind::PermissionDenied, "Permission denied (os error 13)"));
        }
        self.bytes.extend_from_slice(bytes);
        Ok(())
    }
    /// `print!`, which panics where `write_all` fails: the model leaves the panic out.
    pub fn print(&mut self, text: &str) {
        if self.open {
            self.bytes.extend_from_slice(text.as_bytes());
        }
    }
    pub fn flush(&mut self) -> Result<(), IoError> {
        Ok(())
    }
}

pub fn empty_sink() -> Sink {
    Sink { bytes: Vec::new(), open: true }
}

fn if_writable(path: &str) -> Result<(), IoError> {
    if writable(path) {
        Ok(())
    } else {
        Err(IoError::new(ErrorKind::PermissionDenied, "Permission denied (os error 13)"))
    }
}

/// Whether the writes of files go through. What they leave on the disk is not in the model.
pub fn create_dir_all(path: &str) -> Result<(), IoError> {
    if is_dir(path) { Ok(()) } else { if_writable(path) }
}
pub fn remove_file(path: &str) -> Result<(), IoError> {
    if_writable(path)
}
pub fn write(path: &str, _bytes: &[u8]) -> Result<(), IoError> {
    if_writable(path)
}
pub fn rename(_from: &str, to: &str) -> Result<(), IoError> {
    if_writable(to)
}

#[lean = "Rs.World.writable path"]
pub fn writable(path: &str) -> bool {}

pub fn read_to_string(path: &str) -> Result<String, IoError> {
    let bytes = read(path)?;
    match std::str::from_utf8(&bytes) {
        Ok(text) => Ok(text.to_owned()),
        Err(_) => Err(IoError::new(ErrorKind::InvalidData, "stream did not contain valid UTF-8")),
    }
}

/// `Path::file_stem`.
pub fn file_stem(path: &str) -> Option<String> {
    let name = Path::new(path).file_name()?.to_owned();
    match name.rfind('.') {
        Some(0) | None => Some(name),
        Some(at) => Some(name[..at].to_owned()),
    }
}

/// The bytes of a number, the lowest first.
pub fn number_bytes(value: f64) -> Vec<u8> {
    let mut bits = value.to_bits();
    let mut bytes = Vec::new();
    for _ in 0..8 {
        bytes.push((bits % 256) as u8);
        bits /= 256;
    }
    bytes
}

/// The bytes of a number that an `f32` holds, the lowest first; one below 2^-126 is written as zero.
pub fn single_bytes(value: f64) -> Vec<u8> {
    let bits = value.to_bits();
    let sign = bits >> 63;
    let exponent = (bits >> 52) % 2048;
    let fraction = (bits >> 29) % 8_388_608;
    let mut left = if exponent == 2047 {
        sign * 2_147_483_648 + 2_139_095_040 + if bits % 4_503_599_627_370_496 == 0 { 0 } else { 4_194_304 }
    } else if exponent < 897 {
        sign * 2_147_483_648
    } else {
        sign * 2_147_483_648 + (exponent - 896) * 8_388_608 + fraction
    };
    let mut bytes = Vec::new();
    for _ in 0..4 {
        bytes.push((left % 256) as u8);
        left /= 256;
    }
    bytes
}

/// `Path::extension`.
pub fn extension(path: &str) -> Option<String> {
    let name = Path::new(path).file_name()?.to_owned();
    match name.rfind('.') {
        Some(0) | None => None,
        Some(at) => Some(name[at + 1..].to_owned()),
    }
}

/// The nanoseconds of the clock within its second.
#[lean = "Rs.World.nanoseconds"]
pub fn nanoseconds() -> u32 {}

/// Whether the chunk database at a path opens and gives its lock.
#[lean = "Rs.World.cacheOpens path"]
pub fn cache_opens(path: &str) -> bool {}

pub fn cache_base(path: &str) -> Connection {
    database(path.to_owned())
}

/// `env::split_paths`.
pub fn split_paths(paths: &str) -> Vec<String> {
    paths.split(':').map(str::to_owned).collect()
}

/// The names in a directory; `None` when it cannot be read.
#[lean = "Rs.World.entries path"]
pub fn entries(path: &str) -> Option<Vec<String>> {}

/// When a file was last written, in seconds since 1970.
#[lean = "Rs.World.modified path"]
pub fn modified(path: &str) -> Option<u64> {}

/// Whether a command starts.
#[lean = "Rs.World.spawned program args"]
pub fn spawned(program: &str, args: &[String]) -> bool {}

/// What a stopwatch started with the work reads at its reading `count`, in milliseconds.
#[lean = "Rs.World.elapsed count"]
pub fn elapsed(count: usize) -> u64 {}

/// A connection or a running program: its name, what is sent to it, and what it has answered so far.
#[derive(Clone, Debug)]
pub struct Stream {
    pub peer: String,
    pub sent: Sink,
    pub answer: File,
}

/// What a peer answers once it has got all of `sent`, after what it had answered before the last write.
#[lean = "Rs.World.heard peer sent"]
pub fn heard(peer: &str, sent: &[u8]) -> Vec<u8> {}

/// Why what a peer answers stops: the code of an error, `None` when the peer ends it.
#[lean = "Rs.World.cut peer sent"]
pub fn cut(peer: &str, sent: &[u8]) -> Option<i64> {}

/// Why a write does not go through.
#[lean = "Rs.World.unsent peer sent"]
pub fn unsent(peer: &str, sent: &[u8]) -> Option<i64> {}

/// Why a peer is not reached.
#[lean = "Rs.World.unreached peer"]
pub fn unreached(peer: &str) -> Option<i64> {}

/// What the TLS handshake says when it fails.
#[lean = "Rs.World.unsecured host peer"]
pub fn unsecured(host: &str, peer: &str) -> Option<String> {}

/// The names of the connections a port gets.
#[lean = "Rs.World.callers port"]
pub fn callers(port: u16) -> Vec<String> {}

/// An error of the system for its number.
pub fn system_error(code: i64) -> IoError {
    let kind = match code {
        2 => ErrorKind::NotFound,
        11 => ErrorKind::WouldBlock,
        13 => ErrorKind::PermissionDenied,
        32 => ErrorKind::BrokenPipe,
        103 => ErrorKind::ConnectionAborted,
        104 => ErrorKind::ConnectionReset,
        110 => ErrorKind::TimedOut,
        _ => ErrorKind::Other,
    };
    IoError::new(kind, &format!("os error {code}"))
}

impl Stream {
    /// The connection as it opens: a peer may speak first.
    pub fn open(peer: String) -> Stream {
        let bytes = heard(&peer, &[]);
        Stream { peer, sent: empty_sink(), answer: File { bytes, at: 0 } }
    }
    /// `TcpStream::connect`.
    pub fn connect(host: &str, port: u16) -> Result<Stream, IoError> {
        let peer = format!("{host}:{port}");
        match unreached(&peer) {
            Some(code) => Err(system_error(code)),
            None => Ok(Stream::open(peer)),
        }
    }
    /// `Command::spawn` with its standard input and output on pipes.
    pub fn start(program: &str) -> Result<Stream, IoError> {
        if spawned(program, &[]) {
            Ok(Stream::open(program.to_owned()))
        } else {
            Err(system_error(2))
        }
    }
    /// The TLS connection over this one: another stream, whose name has what was sent before it.
    pub fn secure(self, host: &str) -> Result<Stream, String> {
        let peer = format!("{host} over {} after {}", self.peer, String::from_utf8_lossy(&self.sent.bytes));
        match unsecured(host, &peer) {
            Some(why) => Err(why),
            None => Ok(Stream::open(peer)),
        }
    }
    /// `Write::write_all`: the peer gets the bytes and may answer.
    pub fn write_all(&mut self, bytes: &[u8]) -> Result<(), IoError> {
        self.sent.write_all(bytes)?;
        if let Some(code) = unsent(&self.peer, &self.sent.bytes) {
            return Err(system_error(code));
        }
        self.answer.bytes.extend(heard(&self.peer, &self.sent.bytes));
        Ok(())
    }
    /// The error at the end of what the peer answers.
    fn end(&self) -> Result<(), IoError> {
        match cut(&self.peer, &self.sent.bytes) {
            Some(code) => Err(system_error(code)),
            None => Ok(()),
        }
    }
    /// `Read::read` of one byte: `None` at the end.
    pub fn read_byte(&mut self) -> Result<Option<u8>, IoError> {
        let got = self.answer.read_at_most(1);
        match got.first() {
            Some(byte) => Ok(Some(*byte)),
            None => {
                self.end()?;
                Ok(None)
            }
        }
    }
    /// `BufRead::read_line`.
    pub fn read_line(&mut self, out: &mut String) -> Result<usize, IoError> {
        let mut line = Vec::new();
        let read = self.answer.read_until(10, &mut line)?;
        if line.last() != Some(&10) {
            self.end()?;
        }
        match std::str::from_utf8(&line) {
            Ok(text) => {
                out.push_str(text);
                Ok(read)
            }
            Err(_) => Err(IoError::new(ErrorKind::InvalidData, "stream did not contain valid UTF-8")),
        }
    }
    /// `Read::read_exact` on a buffer of `len` bytes.
    pub fn read_exact_len(&mut self, len: usize) -> Result<Vec<u8>, IoError> {
        let got = self.answer.read_at_most(len as u64);
        if got.len() < len {
            self.end()?;
            return Err(IoError::new(ErrorKind::UnexpectedEof, "failed to fill whole buffer"));
        }
        Ok(got)
    }
}

/// `TcpListener::bind` on the loopback: the connections the port gets while the program runs.
pub fn listen(port: u16) -> Result<Vec<Stream>, IoError> {
    match unreached(&format!("127.0.0.1:{port}")) {
        Some(code) => Err(system_error(code)),
        None => Ok(callers(port).into_iter().map(Stream::open).collect()),
    }
}

/// `Instant`: a clock that never goes back, and how many times it was read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Clock {
    pub at: u64,
    pub readings: u64,
}

/// The nanoseconds from one reading to the next.
#[lean = "(Int.ofNat (Rs.World.ticks reading))"]
pub fn ticks(reading: u64) -> u64 {}

impl Clock {
    pub fn started() -> Clock {
        Clock { at: 0, readings: 0 }
    }
    /// The nanoseconds since the clock was started.
    pub fn read(&mut self) -> u64 {
        self.at += ticks(self.readings);
        self.readings += 1;
        self.at
    }
}

/// `Duration::as_secs_f64` of nanoseconds.
pub fn seconds_of(nanoseconds: u64) -> f64 {
    nanoseconds as f64 / 1e9
}

/// Whether the program was built beside the C library.
#[lean = "Rs.World.linkedLibproj"]
pub fn linked_libproj() -> bool {}

/// `env::args`.
#[lean = "Rs.World.arguments"]
pub fn arguments() -> Vec<String> {}

/// `env::var`.
pub fn var(name: &str) -> Result<String, ()> {
    match environment(name) {
        Some(text) => Ok(text),
        None => Err(()),
    }
}

/// `env::var_os`.
pub fn var_os(name: &str) -> Option<String> {
    environment(name)
}

#[lean = "Rs.World.files path"]
pub fn file_bytes(path: &str) -> Option<Vec<u8>> {}

#[lean = "Rs.World.isFile path"]
pub fn is_file(path: &str) -> bool {}

#[lean = "Rs.World.isDir path"]
pub fn is_dir(path: &str) -> bool {}

#[lean = "Rs.World.environment name"]
pub fn environment(name: &str) -> Option<String> {}

#[lean = "Rs.World.seconds"]
pub fn unix_seconds() -> u64 {}

/// `proj.db`: text, numbers and NULL, one line per cell of a recorded answer.
#[lean = "Rs.World.answer sql (params.map @key_of@)"]
pub fn recorded(sql: &str, params: &[ValueRef]) -> Option<Vec<Vec<String>>> {}

/// A parameter in the key of a recorded answer.
pub fn key_of(value: &ValueRef) -> String {
    match value {
        ValueRef::Null => "n".to_owned(),
        ValueRef::Integer(n) => format!("i{n}"),
        ValueRef::Real(x) => format!("r{}", x.to_bits()),
        ValueRef::Text(bytes) => format!("t{}", String::from_utf8_lossy(bytes)),
        ValueRef::Blob(_) => "b".to_owned(),
    }
}

/// A recorded cell: `n`, `i<integer>`, `r<bits>`, `t<text>`.
pub fn cell_of(text: &str) -> ValueRef {
    if let Some(rest) = text.strip_prefix('i') {
        return ValueRef::Integer(rest.parse::<i64>().unwrap_or(0));
    }
    if let Some(rest) = text.strip_prefix('r') {
        return ValueRef::Real(f64::from_bits(rest.parse::<u64>().unwrap_or(0)));
    }
    if let Some(rest) = text.strip_prefix('t') {
        return ValueRef::Text(rest.as_bytes().to_vec());
    }
    ValueRef::Null
}

pub fn embedded() -> Connection {
    Connection {
        ask: |sql, params| match recorded(sql, params) {
            Some(rows) => Ok(rows.iter().map(|row| Row { cells: row.iter().map(|cell| cell_of(cell)).collect() }).collect()),
            None => Err(SqlError::Other("the query is not in the record".to_owned())),
        },
    }
}

/// The tags of `tiff::tags::Tag` that the crate reads.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tag {
    NewSubfileType,
    ImageWidth,
    ImageLength,
    BitsPerSample,
    Compression,
    FillOrder,
    PhotometricInterpretation,
    StripOffsets,
    SamplesPerPixel,
    RowsPerStrip,
    StripByteCounts,
    PlanarConfiguration,
    Predictor,
    TileWidth,
    TileLength,
    TileOffsets,
    TileByteCounts,
    SampleFormat,
    Unknown(u16),
}

impl Tag {
    pub fn from_u16_exhaustive(code: u16) -> Tag {
        Tag::Unknown(code)
    }
    pub fn code(&self) -> i64 {
        match self {
            Tag::NewSubfileType => 254,
            Tag::ImageWidth => 256,
            Tag::ImageLength => 257,
            Tag::BitsPerSample => 258,
            Tag::Compression => 259,
            Tag::FillOrder => 266,
            Tag::PhotometricInterpretation => 262,
            Tag::StripOffsets => 273,
            Tag::SamplesPerPixel => 277,
            Tag::RowsPerStrip => 278,
            Tag::StripByteCounts => 279,
            Tag::PlanarConfiguration => 284,
            Tag::Predictor => 317,
            Tag::TileWidth => 322,
            Tag::TileLength => 323,
            Tag::TileOffsets => 324,
            Tag::TileByteCounts => 325,
            Tag::SampleFormat => 339,
            Tag::Unknown(code) => *code as i64,
        }
    }
}

/// `tiff::decoder::ifd::Value`, with one integer type.
#[derive(Clone, Debug, PartialEq)]
pub enum Value {
    Unsigned(u64),
    Double(f64),
    Ascii(String),
    List(Vec<Value>),
}

impl Value {
    pub fn into_u64(self) -> Result<u64, ()> {
        match self {
            Value::Unsigned(n) => Ok(n),
            _ => Err(()),
        }
    }
    pub fn into_u32(self) -> Result<u32, ()> {
        match self {
            Value::Unsigned(n) => u32::try_from(n).map_err(|_| ()),
            _ => Err(()),
        }
    }
    pub fn items(&self) -> Vec<Value> {
        match self {
            Value::List(items) => items.clone(),
            other => vec![other.clone()],
        }
    }
    pub fn into_u16_vec(self) -> Result<Vec<u16>, ()> {
        let mut out: Vec<u16> = Vec::new();
        for item in self.items() {
            let n = item.into_u64()?;
            out.push(u16::try_from(n).map_err(|_| ())?);
        }
        Ok(out)
    }
    pub fn into_u64_vec(self) -> Result<Vec<u64>, ()> {
        let mut out: Vec<u64> = Vec::new();
        for item in self.items() {
            out.push(item.into_u64()?);
        }
        Ok(out)
    }
    pub fn into_f64_vec(self) -> Result<Vec<f64>, ()> {
        let mut out: Vec<f64> = Vec::new();
        for item in self.items() {
            match item {
                Value::Double(x) => out.push(x),
                _ => return Err(()),
            }
        }
        Ok(out)
    }
    pub fn into_string(self) -> Result<String, ()> {
        match self {
            Value::Ascii(text) => Ok(text),
            _ => Err(()),
        }
    }
}

/// `tiff::decoder::DecodingResult`: the samples, already the `f32` the crate makes of them.
#[derive(Clone, Debug)]
pub enum DecodingResult {
    F32(Vec<f32>),
}

/// An entry of an image directory: its tag, its type, its count and where its values are.
#[derive(Clone, Debug)]
pub struct TiffEntry {
    tag: i64,
    kind: i64,
    count: i64,
    at: i64,
}

fn byte_at(bytes: &[u8], at: i64) -> i64 {
    match bytes.get(at as usize) {
        Some(byte) => *byte as i64,
        None => 0,
    }
}

/// `len` bytes at `at` as an unsigned number.
fn number_at(bytes: &[u8], big: bool, at: i64, len: i64) -> i64 {
    let mut out: i64 = 0;
    for k in 0..len {
        let step = if big { k } else { len - 1 - k };
        out = out * 256 + byte_at(bytes, at + step);
    }
    out
}

fn size_of_kind(kind: i64) -> i64 {
    match kind {
        1 | 2 | 6 | 7 => 1,
        3 | 8 => 2,
        4 | 9 | 11 => 4,
        5 | 10 | 12 => 8,
        _ => 0,
    }
}

/// `tiff::decoder::Decoder` for the classic TIFF of the grids: Deflate or no compression, and their predictors.
#[derive(Clone, Debug)]
pub struct Decoder {
    bytes: Vec<u8>,
    big: bool,
    next: i64,
    entries: Vec<TiffEntry>,
}

impl Decoder {
    pub fn of(bytes: &[u8]) -> Result<Decoder, ()> {
        let big = byte_at(bytes, 0) == 77 && byte_at(bytes, 1) == 77;
        let little = byte_at(bytes, 0) == 73 && byte_at(bytes, 1) == 73;
        if !big && !little {
            return Err(());
        }
        if number_at(bytes, big, 2, 2) != 42 {
            return Err(());
        }
        let first = number_at(bytes, big, 4, 4);
        let empty: Vec<TiffEntry> = Vec::new();
        let start = Decoder { bytes: bytes.to_vec(), big, next: first, entries: empty };
        start.at_next()
    }
    fn at_next(&self) -> Result<Decoder, ()> {
        let at = self.next;
        let size = self.bytes.len() as i64;
        if at == 0 || at + 2 > size {
            return Err(());
        }
        let count = number_at(&self.bytes, self.big, at, 2);
        if at + 2 + count * 12 + 4 > size {
            return Err(());
        }
        let mut entries: Vec<TiffEntry> = Vec::new();
        for k in 0..count {
            let e = at + 2 + k * 12;
            let kind = number_at(&self.bytes, self.big, e + 2, 2);
            let n = number_at(&self.bytes, self.big, e + 4, 4);
            let inline = size_of_kind(kind) * n <= 4;
            let place = if inline { e + 8 } else { number_at(&self.bytes, self.big, e + 8, 4) };
            entries.push(TiffEntry { tag: number_at(&self.bytes, self.big, e, 2), kind, count: n, at: place });
        }
        let next = number_at(&self.bytes, self.big, at + 2 + count * 12, 4);
        Ok(Decoder { bytes: self.bytes.clone(), big: self.big, next, entries })
    }
    pub fn inner(&self) -> Vec<u8> {
        self.bytes.clone()
    }
    pub fn more_images(&self) -> bool {
        self.next != 0
    }
    pub fn next_image(&mut self) -> Result<(), ()> {
        let there = self.at_next()?;
        *self = there;
        Ok(())
    }
    pub fn seek_to_image(&mut self, index: usize) -> Result<(), ()> {
        let mut here = Decoder::of(&self.bytes)?;
        for _ in 0..index {
            here = here.at_next()?;
        }
        *self = here;
        Ok(())
    }
    pub fn find_tag(&self, tag: Tag) -> Result<Option<Value>, ()> {
        let code = tag.code();
        for entry in &self.entries {
            if entry.tag != code {
                continue;
            }
            let size = size_of_kind(entry.kind);
            if size == 0 || entry.at + size * entry.count > self.bytes.len() as i64 {
                return Err(());
            }
            if entry.kind == 2 {
                let mut text: Vec<u8> = Vec::new();
                for k in 0..entry.count {
                    let byte = byte_at(&self.bytes, entry.at + k);
                    if byte == 0 {
                        break;
                    }
                    text.push(byte as u8);
                }
                return Ok(Some(Value::Ascii(String::from_utf8_lossy(&text))));
            }
            let mut items: Vec<Value> = Vec::new();
            for k in 0..entry.count {
                let n = number_at(&self.bytes, self.big, entry.at + k * size, size);
                items.push(if entry.kind == 12 { Value::Double(f64::from_bits(n as u64)) } else { Value::Unsigned(n as u64) });
            }
            if entry.count == 1 {
                return Ok(Some(items[0].clone()));
            }
            return Ok(Some(Value::List(items)));
        }
        Ok(None)
    }
    pub fn get_tag_u32(&self, tag: Tag) -> Result<u32, ()> {
        match self.find_tag(tag)? {
            Some(value) => value.into_u32(),
            None => Err(()),
        }
    }
    pub fn get_tag_u64_vec(&self, tag: Tag) -> Result<Vec<u64>, ()> {
        match self.find_tag(tag)? {
            Some(value) => value.into_u64_vec(),
            None => Err(()),
        }
    }
    pub fn dimensions(&self) -> Result<(u32, u32), ()> {
        Ok((self.get_tag_u32(Tag::ImageWidth)?, self.get_tag_u32(Tag::ImageLength)?))
    }
    pub fn chunk_dimensions(&self) -> (u32, u32) {
        let width = self.get_tag_u32(Tag::ImageWidth).unwrap_or(0);
        let height = self.get_tag_u32(Tag::ImageLength).unwrap_or(0);
        match self.get_tag_u32(Tag::TileWidth) {
            Ok(tile) => (tile, self.get_tag_u32(Tag::TileLength).unwrap_or(0)),
            Err(_) => (width, self.get_tag_u32(Tag::RowsPerStrip).unwrap_or(height).min(height)),
        }
    }
    pub fn chunk_data_dimensions(&self, index: u32) -> (u32, u32) {
        let width = self.get_tag_u32(Tag::ImageWidth).unwrap_or(0);
        let height = self.get_tag_u32(Tag::ImageLength).unwrap_or(0);
        let (tile_w, tile_h) = self.chunk_dimensions();
        let across = width.div_ceil(tile_w);
        let down = height.div_ceil(tile_h);
        let local = index % (across * down);
        let col = local % across;
        let row = local / across;
        ((width - col * tile_w).min(tile_w), (height - row * tile_h).min(tile_h))
    }
    pub fn read_chunk(&self, index: u32) -> Result<DecodingResult, ()> {
        let tiled = self.get_tag_u32(Tag::TileWidth).is_ok();
        let offsets = self.get_tag_u64_vec(if tiled { Tag::TileOffsets } else { Tag::StripOffsets })?;
        let counts = self.get_tag_u64_vec(if tiled { Tag::TileByteCounts } else { Tag::StripByteCounts })?;
        let from = *offsets.get(index as usize).ok_or(())? as usize;
        let len = *counts.get(index as usize).ok_or(())? as usize;
        if from + len > self.bytes.len() {
            return Err(());
        }
        let stored: Vec<u8> = self.bytes[from..from + len].to_vec();
        let compression = self.get_tag_u32(Tag::Compression).unwrap_or(1);
        let mut raw: Vec<u8> = Vec::new();
        if compression == 1 {
            raw = stored;
        } else {
            raw = crate::projections::models::inflate::zlib_decode(&stored).ok_or(())?;
        }
        let bits = first_of(self.find_tag(Tag::BitsPerSample)?)?;
        let format = first_of(self.find_tag(Tag::SampleFormat)?)?;
        let spp = self.get_tag_u32(Tag::SamplesPerPixel).unwrap_or(1) as usize;
        let planar = self.get_tag_u32(Tag::PlanarConfiguration).unwrap_or(1);
        let stride: usize = if planar == 2 { 1 } else { spp };
        let order = if self.big { crate::projections::tiff_codec::ByteOrder::Big } else { crate::projections::tiff_codec::ByteOrder::Little };
        let (tile_w, tile_h) = self.chunk_dimensions();
        let row_samples = tile_w as usize * stride;
        let row_bytes = row_samples * (bits as usize / 8);
        let predictor = match self.get_tag_u32(Tag::Predictor).unwrap_or(1) {
            2 => crate::projections::tiff_codec::predictor::Predictor::Horizontal,
            3 => crate::projections::tiff_codec::predictor::Predictor::Float,
            _ => crate::projections::tiff_codec::predictor::Predictor::Plain,
        };
        crate::projections::tiff_codec::predictor::undo_predictor(&mut raw, row_bytes, stride, bits, predictor, order)?;
        let values = crate::projections::gridshift::geotiff::samples::raw_samples(&raw, format, bits, order)?;
        let (data_w, data_h) = self.chunk_data_dimensions(index);
        let mut out: Vec<f32> = Vec::new();
        for row in 0..data_h as usize {
            for k in 0..data_w as usize * stride {
                out.push(*values.get(row * row_samples + k).ok_or(())?);
            }
        }
        Ok(DecodingResult::F32(out))
    }
}

/// The bytes of a grid file on disk.
pub fn whole_file(file: &crate::grid_file::GridFile) -> Result<Vec<u8>, ()> {
    match file {
        crate::grid_file::GridFile::Local(local) => read(&local.path).map_err(|_| ()),
        _ => Err(()),
    }
}

fn first_of(value: Option<Value>) -> Result<u32, ()> {
    match value {
        Some(Value::List(items)) => match items.first() {
            Some(item) => item.clone().into_u32(),
            None => Err(()),
        },
        Some(other) => other.into_u32(),
        None => Err(()),
    }
}

/// A lane of a vector register: the number written there, or bits that an integer or mask instruction made.
/// A number of the proofs is a real one, whose bits mean nothing: what an instruction does to a sign or to a whole
/// lane is said on the number.
#[derive(Clone, Copy, Debug)]
pub enum Lane {
    Number(f64),
    Bits(u64),
}

const SIGN: u64 = 0x8000_0000_0000_0000;
const ONES: u64 = 0xFFFF_FFFF_FFFF_FFFF;
const TWO_64: i64 = 18_446_744_073_709_551_616;

/// A signed integer as the 64 bits that hold it.
fn wrapped(n: i64) -> u64 {
    n.rem_euclid(TWO_64)
}

/// The signed integer 64 bits hold.
fn signed(bits: u64) -> i64 {
    if bits >= SIGN { bits - TWO_64 } else { bits }
}

/// The nearest integer, the even one of two as near.
pub fn round_even(x: f64) -> f64 {
    let low = x.floor();
    let left = x - low;
    let near = if left < 0.5 {
        low
    } else if left > 0.5 {
        low + 1.0
    } else if (low as i64) % 2 == 0 {
        low
    } else {
        low + 1.0
    };
    near.copysign(x)
}

impl Lane {
    pub fn number(self) -> f64 {
        match self {
            Lane::Number(x) => x,
            Lane::Bits(b) => f64::from_bits(b),
        }
    }
    pub fn bits(self) -> u64 {
        match self {
            Lane::Number(x) => x.to_bits(),
            Lane::Bits(b) => b,
        }
    }
    /// The highest bit of the lane.
    pub fn high(self) -> bool {
        match self {
            Lane::Number(x) => x.is_sign_negative(),
            Lane::Bits(b) => b >= SIGN,
        }
    }
    pub fn of_test(test: bool) -> Lane {
        Lane::Bits(if test { ONES } else { 0 })
    }
    pub fn and(self, other: Lane) -> Lane {
        match (self, other) {
            (Lane::Bits(m), Lane::Number(x)) => Lane::masked(m, x),
            (Lane::Number(x), Lane::Bits(m)) => Lane::masked(m, x),
            (a, b) => Lane::Bits(a.bits() & b.bits()),
        }
    }
    fn masked(mask: u64, x: f64) -> Lane {
        if mask == SIGN {
            Lane::Bits(if x.is_sign_negative() { SIGN } else { 0 })
        } else if mask == ONES {
            Lane::Number(x)
        } else {
            Lane::Bits(mask & x.to_bits())
        }
    }
    /// The bits of `other` where `self` has none.
    pub fn andnot(self, other: Lane) -> Lane {
        match (self, other) {
            (Lane::Bits(m), Lane::Number(x)) => {
                if m == SIGN {
                    Lane::Number(x.abs())
                } else {
                    Lane::Bits((ONES - m) & x.to_bits())
                }
            }
            (a, b) => Lane::Bits((ONES - a.bits()) & b.bits()),
        }
    }
    pub fn or(self, other: Lane) -> Lane {
        match (self, other) {
            (Lane::Bits(m), Lane::Number(x)) => Lane::joined(m, x),
            (Lane::Number(x), Lane::Bits(m)) => Lane::joined(m, x),
            (a, b) => Lane::Bits(a.bits() | b.bits()),
        }
    }
    fn joined(mask: u64, x: f64) -> Lane {
        if mask == 0 {
            Lane::Number(x)
        } else if mask == SIGN {
            Lane::Number(-x.abs())
        } else {
            Lane::Bits(mask | x.to_bits())
        }
    }
    pub fn xor(self, other: Lane) -> Lane {
        match (self, other) {
            (Lane::Bits(m), Lane::Number(x)) => Lane::flipped(m, x),
            (Lane::Number(x), Lane::Bits(m)) => Lane::flipped(m, x),
            (a, b) => Lane::Bits(a.bits() ^ b.bits()),
        }
    }
    fn flipped(mask: u64, x: f64) -> Lane {
        if mask == SIGN {
            Lane::Number(-x)
        } else {
            Lane::Bits(mask ^ x.to_bits())
        }
    }
    /// The bits of `yes` where `self` has one, those of `no` elsewhere.
    pub fn choose(self, yes: Lane, no: Lane) -> Lane {
        let mask = self.bits();
        if mask == ONES {
            yes
        } else if mask == 0 {
            no
        } else if mask == SIGN {
            Lane::Number(no.number().copysign(yes.number()))
        } else {
            Lane::Bits((mask & yes.bits()) | ((ONES - mask) & no.bits()))
        }
    }
}

/// A vector register: `__m256d`, `__m256i`, `__m512d`, `__m512i`, `float64x2_t`, `int64x2_t`, `uint64x2_t`.
#[derive(Clone, Debug)]
pub struct Register {
    lanes: Vec<Lane>,
}

pub type __m256d = Register;
pub type __m256i = Register;
pub type __m512d = Register;
pub type __m512i = Register;
pub type __m128i = Register;
pub type float64x2_t = Register;
pub type int64x2_t = Register;
pub type uint64x2_t = Register;
pub type __mmask8 = u8;

pub const _CMP_EQ_OQ: i32 = 0;
pub const _CMP_LT_OQ: i32 = 17;
pub const _CMP_LE_OQ: i32 = 18;
pub const _CMP_GE_OQ: i32 = 29;
pub const _CMP_GT_OQ: i32 = 30;
pub const _CMP_TRUE_UQ: i32 = 15;
pub const _MM_FROUND_TO_NEAREST_INT: i32 = 0;
pub const _MM_FROUND_TO_NEG_INF: i32 = 1;
pub const _MM_FROUND_NO_EXC: i32 = 8;

impl Register {
    pub fn of(values: &[f64]) -> Register {
        Register { lanes: values.iter().map(|x| Lane::Number(*x)).collect() }
    }
    pub fn numbers(&self) -> Vec<f64> {
        self.lanes.iter().map(|l| l.number()).collect()
    }
    fn filled(n: usize, lane: Lane) -> Register {
        Register { lanes: vec![lane; n] }
    }
    fn each(&self, f: impl Fn(Lane) -> Lane) -> Register {
        Register { lanes: self.lanes.iter().map(|l| f(*l)).collect() }
    }
    fn with(&self, other: &Register, f: impl Fn(Lane, Lane) -> Lane) -> Register {
        Register { lanes: self.lanes.iter().zip(&other.lanes).map(|(a, b)| f(*a, *b)).collect() }
    }
    fn compared(&self, predicate: i32, other: &Register) -> Vec<bool> {
        self.lanes.iter().zip(&other.lanes).map(|(a, b)| compares(predicate, a.number(), b.number())).collect()
    }
}

fn compares(predicate: i32, a: f64, b: f64) -> bool {
    if predicate == 0 {
        a == b
    } else if predicate == 17 {
        a < b
    } else if predicate == 18 {
        a <= b
    } else if predicate == 29 {
        a >= b
    } else if predicate == 30 {
        a > b
    } else {
        true
    }
}

/// One bit for each lane, the first lane in the lowest.
pub fn packed(tests: &[bool]) -> i64 {
    let mut out: i64 = 0;
    let mut weight: i64 = 1;
    for test in tests {
        if *test {
            out += weight;
        }
        weight *= 2;
    }
    out
}

/// The instructions of `core::arch` that the crate reaches through `pulp`, by their names there.
#[derive(Clone, Copy, Debug)]
pub struct Instructions;

impl Instructions {
    pub fn _mm256_set1_pd(self, v: f64) -> Register { Register::filled(4, Lane::Number(v)) }
    pub fn _mm256_setzero_pd(self) -> Register { Register::filled(4, Lane::Number(0.0)) }
    pub fn _mm256_set1_epi64x(self, v: i64) -> Register { Register::filled(4, Lane::Bits(wrapped(v))) }
    pub fn _mm256_castpd_si256(self, a: Register) -> Register { a }
    pub fn _mm256_castsi256_pd(self, a: Register) -> Register { a }
    pub fn _mm256_add_pd(self, a: Register, b: Register) -> Register { a.with(&b, |x, y| Lane::Number(x.number() + y.number())) }
    pub fn _mm256_sub_pd(self, a: Register, b: Register) -> Register { a.with(&b, |x, y| Lane::Number(x.number() - y.number())) }
    pub fn _mm256_mul_pd(self, a: Register, b: Register) -> Register { a.with(&b, |x, y| Lane::Number(x.number() * y.number())) }
    pub fn _mm256_div_pd(self, a: Register, b: Register) -> Register { a.with(&b, |x, y| Lane::Number(x.number() / y.number())) }
    pub fn _mm256_max_pd(self, a: Register, b: Register) -> Register { a.with(&b, |x, y| if x.number() > y.number() { x } else { y }) }
    pub fn _mm256_min_pd(self, a: Register, b: Register) -> Register { a.with(&b, |x, y| if x.number() < y.number() { x } else { y }) }
    pub fn _mm256_fmadd_pd(self, a: Register, b: Register, c: Register) -> Register {
        let product = a.lanes.iter().zip(&b.lanes).zip(&c.lanes);
        Register { lanes: product.map(|((x, y), z)| Lane::Number(x.number().mul_add(y.number(), z.number()))).collect() }
    }
    pub fn _mm256_sqrt_pd(self, a: Register) -> Register { a.each(|x| Lane::Number(x.number().sqrt())) }
    pub fn _mm256_floor_pd(self, a: Register) -> Register { a.each(|x| Lane::Number(x.number().floor())) }
    pub fn _mm256_round_pd<const MODE: i32>(self, a: Register) -> Register { rounded(MODE, &a) }
    pub fn _mm256_and_pd(self, a: Register, b: Register) -> Register { a.with(&b, |x, y| x.and(y)) }
    pub fn _mm256_andnot_pd(self, a: Register, b: Register) -> Register { a.with(&b, |x, y| x.andnot(y)) }
    pub fn _mm256_or_pd(self, a: Register, b: Register) -> Register { a.with(&b, |x, y| x.or(y)) }
    pub fn _mm256_xor_pd(self, a: Register, b: Register) -> Register { a.with(&b, |x, y| x.xor(y)) }
    pub fn _mm256_and_si256(self, a: Register, b: Register) -> Register { a.with(&b, |x, y| Lane::Bits(x.bits() & y.bits())) }
    pub fn _mm256_or_si256(self, a: Register, b: Register) -> Register { a.with(&b, |x, y| Lane::Bits(x.bits() | y.bits())) }
    pub fn _mm256_add_epi64(self, a: Register, b: Register) -> Register { a.with(&b, |x, y| Lane::Bits(wrapped(x.bits() + y.bits()))) }
    pub fn _mm256_sub_epi64(self, a: Register, b: Register) -> Register { a.with(&b, |x, y| Lane::Bits(wrapped(x.bits() - y.bits()))) }
    pub fn _mm256_slli_epi64<const SHIFT: i32>(self, a: Register) -> Register { shifted_left(SHIFT, &a) }
    pub fn _mm256_srli_epi64<const SHIFT: i32>(self, a: Register) -> Register { a.each(|x| Lane::Bits(x.bits() >> SHIFT)) }
    pub fn _mm256_blendv_pd(self, no: Register, yes: Register, mask: Register) -> Register {
        let lanes = no.lanes.iter().zip(&yes.lanes).zip(&mask.lanes);
        Register { lanes: lanes.map(|((n, y), m)| if m.high() { *y } else { *n }).collect() }
    }
    pub fn _mm256_movemask_pd(self, a: Register) -> i32 {
        let tests: Vec<bool> = a.lanes.iter().map(|x| x.high()).collect();
        packed(&tests)
    }
    pub fn _mm256_cmp_pd<const PREDICATE: i32>(self, a: Register, b: Register) -> Register {
        Register { lanes: a.compared(PREDICATE, &b).iter().map(|t| Lane::of_test(*t)).collect() }
    }

    pub fn _mm512_set1_pd(self, v: f64) -> Register { Register::filled(8, Lane::Number(v)) }
    pub fn _mm512_setzero_pd(self) -> Register { Register::filled(8, Lane::Number(0.0)) }
    pub fn _mm512_set1_epi64(self, v: i64) -> Register { Register::filled(8, Lane::Bits(wrapped(v))) }
    pub fn _mm_set1_epi64x(self, v: i64) -> Register { Register::filled(2, Lane::Bits(wrapped(v))) }
    pub fn _mm512_castpd_si512(self, a: Register) -> Register { a }
    pub fn _mm512_castsi512_pd(self, a: Register) -> Register { a }
    pub fn _mm512_add_pd(self, a: Register, b: Register) -> Register { a.with(&b, |x, y| Lane::Number(x.number() + y.number())) }
    pub fn _mm512_sub_pd(self, a: Register, b: Register) -> Register { a.with(&b, |x, y| Lane::Number(x.number() - y.number())) }
    pub fn _mm512_mul_pd(self, a: Register, b: Register) -> Register { a.with(&b, |x, y| Lane::Number(x.number() * y.number())) }
    pub fn _mm512_div_pd(self, a: Register, b: Register) -> Register { a.with(&b, |x, y| Lane::Number(x.number() / y.number())) }
    pub fn _mm512_max_pd(self, a: Register, b: Register) -> Register { a.with(&b, |x, y| if x.number() > y.number() { x } else { y }) }
    pub fn _mm512_min_pd(self, a: Register, b: Register) -> Register { a.with(&b, |x, y| if x.number() < y.number() { x } else { y }) }
    pub fn _mm512_fmadd_pd(self, a: Register, b: Register, c: Register) -> Register {
        let product = a.lanes.iter().zip(&b.lanes).zip(&c.lanes);
        Register { lanes: product.map(|((x, y), z)| Lane::Number(x.number().mul_add(y.number(), z.number()))).collect() }
    }
    pub fn _mm512_sqrt_pd(self, a: Register) -> Register { a.each(|x| Lane::Number(x.number().sqrt())) }
    pub fn _mm512_roundscale_pd<const MODE: i32>(self, a: Register) -> Register { rounded(MODE, &a) }
    pub fn _mm512_and_pd(self, a: Register, b: Register) -> Register { a.with(&b, |x, y| x.and(y)) }
    pub fn _mm512_andnot_pd(self, a: Register, b: Register) -> Register { a.with(&b, |x, y| x.andnot(y)) }
    pub fn _mm512_or_pd(self, a: Register, b: Register) -> Register { a.with(&b, |x, y| x.or(y)) }
    pub fn _mm512_xor_pd(self, a: Register, b: Register) -> Register { a.with(&b, |x, y| x.xor(y)) }
    pub fn _mm512_and_si512(self, a: Register, b: Register) -> Register { a.with(&b, |x, y| Lane::Bits(x.bits() & y.bits())) }
    pub fn _mm512_or_si512(self, a: Register, b: Register) -> Register { a.with(&b, |x, y| Lane::Bits(x.bits() | y.bits())) }
    pub fn _mm512_add_epi64(self, a: Register, b: Register) -> Register { a.with(&b, |x, y| Lane::Bits(wrapped(x.bits() + y.bits()))) }
    pub fn _mm512_sub_epi64(self, a: Register, b: Register) -> Register { a.with(&b, |x, y| Lane::Bits(wrapped(x.bits() - y.bits()))) }
    pub fn _mm512_slli_epi64<const SHIFT: u32>(self, a: Register) -> Register { shifted_left(SHIFT, &a) }
    pub fn _mm512_srli_epi64<const SHIFT: u32>(self, a: Register) -> Register { a.each(|x| Lane::Bits(x.bits() >> SHIFT)) }
    /// The count is the lower lane of the second register.
    pub fn _mm512_sll_epi64(self, a: Register, count: Register) -> Register { shifted_left(count.lanes[0].bits(), &a) }
    pub fn _mm512_mask_blend_pd(self, mask: u8, no: Register, yes: Register) -> Register {
        let mut lanes: Vec<Lane> = Vec::new();
        for (index, lane) in no.lanes.iter().enumerate() {
            lanes.push(if (mask >> index) & 1 == 1 { yes.lanes[index] } else { *lane });
        }
        Register { lanes }
    }
    pub fn _mm512_cmp_pd_mask<const PREDICATE: i32>(self, a: Register, b: Register) -> u8 {
        packed(&a.compared(PREDICATE, &b))
    }
    pub fn _mm512_movepi64_mask(self, a: Register) -> u8 {
        let tests: Vec<bool> = a.lanes.iter().map(|x| x.high()).collect();
        packed(&tests)
    }

    pub fn vdupq_n_f64(self, v: f64) -> Register { Register::filled(2, Lane::Number(v)) }
    pub fn vdupq_n_s64(self, v: i64) -> Register { Register::filled(2, Lane::Bits(wrapped(v))) }
    pub fn vdupq_n_u64(self, v: u64) -> Register { Register::filled(2, Lane::Bits(v)) }
    pub fn vaddq_f64(self, a: Register, b: Register) -> Register { a.with(&b, |x, y| Lane::Number(x.number() + y.number())) }
    pub fn vsubq_f64(self, a: Register, b: Register) -> Register { a.with(&b, |x, y| Lane::Number(x.number() - y.number())) }
    pub fn vmulq_f64(self, a: Register, b: Register) -> Register { a.with(&b, |x, y| Lane::Number(x.number() * y.number())) }
    pub fn vdivq_f64(self, a: Register, b: Register) -> Register { a.with(&b, |x, y| Lane::Number(x.number() / y.number())) }
    /// `a + b * c`, rounded once.
    pub fn vfmaq_f64(self, a: Register, b: Register, c: Register) -> Register {
        let product = b.lanes.iter().zip(&c.lanes).zip(&a.lanes);
        Register { lanes: product.map(|((x, y), z)| Lane::Number(x.number().mul_add(y.number(), z.number()))).collect() }
    }
    pub fn vnegq_f64(self, a: Register) -> Register { a.each(|x| Lane::Number(-x.number())) }
    pub fn vabsq_f64(self, a: Register) -> Register { a.each(|x| Lane::Number(x.number().abs())) }
    pub fn vsqrtq_f64(self, a: Register) -> Register { a.each(|x| Lane::Number(x.number().sqrt())) }
    pub fn vrndmq_f64(self, a: Register) -> Register { a.each(|x| Lane::Number(x.number().floor())) }
    pub fn vrndnq_f64(self, a: Register) -> Register { a.each(|x| Lane::Number(round_even(x.number()))) }
    pub fn vcvtq_s64_f64(self, a: Register) -> Register { a.each(|x| Lane::Bits(wrapped(x.number() as i64))) }
    pub fn vcvtq_f64_s64(self, a: Register) -> Register { a.each(|x| Lane::Number(signed(x.bits()) as f64)) }
    pub fn vceqq_f64(self, a: Register, b: Register) -> Register { a.with(&b, |x, y| Lane::of_test(x.number() == y.number())) }
    pub fn vcltq_f64(self, a: Register, b: Register) -> Register { a.with(&b, |x, y| Lane::of_test(x.number() < y.number())) }
    pub fn vcleq_f64(self, a: Register, b: Register) -> Register { a.with(&b, |x, y| Lane::of_test(x.number() <= y.number())) }
    pub fn vcgtq_f64(self, a: Register, b: Register) -> Register { a.with(&b, |x, y| Lane::of_test(x.number() > y.number())) }
    pub fn vcgeq_f64(self, a: Register, b: Register) -> Register { a.with(&b, |x, y| Lane::of_test(x.number() >= y.number())) }
    /// A signed integer is below zero when its highest bit is one.
    pub fn vcltq_s64(self, a: Register, b: Register) -> Register {
        a.with(&b, |x, y| Lane::of_test(if y.bits() == 0 { x.high() } else { signed(x.bits()) < signed(y.bits()) }))
    }
    pub fn vbslq_f64(self, mask: Register, yes: Register, no: Register) -> Register {
        let lanes = mask.lanes.iter().zip(&yes.lanes).zip(&no.lanes);
        Register { lanes: lanes.map(|((m, y), n)| m.choose(*y, *n)).collect() }
    }
    pub fn vandq_u64(self, a: Register, b: Register) -> Register { a.with(&b, |x, y| Lane::Bits(x.bits() & y.bits())) }
    pub fn vorrq_u64(self, a: Register, b: Register) -> Register { a.with(&b, |x, y| Lane::Bits(x.bits() | y.bits())) }
    pub fn veorq_u64(self, a: Register, b: Register) -> Register { a.with(&b, |x, y| Lane::Bits(x.bits() ^ y.bits())) }
    pub fn vaddq_s64(self, a: Register, b: Register) -> Register { a.with(&b, |x, y| Lane::Bits(wrapped(x.bits() + y.bits()))) }
    pub fn vsubq_s64(self, a: Register, b: Register) -> Register { a.with(&b, |x, y| Lane::Bits(wrapped(x.bits() - y.bits()))) }
    pub fn vshlq_n_s64<const SHIFT: i32>(self, a: Register) -> Register { shifted_left(SHIFT, &a) }
    pub fn vshrq_n_s64<const SHIFT: i32>(self, a: Register) -> Register { a.each(|x| Lane::Bits(wrapped(signed(x.bits()) >> SHIFT))) }
    pub fn vshrq_n_u64<const SHIFT: i32>(self, a: Register) -> Register { a.each(|x| Lane::Bits(x.bits() >> SHIFT)) }
    pub fn vgetq_lane_u64<const LANE: i32>(self, a: Register) -> u64 { a.lanes[LANE as usize].bits() }
}

fn shifted_left(shift: i64, a: &Register) -> Register {
    a.each(|x| Lane::Bits(wrapped(x.bits() << shift)))
}

/// Mode 0 is the nearest, mode 1 down; bit 3 only silences an exception.
fn rounded(mode: i32, a: &Register) -> Register {
    if mode % 8 == 1 {
        a.each(|x| Lane::Number(x.number().floor()))
    } else {
        a.each(|x| Lane::Number(round_even(x.number())))
    }
}

/// `pulp::x86::V3`.
#[derive(Clone, Copy, Debug)]
pub struct V3 {
    pub avx: Instructions,
    pub avx2: Instructions,
    pub fma: Instructions,
}

impl V3 {
    pub fn try_new() -> Option<V3> {
        has_unit("avx2").then_some(V3 { avx: Instructions, avx2: Instructions, fma: Instructions })
    }
    pub fn vectorize<T>(self, f: impl Fn() -> T) -> T {
        f()
    }
}

/// `pulp::x86::V4`.
#[derive(Clone, Copy, Debug)]
pub struct V4 {
    pub avx512f: Instructions,
    pub avx512dq: Instructions,
    pub sse2: Instructions,
}

impl V4 {
    pub fn try_new() -> Option<V4> {
        has_unit("avx512").then_some(V4 { avx512f: Instructions, avx512dq: Instructions, sse2: Instructions })
    }
    pub fn vectorize<T>(self, f: impl Fn() -> T) -> T {
        f()
    }
}

/// `pulp::aarch64::Neon`.
#[derive(Clone, Copy, Debug)]
pub struct Neon {
    pub neon: Instructions,
}

impl Neon {
    pub fn try_new() -> Option<Neon> {
        has_unit("neon").then_some(Neon { neon: Instructions })
    }
}

#[lean = "Rs.World.hasUnit name"]
pub fn has_unit(name: &str) -> bool {}

/// Any `Vector<N>`: `N` lanes, each instruction done lane by lane. The kernels are translated on this type; the
/// theorems about `v4.rs`, `neon.rs` and `v8.rs` say that their registers do the same.
#[derive(Clone, Debug)]
pub struct Packet {
    lanes: Vec<f64>,
}

#[derive(Clone, Debug)]
pub struct PacketMask {
    lanes: Vec<bool>,
}

/// The token of a path: how many lanes it has.
#[derive(Clone, Copy, Debug)]
pub struct PacketToken {
    pub width: usize,
}

impl PacketToken {
    pub fn vectorize<T>(self, f: impl Fn() -> T) -> T {
        f()
    }
}

fn power_of_two(k: f64) -> f64 {
    f64::from_bits(wrapped((wrapped(k as i64) + 1023) << 52))
}

impl Packet {
    pub fn width(&self) -> usize {
        self.lanes.len()
    }
    fn each(&self, f: impl Fn(f64) -> f64) -> Packet {
        Packet { lanes: self.lanes.iter().map(|x| f(*x)).collect() }
    }
    fn with(&self, other: &Packet, f: impl Fn(f64, f64) -> f64) -> Packet {
        Packet { lanes: self.lanes.iter().zip(&other.lanes).map(|(a, b)| f(*a, *b)).collect() }
    }
    fn test(&self, other: &Packet, f: impl Fn(f64, f64) -> bool) -> PacketMask {
        PacketMask { lanes: self.lanes.iter().zip(&other.lanes).map(|(a, b)| f(*a, *b)).collect() }
    }
}

impl Vector for Packet {
    type Token = PacketToken;
    type Mask = PacketMask;

    fn splat(tok: PacketToken, value: f64) -> Packet { Packet { lanes: vec![value; tok.width] } }
    fn zero(tok: PacketToken) -> Packet { Packet { lanes: vec![0.0; tok.width] } }
    fn load(tok: PacketToken, lanes: &[f64]) -> Packet { Packet { lanes: lanes.to_vec() } }
    fn store(self, lanes: &mut [f64]) {
        *lanes = self.lanes;
    }
    fn to_array(self) -> Vec<f64> { self.lanes }
    fn splat_like(self, value: f64) -> Packet { Packet { lanes: vec![value; self.lanes.len()] } }
    fn reload(self, lanes: &[f64]) -> Packet { Packet { lanes: lanes.to_vec() } }
    fn select(mask: PacketMask, if_true: Packet, if_false: Packet) -> Packet {
        let lanes = mask.lanes.iter().zip(&if_true.lanes).zip(&if_false.lanes);
        Packet { lanes: lanes.map(|((m, y), n)| if *m { *y } else { *n }).collect() }
    }
    fn eq(self, other: Packet) -> PacketMask { self.test(&other, |a, b| a == b) }
    fn lt(self, other: Packet) -> PacketMask { self.test(&other, |a, b| a < b) }
    fn le(self, other: Packet) -> PacketMask { self.test(&other, |a, b| a <= b) }
    fn gt(self, other: Packet) -> PacketMask { self.test(&other, |a, b| a > b) }
    fn ge(self, other: Packet) -> PacketMask { self.test(&other, |a, b| a >= b) }
    fn abs(self) -> Packet { self.each(|x| x.abs()) }
    fn sqrt(self) -> Packet { self.each(|x| x.sqrt()) }
    fn floor(self) -> Packet { self.each(|x| x.floor()) }
    fn max(self, other: Packet) -> Packet { self.with(&other, |a, b| if a > b { a } else { b }) }
    fn min(self, other: Packet) -> Packet { self.with(&other, |a, b| if a < b { a } else { b }) }
    fn round(self) -> Packet { self.each(|x| round_even(x)) }
    fn copysign(self, sign: Packet) -> Packet { self.with(&sign, |a, b| a.copysign(b)) }
    fn mul_add(self, a: Packet, b: Packet) -> Packet {
        let product = self.lanes.iter().zip(&a.lanes).zip(&b.lanes);
        Packet { lanes: product.map(|((x, y), z)| x.mul_add(*y, *z)).collect() }
    }
    fn is_finite(self) -> PacketMask { PacketMask { lanes: self.lanes.iter().map(|x| x.abs() <= f64::MAX).collect() } }
    fn sign_mask(self) -> PacketMask { PacketMask { lanes: self.lanes.iter().map(|x| x.is_sign_negative()).collect() } }
    fn scale_pow2(self, k: Packet) -> Packet {
        self.with(&k, |x, k| {
            let half = round_even(k * 0.5);
            x * power_of_two(half) * power_of_two(k - half)
        })
    }
    fn integer_bit_mask<const SHIFT: i32>(self) -> PacketMask {
        PacketMask { lanes: self.lanes.iter().map(|x| (wrapped(*x as i64) >> (63 - SHIFT)) & 1 == 1).collect() }
    }
    fn split_exponent(self) -> (Packet, Packet) {
        (
            self.each(|x| f64::from_bits((x.to_bits() & 0x000F_FFFF_FFFF_FFFF) | 0x3FF0_0000_0000_0000)),
            self.each(|x| ((x.to_bits() >> 52) - 1023) as f64),
        )
    }
}

impl Add for Packet {
    fn add(self, other: Packet) -> Packet { self.with(&other, |a, b| a + b) }
}
impl Sub for Packet {
    fn sub(self, other: Packet) -> Packet { self.with(&other, |a, b| a - b) }
}
impl Mul for Packet {
    fn mul(self, other: Packet) -> Packet { self.with(&other, |a, b| a * b) }
}
impl Div for Packet {
    fn div(self, other: Packet) -> Packet { self.with(&other, |a, b| a / b) }
}
impl Neg for Packet {
    fn neg(self) -> Packet { self.each(|a| -a) }
}

impl PacketMask {
    pub fn and(self, other: PacketMask) -> PacketMask {
        PacketMask { lanes: self.lanes.iter().zip(&other.lanes).map(|(a, b)| *a && *b).collect() }
    }
    pub fn or(self, other: PacketMask) -> PacketMask {
        PacketMask { lanes: self.lanes.iter().zip(&other.lanes).map(|(a, b)| *a || *b).collect() }
    }
    pub fn not(self) -> PacketMask {
        PacketMask { lanes: self.lanes.iter().map(|a| !*a).collect() }
    }
    pub fn bits(self) -> u32 {
        packed(&self.lanes)
    }
    pub fn any(self) -> bool {
        self.lanes.iter().any(|a| *a)
    }
    pub fn all(self) -> bool {
        self.lanes.iter().all(|a| *a)
    }
}

/// Functions of the crate that hold a lock, a flag of the thread or a handle: what they compute.
#[lean = "Rs.World.builtWith name"]
pub fn built_with(name: &str) -> Option<String> {}

#[lean = "Rs.World.executable"]
pub fn executable() -> Option<String> {}

/// The time since 1970, in milliseconds; an error before.
pub fn since_epoch() -> Result<u64, ()> {
    let seconds = unix_seconds() as i64;
    if seconds < 0 {
        return Err(());
    }
    Ok(seconds as u64 * 1000)
}

/// `tiff::decoder::DecodingResult` with the types of the samples; `Other` for the ones no grid has.
#[derive(Clone, Debug)]
pub enum Decoded {
    U16(Vec<u16>),
    I16(Vec<i16>),
    U32(Vec<u32>),
    I32(Vec<i32>),
    F32(Vec<f32>),
    F64(Vec<f64>),
    Other,
}

/// `geo-types` 0.7 on `f64`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct GeoCoord {
    pub x: f64,
    pub y: f64,
}
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct GeoPoint(pub GeoCoord);
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct GeoLine {
    pub start: GeoCoord,
    pub end: GeoCoord,
}
#[derive(Clone, Debug, PartialEq)]
pub struct GeoLineString(pub Vec<GeoCoord>);
#[derive(Clone, Debug, PartialEq)]
pub struct GeoPolygon {
    pub exterior: GeoLineString,
    pub interiors: Vec<GeoLineString>,
}
#[derive(Clone, Debug, PartialEq)]
pub struct GeoMultiPoint(pub Vec<GeoPoint>);
#[derive(Clone, Debug, PartialEq)]
pub struct GeoMultiLineString(pub Vec<GeoLineString>);
#[derive(Clone, Debug, PartialEq)]
pub struct GeoMultiPolygon(pub Vec<GeoPolygon>);
#[derive(Clone, Debug)]
pub struct GeoGeometryCollection(pub Vec<GeoGeometry>);
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct GeoRect {
    min: GeoCoord,
    max: GeoCoord,
}
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct GeoTriangle(pub GeoCoord, pub GeoCoord, pub GeoCoord);
#[derive(Clone, Debug)]
pub enum GeoGeometry {
    Point(GeoPoint),
    Line(GeoLine),
    LineString(GeoLineString),
    Polygon(GeoPolygon),
    MultiPoint(GeoMultiPoint),
    MultiLineString(GeoMultiLineString),
    MultiPolygon(GeoMultiPolygon),
    GeometryCollection(GeoGeometryCollection),
    Rect(GeoRect),
    Triangle(GeoTriangle),
}
impl GeoPoint {
    pub fn new(x: f64, y: f64) -> GeoPoint {
        GeoPoint(GeoCoord { x, y })
    }
    pub fn x(self) -> f64 {
        self.0.x
    }
    pub fn y(self) -> f64 {
        self.0.y
    }
}
impl GeoLineString {
    /// A ring ends where it starts.
    pub fn close(&mut self) {
        if self.0.first() != self.0.last() {
            let first = self.0[0];
            self.0.push(first);
        }
    }
}
impl GeoRect {
    pub fn new(a: GeoCoord, b: GeoCoord) -> GeoRect {
        let (low_x, high_x) = if a.x < b.x { (a.x, b.x) } else { (b.x, a.x) };
        let (low_y, high_y) = if a.y < b.y { (a.y, b.y) } else { (b.y, a.y) };
        GeoRect { min: GeoCoord { x: low_x, y: low_y }, max: GeoCoord { x: high_x, y: high_y } }
    }
    pub fn min(self) -> GeoCoord {
        self.min
    }
    pub fn max(self) -> GeoCoord {
        self.max
    }
}
impl GeoTriangle {
    pub fn unchecked_winding(a: GeoCoord, b: GeoCoord, c: GeoCoord) -> GeoTriangle {
        GeoTriangle(a, b, c)
    }
    pub fn v1(self) -> GeoCoord {
        self.0
    }
    pub fn v2(self) -> GeoCoord {
        self.1
    }
    pub fn v3(self) -> GeoCoord {
        self.2
    }
}

/// A graphics adapter, `wgpu::AdapterInfo` and its features: name, interface, whether it shares the memory of the program, `SHADER_F64`,
/// `MAPPABLE_PRIMARY_BUFFERS`. `None`: there is none.
#[lean = "Rs.World.gpuAdapter high"]
pub fn gpu_adapter(high: bool) -> Option<(String, String, bool, bool, bool)> {}

/// The limits of the device opened on it: bytes of a storage buffer, workgroups of a dispatch. `None`: refused.
#[lean = "Rs.World.gpuDevice doubles mappable"]
pub fn gpu_device(doubles: bool, mappable: bool) -> Option<(u64, u64)> {}

/// The text of an error of the driver.
#[lean = "Rs.World.gpuReason what"]
pub fn gpu_reason(what: &str) -> String {}

/// The errors no scope caught, when the program reads their count at the step `step` for the work `work`: how many, and the last one.
#[lean = "Rs.World.gpuReports step work"]
pub fn gpu_reports(step: &str, work: u64) -> (u64, String) {}

/// What a dispatch of the entry `entry` of the shader leaves in the output and in the status word.
#[lean = "Rs.World.gpuComputed shader entry params program input header repeats"]
pub fn gpu_computed(shader: &str, entry: &str, params: &[u8], program: &[u8], input: &[u8], header: &[u32], repeats: u32) -> (Vec<u8>, Vec<u8>) {}

/// The number of a submission. `None`: the device refused it.
#[lean = "Rs.World.gpuSubmitted input header"]
pub fn gpu_submitted(input: &[u8], header: &[u32]) -> Option<u64> {}

/// The error of the wait for a submission.
#[lean = "Rs.World.gpuWaited submission"]
pub fn gpu_waited(submission: u64) -> Option<String> {}

/// The answer to the request to map a buffer: `Err` when the channel closed or when the device refused.
#[lean = "Rs.World.gpuMapped bytes mode"]
pub fn gpu_mapped(bytes: &[u8], mode: &str) -> Option<String> {}

/// The error of the view of a mapped buffer.
#[lean = "Rs.World.gpuViewed bytes"]
pub fn gpu_viewed(bytes: &[u8]) -> Option<String> {}

/// Whether the queue gives room for an upload.
#[lean = "Rs.World.gpuUploads size"]
pub fn gpu_uploads(size: u64) -> bool {}

/// `std::thread::available_parallelism`.
#[lean = "Rs.World.cores.map fun others => Int.ofNat others + 1"]
pub fn cores() -> Option<usize> {}

/// `wgpu::ComputePipeline`: the text of the shader and the entry it runs.
#[derive(Clone, Debug)]
pub struct Pipeline {
    pub shader: String,
    pub entry: String,
}

/// `{:e}` of a number: its digits, one of them before the point.
pub fn exponent_form(value: f64) -> String {
    let text = format!("{value}");
    let (sign, text) = match text.strip_prefix('-') {
        Some(rest) => ("-", rest.to_owned()),
        None => ("", text),
    };
    let (whole, part) = match text.split_once('.') {
        Some((whole, part)) => (whole.to_owned(), part.to_owned()),
        None => (text.clone(), String::new()),
    };
    let point = whole.len() as i64;
    let digits = format!("{whole}{part}");
    let kept = digits.trim_start_matches('0').to_owned();
    if kept.is_empty() {
        return format!("{sign}0e0");
    }
    let exponent = point - 1 - (digits.len() as i64 - kept.len() as i64);
    let kept = kept.trim_end_matches('0').to_owned();
    if kept.len() == 1 {
        format!("{sign}{kept}e{exponent}")
    } else {
        format!("{sign}{}.{}e{exponent}", &kept[..1], &kept[1..])
    }
}

/// The bytes of 32-bit integers, lowest first.
pub fn word_bytes(words: &[u32]) -> Vec<u8> {
    let mut bytes = Vec::new();
    for word in words {
        let mut rest = *word;
        for _ in 0..4 {
            bytes.push((rest % 256) as u8);
            rest = rest / 256;
        }
    }
    bytes
}

/// The error of a poll of the device that does not wait.
#[lean = "Rs.World.gpuPolled bytes"]
pub fn gpu_polled(bytes: &[u8]) -> Option<String> {}

/// A buffer of the device after a write at its start. A write longer than the buffer is an error of the device, which leaves it.
pub fn uploaded(buffer: &[u8], bytes: &[u8]) -> Vec<u8> {
    if bytes.len() > buffer.len() {
        return buffer.to_vec();
    }
    let mut out = bytes.to_vec();
    out.extend_from_slice(&buffer[bytes.len()..]);
    out
}

/// `bytes` cut or filled with zeros to the size of a buffer.
pub fn sized(bytes: &[u8], size: usize) -> Vec<u8> {
    let mut out = bytes.to_vec();
    out.resize(size, 0);
    out
}

mod replaced {
    #[replaces = "projections::gridshift::tiles::with_tiles"]
    pub(super) fn with_tiles<T>(body: impl Fn() -> Result<T, TransformError>) -> Result<T, TransformError> {
        body()
    }
    #[replaces = "projections::gridshift::tiles::with_tiles_watch"]
    pub(super) fn with_tiles_watch<T>(body: impl Fn() -> Result<T, TransformError>) -> (Result<T, TransformError>, bool) {
        (body(), false)
    }
    #[replaces = "datadir::compiled_data_dir"]
    pub(crate) fn compiled_data_dir() -> Option<String> {
        None
    }
    #[replaces = "datadir::relative_share_proj"]
    pub(crate) fn relative_share_proj() -> Option<String> {
        None
    }
    #[replaces = "grid_file::LocalFile::open"]
    pub(crate) fn open(path: &Path) -> io::Result<Self> {
        let bytes = crate::outside::read(path)?;
        Ok(Self { path: path.to_owned(), api: None, size: bytes.len() as u64, handle: None })
    }
    #[replaces = "grid_file::LocalFile::read_at"]
    fn read_at(&mut self, offset: u64, len: usize) -> io::Result<Vec<u8>> {
        let bytes = crate::outside::read(&self.path)?;
        let from = (offset as usize).min(bytes.len());
        let to = (from + len).min(bytes.len());
        Ok(bytes[from..to].to_vec())
    }
    #[replaces = "projections::gridshift::tiles::Samples::get"]
    pub(super) fn get(&self, x: usize, y: usize, sample: usize, width: usize, spp: usize) -> Option<f32> {
        match self {
            Self::Flat(values) => {
                let index = (y * width + x) * spp + sample;
                values.get(index).copied()
            }
            Self::Lazy(lazy) => {
                let (chunk, inside) = lazy.geo.locate(x, y, sample)?;
                let values = lazy.load(chunk).ok()?;
                values.get(inside).copied()
            }
            Self::Undecoded => Some(f32::INFINITY),
        }
    }
    #[replaces = "projections::gridshift::tiles::LazyIfd::load"]
    pub(super) fn load(&self, chunk: usize) -> Result<Vec<f32>, ()> {
        let values = match self.reading {
            Reading::Raw => self.read_raw(chunk)?,
            Reading::Decoded => self.read_decoded(chunk)?,
            Reading::Coded(coded) => self.read_coded(chunk, coded)?,
        };
        Ok(values)
    }
    #[replaces = "projections::gridshift::tiles::LazyIfd::decode_chunk"]
    fn decode_chunk(&self, chunk: usize) -> Result<Vec<f32>, ()> {
        let bytes = crate::outside::whole_file(&self.file)?;
        let mut decoder = crate::outside::Decoder::of(&bytes)?;
        decoder.seek_to_image(self.ifd)?;
        let decoded = decoder.read_chunk(chunk as u32)?;
        let values = geotiff::to_f32(decoded)?;
        let (data_w, data_h) = self.geo.data_dims(self.geo.plane_tile(chunk));
        let row_len = data_w * self.geo.chunk_spp;
        if row_len == 0 || values.len() < row_len * data_h {
            return Err(());
        }
        let stride = self.geo.tile_w * self.geo.chunk_spp;
        let mut out: Vec<f32> = vec![0.0_f32; stride * data_h];
        for row in 0..data_h {
            for k in 0..row_len {
                out[row * stride + k] = values[row * row_len + k];
            }
        }
        Ok(out)
    }
    #[replaces = "projections::gridshift::tiles::chop_single_strip"]
    fn chop_single_strip(image: ImageTiles, file_size: Option<u64>) -> Result<ImageTiles, ()> {
        if image.places.len() != 1 {
            return Ok(image);
        }
        let (offset, count) = image.places[0];
        let single = image.layout == Layout::Strips && image.storage == Storage::Chunky && matches!(image.reading, Reading::Raw);
        if !single {
            return Ok(image);
        }
        let row_bits = image.size.0 as u64 * image.spp as u64 * image.bits as u64;
        let row_bytes = row_bits.div_ceil(8);
        if row_bytes == 0 {
            return Ok(image);
        }
        let rows = (8192 / row_bytes).max(1);
        let strip_bytes = rows * row_bytes;
        if rows >= image.tile.1 as u64 {
            return Ok(image);
        }
        if offset + count >= 1 << 64 {
            return Err(());
        }
        let strips = (image.size.1 as u64).div_ceil(rows);
        let held = match file_size {
            Some(size) => offset < size && (strips - 1).saturating_mul(strip_bytes) <= size - offset,
            None => false,
        };
        if strips > 1_000_000 && !held {
            return Ok(image);
        }
        let mut out = image;
        out.places = strip_places(offset, count, strip_bytes, strips as u32);
        out.tile = (out.tile.0, rows as u32);
        Ok(out)
    }
    #[replaces = "projections::gridshift::tiles::take_missing"]
    fn take_missing() -> Vec<(Arc<LazyIfd>, usize)> {
        Vec::new()
    }
    #[replaces = "projections::gridshift::geotiff::load_images"]
    #[same]
    fn load_images(bytes: &[u8]) -> Result<Vec<RawIfd>, ()> {
        let order = if bytes.starts_with(b"MM") { ByteOrder::Big } else { ByteOrder::Little };
        let mut decoder = crate::outside::Decoder::of(bytes)?;
        let mut out: Vec<RawIfd> = Vec::new();
        loop {
            match read_ifd(&mut decoder, Mode::Eager { order }) {
                Ok(ifd) => out.push(ifd),
                Err(_) => break,
            }
            if !decoder.more_images() {
                break;
            }
            if decoder.next_image().is_err() {
                break;
            }
        }
        if out.is_empty() {
            Err(())
        } else {
            Ok(out)
        }
    }
    #[replaces = "projections::gridshift::geotiff::load_lazy_images"]
    fn load_lazy_images(file: &Arc<Mutex<GridFile>>) -> Result<Option<Vec<RawIfd>>, ()> {
        let bytes = crate::outside::whole_file(file)?;
        let order = if bytes.starts_with(b"MM") { ByteOrder::Big } else { ByteOrder::Little };
        let mut decoder = crate::outside::Decoder::of(&bytes)?;
        let mut out: Vec<RawIfd> = Vec::new();
        loop {
            let mode = Mode::Lazy { file, order, ifd: out.len() };
            match read_ifd(&mut decoder, mode) {
                Ok(ifd) => out.push(ifd),
                Err(IfdFail::NotLazy) => return Ok(None),
                Err(IfdFail::Invalid) => {
                    if out.is_empty() {
                        return Err(());
                    }
                    break;
                }
            }
            if !decoder.more_images() {
                break;
            }
            if decoder.next_image().is_err() {
                break;
            }
        }
        Ok(Some(out))
    }
    #[replaces = "projections::gridshift::geotiff::coded::chunk_bytes"]
    fn chunk_bytes(reader: &Vec<u8>, offset: u64, size: usize) -> Result<Vec<u8>, ()> {
        let from = offset as usize;
        if from + size > reader.len() {
            return Err(());
        }
        Ok(reader[from..from + size].to_vec())
    }
    #[replaces = "projections::gridshift::geotiff::samples::raw_samples"]
    pub(in crate::projections::gridshift) fn raw_samples(bytes: &[u8], format: u32, bits: u32, order: ByteOrder) -> Result<Vec<f32>, ()> {
        let size = (bits / 8) as usize;
        if size == 0 || bytes.len() % size != 0 {
            return Err(());
        }
        let big = order == ByteOrder::Big;
        let mut out: Vec<f32> = Vec::new();
        for k in 0..bytes.len() / size {
            let word = crate::outside::number_at(bytes, big, (k * size) as i64, size as i64);
            let value = match (format, bits) {
                (1, 16) => word as f64 as f32,
                (2, 16) => (word as i16) as f64 as f32,
                (1, 32) => word as f64 as f32,
                (2, 32) => (word as i32) as f64 as f32,
                (3, 32) => f32::from_bits(word as u32),
                (3, 64) => f64::from_bits(word as u64) as f32,
                _ => return Err(()),
            };
            out.push(value);
        }
        Ok(out)
    }
    #[replaces = "projections::gridshift::geotiff::samples::to_f32"]
    pub(in crate::projections::gridshift) fn to_f32(decoded: crate::outside::DecodingResult) -> Result<Vec<f32>, ()> {
        match decoded {
            crate::outside::DecodingResult::F32(values) => Ok(values),
        }
    }
    #[replaces = "projections::gridshift::geotiff::samples::place"]
    pub(super) fn place(dest: &mut [f32], width: usize, spp: usize, storage: Storage, plane: usize, x0: usize, y0: usize, data_w: usize, copy_w: usize, copy_h: usize, chunk: &[f32]) -> Result<(), ()> {
        let separate = matches!(storage, Storage::Separate);
        let chunk_spp: usize = if separate { 1 } else { spp };
        if separate && plane >= spp {
            return Err(());
        }
        for row in 0..copy_h {
            for col in 0..copy_w {
                for s in 0..chunk_spp {
                    let src = (row * data_w + col) * chunk_spp + s;
                    let dst = ((y0 + row) * width + x0 + col) * spp + if separate { plane } else { s };
                    if src >= chunk.len() || dst >= dest.len() {
                        return Err(());
                    }
                    dest[dst] = chunk[src];
                }
            }
        }
        Ok(())
    }
    #[replaces = "datadir::split_list"]
    fn split_list(list: &str) -> Vec<String> {
        list.split(LIST_SEPARATOR).map(str::to_owned).collect()
    }
    #[replaces = "network::old_grid_filename"]
    pub(crate) fn old_grid_filename(name: &str) -> Option<String> {
        if !plain_name(name) || !name.contains(".tif") {
            return None;
        }
        let connection = crate::outside::embedded();
        let statement = connection
            .prepare_cached("SELECT old_proj_grid_name FROM grid_alternatives WHERE proj_grid_name = ?1")
            .ok()?;
        let old = statement.query_row([name], |row| row.get::<_, Option<String>>(0)).ok()?;
        old.filter(|old| !old.is_empty())
    }
    #[replaces = "network::with_inverse_probe"]
    pub(crate) fn with_inverse_probe<T>(body: impl Fn() -> T) -> T {
        body()
    }
    #[replaces = "network::with_deferred_grids"]
    pub(crate) fn with_deferred_grids<T>(body: impl Fn() -> T) -> T {
        body()
    }
    #[replaces = "network::with_grids_deferred_at_creation"]
    pub(crate) fn with_grids_deferred_at_creation<T>(body: impl Fn() -> T) -> T {
        body()
    }
    #[replaces = "grid_info::with_network_off"]
    pub(crate) fn with_network_off<T>(body: impl Fn() -> T) -> T {
        body()
    }
    #[replaces = "grid_info::with_records_untouched"]
    pub(crate) fn with_records_untouched<T>(body: impl Fn() -> T) -> T {
        body()
    }
    #[replaces = "log_channel::muted"]
    pub(crate) fn muted<T>(body: impl Fn() -> T) -> T {
        body()
    }
    #[replaces = "projections::gridshift::with_files_kept_open"]
    pub(crate) fn with_files_kept_open<T>(body: impl Fn() -> T) -> T {
        body()
    }
    #[replaces = "network::with_context"]
    pub(crate) fn with_context<T>(ctx: &GridContext, body: impl Fn() -> T) -> T {
        body()
    }
    #[replaces = "projections::gridshift::geotiff::contained"]
    pub(super) fn contained<T>(read: impl Fn() -> Result<T, ()>) -> Result<T, ()> {
        read()
    }
    #[replaces = "log_channel::replace_log_sink"]
    pub fn replace_log_sink(sink: Option<LogSink>) -> Option<LogSink> {
        None
    }
    #[replaces = "projdb::shared_read_only"]
    pub(crate) fn shared_read_only() -> Result<Option<Connection>, DbFail> {
        Ok(Some(crate::outside::embedded()))
    }
    #[replaces = "projdb::keep_statements"]
    pub(crate) fn keep_statements(connection: &Connection) {}
    #[replaces = "projections::gridshift::now_year"]
    fn now_year() -> f64 {
        1970.0 + f64_u64(crate::outside::unix_seconds()) / (365.25 * 24.0 * 3600.0)
    }
    #[replaces = "network_cache::unix_now"]
    pub(crate) fn unix_now() -> i64 {
        crate::outside::unix_seconds() as i64
    }
    #[replaces = "network_cache::DiskChunkCache::open"]
    pub(crate) fn open(path: &str) -> Option<Self> {
        if !crate::outside::cache_opens(path) {
            return None;
        }
        Some(Self { conn: crate::outside::cache_base(path) })
    }
    #[replaces = "datadir::home_is_writable"]
    fn home_is_writable(path: &str) -> bool {
        crate::outside::is_dir(path)
    }
    #[replaces = "network::proj_grid_filename"]
    pub(crate) fn proj_grid_filename(name: &str) -> Option<String> {
        if !bare_short_name(name) {
            return None;
        }
        let connection = crate::outside::embedded();
        let statement = connection
            .prepare_cached(
                "SELECT proj_grid_name FROM grid_alternatives \
                 WHERE old_proj_grid_name = ?1 AND proj_grid_name <> ''",
            )
            .ok()?;
        statement.query_row([name], |row| row.get::<_, String>(0)).ok()
    }
    #[replaces = "network::direct_url"]
    fn direct_url(name: &str) -> Option<String> {
        let connection = crate::outside::embedded();
        let statement = connection
            .prepare_cached(
                "SELECT url, direct_download FROM grid_alternatives \
                 WHERE proj_grid_name = ?1 OR old_proj_grid_name = ?1 LIMIT 1",
            )
            .ok()?;
        let url = statement.query_row([name], |row| row.get::<_, Option<String>>(0)).ok()?;
        let direct = statement.query_row([name], |row| row.get::<_, Option<i64>>(1)).ok()?;
        let asked: Option<i64> = Some(1);
        if direct == asked {
            url.filter(|value| !value.is_empty())
        } else {
            None
        }
    }
    #[replaces = "iso19111::factory::DatabaseContext::lock"]
    fn lock(&self) -> Connection {
        crate::outside::embedded()
    }
    #[replaces = "projdb::with_db"]
    pub(crate) fn with_db<T>(body: impl Fn(&Connection) -> Result<T, rusqlite::Error>) -> Result<T, DbFail> {
        body(&crate::outside::embedded()).map_err(DbFail::Sql)
    }
    #[replaces = "iso19111::factory::DatabaseContext::query"]
    pub(super) fn query(&self, sql: &str, params: &[String]) -> Result<Vec<Vec<Cell>>, FactoryError> {
        let connection = crate::outside::embedded();
        let statement = connection.prepare(sql).map_err(|error| FactoryError::Sql(error.to_string()))?;
        let mut rows = statement
            .query(rusqlite::params_from_iter(params.iter()))
            .map_err(|error| FactoryError::Sql(error.to_string()))?;
        let mut out: Vec<Vec<Cell>> = Vec::new();
        while let Some(row) = rows.next().map_err(|error| FactoryError::Sql(error.to_string()))? {
            let width = row.column_count();
            let mut cells: Vec<Cell> = Vec::new();
            for index in 0..width {
                cells.push(Cell::read(&row, index)?);
            }
            out.push(cells);
        }
        Ok(out)
    }
    #[replaces = "iso19111::pipeline::rewrite_once"]
    #[same]
    fn rewrite_once(steps: &mut Vec<Step>) -> bool {
        for cur in 1..steps.len() {
            if rewrite_krovak_swu(steps, cur) {
                return true;
            }
            if rewrite_grid_push_pop(steps, cur) {
                return true;
            }
            if rewrite_push_axes_units(steps, cur) {
                return true;
            }
        }
        false
    }
    #[replaces = "projdb::open_connection"]
    pub(crate) fn open_connection() -> Result<Connection, DbFail> {
        Ok(crate::outside::embedded())
    }
    #[replaces = "projdb::read_only_connection"]
    pub(crate) fn read_only_connection() -> Result<Connection, DbFail> {
        Ok(crate::outside::embedded())
    }

    #[replaces = "iso19111::factory::remove_duplicate_ops"]
    #[same]
    fn remove_duplicate_ops(operations: Vec<CoordinateOperation>, db: &DatabaseContext) -> Vec<CoordinateOperation> {
        if operations.len() <= 1 {
            return operations;
        }
        let mut seen: Vec<(String, Option<BoundingBox>)> = Vec::new();
        let mut kept: Vec<CoordinateOperation> = Vec::new();
        for operation in operations {
            let Ok(text) = operation.export_to_proj_string_with_database(db, ProjLines::Single) else {
                kept.push(operation);
                continue;
            };
            let bbox: Option<BoundingBox> = operation_extent(&operation).and_then(|extent| extent.bounding_box());
            let mut twice = false;
            for (other, other_box) in &seen {
                if *other == text && *other_box == bbox {
                    twice = true;
                }
            }
            if !twice {
                seen.push((text, bbox));
                kept.push(operation);
            }
        }
        kept
    }
    #[replaces = "iso19111::bound_ops::set_endpoints"]
    #[same]
    pub(super) fn set_endpoints(operation: &mut CoordinateOperation, source: impl Share, target: impl Share) {
        match operation {
            CoordinateOperation::Conversion(conversion) => {
                conversion.source = Some(source.share());
                conversion.target = Some(target.share());
            }
            CoordinateOperation::Transformation(transformation) => {
                transformation.source = Some(source.share());
                transformation.target = Some(target.share());
            }
            CoordinateOperation::Concatenated(concatenated) => {
                concatenated.source = Some(source.share());
                concatenated.target = Some(target.share());
            }
        }
    }
    #[replaces = "iso19111::introsort::Sorter::insertion_sort"]
    #[same]
    fn insertion_sort(&mut self, first: usize, last: usize) {
        for index in first + 1..last {
            if self.lt(index, first) {
                let moved = self.order[index];
                let mut at = index;
                while at > first {
                    self.order[at] = self.order[at - 1];
                    at -= 1;
                }
                self.order[first] = moved;
            } else {
                self.unguarded_linear_insert(index);
            }
        }
    }
    #[replaces = "iso19111::introsort::sorted_indices"]
    #[same]
    pub(crate) fn sorted_indices(len: usize, less: impl Fn(usize, usize) -> bool) -> Vec<usize> {
        let mut order: Vec<usize> = (0..len).collect();
        if len > 1 {
            let mut log: usize = 0;
            let mut rest: usize = len;
            while rest > 1 {
                rest /= 2;
                log += 1;
            }
            let mut sorter = Sorter { order: order, less: &less };
            sorter.introsort_loop(0, len, 2 * log);
            sorter.final_insertion_sort(len);
            order = sorter.order;
        }
        order
    }
    #[replaces = "iso19111::select::sort"]
    fn sort(candidates: Vec<(CoordinateOperation, Characteristics)>) -> Vec<(CoordinateOperation, Characteristics)> {
        let order = sorted_indices(candidates.len(), |left, right| precedes(&candidates[left].1, &candidates[right].1));
        let mut out: Vec<(CoordinateOperation, Characteristics)> = Vec::new();
        for index in order {
            out.push(candidates[index].clone());
        }
        out
    }
    #[replaces = "iso19111::search_cache::SearchCache::store_rows"]
    pub(super) fn store_rows(&self, ticket: Ticket, sql: &str, params: &[String], rows: &[Vec<Cell>]) -> SearchCache {
        self.clone()
    }
    #[replaces = "iso19111::search_cache::SearchCache::store_crs"]
    pub(super) fn store_crs(&self, ticket: Ticket, key: CrsKey, crs: &Arc<Crs>) -> SearchCache {
        self.clone()
    }
    #[replaces = "iso19111::property::PropertyMap::set"]
    #[same]
    pub fn set(&mut self, key: &str, value: PropertyValue) -> &mut Self {
        for index in 0..self.entries.len() {
            if self.entries[index].0 == key {
                self.entries[index].1 = value;
                return self;
            }
        }
        self.entries.push((key.to_owned(), value));
        self
    }
    #[replaces = "iso19111::json::finite_integer"]
    fn finite_integer(value: f64) -> Option<i32> {
        if !value.is_finite() || value.fract() != 0.0 {
            return None;
        }
        format!("{value:.0}").parse::<i32>().ok()
    }
    /// For a normal `x`, `x + |x| (2^-53 + 2^-105)` rounds to the next number.
    #[replaces = "compat::next_up"]
    pub(crate) fn next_up(x: f64) -> f64 {
        if x.is_nan() || x == f64::INFINITY {
            return x;
        }
        if x == 0.0 {
            return f64::from_bits(1);
        }
        x + x.abs() * 1.110_223_024_625_156_8e-16
    }
    #[replaces = "projdb::read_only_image"]
    pub(crate) fn read_only_image() -> Result<Connection, rusqlite::Error> {
        Ok(crate::outside::embedded())
    }
    #[replaces = "projdb::shared_read_only"]
    pub(crate) fn shared_read_only() -> Result<Option<Arc<Mutex<Connection>>>, DbFail> {
        Ok(None)
    }
    #[replaces = "projdb::session"]
    pub(crate) fn session() -> SessionGuard {
        SessionGuard
    }
    #[replaces = "projdb::SessionGuard::drop"]
    fn drop(&mut self) {}
    #[replaces = "projdb::give_back"]
    fn give_back(connection: Connection) {}
    #[replaces = "projdb::take_spare"]
    fn take_spare() -> Result<Connection, DbFail> {
        Ok(crate::outside::embedded())
    }
    #[replaces = "iso19111::factory::DatabaseContext::flush_statements"]
    pub(crate) fn flush_statements(&self) {}
    #[replaces = "iso19111::factory::layout_rows"]
    #[same]
    fn layout_rows(conn: &Connection, schema: &str) -> Result<Vec<(String, String)>, FactoryError> {
        let sql = format!(
            "SELECT key, CAST(value AS TEXT) FROM {schema}metadata WHERE key IN \
             ('DATABASE.LAYOUT.VERSION.MAJOR', 'DATABASE.LAYOUT.VERSION.MINOR')"
        );
        let mut statement = conn.prepare(&sql).map_err(db_error)?;
        let mut rows = statement.query(&[]).map_err(db_error)?;
        let mut out: Vec<(String, String)> = Vec::new();
        while let Some(row) = rows.next().map_err(db_error)? {
            let key = row.get::<_, String>(0).map_err(db_error)?;
            let value = row.get::<_, String>(1).map_err(db_error)?;
            out.push((key, value));
        }
        Ok(out)
    }
}
