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
    Other(String),
}

impl SqlError {
    pub fn to_string(&self) -> String {
        match self {
            Self::QueryReturnedNoRows => "Query returned no rows".to_owned(),
            Self::InvalidQuery => "Query is not read-only".to_owned(),
            Self::InvalidColumnType(index, name, _) => format!("Invalid column type at index: {index}, name: {name}"),
            Self::ToSqlConversionFailure(_) => "conversion".to_owned(),
            Self::Other(text) => text.clone(),
        }
    }
}

pub struct NulError;
pub struct Utf8Error;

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

impl Connection {
    pub fn prepare(&self, sql: &str) -> Result<Statement, SqlError> {
        Ok(Statement { base: self.clone(), sql: sql.to_owned() })
    }
    pub fn prepare_cached(&self, sql: &str) -> Result<Statement, SqlError> {
        self.prepare(sql)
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
    pub fn read_to_end(&mut self, out: &mut Vec<u8>) -> Result<usize, IoError> {
        let from = (self.at as usize).min(self.bytes.len());
        let rest: Vec<u8> = self.bytes[from..].to_vec();
        self.at = self.bytes.len() as u64;
        out.extend(rest);
        Ok(self.bytes.len() - from)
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
pub fn read_to_string(path: &str) -> Result<String, IoError> {
    let bytes = read(path)?;
    match std::str::from_utf8(&bytes) {
        Ok(text) => Ok(text.to_owned()),
        Err(_) => Err(IoError::new(ErrorKind::InvalidData, "stream did not contain valid UTF-8")),
    }
}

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

/// Functions of the crate that hold a lock, a flag of the thread or a handle: what they compute.
mod replaced {
    #[replaces = "projections::gridshift::tiles::with_tiles"]
    pub(super) fn with_tiles<T>(body: impl Fn() -> Result<T, TransformError>) -> Result<T, TransformError> {
        body()
    }
    #[replaces = "projections::gridshift::tiles::with_tiles_watch"]
    pub(super) fn with_tiles_watch<T>(body: impl Fn() -> Result<T, TransformError>) -> (Result<T, TransformError>, bool) {
        (body(), false)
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
        None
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
}
