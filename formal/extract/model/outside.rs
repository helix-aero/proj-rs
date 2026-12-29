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
    fn chop_single_strip(image: ImageTiles) -> Result<ImageTiles, ()> {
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
        let strips = (image.size.1 as u64).div_ceil(rows);
        let mut places: Vec<(u64, u64)> = Vec::new();
        let mut left = count;
        let mut at = offset;
        for _ in 0..strips {
            let bytes = strip_bytes.min(left);
            places.push((if bytes == 0 { 0 } else { at }, bytes));
            at += bytes;
            left -= bytes;
        }
        let mut out = image;
        out.places = places;
        out.tile = (out.tile.0, rows as u32);
        Ok(out)
    }
    #[replaces = "projections::gridshift::tiles::take_missing"]
    fn take_missing() -> Vec<(Arc<LazyIfd>, usize)> {
        Vec::new()
    }
    #[replaces = "projections::gridshift::geotiff::load_images"]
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

    #[replaces = "iso19111::factory::remove_duplicate_ops"]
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
    pub(super) fn store_rows(&self, ticket: Ticket, sql: &str, params: &[String], rows: &[Vec<Cell>]) {}
    #[replaces = "iso19111::search_cache::SearchCache::store_crs"]
    pub(super) fn store_crs(&self, ticket: Ticket, key: CrsKey, crs: &Arc<Crs>) {}
    #[replaces = "iso19111::property::PropertyMap::set"]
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
    pub(crate) fn read_only_image() -> Result<Connection, DbFail> {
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
