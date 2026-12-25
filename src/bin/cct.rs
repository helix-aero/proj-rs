//! `cct`: transform coordinates with one PROJ operation.
//!
//! Angular input is degrees and becomes radians before the operation. A degree
//! output (`+xy_out=deg`) is already degrees, so it is not converted again.
//! `-d` sets the decimals of x, y, and z. Time stays at 4 decimals. A missing
//! height or time is infinity. `-o` writes those same lines to a file.

#![allow(
    clippy::print_stdout,
    clippy::print_stderr,
    reason = "cct writes coordinates to stdout and usage to stderr"
)]

use std::fs::File;
use std::io::{self, BufRead, BufReader, BufWriter, Write};
use std::process::ExitCode;

use proj_rs::{
    errno, AlternativeGridNames, AuthorityFactory, CoordinateOperation, DatabaseContext, Error,
    Operation, ParameterValue, Transformation, WktObject, WktParser, Xyzt,
};

const RELEASE: &str = "Rel. 9.9.1, December 15th, 2026";

const DEFAULT_ANGLE_DECIMALS: usize = 10;
const DEFAULT_DISTANCE_DECIMALS: usize = 4;

pub(crate) fn main() -> ExitCode {
    run_with(std::env::args().collect())
}

/// Runs the command with `argv` as the process arguments, the program name first.
pub(crate) fn run_with(argv: Vec<String>) -> ExitCode {
    let args: Vec<String> = argv.into_iter().skip(1).collect();
    let options = match Options::parse(&args) {
        Ok(options) => options,
        Err(message) => {
            eprintln!("cct: {message}");
            eprintln!("{}", usage());
            return ExitCode::from(1);
        }
    };
    if options.help {
        println!("{}", usage());
        return ExitCode::SUCCESS;
    }
    if options.version {
        println!("cct: {RELEASE}");
        return ExitCode::SUCCESS;
    }
    let operation = match resolve_operation(&options.definition) {
        Ok(operation) => operation,
        Err(error) => {
            eprintln!("cct: {error}");
            return ExitCode::from(1);
        }
    };
    if options.inverse && !operation.has_inverse() {
        eprintln!("Inverse operation not available");
        return ExitCode::from(1);
    }
    let mut progress = Progress {
        skip_lines: options.skip_lines,
        file: "<stdin>".to_owned(),
    };
    let run = |path: Option<&str>, reader: &mut dyn BufRead, output: &mut dyn Write| {
        if let Some(path) = path {
            path.clone_into(&mut progress.file);
        }
        transcribe(&options, &operation, &mut progress, reader, output)
    };
    match options.output.as_deref() {
        Some(path) => match File::create(path) {
            Ok(file) => {
                let mut output = BufWriter::new(file);
                drive(&options, &mut output, run)
            }
            Err(_) => {
                eprintln!("cct: Cannot open '{path}' for output");
                ExitCode::from(1)
            }
        },
        None => {
            let stdout = io::stdout();
            let mut output = stdout.lock();
            drive(&options, &mut output, run)
        }
    }
}

fn drive(
    options: &Options,
    output: &mut dyn Write,
    mut run: impl FnMut(Option<&str>, &mut dyn BufRead, &mut dyn Write) -> ExitCode,
) -> ExitCode {
    if options.files.is_empty() {
        return run(None, &mut io::stdin().lock(), output);
    }
    for path in &options.files {
        let file = match File::open(path) {
            Ok(file) => file,
            Err(_) => {
                eprintln!("Cannot open file {path}");
                return ExitCode::from(1);
            }
        };
        let mut reader = BufReader::new(file);
        let code = run(Some(path), &mut reader, output);
        if code != ExitCode::SUCCESS {
            return code;
        }
    }
    ExitCode::SUCCESS
}

struct Options {
    help: bool,
    version: bool,
    inverse: bool,
    /// `None` keeps PROJ's split default: 10 decimals for angles, 4 for distances.
    decimals: Option<usize>,
    z: Option<f64>,
    t: Option<f64>,
    /// The columns of x, y, z and t, from 1. A column of 0 is the start of the line.
    columns: [usize; 4],
    /// The column where the comment that is copied to the output begins.
    comment: usize,
    skip_lines: i64,
    output: Option<String>,
    definition: String,
    files: Vec<String>,
}

impl Options {
    fn parse(args: &[String]) -> Result<Self, String> {
        let mut help = false;
        let mut version = false;
        let mut inverse = false;
        let mut decimals = None;
        let mut z = None;
        let mut t = None;
        let mut columns = None;
        let mut skip_lines = 0;
        let mut output = None;
        let mut parts = Vec::new();
        let mut files = Vec::new();
        let mut index = 0;
        while index < args.len() {
            let arg = args[index].as_str();
            if let Some((key, attached)) = option_of(arg)? {
                let mut value = || {
                    if let Some(text) = attached {
                        return Ok(text.to_owned());
                    }
                    index += 1;
                    args.get(index)
                        .cloned()
                        .ok_or_else(|| format!("missing -{key} value"))
                };
                match key {
                    'd' => {
                        let text = value()?;
                        decimals = Some(
                            text.parse()
                                .map_err(|_| format!("-d {text} is not a decimal count"))?,
                        );
                    }
                    'z' => z = Some(number_option('z', &value()?)?),
                    't' => t = Some(number_option('t', &value()?)?),
                    'c' => columns = Some(value()?),
                    's' => {
                        let text = value()?;
                        skip_lines = text
                            .parse()
                            .map_err(|_| format!("-s {text} is not a line count"))?;
                    }
                    'o' => output = Some(value()?),
                    _ => {
                        for flag in arg.trim_start_matches('-').chars() {
                            match (key, flag) {
                                ('V', _) => version = true,
                                ('h', _) | ('f', 'h') => help = true,
                                ('I', _) | ('f', 'I') => inverse = true,
                                _ => {}
                            }
                        }
                    }
                }
                index += 1;
                continue;
            }
            match arg {
                other if parts.is_empty() || other.starts_with('+') => parts.push(other.to_owned()),
                other => files.push(other.to_owned()),
            }
            index += 1;
        }
        if !help && !version && parts.is_empty() {
            return Err("missing +proj definition".to_owned());
        }
        let wanted = 4 - usize::from(z.is_some()) - usize::from(t.is_some());
        let (columns, comment) = match columns {
            None => ([1, 2, 3, 4], wanted + 1),
            Some(text) => {
                let given: Vec<usize> = text
                    .split(',')
                    .map_while(|column| column.trim().parse().ok())
                    .collect();
                if given.len() != wanted {
                    return Err(format!("Too few input columns given: '{text}'"));
                }
                let mut columns = [0; 4];
                for (slot, column) in columns.iter_mut().zip(given) {
                    *slot = column;
                }
                (columns, columns.iter().max().map_or(1, |last| last + 1))
            }
        };
        Ok(Self {
            help,
            version,
            inverse,
            decimals,
            z,
            t,
            columns,
            comment,
            skip_lines,
            output,
            definition: parts.join(" "),
            files,
        })
    }
}

/// The key of an option and the value stuck to it (`-z0`, `--height=0`). `f` stands for a run of flags
/// (`-Iv`), `V` for `--version`. `None` for an operand.
fn option_of(arg: &str) -> Result<Option<(char, Option<&str>)>, String> {
    let unknown = || Err(format!("unknown option {arg}"));
    if let Some(long) = arg.strip_prefix("--") {
        let (name, value) = match long.split_once('=') {
            Some((name, value)) => (name, Some(value)),
            None => (long, None),
        };
        let key = match name {
            "output" => 'o',
            "columns" => 'c',
            "decimals" => 'd',
            "height" => 'z',
            "time" => 't',
            "skip-lines" => 's',
            "verbose" => 'v',
            "inverse" => 'I',
            "help" => 'h',
            "version" => 'V',
            _ => return unknown(),
        };
        return Ok(Some((key, value)));
    }
    let Some(short) = arg.strip_prefix('-').filter(|short| !short.is_empty()) else {
        return Ok(None);
    };
    if short.chars().all(|flag| matches!(flag, 'h' | 'v' | 'I')) {
        return Ok(Some(('f', None)));
    }
    let key = short.chars().next().unwrap_or('-');
    if !matches!(key, 'c' | 'd' | 'o' | 'z' | 't' | 's') {
        return unknown();
    }
    let value = &short[1..];
    Ok(Some((key, (!value.is_empty()).then_some(value))))
}

fn number_option(key: char, text: &str) -> Result<f64, String> {
    leading_number(text).ok_or_else(|| format!("-{key} {text} is not a number"))
}

/// The lines left to skip, and the place in the input for the messages.
struct Progress {
    skip_lines: i64,
    file: String,
}

fn transcribe(
    options: &Options,
    operation: &Operation,
    progress: &mut Progress,
    input: &mut dyn BufRead,
    mut output: impl Write,
) -> ExitCode {
    let decimals_angles = options.decimals.unwrap_or(DEFAULT_ANGLE_DECIMALS);
    let decimals_distances = options.decimals.unwrap_or(DEFAULT_DISTANCE_DECIMALS);
    // `%14` / `%12` when the output is radians or degrees; `%13` for metres.
    let columns =
        if operation.angular_output(options.inverse) || operation.degree_output(options.inverse) {
            Columns::Angle
        } else {
            Columns::Distance
        };
    let mut buffer = Vec::new();
    let mut record = 0_usize;
    loop {
        buffer.clear();
        match input.read_until(b'\n', &mut buffer) {
            Ok(0) => break,
            Ok(_) => {}
            Err(_) => {
                eprintln!("cct: could not read input");
                return ExitCode::from(1);
            }
        }
        let text = String::from_utf8_lossy(&buffer);
        let line = match text.strip_prefix('\u{feff}') {
            Some(rest) if record == 0 => rest,
            _ => &text,
        };
        let index = record;
        record += 1;
        if progress.skip_lines > 0 {
            progress.skip_lines -= 1;
            continue;
        }
        let bare = line.strip_suffix('\n').unwrap_or(line);
        let first = column(bare, 1);
        if first.is_empty() || first.starts_with('#') {
            if emit(&mut output, bare).is_err() {
                return ExitCode::from(1);
            }
            continue;
        }
        let Some(mut coord) = parse_coord(bare, options) else {
            eprintln!(
                "cct: Could not parse file '{}' line {record}",
                progress.file
            );
            let text = format!("# Record {index} UNREADABLE: {bare}\n");
            if emit(&mut output, &text).is_err() {
                return ExitCode::from(1);
            }
            continue;
        };
        if operation.angular_input(options.inverse) {
            coord.x = coord.x.to_radians();
            coord.y = coord.y.to_radians();
        }
        let transformed = if [coord.x, coord.y, coord.z, coord.t]
            .iter()
            .any(|value| value.is_nan())
        {
            // `proj_trans` gives back a point that is NaN everywhere.
            Ok(Xyzt {
                x: f64::NAN,
                y: f64::NAN,
                z: f64::NAN,
                t: f64::NAN,
            })
        } else if options.inverse {
            operation.inverse(coord)
        } else {
            operation.forward(coord)
        };
        let mut got = match transformed {
            Ok(got) if got.x != f64::INFINITY => got,
            other => {
                let code = other.err().map_or(errno::PROJ_ERR_COORD_TRANSFM, |error| {
                    Error::from(error).code()
                });
                let why = errno::error_string(code).unwrap_or_default();
                let text = format!("# Record {index} TRANSFORMATION ERROR: {bare}\n ({why})");
                if emit(&mut output, &text).is_err() {
                    return ExitCode::from(1);
                }
                continue;
            }
        };
        if operation.angular_output(options.inverse) {
            got.x = got.x.to_degrees();
            got.y = got.y.to_degrees();
        }
        let comment = column(bare, options.comment);
        let mut text = format_point(got, columns, decimals_angles, decimals_distances);
        if !comment.is_empty() {
            text.push(' ');
            text.push_str(comment);
        }
        if emit(&mut output, &text).is_err() {
            return ExitCode::from(1);
        }
    }
    if output.flush().is_err() {
        eprintln!("cct: write error");
        return ExitCode::from(1);
    }
    ExitCode::SUCCESS
}

fn emit(output: &mut impl Write, line: &str) -> io::Result<()> {
    writeln!(output, "{line}").inspect_err(|_| eprintln!("cct: write error"))
}

/// `line` from its `number`-th field on; the whole line for 0.
fn column(line: &str, number: usize) -> &str {
    let mut rest = line;
    for passed in 0..number {
        rest = rest.trim_start();
        if passed + 1 < number {
            rest = rest.trim_start_matches(|letter: char| !letter.is_whitespace());
        }
    }
    rest
}

/// The number a text begins with, as `proj_strtod` reads it: digits may be grouped with `_`.
fn leading_number(text: &str) -> Option<f64> {
    let text = text.trim_start();
    if text
        .get(..3)
        .is_some_and(|word| word.eq_ignore_ascii_case("nan"))
    {
        return Some(f64::NAN);
    }
    let mut number = String::new();
    let mut end = 0;
    let mut digits = false;
    let mut point = false;
    let mut exponent = false;
    for letter in text.chars() {
        match letter {
            '0'..='9' => digits = true,
            '+' | '-' if number.is_empty() || number.ends_with(['e', 'E']) => {}
            '.' if !point && !exponent => point = true,
            'e' | 'E' if digits && !exponent => exponent = true,
            '_' if digits => continue,
            _ => break,
        }
        number.push(letter);
        if letter.is_ascii_digit() || (letter == '.' && digits) {
            end = number.len();
        }
    }
    number.truncate(end);
    number.parse().ok()
}

/// A field that is missing or not a number is `HUGE_VAL`. `None` when x is one, or when a number is
/// too large to be read.
fn parse_coord(line: &str, options: &Options) -> Option<Xyzt> {
    let read = |index: usize| -> Option<f64> {
        match leading_number(column(line, options.columns[index])) {
            Some(value) if value.is_infinite() => None,
            Some(value) => Some(value),
            None => Some(f64::INFINITY),
        }
    };
    let coord = Xyzt {
        x: read(0)?,
        y: read(1)?,
        z: options.z.map_or_else(|| read(2), Some)?,
        t: options.t.map_or_else(|| read(3), Some)?,
    };
    (coord.x != f64::INFINITY).then_some(coord)
}

/// Angle columns are wider than distance columns. Not a `bool`: the call site
/// must name which layout it wants.
#[derive(Clone, Copy)]
enum Columns {
    Angle,
    Distance,
}

/// `cct.cpp` prints `%14.*f  %14.*f  %12.*f  %12.4f` for angles and
/// `%13.*f  %13.*f  %12.*f  %12.4f` for distances. Time is always 4 decimals.
fn format_point(
    point: Xyzt,
    columns: Columns,
    decimals_angles: usize,
    decimals_distances: usize,
) -> String {
    let (xy_width, xy_prec) = match columns {
        Columns::Angle => (14, decimals_angles),
        Columns::Distance => (13, decimals_distances),
    };
    let z_prec = decimals_distances;
    let z_width = 12;
    let t_width = 12;
    let t_prec = 4;
    let Xyzt { x, y, z, t } = point;
    // C prints `nan`.
    format!(
        "{x:>xy_width$.xy_prec$}  {y:>xy_width$.xy_prec$}  {z:>z_width$.z_prec$}  {t:>t_width$.t_prec$}"
    )
    .replace("NaN", "nan")
}

fn resolve_operation(definition: &str) -> Result<Operation, String> {
    let text = if let Some(path) = definition.strip_prefix('@') {
        std::fs::read_to_string(path).map_err(|_| format!("cannot open {path}"))?
    } else {
        definition.to_owned()
    };
    let trimmed = text.trim();
    if trimmed.contains("proj=") || trimmed.contains("init=") {
        return Operation::create(trimmed).map_err(|error| error.to_string());
    }
    if looks_like_crs(trimmed) {
        return Err("Input object is not a coordinate operation, but a CRS.".to_owned());
    }
    if trimmed.starts_with("COORDINATEOPERATION")
        || trimmed.starts_with("CONVERSION")
        || trimmed.starts_with("CONCATENATEDOPERATION")
    {
        let mut parser = WktParser::new();
        let object = parser
            .create_from_wkt(trimmed)
            .map_err(|error| error.to_string())?;
        return operation_from_wkt(object);
    }
    if let Some((auth, code)) = authority_code(trimmed) {
        return operation_from_database(&auth, &code);
    }
    operation_from_name(trimmed)
}

fn looks_like_crs(text: &str) -> bool {
    let head = text.trim_start();
    head.starts_with("GEOGCRS")
        || head.starts_with("GEODCRS")
        || head.starts_with("PROJCRS")
        || head.starts_with("VERTCRS")
        || head.starts_with("COMPOUNDCRS")
        || head.starts_with("BOUNDCRS")
        || head.starts_with("GEOCCS")
        || head.starts_with("GEOGCS")
        || head.starts_with("PROJCS")
}

fn authority_code(text: &str) -> Option<(String, String)> {
    let (auth, code) = text.split_once(':')?;
    if auth.is_empty()
        || !auth
            .chars()
            .all(|ch| ch.is_ascii_alphanumeric() || ch == '_')
        || code.is_empty()
        || !code.chars().all(|ch| ch.is_ascii_digit())
    {
        return None;
    }
    Some((auth.to_owned(), code.to_owned()))
}

fn operation_from_database(auth: &str, code: &str) -> Result<Operation, String> {
    let db = DatabaseContext::create().map_err(|error| error.to_string())?;
    let factory = AuthorityFactory::create(&db, auth);
    let operation = factory
        .create_coordinate_operation(code, AlternativeGridNames::Official)
        .map_err(|error| error.to_string())?;
    let definition = coordinate_operation_proj(&operation)?;
    Operation::create(&definition).map_err(|error| error.to_string())
}

fn operation_from_name(name: &str) -> Result<Operation, String> {
    let connection = proj_rs::embedded_proj_db()?;
    let code: i64 = connection
        .query_row(
            "SELECT code FROM coordinate_operation_view \
             WHERE name = ?1 AND auth_name = 'EPSG' \
             ORDER BY code LIMIT 1",
            rusqlite::params![name],
            |row| row.get(0),
        )
        .map_err(|_| format!("unknown operation `{name}`"))?;
    operation_from_database("EPSG", &code.to_string())
}

fn operation_from_wkt(object: WktObject) -> Result<Operation, String> {
    match object {
        WktObject::Conversion(conversion) => conversion
            .export_to_proj_string()
            .map_err(|error| error.to_string())
            .and_then(|definition| {
                Operation::create(&definition).map_err(|error| error.to_string())
            }),
        WktObject::Transformation(transformation) => {
            let definition = transformation_proj(&transformation)?;
            Operation::create(&definition).map_err(|error| error.to_string())
        }
        WktObject::Crs(_) => {
            Err("Input object is not a coordinate operation, but a CRS.".to_owned())
        }
        _ => Err("Input object is not a coordinate operation.".to_owned()),
    }
}

fn coordinate_operation_proj(operation: &CoordinateOperation) -> Result<String, String> {
    match operation {
        CoordinateOperation::Conversion(conversion) => conversion
            .export_to_proj_string()
            .map_err(|error| error.to_string()),
        CoordinateOperation::Transformation(transformation) => transformation_proj(transformation),
        CoordinateOperation::Concatenated(_) => {
            Err("concatenated operation is not a single helmert".to_owned())
        }
    }
}

fn transformation_proj(transformation: &Transformation) -> Result<String, String> {
    let method = transformation.method().code();
    let convention = match method {
        "1032" | "9607" | "1038" | "1056" | "1057" | "1066" => "coordinate_frame",
        "1033" | "9606" | "1037" | "1053" | "1054" | "1065" => "position_vector",
        _ => "",
    };
    let mut parts = vec!["+proj=helmert".to_owned()];
    push_len(
        &mut parts,
        "x",
        measure(transformation, "8605", "X-axis translation"),
    );
    push_len(
        &mut parts,
        "y",
        measure(transformation, "8606", "Y-axis translation"),
    );
    push_len(
        &mut parts,
        "z",
        measure(transformation, "8607", "Z-axis translation"),
    );
    push_arcsec(
        &mut parts,
        "rx",
        measure(transformation, "8608", "X-axis rotation"),
    );
    push_arcsec(
        &mut parts,
        "ry",
        measure(transformation, "8609", "Y-axis rotation"),
    );
    push_arcsec(
        &mut parts,
        "rz",
        measure(transformation, "8610", "Z-axis rotation"),
    );
    push_ppm(
        &mut parts,
        "s",
        measure(transformation, "8611", "Scale difference"),
    );
    let rates = measure(
        transformation,
        "1040",
        "Rate of change of X-axis translation",
    )
    .is_some()
        || measure(transformation, "1043", "Rate of change of X-axis rotation").is_some()
        || measure(transformation, "1047", "Parameter reference epoch").is_some();
    if rates {
        push_len(
            &mut parts,
            "dx",
            measure(
                transformation,
                "1040",
                "Rate of change of X-axis translation",
            ),
        );
        push_len(
            &mut parts,
            "dy",
            measure(
                transformation,
                "1041",
                "Rate of change of Y-axis translation",
            ),
        );
        push_len(
            &mut parts,
            "dz",
            measure(
                transformation,
                "1042",
                "Rate of change of Z-axis translation",
            ),
        );
        push_arcsec(
            &mut parts,
            "drx",
            measure(transformation, "1043", "Rate of change of X-axis rotation"),
        );
        push_arcsec(
            &mut parts,
            "dry",
            measure(transformation, "1044", "Rate of change of Y-axis rotation"),
        );
        push_arcsec(
            &mut parts,
            "drz",
            measure(transformation, "1045", "Rate of change of Z-axis rotation"),
        );
        push_ppm(
            &mut parts,
            "ds",
            measure(transformation, "1046", "Rate of change of Scale difference"),
        );
        if let Some(epoch) = raw_measure(transformation, "1047", "Parameter reference epoch") {
            parts.push(format!("+t_epoch={}", trim_num(epoch)));
        }
    }
    if !convention.is_empty() {
        parts.push(format!("+convention={convention}"));
    }
    Ok(parts.join(" "))
}

fn measure(transformation: &Transformation, code: &str, name: &str) -> Option<f64> {
    param_pair(transformation, code, name).map(|(_, si, unit)| yearly(si, &unit))
}

fn yearly(si: f64, unit: &str) -> f64 {
    // Database factors for "per year" quantities are per SI second.
    if unit.to_ascii_lowercase().contains("per year") {
        si * 31_556_925.445
    } else {
        si
    }
}

fn raw_measure(transformation: &Transformation, code: &str, name: &str) -> Option<f64> {
    param_pair(transformation, code, name).map(|(raw, _, _)| raw)
}

fn param_pair(
    transformation: &Transformation,
    code: &str,
    name: &str,
) -> Option<(f64, f64, String)> {
    transformation.parameters().iter().find_map(|parameter| {
        let code_match = !code.is_empty() && parameter.code() == code;
        let name_match = parameter.name().eq_ignore_ascii_case(name);
        if !code_match && !name_match {
            return None;
        }
        match parameter.value() {
            ParameterValue::Measure(measure) => Some((
                measure.value(),
                measure.si_value(),
                measure.unit().name().to_owned(),
            )),
            _ => None,
        }
    })
}

fn push_len(parts: &mut Vec<String>, key: &str, metres: Option<f64>) {
    if let Some(value) = metres.filter(|value| *value != 0.0) {
        parts.push(format!("+{key}={}", trim_num(value)));
    }
}

fn push_arcsec(parts: &mut Vec<String>, key: &str, radians: Option<f64>) {
    if let Some(value) = radians.filter(|value| *value != 0.0) {
        let arcsec = value.to_degrees() * 3_600.0;
        parts.push(format!("+{key}={}", trim_num(arcsec)));
    }
}

fn push_ppm(parts: &mut Vec<String>, key: &str, si: Option<f64>) {
    if let Some(value) = si.filter(|value| *value != 0.0) {
        let ppm = value / 1e-6;
        parts.push(format!("+{key}={}", trim_num(ppm)));
    }
}

fn trim_num(value: f64) -> String {
    let mut text = format!("{value:.12}");
    if let Some(dot) = text.find('.') {
        while text.ends_with('0') && text.len() > dot + 2 {
            text.pop();
        }
    }
    text
}

fn usage() -> &'static str {
    "Usage: cct [-options]... [+operator_specs]... infile...\n\
     Angular axes are degrees. One x y [z] [t] point per line.\n\
     -o writes the coordinate lines to a file instead of stdout."
}
