use vstd::prelude::*;

verus! {

global size_of usize == 8;

spec fn inner(byte: u8) -> bool {
    0x80 <= byte < 0xC0
}

spec fn boundary(bytes: Seq<u8>, at: int) -> bool {
    0 <= at <= bytes.len() && (at == bytes.len() || !inner(bytes[at]))
}

spec fn utf8(bytes: Seq<u8>) -> bool {
    &&& bytes.len() > 0 ==> !inner(bytes[0])
    &&& forall|i: int| 0 <= i < bytes.len() && #[trigger] bytes[i] < 0x80 ==> boundary(bytes, i + 1)
    &&& forall|i: int| 0 <= i < bytes.len() && #[trigger] bytes[i] == 0xC2 ==> boundary(bytes, i + 2)
}

uninterp spec fn bytes_of(text: &str) -> Seq<u8>;

#[verifier::external_body]
fn as_bytes(text: &str) -> (bytes: &[u8])
    ensures
        bytes@ == bytes_of(text),
        bytes@.len() <= isize::MAX,
        utf8(bytes@),
{
    text.as_bytes()
}

#[verifier::external_body]
fn cut(text: &str, from: usize, to: usize) -> (part: &str)
    requires
        from <= to,
        boundary(bytes_of(text), from as int),
        boundary(bytes_of(text), to as int),
    ensures
        bytes_of(part) == bytes_of(text).subrange(from as int, to as int),
{
    &text[from..to]
}

fn rest_of(text: &str, from: usize) -> (part: &str)
    requires
        boundary(bytes_of(text), from as int),
    ensures
        bytes_of(part) == bytes_of(text).subrange(from as int, bytes_of(text).len() as int),
{
    let length = as_bytes(text).len();
    cut(text, from, length)
}

#[verifier::external_body]
fn minus_one() -> f64 {
    -1.0
}

#[verifier::external_body]
fn starts(text: &str, byte: u8) -> (found: bool)
    requires
        byte < 0x80,
    ensures
        utf8(bytes_of(text)),
        found ==> bytes_of(text).len() > 0 && bytes_of(text)[0] == byte,
{
    text.as_bytes().first() == Some(&byte)
}

#[verifier::external_body]
fn trim_start(text: &str) -> &str {
    text.trim_start()
}

#[verifier::external_body]
fn take_number(text: &str) -> Option<(f64, &str)> {
    unimplemented!()
}

#[verifier::external_body]
fn hemisphere(text: &str) -> Option<f64> {
    unimplemented!()
}

#[verifier::external_body]
fn hemisphere_only(signed: f64, rest: &str) -> Option<f64> {
    unimplemented!()
}

#[verifier::external_body]
fn negative(value: f64) -> bool {
    value.is_sign_negative()
}

#[verifier::external_body]
fn positive(value: f64) -> f64 {
    value.abs()
}

// verus-mirror:start engine_assemble_dms
// prod: fn assemble_dms(text: &str) -> Option<f64> {
// verus-begin
fn assemble_dms(text: &str) -> (result: Option<f64>)
{
// verus-end
    // prod: let (signed, rest) = take_number(text.trim())?;
    let (signed, rest) = take_number(text)?; // verus
    // prod: let sign = if signed.is_sign_negative() { -1.0 } else { 1.0 };
    let sign = if negative(signed) { minus_one() } else { 1.0 }; // verus
    // prod: let mut degrees = signed.abs();
    let mut degrees = positive(signed); // verus
    // prod: let rest = rest.trim_start();
    let rest = trim_start(rest); // verus
    // prod: if rest.is_empty() {
    if as_bytes(rest).len() == 0 { // verus
        return Some(signed);
    }
    // prod: let bytes = rest.as_bytes();
    let bytes = as_bytes(rest); // verus
    if bytes[0] != b'd' && bytes[0] != b'D' {
        return hemisphere_only(signed, rest);
    }
    // prod: let mut cursor = rest[1..].trim_start();
    let mut cursor = trim_start(rest_of(rest, 1)); // verus
    if let Some((minutes, next)) = take_number(cursor) {
        // prod: degrees += minutes.abs() / 60.0;
        degrees += positive(minutes) / 60.0; // verus
        // prod: cursor = next.trim_start();
        cursor = trim_start(next); // verus
        // prod: if cursor.starts_with('\'') || cursor.starts_with('m') || cursor.starts_with('M') {
        if starts(cursor, b'\'') || starts(cursor, b'm') || starts(cursor, b'M') { // verus
            // prod: cursor = cursor[1..].trim_start();
            cursor = trim_start(rest_of(cursor, 1)); // verus
        }
        if let Some((seconds, next)) = take_number(cursor) {
            // prod: degrees += seconds.abs() / 3600.0;
            // prod: cursor = next.trim_start();
            degrees += positive(seconds) / 3600.0; cursor = trim_start(next); // verus
            // A lone `S` is south, not the seconds marker. `45.6S` is the gie case.
            // prod: if cursor.starts_with('"')
            // prod: || ((cursor.starts_with('s') || cursor.starts_with('S'))
            // prod: && hemisphere(cursor).is_none())
            if starts(cursor, b'"') || ((starts(cursor, b's') || starts(cursor, b'S')) && hemisphere(cursor).is_none()) // verus
            {
                // prod: cursor = cursor[1..].trim_start();
                cursor = trim_start(rest_of(cursor, 1)); // verus
            }
        }
    }
    if let Some(hemi) = hemisphere(cursor) {
        // prod: return Some(degrees.abs() * hemi);
        return Some(positive(degrees) * hemi); // verus
    }
    // prod: if !cursor.is_empty() {
    if as_bytes(cursor).len() > 0 { // verus
        return None;
    }
    Some(degrees * sign)
}
// verus-mirror:end engine_assemble_dms

fn byte_is(bytes: &[u8], at: usize, byte: u8) -> (found: bool)
    ensures
        found ==> at < bytes@.len() && bytes@[at as int] == byte,
{
    at < bytes.len() && bytes[at] == byte
}

#[verifier::external_body]
fn field_size(text: &str) -> Option<usize> {
    unimplemented!()
}

#[verifier::external_body]
fn digits_of(conversion: u8, upper: bool, plus: bool, value: f64, precision: usize) -> Option<String> {
    unimplemented!()
}

uninterp spec fn held(text: &String) -> &str;

#[verifier::external_body]
fn view(text: &String) -> (view: &str)
    ensures
        view == held(text),
{
    text.as_str()
}

#[verifier::external_body]
fn finite(value: f64) -> bool {
    value.is_finite()
}

#[verifier::external_body]
fn sign_and_digits(body: &str) -> (signed: bool)
    ensures
        utf8(bytes_of(body)),
        signed ==> bytes_of(body).len() > 0 && bytes_of(body)[0] < 0x80,
{
    body.starts_with(['-', '+'])
}

#[verifier::external_body]
fn padded(sign: &str, zeros: bool, fill: usize, digits: &str) -> String {
    unimplemented!()
}

// verus-mirror:start dms_format_number
// prod: pub(crate) fn format_number(spec: &str, value: f64) -> Option<String> {
// verus-begin
fn format_number(spec: &str, value: f64) -> (result: Option<String>)
{
// verus-end
    // prod: let bytes = spec.as_bytes();
    let bytes = as_bytes(spec); // verus
    // prod: if bytes.first() != Some(&b'%') {
    if !byte_is(bytes, 0, b'%') { // verus
        return None;
    }
    let mut i = 1;
    // prod: let plus = bytes.get(i) == Some(&b'+');
    let plus = byte_is(bytes, i, b'+'); // verus
    if plus {
        i += 1;
    }
    let width_start = i;
    // prod: while bytes.get(i).is_some_and(u8::is_ascii_digit) {
    while i < bytes.len() && bytes[i].is_ascii_digit() // verus
        // verus-begin
        invariant
            bytes@ == bytes_of(spec),
            bytes@.len() <= isize::MAX,
            width_start <= i <= bytes@.len(),
            utf8(bytes@),
            boundary(bytes@, i as int),
        decreases bytes@.len() - i,
        // verus-end
    { // verus
        i += 1;
    }
    // prod: let zero_pad = bytes.get(width_start) == Some(&b'0');
    let zero_pad = byte_is(bytes, width_start, b'0'); // verus
    let width = if i > width_start {
        // prod: field_size(spec.get(width_start..i)?)?
        field_size(cut(spec, width_start, i))? // verus
    } else {
        0
    };
    let mut precision = 6;
    // prod: if bytes.get(i) == Some(&b'.') {
    if byte_is(bytes, i, b'.') { // verus
        i += 1;
        let precision_start = i;
        // prod: while bytes.get(i).is_some_and(u8::is_ascii_digit) {
        while i < bytes.len() && bytes[i].is_ascii_digit() // verus
            // verus-begin
            invariant
                bytes@ == bytes_of(spec),
                bytes@.len() <= isize::MAX,
                precision_start <= i <= bytes@.len(),
                utf8(bytes@),
                boundary(bytes@, i as int),
            decreases bytes@.len() - i,
            // verus-end
        { // verus
            i += 1;
        }
        precision = if i > precision_start {
            // prod: field_size(spec.get(precision_start..i)?)?
            field_size(cut(spec, precision_start, i))? // verus
        } else {
            0
        };
    }
    if i + 1 != bytes.len() {
        return None;
    }
    let conversion = bytes[i];
    // prod: let upper = conversion.is_ascii_uppercase();
    let upper = conversion >= 65 && conversion <= 90; // verus
    // prod: let body = match conversion.to_ascii_lowercase() {
    // prod: b'f' => c_fixed(value, precision),
    // prod: b'e' => c_exponent(value, precision),
    // prod: b'g' => c_general(value, precision),
    // prod: _ => return None,
    // prod: };
    // prod: let body = if upper {
    // prod: body.to_ascii_uppercase()
    // prod: } else {
    // prod: body
    // prod: };
    // prod: let body = if plus && !body.starts_with('-') {
    // prod: format!("+{body}")
    // prod: } else {
    // prod: body
    // prod: };
    let body = digits_of(conversion, upper, plus, value, precision)?; // verus
    // prod: let length = body.len();
    let length = as_bytes(view(&body)).len(); // verus
    if length >= width {
        return Some(body);
    }
    let fill = width - length;
    // prod: if zero_pad && value.is_finite() {
    if zero_pad && finite(value) { // verus
        // prod: let (sign, digits) = match body.strip_prefix(['-', '+']) {
        // prod: Some(rest) => (&body[..1], rest),
        // prod: None => ("", body.as_str()),
        // prod: };
        // verus-begin
        let text = view(&body);
        let (sign, digits) = if sign_and_digits(text) { (cut(text, 0, 1), rest_of(text, 1)) } else { ("", text) };
        // verus-end
        // prod: Some(format!("{sign}{}{digits}", "0".repeat(fill)))
        Some(padded(sign, true, fill, digits)) // verus
    } else {
        // prod: Some(format!("{}{body}", " ".repeat(fill)))
        Some(padded("", false, fill, view(&body))) // verus
    }
}
// verus-mirror:end dms_format_number


#[verifier::external_body]
fn hex_of(pair: &[u8]) -> Option<u8> {
    unimplemented!()
}

#[verifier::external_body]
fn lossy(bytes: &Vec<u8>) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

// verus-mirror:start serve_percent_decode
// prod: fn percent_decode(text: &str) -> String {
// verus-begin
fn percent_decode(text: &str) -> (result: String)
{
// verus-end
    // prod: let bytes = text.as_bytes();
    let bytes = as_bytes(text); // verus
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len()
        // verus-begin
        invariant
            bytes@.len() <= isize::MAX,
            i <= bytes@.len(),
        decreases bytes@.len() - i,
        // verus-end
    {
        // prod: let hex = (bytes[i] == b'%' && i + 2 < bytes.len())
        // prod: .then(|| std::str::from_utf8(&bytes[i + 1..i + 3]).ok())
        // prod: .flatten()
        // prod: .filter(|h| !h.starts_with('+'))
        // prod: .and_then(|h| u8::from_str_radix(h, 16).ok());
        let hex = if bytes[i] == b'%' && i + 2 < bytes.len() { hex_of(&bytes[i + 1..i + 3]) } else { None }; // verus
        // prod: match (bytes[i], hex) {
        // prod: (_, Some(b)) => {
        // verus-begin
        match hex {
            Some(b) => {
        // verus-end
                out.push(b);
                i += 2;
            }
            // prod: (b'+', None) => out.push(b' '),
            // prod: (b, None) => out.push(b),
            // verus-begin
            None => out.push(if bytes[i] == b'+' { b' ' } else { bytes[i] }),
            // verus-end
        }
        i += 1;
    }
    // prod: String::from_utf8_lossy(&out).into_owned()
    lossy(&out) // verus
}
// verus-mirror:end serve_percent_decode

const MAX_PARGS: usize = 50;

#[derive(Clone, Copy)]
enum Width {
    Fixed,
    Trimmed,
}

struct Dms {
    code: u32,
}

impl Dms {
    #[verifier::external_body]
    fn set(&mut self, digits: usize, width: Width)
        requires
            digits < 10,
    {
        unimplemented!()
    }
}

struct Options {
    full: bool,
    inverse: bool,
    pos_azi: bool,
    list: Option<String>,
    tag: Option<u8>,
    dms: Dms,
    oform: Option<String>,
    osform: Option<String>,
}

#[verifier::external_body]
fn message(text: &str) -> String {
    text.to_owned()
}

#[verifier::external_body]
fn lossy_text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

#[verifier::external_body]
fn copied(text: &str) -> String {
    text.to_owned()
}

// verus-mirror:start geod_parse_args
// prod: fn parse_args(
// prod: args: &[String],
// prod: options: &mut Options,
// prod: pargs: &mut Vec<String>,
// prod: files: &mut Vec<String>,
// prod: ) -> Result<(), String> {
// verus-begin
fn parse_args(
    args: &[String],
    options: &mut Options,
    pargs: &mut Vec<String>,
    files: &mut Vec<String>,
) -> (result: Result<(), String>)
    requires
        args@.len() <= isize::MAX,
{
// verus-end
    let mut index = 0;
    while index < args.len()
        // verus-begin
        invariant
            index <= args@.len() <= isize::MAX,
        decreases args@.len() - index,
        // verus-end
    {
        // prod: let arg = args[index].as_bytes();
        let arg = as_bytes(view(&args[index])); // verus
        // prod: if arg.first() == Some(&b'-') {
        if byte_is(arg, 0, b'-') { // verus
            if arg.len() == 1 {
                // prod: files.push("-".to_owned());
                files.push(copied("-")); // verus
            }
            let mut j = 1;
            // verus-begin
            let ghost first = index;
            // verus-end
            while j < arg.len()
                // verus-begin
                invariant
                    first <= index < args@.len() <= isize::MAX,
                    arg@.len() <= isize::MAX,
                    1 <= j,
                decreases arg@.len() - j,
                // verus-end
            {
                match arg[j] {
                    b'a' => options.full = true,
                    b'I' => options.inverse = true,
                    b'p' => options.pos_azi = true,
                    b'l' => {
                        // `-l` lists and exits: the rest of the switch is its argument.
                        // prod: options.list = Some(String::from_utf8_lossy(&arg[j + 1..]).into_owned());
                        options.list = Some(lossy_text(&arg[j + 1..])); // verus
                        return Ok(());
                    }
                    b't' => {
                        j += 1;
                        // prod: let tag = *arg.get(j).ok_or("missing -t col. 1 tag")?;
                        if j >= arg.len() { return Err(message("missing -t col. 1 tag")); } let tag = arg[j]; // verus
                        options.tag = Some(tag);
                    }
                    // prod: letter @ (b'W' | b'w') => {
                    letter if letter == b'W' || letter == b'w' => { // verus
                        j += 1;
                        // prod: let digit = arg
                        // prod: .get(j)
                        // prod: .copied()
                        // prod: .filter(u8::is_ascii_digit)
                        // prod: .ok_or("-W argument missing or non-digit")?;
                        if j >= arg.len() || !arg[j].is_ascii_digit() { return Err(message("-W argument missing or non-digit")); } let digit = arg[j]; // verus
                        let width = if letter == b'W' {
                            Width::Fixed
                        } else {
                            Width::Trimmed
                        };
                        // prod: options.dms.set(usize::from(digit - b'0'), width);
                        options.dms.set((digit - b'0') as usize, width); // verus
                    }
                    // prod: letter @ (b'f' | b'F') => {
                    letter if letter == b'f' || letter == b'F' => { // verus
                        index += 1;
                        // prod: let value = args
                        // prod: .get(index)
                        // prod: .ok_or_else(|| format!("missing argument for -{}", char::from(letter)))?
                        // prod: .clone();
                        if index >= args.len() { return Err(message("missing argument")); } let value = copied(view(&args[index])); // verus
                        if letter == b'f' {
                            options.oform = Some(value);
                        } else {
                            options.osform = Some(value);
                        }
                    }
                    // prod: other => return Err(format!("invalid option: -{}", char::from(other))),
                    _ => return Err(message("invalid option")), // verus
                }
                j += 1;
            }
        // prod: } else if arg.first() == Some(&b'+') {
        } else if byte_is(arg, 0, b'+') { // verus
            if pargs.len() >= MAX_PARGS {
                // prod: return Err("overflowed + argument table".to_owned());
                return Err(message("overflowed + argument table")); // verus
            }
            // prod: pargs.push(args[index][1..].to_owned());
            pargs.push(copied(rest_of(view(&args[index]), 1))); // verus
        } else {
            // prod: files.push(args[index].clone());
            files.push(copied(view(&args[index]))); // verus
        }
        index += 1;
    }
    Ok(())
}
// verus-mirror:end geod_parse_args

#[verifier::external_body]
fn field(bytes: &[u8], from: usize, to: usize) -> Option<i32>
    requires
        from <= to <= bytes@.len(),
{
    std::str::from_utf8(&bytes[from..to]).ok()?.parse::<i32>().ok()
}

fn days_before(table: &[i32; 12], months: usize) -> (days: i32)
    requires
        months <= 12,
        forall|i: int| 0 <= i < 12 ==> 28 <= (#[trigger] table@[i]) <= 31,
    ensures
        0 <= days <= 31 * months,
{
    let mut days = 0;
    for at in 0..months
        invariant
            months <= 12,
            0 <= days <= 31 * at,
            forall|i: int| 0 <= i < 12 ==> 28 <= (#[trigger] table@[i]) <= 31,
    {
        days += table[at];
    }
    days
}

#[verifier::external_body]
fn year_and_part(year: i32, day_in_year: i32, hour: i32, minute: i32, second: i32, leap: bool) -> f64
    requires
        0 <= day_in_year <= 403,
{
    unimplemented!()
}

// verus-mirror:start defmodel_date
// prod: fn iso8601_to_decimal_year(text: &str) -> Option<f64> {
// verus-begin
fn iso8601_to_decimal_year(text: &str) -> (result: Option<f64>)
{
// verus-end
    // prod: let bytes = text.as_bytes();
    let bytes = as_bytes(text); // verus
    if bytes.len() != 20
        || bytes[4] != b'-'
        || bytes[7] != b'-'
        || bytes[10] != b'T'
        || bytes[13] != b':'
        || bytes[16] != b':'
        || bytes[19] != b'Z'
    {
        return None;
    }
    // prod: let field = |range: std::ops::Range<usize>| -> Option<i32> {
    // prod: std::str::from_utf8(&bytes[range]).ok()?.parse::<i32>().ok()
    // prod: };
    // prod: let year = field(0..4)?;
    let year = field(bytes, 0, 4)?; // verus
    // prod: let month = field(5..7)?;
    let month = field(bytes, 5, 7)?; // verus
    // prod: let day = field(8..10)?;
    let day = field(bytes, 8, 10)?; // verus
    // prod: let hour = field(11..13)?;
    let hour = field(bytes, 11, 13)?; // verus
    // prod: let minute = field(14..16)?;
    let minute = field(bytes, 14, 16)?; // verus
    // prod: let second = field(17..19)?;
    let second = field(bytes, 17, 19)?; // verus
    // prod: if year < 1582
    // prod: || !(1..=12).contains(&month)
    // prod: || !(1..=31).contains(&day)
    // prod: || !(0..24).contains(&hour)
    // prod: || !(0..60).contains(&minute)
    // prod: || !(0..61).contains(&second)
    // prod: {
    if year < 1582 || month < 1 || month > 12 || day < 1 || day > 31 || hour < 0 || hour >= 24 || minute < 0 || minute >= 60 || second < 0 || second >= 61 { // verus
        return None;
    }
    let leap = (year % 4 == 0 && year % 100 != 0) || year % 400 == 0;
    let table: [i32; 12] = if leap {
        [31, 29, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]
    } else {
        [31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]
    };
    // prod: let month_index = usize::try_from(month - 1).ok()?;
    let month_index = (month - 1) as usize; // verus
    if day > table[month_index] {
        return None;
    }
    // prod: let day_in_year = day - 1 + table.iter().take(month_index).sum::<i32>();
    let day_in_year = day - 1 + days_before(&table, month_index); // verus
    // prod: let seconds = f64::from(day_in_year) * 86_400.0
    // prod: + f64::from(hour) * 3_600.0
    // prod: + f64::from(minute) * 60.0
    // prod: + f64::from(second);
    // prod: let length = if leap {
    // prod: 86_400.0 * 366.0
    // prod: } else {
    // prod: 86_400.0 * 365.0
    // prod: };
    // prod: Some(f64::from(year) + seconds / length)
    Some(year_and_part(year, day_in_year, hour, minute, second, leap)) // verus
}
// verus-mirror:end defmodel_date

} // verus!

fn main() {}
