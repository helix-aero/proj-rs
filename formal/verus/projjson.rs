use vstd::prelude::*;

verus! {

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExUtf8Error(std::str::Utf8Error);

pub assume_specification[ std::str::from_utf8 ](bytes: &[u8]) -> Result<&str, std::str::Utf8Error>
;

pub assume_specification[ <char>::from_u32 ](code: u32) -> Option<char>
;

pub assume_specification<T, F: FnOnce(T) -> bool>[ Option::<T>::is_some_and ](option: Option<T>, test: F) -> (result: bool)
    requires
        option matches Some(value) ==> call_requires(test, (value,)),
    ensures
        option is None ==> !result,
        option matches Some(value) ==> call_ensures(test, (value,), result),
;

#[verifier::external_body]
proof fn bytes_fit_in_memory(bytes: &[u8])
    ensures
        bytes@.len() <= isize::MAX,
{
}

fn escape_at(bytes: &[u8], at: usize) -> (found: bool)
    requires
        at <= bytes@.len() <= isize::MAX,
    ensures
        found ==> at + 2 <= bytes@.len(),
{
    at + 2 <= bytes.len() && bytes[at] == 92 && bytes[at + 1] == 117
}

#[verifier::external_body]
fn hex_at(bytes: &[u8], at: usize) -> (value: Option<u32>)
    requires
        at <= bytes@.len() <= isize::MAX,
    ensures
        value matches Some(value) ==> value <= 0xffff && at + 4 <= bytes@.len(),
{
    unimplemented!()
}

#[derive(Clone, Copy)]
struct Rest<'a> {
    text: &'a str,
    size: Ghost<nat>,
}

#[verifier::external_body]
fn rest_of(bytes: &[u8], at: usize) -> (rest: Result<Rest<'_>, String>)
    requires
        at <= bytes@.len(),
    ensures
        rest matches Ok(rest) ==> rest.size@ == bytes@.len() - at,
{
    unimplemented!()
}

#[verifier::external_body]
fn first_char<'a>(rest: Rest<'a>) -> (ch: Option<char>) {
    unimplemented!()
}

#[verifier::external_body]
fn len_of(ch: char, rest: Rest<'_>) -> (size: usize)
    ensures
        1 <= size <= rest.size@,
{
    unimplemented!()
}

#[verifier::external_body]
fn number_in(text: &str) -> Option<f64> {
    text.parse::<f64>().ok().filter(|number| number.is_finite())
}

enum Value {
    Null,
    Bool(bool),
    Number(f64),
    String(String),
    Array(Vec<Value>),
    Object(Object),
}

struct Object(Vec<(String, Value)>);

struct JsonParser<'a> {
    text: &'a str,
    bytes: &'a [u8],
    index: usize,
}

// verus-mirror:start crs_json_parser
impl<'a> JsonParser<'a> {
    // verus-begin
    spec fn wf(&self) -> bool {
        self.index <= self.bytes@.len() <= isize::MAX
    }

    spec fn after(&self, before: Self) -> bool {
        &&& self.wf()
        &&& self.bytes == before.bytes
        &&& self.index >= before.index
    }

    spec fn left(&self) -> int {
        self.bytes@.len() - self.index
    }
    // verus-end

    // prod: fn skip(&mut self) {
    // verus-begin
    fn skip(&mut self)
        requires
            old(self).wf(),
        ensures
            final(self).after(*old(self)),
    {
    // verus-end
        while self
            .bytes
            .get(self.index)
            // prod: .is_some_and(u8::is_ascii_whitespace)
            // verus-begin
            .is_some_and(|byte: &u8| byte.is_ascii_whitespace())
            invariant
                self.after(*old(self)),
            decreases self.left(),
            // verus-end
        {
            self.index += 1;
        }
    }

    // prod: fn peek(&mut self) -> Option<u8> {
    // verus-begin
    fn peek(&mut self) -> (result: Option<u8>)
        requires
            old(self).wf(),
        ensures
            final(self).after(*old(self)),
            result matches Some(byte) ==> final(self).index < final(self).bytes@.len() && byte == final(self).bytes@[final(self).index as int],
    {
    // verus-end
        self.skip();
        self.bytes.get(self.index).copied()
    }

    // prod: fn value(&mut self, depth: usize) -> Result<Value, String> {
    // verus-begin
    fn value(&mut self, depth: usize) -> (result: Result<Value, String>)
        requires
            old(self).wf(),
            depth <= 33,
        ensures
            final(self).after(*old(self)),
            result is Ok ==> final(self).index > old(self).index,
        decreases 33 - depth, 1int,
    {
    // verus-end
        if depth > 32 {
            return Err("PROJJSON is too deep".to_owned());
        }
        match self.peek() {
            Some(b'{') => self.object(depth),
            Some(b'[') => self.array(depth),
            Some(b'"') => Ok(Value::String(self.string()?)),
            Some(b't') => self.literal(b"true", Value::Bool(true)),
            Some(b'f') => self.literal(b"false", Value::Bool(false)),
            Some(b'n') => self.literal(b"null", Value::Null),
            Some(b'-' | b'0'..=b'9') => self.number(),
            _ => Err("PROJJSON value is not valid".to_owned()),
        }
    }

    // prod: fn literal(&mut self, text: &[u8], value: Value) -> Result<Value, String> {
    // verus-begin
    fn literal(&mut self, text: &[u8], value: Value) -> (result: Result<Value, String>)
        requires
            old(self).wf(),
            text@.len() > 0,
        ensures
            final(self).after(*old(self)),
            result is Ok ==> final(self).index > old(self).index,
    {
    // verus-end
        self.skip();
        if self
            .bytes
            .get(self.index..)
            // prod: .is_some_and(|rest| rest.starts_with(text))
            // verus-begin
            .is_some_and(|rest: &[u8]| -> (found: bool)
                ensures
                    found ==> text@.len() <= rest@.len(),
            { rest.starts_with(text) })
            // verus-end
        {
            self.index += text.len();
            Ok(value)
        } else {
            Err("PROJJSON literal is not valid".to_owned())
        }
    }

    // prod: fn object(&mut self, depth: usize) -> Result<Value, String> {
    // verus-begin
    fn object(&mut self, depth: usize) -> (result: Result<Value, String>)
        requires
            old(self).wf(),
            depth <= 32,
        ensures
            final(self).after(*old(self)),
            result is Ok ==> final(self).index > old(self).index,
        decreases 33 - depth, 0int,
    {
    // verus-end
        self.eat(b'{')?;
        let mut pairs = Vec::new();
        if self.peek() == Some(b'}') {
            self.index += 1;
            return Ok(Value::Object(Object(pairs)));
        }
        loop
            // verus-begin
            invariant
                self.after(*old(self)),
                self.index > old(self).index,
                depth <= 32,
            ensures
                self.after(*old(self)),
                self.index > old(self).index,
            decreases self.left(),
            // verus-end
        {
            let key = self.string()?;
            self.eat(b':')?;
            let value = self.value(depth + 1)?;
            pairs.push((key, value));
            match self.peek() {
                Some(b',') => self.index += 1,
                Some(b'}') => {
                    self.index += 1;
                    break;
                }
                _ => return Err("PROJJSON object is not closed".to_owned()),
            }
        }
        Ok(Value::Object(Object(pairs)))
    }

    // prod: fn array(&mut self, depth: usize) -> Result<Value, String> {
    // verus-begin
    fn array(&mut self, depth: usize) -> (result: Result<Value, String>)
        requires
            old(self).wf(),
            depth <= 32,
        ensures
            final(self).after(*old(self)),
            result is Ok ==> final(self).index > old(self).index,
        decreases 33 - depth, 0int,
    {
    // verus-end
        self.eat(b'[')?;
        let mut items = Vec::new();
        if self.peek() == Some(b']') {
            self.index += 1;
            return Ok(Value::Array(items));
        }
        loop
            // verus-begin
            invariant
                self.after(*old(self)),
                self.index > old(self).index,
                depth <= 32,
            ensures
                self.after(*old(self)),
                self.index > old(self).index,
            decreases self.left(),
            // verus-end
        {
            items.push(self.value(depth + 1)?);
            match self.peek() {
                Some(b',') => self.index += 1,
                Some(b']') => {
                    self.index += 1;
                    break;
                }
                _ => return Err("PROJJSON array is not closed".to_owned()),
            }
        }
        Ok(Value::Array(items))
    }

    // prod: fn eat(&mut self, expected: u8) -> Result<(), String> {
    // verus-begin
    fn eat(&mut self, expected: u8) -> (result: Result<(), String>)
        requires
            old(self).wf(),
        ensures
            final(self).after(*old(self)),
            result is Ok ==> final(self).index > old(self).index,
    {
    // verus-end
        if self.peek() == Some(expected) {
            self.index += 1;
            Ok(())
        } else {
            Err("PROJJSON syntax is not valid".to_owned())
        }
    }

    // prod: fn string(&mut self) -> Result<String, String> {
    // verus-begin
    fn string(&mut self) -> (result: Result<String, String>)
        requires
            old(self).wf(),
        ensures
            final(self).after(*old(self)),
            result is Ok ==> final(self).index > old(self).index,
    {
    // verus-end
        self.eat(b'"')?;
        let mut out = String::new();
        loop
            // verus-begin
            invariant
                self.after(*old(self)),
                self.index > old(self).index,
            decreases self.left(),
            // verus-end
        {
            let byte = *self
                .bytes
                .get(self.index)
                // prod: .ok_or_else(|| "PROJJSON string is not closed".to_owned())?;
                .ok_or("PROJJSON string is not closed".to_owned())?; // verus
            self.index += 1;
            match byte {
                b'"' => return Ok(out),
                b'\\' => {
                    let escaped = *self
                        .bytes
                        .get(self.index)
                        // prod: .ok_or_else(|| "PROJJSON string is not closed".to_owned())?;
                        .ok_or("PROJJSON string is not closed".to_owned())?; // verus
                    self.index += 1;
                    match escaped {
                        b'"' | b'\\' | b'/' => out.push(char::from(escaped)),
                        b'b' => out.push('\u{0008}'),
                        b'f' => out.push('\u{000c}'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => out.push(self.unicode_escape()?),
                        _ => return Err("PROJJSON string escape is not valid".to_owned()),
                    }
                }
                0..=0x1f => return Err("PROJJSON string has a control character".to_owned()),
                0x20..=0x7e => out.push(char::from(byte)),
                _ => {
                    self.index -= 1;
                    // prod: let ch = self
                    // prod: .text
                    // prod: .get(self.index..)
                    // prod: .and_then(|rest| rest.chars().next())
                    // prod: .ok_or_else(|| "PROJJSON string is not UTF-8".to_owned())?;
                    // verus-begin
                    let rest = rest_of(self.bytes, self.index)?;
                    let ch = first_char(rest).ok_or("PROJJSON string is not UTF-8".to_owned())?;
                    // verus-end
                    out.push(ch);
                    // prod: self.index += ch.len_utf8();
                    self.index += len_of(ch, rest); // verus
                }
            }
        }
    }

    // prod: fn unicode_escape(&mut self) -> Result<char, String> {
    // verus-begin
    fn unicode_escape(&mut self) -> (result: Result<char, String>)
        requires
            old(self).wf(),
        ensures
            final(self).after(*old(self)),
            result is Ok ==> final(self).index > old(self).index,
    {
    // verus-end
        let first = self.hex4()?;
        // prod: let code = if (0xd800..0xdc00).contains(&first) {
        let code = if 0xd800 <= first && first < 0xdc00 { // verus
            // prod: if self.bytes.get(self.index..self.index + 2) != Some(b"\\u") {
            if !escape_at(self.bytes, self.index) { // verus
                return Err("PROJJSON string escape is a lone surrogate".to_owned());
            }
            self.index += 2;
            let second = self.hex4()?;
            // prod: if !(0xdc00..0xe000).contains(&second) {
            if !(0xdc00 <= second && second < 0xe000) { // verus
                return Err("PROJJSON string escape is a lone surrogate".to_owned());
            }
            assert(forall|high: u32| high < 0x400 ==> #[trigger] (high << 10u32) <= 0xf_fc00) by (bit_vector); // verus
            0x10000 + ((first - 0xd800) << 10) + (second - 0xdc00)
        } else {
            first
        };
        // prod: char::from_u32(code).ok_or_else(|| "PROJJSON string escape is not a character".to_owned())
        char::from_u32(code).ok_or("PROJJSON string escape is not a character".to_owned()) // verus
    }

    // prod: fn hex4(&mut self) -> Result<u32, String> {
    // verus-begin
    fn hex4(&mut self) -> (result: Result<u32, String>)
        requires
            old(self).wf(),
        ensures
            final(self).after(*old(self)),
            result is Ok ==> final(self).index > old(self).index,
            result matches Ok(value) ==> value <= 0xffff,
    {
    // verus-end
        // prod: let digits = self
        // prod: .bytes
        // prod: .get(self.index..self.index + 4)
        // prod: .filter(|digits| digits.iter().all(u8::is_ascii_hexdigit))
        // prod: .ok_or_else(|| "PROJJSON string escape is not four digits".to_owned())?;
        // prod: let text = std::str::from_utf8(digits)
        // prod: .map_err(|_| "PROJJSON string escape is not hex".to_owned())?;
        // prod: let value = u32::from_str_radix(text, 16)
        // prod: .map_err(|_| "PROJJSON string escape is not hex".to_owned())?;
        let value = hex_at(self.bytes, self.index).ok_or("PROJJSON string escape is not hex".to_owned())?; // verus
        self.index += 4;
        Ok(value)
    }

    // prod: fn number(&mut self) -> Result<Value, String> {
    // verus-begin
    fn number(&mut self) -> (result: Result<Value, String>)
        requires
            old(self).wf(),
        ensures
            final(self).after(*old(self)),
            result is Ok ==> final(self).index > old(self).index,
    {
    // verus-end
        self.skip();
        let start = self.index;
        if self.bytes.get(self.index) == Some(&b'-') {
            self.index += 1;
        }
        let digits = self.index;
        while self.bytes.get(self.index).is_some_and(u8::is_ascii_digit)
            // verus-begin
            invariant
                self.after(*old(self)),
                start <= self.index,
                old(self).index <= start,
                digits <= self.index,
                start <= digits,
            decreases self.left(),
            // verus-end
        {
            self.index += 1;
        }
        if self.index == digits {
            return Err("PROJJSON number is empty".to_owned());
        }
        if self.bytes.get(self.index) == Some(&b'.') {
            self.index += 1;
            let fraction = self.index;
            while self.bytes.get(self.index).is_some_and(u8::is_ascii_digit)
                // verus-begin
                invariant
                    self.after(*old(self)),
                    start <= self.index,
                    old(self).index <= start,
                    fraction <= self.index,
                    start <= fraction,
                decreases self.left(),
                // verus-end
            {
                self.index += 1;
            }
            if self.index == fraction {
                return Err("PROJJSON number is empty".to_owned());
            }
        }
        if matches!(self.bytes.get(self.index), Some(b'e' | b'E')) {
            self.index += 1;
            if matches!(self.bytes.get(self.index), Some(b'+' | b'-')) {
                self.index += 1;
            }
            let exp = self.index;
            while self.bytes.get(self.index).is_some_and(u8::is_ascii_digit)
                // verus-begin
                invariant
                    self.after(*old(self)),
                    start <= self.index,
                    old(self).index <= start,
                    exp <= self.index,
                    start <= exp,
                decreases self.left(),
                // verus-end
            {
                self.index += 1;
            }
            if self.index == exp {
                return Err("PROJJSON number is empty".to_owned());
            }
        }
        let text = std::str::from_utf8(&self.bytes[start..self.index])
            // prod: .map_err(|_| "PROJJSON number is not UTF-8".to_owned())?;
            .ok().ok_or("PROJJSON number is not UTF-8".to_owned())?; // verus
        // prod: let value = text
        // prod: .parse::<f64>()
        // prod: .ok()
        // prod: .filter(|number| number.is_finite())
        // prod: .ok_or_else(|| "PROJJSON number is not finite".to_owned())?;
        let value = number_in(text).ok_or("PROJJSON number is not finite".to_owned())?; // verus
        Ok(Value::Number(value))
    }
}
// verus-mirror:end crs_json_parser

// verus-mirror:start crs_parse_json
pub(crate) fn parse_json(text: &str) -> Result<Value, String> {
    let mut parser = JsonParser {
        text,
        bytes: text.as_bytes(),
        index: 0,
    };
    proof { bytes_fit_in_memory(parser.bytes); } // verus
    let value = parser.value(0)?;
    parser.skip();
    if parser.index != parser.bytes.len() {
        return Err("PROJJSON has trailing text".to_owned());
    }
    Ok(value)
}
// verus-mirror:end crs_parse_json

} // verus!

fn main() {}
