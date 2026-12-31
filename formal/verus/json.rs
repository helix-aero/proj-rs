use std::collections::BTreeMap;
use vstd::prelude::*;

verus! {

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExUtf8Error(std::str::Utf8Error);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExParseIntError(std::num::ParseIntError);

pub assume_specification[ std::str::from_utf8 ](bytes: &[u8]) -> Result<&str, std::str::Utf8Error>
;

pub assume_specification[ <u32>::from_str_radix ](text: &str, radix: u32) -> Result<u32, std::num::ParseIntError>
    requires
        2 <= radix <= 36,
;

pub assume_specification[ <char>::from_u32 ](code: u32) -> Option<char>
;

pub assume_specification[ <f64>::is_finite ](value: f64) -> bool
;

#[verifier::external_body]
fn number_in(text: &str) -> Option<f64> {
    text.parse::<f64>().ok()
}

pub assume_specification<T, F: FnOnce(T) -> bool>[ Option::<T>::is_some_and ](option: Option<T>, test: F) -> (result: bool)
    requires
        option matches Some(value) ==> call_requires(test, (value,)),
    ensures
        option is None ==> !result,
;

pub assume_specification<T, F: FnOnce(&T) -> bool>[ Option::<T>::filter ](option: Option<T>, test: F) -> (result: Option<T>)
    requires
        option matches Some(value) ==> call_requires(test, (&value,)),
    ensures
        result is Some ==> result == option,
;

#[verifier::external_body]
proof fn bytes_fit_in_memory(bytes: &[u8])
    ensures
        bytes@.len() <= isize::MAX,
{
}

enum Value {
    Null,
    Bool(bool),
    Number(f64),
    String(String),
    Array(Vec<Value>),
    Object(BTreeMap<String, Value>),
}

fn held(text: Option<String>) -> (result: Option<Value>)
    ensures
        result is Some <==> text is Some,
{
    match text {
        Some(text) => Some(Value::String(text)),
        None => None,
    }
}

// verus-mirror:start json_depth
const MAX_DEPTH: usize = 64;
// verus-mirror:end json_depth

// verus-mirror:start json_parser
struct Parser<'a> {
    bytes: &'a [u8],
    index: usize,
}

impl<'a> Parser<'a> {
    // verus-begin
    spec fn wf(self) -> bool {
        self.index <= self.bytes@.len() <= isize::MAX
    }

    spec fn after(self, old: Self) -> bool {
        self.wf() && self.bytes == old.bytes && self.index >= old.index
    }

    spec fn left(self) -> int {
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
            .is_some_and(|byte| matches!(byte, b' ' | b'\t' | b'\n' | b'\r'))
            // verus-begin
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

    // prod: fn eat(&mut self, expected: u8) -> Option<()> {
    // verus-begin
    fn eat(&mut self, expected: u8) -> (result: Option<()>)
        requires
            old(self).wf(),
        ensures
            final(self).after(*old(self)),
            result is Some ==> final(self).index > old(self).index,
    {
    // verus-end
        if self.peek()? == expected {
            self.index += 1;
            Some(())
        } else {
            None
        }
    }

    // prod: fn value(&mut self, depth: usize) -> Option<Value> {
    // verus-begin
    fn value(&mut self, depth: usize) -> (result: Option<Value>)
        requires
            old(self).wf(),
            depth <= MAX_DEPTH + 1,
        ensures
            final(self).after(*old(self)),
            result is Some ==> final(self).index > old(self).index,
        decreases MAX_DEPTH + 1 - depth, 1int,
    {
    // verus-end
        if depth > MAX_DEPTH {
            return None;
        }
        match self.peek()? {
            b'n' => self.literal(b"null", Value::Null),
            b't' => self.literal(b"true", Value::Bool(true)),
            b'f' => self.literal(b"false", Value::Bool(false)),
            // prod: b'"' => self.string().map(Value::String),
            b'"' => { let text = self.string(); held(text) } // verus
            b'[' => self.array(depth),
            b'{' => self.object(depth),
            b'-' | b'0'..=b'9' => self.number(),
            _ => None,
        }
    }

    // prod: fn literal(&mut self, text: &[u8], value: Value) -> Option<Value> {
    // verus-begin
    fn literal(&mut self, text: &[u8], value: Value) -> (result: Option<Value>)
        requires
            old(self).wf(),
            text@.len() > 0,
        ensures
            final(self).after(*old(self)),
            result is Some ==> final(self).index > old(self).index,
    {
    // verus-end
        self.skip();
        if self.bytes.get(self.index..)?.starts_with(text) {
            self.index += text.len();
            Some(value)
        } else {
            None
        }
    }

    // prod: fn string(&mut self) -> Option<String> {
    // verus-begin
    fn string(&mut self) -> (result: Option<String>)
        requires
            old(self).wf(),
        ensures
            final(self).after(*old(self)),
            result is Some ==> final(self).index > old(self).index,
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
            let byte = *self.bytes.get(self.index)?;
            self.index += 1;
            match byte {
                b'"' => return Some(out),
                b'\\' => {
                    let escaped = *self.bytes.get(self.index)?;
                    self.index += 1;
                    match escaped {
                        b'"' | b'\\' | b'/' => out.push(char::from(escaped)),
                        b'b' => out.push('\u{0008}'),
                        b'f' => out.push('\u{000c}'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            let hex = self
                                .bytes
                                .get(self.index..self.index + 4)
                                .filter(|digits| digits.iter().all(u8::is_ascii_hexdigit))?;
                            self.index += 4;
                            let text = std::str::from_utf8(hex).ok()?;
                            let code = u32::from_str_radix(text, 16).ok()?;
                            out.push(char::from_u32(code)?);
                        }
                        _ => return None,
                    }
                }
                0x20..=0x7e => out.push(char::from(byte)),
                _ => {
                    let start = self.index - 1;
                    let sequence = self.bytes.get(start..start + sequence_len(byte))?;
                    let ch = std::str::from_utf8(sequence).ok()?.chars().next()?;
                    if ch == '"' || ch == '\\' || u32::from(ch) < 0x20 {
                        return None;
                    }
                    out.push(ch);
                    self.index = start + sequence.len();
                }
            }
        }
    }

    // prod: fn number(&mut self) -> Option<Value> {
    // verus-begin
    fn number(&mut self) -> (result: Option<Value>)
        requires
            old(self).wf(),
        ensures
            final(self).after(*old(self)),
            result is Some ==> final(self).index > old(self).index,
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
                digits <= self.index,
            decreases self.left(),
            // verus-end
        {
            self.index += 1;
        }
        if self.index == digits {
            return None;
        }
        if self.bytes.get(self.index) == Some(&b'.') {
            self.index += 1;
            let fraction = self.index;
            while self.bytes.get(self.index).is_some_and(u8::is_ascii_digit)
                // verus-begin
                invariant
                    self.after(*old(self)),
                    start <= self.index,
                    fraction <= self.index,
                decreases self.left(),
                // verus-end
            {
                self.index += 1;
            }
            if self.index == fraction {
                return None;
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
                    exp <= self.index,
                decreases self.left(),
                // verus-end
            {
                self.index += 1;
            }
            if self.index == exp {
                return None;
            }
        }
        let text = std::str::from_utf8(self.bytes.get(start..self.index)?).ok()?;
        // prod: let value = text.parse::<f64>().ok()?;
        let value = number_in(text)?; // verus
        if value.is_finite() {
            Some(Value::Number(value))
        } else {
            None
        }
    }

    // prod: fn array(&mut self, depth: usize) -> Option<Value> {
    // verus-begin
    fn array(&mut self, depth: usize) -> (result: Option<Value>)
        requires
            old(self).wf(),
            depth <= MAX_DEPTH,
        ensures
            final(self).after(*old(self)),
            result is Some ==> final(self).index > old(self).index,
        decreases MAX_DEPTH + 1 - depth, 0int,
    {
    // verus-end
        self.eat(b'[')?;
        let mut items = Vec::new();
        if self.peek()? == b']' {
            self.index += 1;
            return Some(Value::Array(items));
        }
        loop
            // verus-begin
            invariant
                self.after(*old(self)),
                depth <= MAX_DEPTH,
                self.index > old(self).index,
            decreases self.left(),
            // verus-end
        {
            items.push(self.value(depth + 1)?);
            match self.peek()? {
                b',' => self.index += 1,
                b']' => {
                    self.index += 1;
                    return Some(Value::Array(items));
                }
                _ => return None,
            }
        }
    }

    // prod: fn object(&mut self, depth: usize) -> Option<Value> {
    // verus-begin
    fn object(&mut self, depth: usize) -> (result: Option<Value>)
        requires
            old(self).wf(),
            depth <= MAX_DEPTH,
        ensures
            final(self).after(*old(self)),
            result is Some ==> final(self).index > old(self).index,
        decreases MAX_DEPTH + 1 - depth, 0int,
    {
    // verus-end
        self.eat(b'{')?;
        let mut map = BTreeMap::new();
        if self.peek()? == b'}' {
            self.index += 1;
            return Some(Value::Object(map));
        }
        loop
            // verus-begin
            invariant
                self.after(*old(self)),
                depth <= MAX_DEPTH,
                self.index > old(self).index,
            decreases self.left(),
            // verus-end
        {
            let key = self.string()?;
            self.eat(b':')?;
            let value = self.value(depth + 1)?;
            map.insert(key, value);
            match self.peek()? {
                b',' => self.index += 1,
                b'}' => {
                    self.index += 1;
                    return Some(Value::Object(map));
                }
                _ => return None,
            }
        }
    }
}
// verus-mirror:end json_parser

// verus-mirror:start json_parse
// prod: pub(super) fn parse(text: &str) -> Option<Value> {
fn parse(text: &str) -> Option<Value> { // verus
    let mut parser = Parser {
        bytes: text.as_bytes(),
        index: 0,
    };
    proof { bytes_fit_in_memory(parser.bytes); } // verus
    if parser.bytes.starts_with(&[0xef, 0xbb, 0xbf]) {
        parser.index = 3;
    }
    let value = parser.value(0)?;
    parser.skip();
    if parser.index != parser.bytes.len() {
        return None;
    }
    Some(value)
}
// verus-mirror:end json_parse

// verus-mirror:start json_sequence_len
// prod: fn sequence_len(first: u8) -> usize {
// verus-begin
fn sequence_len(first: u8) -> (result: usize)
    ensures
        1 <= result <= 4,
{
// verus-end
    match first {
        0..=0x7f => 1,
        0x80..=0xdf => 2,
        0xe0..=0xef => 3,
        _ => 4,
    }
}
// verus-mirror:end json_sequence_len

} // verus!

fn main() {}
