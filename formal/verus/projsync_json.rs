use vstd::prelude::*;

verus! {

pub assume_specification<T, F: FnOnce(T) -> bool>[ Option::<T>::is_some_and ](option: Option<T>, test: F) -> (result: bool)
    requires
        option matches Some(value) ==> call_requires(test, (value,)),
    ensures
        option is None ==> !result,
        option matches Some(value) ==> call_ensures(test, (value,), result),
;

pub assume_specification[ <f64>::min ](a: f64, b: f64) -> f64
;

pub assume_specification[ <f64>::max ](a: f64, b: f64) -> f64
;

pub assume_specification[ <char>::from_u32 ](code: u32) -> Option<char>
;

const MAX_DEPTH: usize = 128;

spec fn starts_char(bytes: Seq<u8>, at: int) -> bool {
    at == bytes.len() || 0 <= at < bytes.len() && !(0x80 <= bytes[at] <= 0xbf)
}

uninterp spec fn valid_text(bytes: Seq<u8>) -> bool;

uninterp spec fn text_bytes(text: &str) -> Seq<u8>;

#[verifier::external_body]
proof fn next_starts(bytes: Seq<u8>, at: int)
    requires
        valid_text(bytes),
        0 <= at < bytes.len(),
        bytes[at] < 0x80,
    ensures
        starts_char(bytes, at + 1),
{
}

#[verifier::external_body]
proof fn reads_text(text: &str)
    ensures
        valid_text(text_bytes(text)),
        text_bytes(text).len() <= isize::MAX,
        starts_char(text_bytes(text), 0),
{
}

#[verifier::external_body]
fn bytes_of(text: &str) -> (bytes: &[u8])
    ensures
        bytes@ == text_bytes(text),
{
    text.as_bytes()
}

fn digit_at(byte: Option<u8>) -> (digit: bool)
    ensures
        digit ==> byte is Some && byte->Some_0 < 0x80,
{
    match byte {
        Some(byte) => byte.is_ascii_digit(),
        None => false,
    }
}

#[verifier::external_body]
fn end_of(bytes: &[u8], at: usize, word: &str) -> (end: Option<usize>)
    requires
        at <= bytes@.len(),
        valid_text(bytes@),
        word.is_ascii(),
    ensures
        end matches Some(end) ==> end == at + word@.len() && end <= bytes@.len() && starts_char(bytes@, end as int),
{
    unimplemented!()
}

#[verifier::external_body]
fn part(text: &str, from: usize, to: usize) -> &str
    requires
        from <= to <= text_bytes(text).len(),
        starts_char(text_bytes(text), from as int),
        starts_char(text_bytes(text), to as int),
{
    &text[from..to]
}

#[verifier::external_body]
fn char_at(text: &str, at: usize) -> (found: Option<(char, usize)>)
    requires
        at <= text_bytes(text).len(),
        starts_char(text_bytes(text), at as int),
    ensures
        found matches Some((_, end)) ==> at < end <= text_bytes(text).len() && starts_char(text_bytes(text), end as int),
{
    unimplemented!()
}

#[verifier::external_body]
fn number_in(literal: &str) -> Option<f64> {
    literal.parse().ok()
}

#[verifier::external_body]
fn integer_in(literal: &str) -> Option<u64> {
    literal.parse().ok()
}

fn escape_at(bytes: &[u8], at: usize) -> (found: bool)
    requires
        at <= bytes@.len() <= isize::MAX,
    ensures
        found ==> at + 2 <= bytes@.len() && bytes@[at as int] == 92 && bytes@[at + 1] == 117,
{
    at + 2 <= bytes.len() && bytes[at] == 92 && bytes[at + 1] == 117
}

#[verifier::external_body]
fn hex_at(bytes: &[u8], at: usize) -> (value: Option<u32>)
    requires
        at <= bytes@.len() <= isize::MAX,
    ensures
        value matches Some(value) ==> value <= 0xffff && at + 4 <= bytes@.len() && forall|i: int|
            at <= i < at + 4 ==> #[trigger] bytes@[i] < 0x80,
{
    unimplemented!()
}

enum Json {
    Null,
    Bool,
    Number { value: f64, unsigned: Option<u64> },
    Str(String),
    Array(Vec<Json>),
    Object(Vec<(String, Json)>),
}

fn held(text: Result<String, String>) -> (value: Result<Json, String>)
    ensures
        value is Ok <==> text is Ok,
{
    match text {
        Ok(text) => Ok(Json::Str(text)),
        Err(error) => Err(error),
    }
}

fn point_of(items: &Vec<Json>) -> Option<(f64, f64)> {
    if items.len() != 2 {
        return None;
    }
    match (&items[0], &items[1]) {
        (Json::Number { value: x, .. }, Json::Number { value: y, .. }) => Some((*x, *y)),
        _ => None,
    }
}

struct Reader<'a> {
    bytes: &'a [u8],
    text: &'a str,
    position: usize,
}

// verus-mirror:start sync_reader
// prod: impl Reader<'_> {
// verus-begin
impl<'a> Reader<'a> {
    spec fn wf(&self) -> bool {
        &&& self.position <= self.bytes@.len() <= isize::MAX
        &&& valid_text(self.bytes@)
        &&& self.bytes@ == text_bytes(self.text)
    }

    spec fn after(&self, before: Self) -> bool {
        &&& self.wf()
        &&& self.bytes == before.bytes
        &&& self.text == before.text
        &&& self.position >= before.position
    }

    spec fn on_char(&self) -> bool {
        starts_char(self.bytes@, self.position as int)
    }

    spec fn left(&self) -> int {
        self.bytes@.len() - self.position
    }
// verus-end
    // prod: fn error(&self, what: &str) -> String {
    // verus-begin
    #[verifier::external_body]
    fn error(&self, what: &str) -> String
    {
    // verus-end
        format!(
            "[json.exception.parse_error] at byte {}: {what}",
            self.position
        )
    }

    // prod: fn skip_space(&mut self) {
    // verus-begin
    fn skip_space(&mut self)
        requires
            old(self).wf(),
            old(self).on_char(),
        ensures
            final(self).after(*old(self)),
            final(self).on_char(),
    {
    // verus-end
        while self
            .bytes
            .get(self.position)
            // prod: .is_some_and(|byte| matches!(byte, b' ' | b'\t' | b'\n' | b'\r'))
            // verus-begin
            .is_some_and(|byte: &u8| -> (space: bool)
                ensures
                    space ==> *byte < 0x80,
            { matches!(byte, b' ' | b'\t' | b'\n' | b'\r') })
            invariant
                self.after(*old(self)),
                self.on_char(),
            decreases self.left(),
            // verus-end
        {
            proof { next_starts(self.bytes@, self.position as int); } // verus
            self.position += 1;
        }
    }

    // prod: fn peek(&self) -> Option<u8> {
    // verus-begin
    fn peek(&self) -> (result: Option<u8>)
        ensures
            result == (if self.position < self.bytes@.len() { Some(self.bytes@[self.position as int]) } else { None::<u8> }),
    {
    // verus-end
        self.bytes.get(self.position).copied()
    }

    // prod: fn value(&mut self, depth: usize) -> Result<Json, String> {
    // verus-begin
    fn value(&mut self, depth: usize) -> (result: Result<Json, String>)
        requires
            old(self).wf(),
            old(self).on_char(),
            depth < MAX_DEPTH,
        ensures
            final(self).after(*old(self)),
            result is Ok ==> final(self).position > old(self).position && final(self).on_char(),
        decreases MAX_DEPTH + 1 - depth, 0int,
    {
    // verus-end
        proof { reveal_strlit("true"); reveal_strlit("false"); reveal_strlit("null"); } // verus
        self.skip_space();
        match self.peek() {
            Some(b'{') => self.object(depth + 1),
            Some(b'[') => self.array(depth + 1),
            // prod: Some(b'"') => self.string().map(Json::Str),
            Some(b'"') => { let text = self.string(); held(text) } // verus
            Some(b't') => self.literal("true", Json::Bool),
            Some(b'f') => self.literal("false", Json::Bool),
            Some(b'n') => self.literal("null", Json::Null),
            Some(byte) if byte == b'-' || byte.is_ascii_digit() => self.number(),
            _ => Err(self.error("unexpected character")),
        }
    }

    // prod: fn literal(&mut self, word: &str, value: Json) -> Result<Json, String> {
    // verus-begin
    fn literal(&mut self, word: &str, value: Json) -> (result: Result<Json, String>)
        requires
            old(self).wf(),
            old(self).on_char(),
            word@.len() > 0,
            word.is_ascii(),
        ensures
            final(self).after(*old(self)),
            result is Ok ==> final(self).position > old(self).position && final(self).on_char(),
    {
    // verus-end
        // prod: if self.bytes[self.position..].starts_with(word.as_bytes()) {
        // prod: self.position += word.len();
        // verus-begin
        if let Some(end) = end_of(self.bytes, self.position, word) {
            self.position = end;
        // verus-end
            Ok(value)
        } else {
            Err(self.error("invalid literal"))
        }
    }

    // prod: fn enter(&self, depth: usize) -> Result<(), String> {
    // verus-begin
    fn enter(&self, depth: usize) -> (result: Result<(), String>)
        ensures
            result is Ok ==> depth < MAX_DEPTH,
    {
    // verus-end
        if depth >= MAX_DEPTH {
            Err("Too deep nesting in JSON content".to_owned())
        } else {
            Ok(())
        }
    }

    // prod: fn array(&mut self, depth: usize) -> Result<Json, String> {
    // verus-begin
    fn array(&mut self, depth: usize) -> (result: Result<Json, String>)
        requires
            old(self).wf(),
            old(self).on_char(),
            depth <= MAX_DEPTH,
            old(self).position < old(self).bytes@.len(),
            old(self).bytes@[old(self).position as int] == 91,
        ensures
            final(self).after(*old(self)),
            result is Ok ==> final(self).position > old(self).position && final(self).on_char(),
        decreases MAX_DEPTH + 1 - depth, 1int,
    {
    // verus-end
        self.enter(depth)?;
        proof { next_starts(self.bytes@, self.position as int); } // verus
        self.position += 1;
        let mut items = Vec::new();
        self.skip_space();
        if self.peek() == Some(b']') {
            proof { next_starts(self.bytes@, self.position as int); } // verus
            self.position += 1;
            return Ok(Json::Array(items));
        }
        loop
            // verus-begin
            invariant
                self.after(*old(self)),
                self.on_char(),
                self.position > old(self).position,
                depth < MAX_DEPTH,
            decreases self.left(),
            // verus-end
        {
            items.push(self.value(depth)?);
            self.skip_space();
            match self.peek() {
                // prod: Some(b',') => self.position += 1,
                Some(b',') => { proof { next_starts(self.bytes@, self.position as int); } self.position += 1 } // verus
                Some(b']') => {
                    proof { next_starts(self.bytes@, self.position as int); } // verus
                    self.position += 1;
                    return Ok(Json::Array(items));
                }
                _ => return Err(self.error("expected ',' or ']'")),
            }
        }
    }

    // prod: fn object(&mut self, depth: usize) -> Result<Json, String> {
    // verus-begin
    fn object(&mut self, depth: usize) -> (result: Result<Json, String>)
        requires
            old(self).wf(),
            old(self).on_char(),
            depth <= MAX_DEPTH,
            old(self).position < old(self).bytes@.len(),
            old(self).bytes@[old(self).position as int] == 123,
        ensures
            final(self).after(*old(self)),
            result is Ok ==> final(self).position > old(self).position && final(self).on_char(),
        decreases MAX_DEPTH + 1 - depth, 1int,
    {
    // verus-end
        self.enter(depth)?;
        proof { next_starts(self.bytes@, self.position as int); } // verus
        self.position += 1;
        let mut members = Vec::new();
        self.skip_space();
        if self.peek() == Some(b'}') {
            proof { next_starts(self.bytes@, self.position as int); } // verus
            self.position += 1;
            return Ok(Json::Object(members));
        }
        loop
            // verus-begin
            invariant
                self.after(*old(self)),
                self.on_char(),
                self.position > old(self).position,
                depth < MAX_DEPTH,
            decreases self.left(),
            // verus-end
        {
            self.skip_space();
            if self.peek() != Some(b'"') {
                return Err(self.error("expected a key"));
            }
            let key = self.string()?;
            self.skip_space();
            if self.peek() != Some(b':') {
                return Err(self.error("expected ':'"));
            }
            proof { next_starts(self.bytes@, self.position as int); } // verus
            self.position += 1;
            let value = self.value(depth)?;
            members.push((key, value));
            self.skip_space();
            match self.peek() {
                // prod: Some(b',') => self.position += 1,
                Some(b',') => { proof { next_starts(self.bytes@, self.position as int); } self.position += 1 } // verus
                Some(b'}') => {
                    proof { next_starts(self.bytes@, self.position as int); } // verus
                    self.position += 1;
                    return Ok(Json::Object(members));
                }
                _ => return Err(self.error("expected ',' or '}'")),
            }
        }
    }

    // prod: fn number(&mut self) -> Result<Json, String> {
    // verus-begin
    fn number(&mut self) -> (result: Result<Json, String>)
        requires
            old(self).wf(),
            old(self).on_char(),
        ensures
            final(self).after(*old(self)),
            result is Ok ==> final(self).position > old(self).position && final(self).on_char(),
    {
    // verus-end
        let start = self.position;
        if self.peek() == Some(b'-') {
            proof { next_starts(self.bytes@, self.position as int); } // verus
            self.position += 1;
        }
        let digits_start = self.position;
        // prod: while self.peek().is_some_and(|byte| byte.is_ascii_digit()) {
        // verus-begin
        while digit_at(self.peek())
            invariant
                self.after(*old(self)),
                self.on_char(),
                start == old(self).position,
                digits_start <= self.position,
            decreases self.left(),
        {
        // verus-end
            proof { next_starts(self.bytes@, self.position as int); } // verus
            self.position += 1;
        }
        if self.position == digits_start {
            return Err(self.error("invalid number"));
        }
        let mut integer = true;
        if self.peek() == Some(b'.') {
            integer = false;
            proof { next_starts(self.bytes@, self.position as int); } // verus
            self.position += 1;
            // prod: while self.peek().is_some_and(|byte| byte.is_ascii_digit()) {
            // verus-begin
            while digit_at(self.peek())
                invariant
                    self.after(*old(self)),
                    self.on_char(),
                    start == old(self).position,
                    digits_start <= self.position,
                    digits_start < self.position,
                decreases self.left(),
            {
            // verus-end
                proof { next_starts(self.bytes@, self.position as int); } // verus
                self.position += 1;
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            integer = false;
            proof { next_starts(self.bytes@, self.position as int); } // verus
            self.position += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                proof { next_starts(self.bytes@, self.position as int); } // verus
                self.position += 1;
            }
            // prod: while self.peek().is_some_and(|byte| byte.is_ascii_digit()) {
            // verus-begin
            while digit_at(self.peek())
                invariant
                    self.after(*old(self)),
                    self.on_char(),
                    start == old(self).position,
                    digits_start <= self.position,
                    digits_start < self.position,
                decreases self.left(),
            {
            // verus-end
                proof { next_starts(self.bytes@, self.position as int); } // verus
                self.position += 1;
            }
        }
        // prod: let literal = &self.text[start..self.position];
        // prod: let value: f64 = literal.parse().map_err(|_| self.error("invalid number"))?;
        // verus-begin
        let literal = part(self.text, start, self.position);
        let value: f64 = number_in(literal).ok_or(self.error("invalid number"))?;
        // verus-end
        let unsigned = if integer {
            // prod: literal.parse::<u64>().ok()
            integer_in(literal) // verus
        } else {
            None
        };
        Ok(Json::Number { value, unsigned })
    }

    // prod: fn string(&mut self) -> Result<String, String> {
    // verus-begin
    fn string(&mut self) -> (result: Result<String, String>)
        requires
            old(self).wf(),
            old(self).on_char(),
            old(self).position < old(self).bytes@.len(),
            old(self).bytes@[old(self).position as int] == 34,
        ensures
            final(self).after(*old(self)),
            result is Ok ==> final(self).position > old(self).position && final(self).on_char(),
    {
    // verus-end
        proof { next_starts(self.bytes@, self.position as int); } // verus
        self.position += 1;
        let mut out = String::new();
        loop
            // verus-begin
            invariant
                self.after(*old(self)),
                self.on_char(),
                self.position > old(self).position,
            decreases self.left(),
            // verus-end
        {
            let Some(byte) = self.peek() else {
                return Err(self.error("unterminated string"));
            };
            match byte {
                b'"' => {
                    proof { next_starts(self.bytes@, self.position as int); } // verus
                    self.position += 1;
                    return Ok(out);
                }
                b'\\' => {
                    proof { next_starts(self.bytes@, self.position as int); } // verus
                    self.position += 1;
                    // prod: let escape = self.peek().ok_or_else(|| self.error("bad escape"))?;
                    let escape = self.peek().ok_or(self.error("bad escape"))?; // verus
                    proof { if escape < 0x80 { next_starts(self.bytes@, self.position as int); } } // verus
                    self.position += 1;
                    match escape {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\u{8}'),
                        b'f' => out.push('\u{c}'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => out.push(self.unicode_escape()?),
                        _ => return Err(self.error("bad escape")),
                    }
                }
                0..=0x1f => return Err(self.error("control character in a string")),
                _ => {
                    // prod: let rest = &self.text[self.position..];
                    // prod: let ch = rest.chars().next().ok_or_else(|| self.error("bad text"))?;
                    // prod: out.push(ch);
                    // prod: self.position += ch.len_utf8();
                    // verus-begin
                    let (ch, end) = char_at(self.text, self.position).ok_or(self.error("bad text"))?;
                    out.push(ch);
                    self.position = end;
                    // verus-end
                }
            }
        }
    }

    // prod: fn unicode_escape(&mut self) -> Result<char, String> {
    // verus-begin
    fn unicode_escape(&mut self) -> (result: Result<char, String>)
        requires
            old(self).wf(),
            old(self).on_char(),
        ensures
            final(self).after(*old(self)),
            result is Ok ==> final(self).position > old(self).position && final(self).on_char(),
    {
    // verus-end
        let first = self.hex4()?;
        // prod: let code = if (0xd800..0xdc00).contains(&first) {
        let code = if 0xd800 <= first && first < 0xdc00 { // verus
            // prod: if self.bytes.get(self.position..self.position + 2) != Some(b"\\u") {
            if !escape_at(self.bytes, self.position) { // verus
                return Err(self.error("lone surrogate"));
            }
            // verus-begin
            proof {
                next_starts(self.bytes@, self.position as int);
                next_starts(self.bytes@, self.position + 1);
            }
            // verus-end
            self.position += 2;
            let second = self.hex4()?;
            // prod: if !(0xdc00..0xe000).contains(&second) {
            if !(0xdc00 <= second && second < 0xe000) { // verus
                return Err(self.error("lone surrogate"));
            }
            assert(forall|high: u32| high < 0x400 ==> #[trigger] (high << 10u32) <= 0xf_fc00) by (bit_vector); // verus
            0x10000 + ((first - 0xd800) << 10) + (second - 0xdc00)
        } else {
            first
        };
        // prod: char::from_u32(code).ok_or_else(|| self.error("invalid code point"))
        char::from_u32(code).ok_or(self.error("invalid code point")) // verus
    }

    // prod: fn hex4(&mut self) -> Result<u32, String> {
    // verus-begin
    fn hex4(&mut self) -> (result: Result<u32, String>)
        requires
            old(self).wf(),
            old(self).on_char(),
        ensures
            final(self).after(*old(self)),
            result is Ok ==> final(self).position > old(self).position && final(self).on_char(),
            result matches Ok(value) ==> value <= 0xffff,
    {
    // verus-end
        // prod: let digits = self
        // prod: .bytes
        // prod: .get(self.position..self.position + 4)
        // prod: .filter(|digits| digits.iter().all(u8::is_ascii_hexdigit))
        // prod: .ok_or_else(|| self.error("bad unicode escape"))?;
        // prod: let text = std::str::from_utf8(digits).map_err(|_| self.error("bad unicode escape"))?;
        // prod: let value = u32::from_str_radix(text, 16).map_err(|_| self.error("bad unicode escape"))?;
        // verus-begin
        let value = hex_at(self.bytes, self.position).ok_or(self.error("bad unicode escape"))?;
        proof {
            next_starts(self.bytes@, self.position as int);
            next_starts(self.bytes@, self.position + 1);
            next_starts(self.bytes@, self.position + 2);
            next_starts(self.bytes@, self.position + 3);
        }
        // verus-end
        self.position += 4;
        Ok(value)
    }
}
// verus-mirror:end sync_reader

impl Json {
    // verus-mirror:start sync_parse
    fn parse(text: &str) -> Result<Json, String> {
        let mut parser = Reader {
            // prod: bytes: text.as_bytes(),
            bytes: bytes_of(text), // verus
            text,
            position: 0,
        };
        proof { reads_text(text); } // verus
        let value = parser.value(0)?;
        parser.skip_space();
        if parser.position != parser.bytes.len() {
            return Err(parser.error("unexpected trailing characters"));
        }
        Ok(value)
    }
    // verus-mirror:end sync_parse
}

// verus-mirror:start sync_multipolygon_bounds
// prod: fn multipolygon_bounds(polygons: &[Json]) -> Vec<f64> {
// verus-begin
fn multipolygon_bounds(polygons: &[Json]) -> (bounds: Vec<f64>)
    ensures
        bounds@.len() == 0 || bounds@.len() == 4,
{
// verus-end
    let mut found_minus_180 = false;
    let mut found_plus_180 = false;
    let mut boxes: Vec<Vec<f64>> = Vec::new();
    // prod: for polygon in polygons {
    // verus-begin
    for polygon in polygons.iter()
        invariant
            forall|i: int| 0 <= i < boxes@.len() ==> (#[trigger] boxes@[i])@.len() == 4,
    {
    // verus-end
        if !matches!(polygon, Json::Array(_)) {
            continue;
        }
        let tmp = get_bbox(polygon);
        if tmp.len() == 4 {
            if tmp[0] == -180.0 {
                found_minus_180 = true;
            } else if tmp[2] == 180.0 {
                found_plus_180 = true;
            }
            boxes.push(tmp);
        }
    }
    let mut merged: Vec<f64> = Vec::new();
    // prod: for mut bbox in boxes {
    // verus-begin
    let ghost all = boxes@;
    for bbox in it: boxes
        invariant
            it.seq() == all,
            forall|i: int| 0 <= i < all.len() ==> (#[trigger] all[i])@.len() == 4,
            merged@.len() == 0 || merged@.len() == 4,
    {
        let mut bbox = bbox;
        assert(bbox@ == all[it.index()]@);
    // verus-end
        if found_minus_180 && found_plus_180 && bbox[0] == -180.0 {
            bbox[0] = 180.0;
            bbox[2] += 360.0;
        }
        if merged.is_empty() {
            merged = bbox;
        } else {
            merged[0] = merged[0].min(bbox[0]);
            merged[1] = merged[1].min(bbox[1]);
            merged[2] = merged[2].max(bbox[2]);
            merged[3] = merged[3].max(bbox[3]);
        }
    }
    merged
}
// verus-mirror:end sync_multipolygon_bounds

// verus-mirror:start sync_get_bbox
// prod: fn get_bbox(json: &Json) -> Vec<f64> {
// verus-begin
fn get_bbox(json: &Json) -> (bounds: Vec<f64>)
    ensures
        bounds@.len() == 0 || bounds@.len() == 4,
    decreases json,
{
// verus-end
    let Json::Array(items) = json else {
        return Vec::new();
    };
    // prod: if let [Json::Number { value: x, .. }, Json::Number { value: y, .. }] = items.as_slice() {
    // prod: return vec![*x, *y, *x, *y];
    // verus-begin
    if let Some((x, y)) = point_of(items) {
        return vec![x, y, x, y];
    // verus-end
    }
    let mut result: Vec<f64> = Vec::new();
    // prod: for item in items {
    // verus-begin
    for item in it: items.iter()
        invariant
            it.seq() == items@.as_ref(),
            *json is Array,
            *items == json->Array_0,
            result@.len() == 0 || result@.len() == 4,
    {
        assert(*item == items@[it.index()]);
        proof { vstd::std_specs::vec::axiom_vec_index_decreases(*items, it.index() as int); }
        assert(decreases_to!(*json => json->Array_0));
        assert(decreases_to!(*items => items[it.index() as int]));
        assert(*item == items[it.index() as int]);
    // verus-end
        if !matches!(item, Json::Array(_)) {
            continue;
        }
        let sub = get_bbox(item);
        if sub.len() != 4 {
            continue;
        }
        if result.is_empty() {
            result = sub;
        } else {
            result[0] = result[0].min(sub[0]);
            result[1] = result[1].min(sub[1]);
            result[2] = result[2].max(sub[2]);
            result[3] = result[3].max(sub[3]);
        }
    }
    result
}
// verus-mirror:end sync_get_bbox

} // verus!

fn main() {}
