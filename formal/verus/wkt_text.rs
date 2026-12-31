use vstd::prelude::*;

verus! {

uninterp spec fn size(text: &str) -> nat;

uninterp spec fn char_at(text: &str, at: int) -> Option<char>;

uninterp spec fn between_chars(text: &str, at: int) -> bool;

spec fn width(ch: char) -> int {
    if (ch as u32) < 0x80 {
        1
    } else if (ch as u32) < 0x800 {
        2
    } else if (ch as u32) < 0x10000 {
        3
    } else {
        4
    }
}

#[verifier::external_body]
proof fn a_text_starts_and_fits(text: &str)
    ensures
        size(text) <= isize::MAX,
        between_chars(text, 0),
{
}

#[verifier::external_body]
fn length(text: &str) -> (bytes: usize)
    ensures
        bytes == size(text),
{
    text.len()
}

#[verifier::external_body]
fn char_from(text: &str, at: usize) -> (ch: Option<char>)
    requires
        at <= size(text),
        between_chars(text, at as int),
    ensures
        ch == char_at(text, at as int),
        ch is None <==> at == size(text),
        ch matches Some(ch) ==> at + width(ch) <= size(text) && between_chars(text, at + width(ch)),
{
    text[at..].chars().next()
}

fn char_in(text: &str, at: usize) -> (ch: char)
    requires
        at < size(text),
        between_chars(text, at as int),
    ensures
        char_at(text, at as int) == Some(ch),
        at + width(ch) <= size(text),
        between_chars(text, at + width(ch)),
{
    match char_from(text, at) {
        Some(ch) => ch,
        None => {
            assert(false);
            ' '
        },
    }
}

fn starts(text: &str, at: usize, wanted: char) -> (found: bool)
    requires
        at <= size(text),
        between_chars(text, at as int),
    ensures
        found <==> char_at(text, at as int) == Some(wanted),
        found ==> at + width(wanted) <= size(text) && between_chars(text, at + width(wanted)),
{
    match char_from(text, at) {
        Some(ch) => ch == wanted,
        None => false,
    }
}

fn space_at(text: &str, at: usize) -> (found: bool)
    requires
        at <= size(text),
        between_chars(text, at as int),
    ensures
        found ==> at + 1 <= size(text) && between_chars(text, at + 1),
{
    match char_from(text, at) {
        Some(ch) => matches!(ch, ' ' | '\t' | '\n' | '\x0c' | '\r'),
        None => false,
    }
}

fn word_at(text: &str, at: usize) -> (found: bool)
    requires
        at <= size(text),
        between_chars(text, at as int),
    ensures
        found ==> at + 1 <= size(text) && between_chars(text, at + 1),
{
    match char_from(text, at) {
        Some(ch) => ('0' <= ch && ch <= '9') || ('a' <= ch && ch <= 'z') || ('A' <= ch && ch <= 'Z') || ch == '_',
        None => false,
    }
}

fn digit_at(text: &str, at: usize) -> (found: bool)
    requires
        at <= size(text),
        between_chars(text, at as int),
    ensures
        found ==> at + 1 <= size(text) && between_chars(text, at + 1),
{
    match char_from(text, at) {
        Some(ch) => '0' <= ch && ch <= '9',
        None => false,
    }
}

fn exponent_at(text: &str, at: usize) -> (found: bool)
    requires
        at <= size(text),
        between_chars(text, at as int),
    ensures
        found ==> at + 1 <= size(text) && between_chars(text, at + 1),
{
    match char_from(text, at) {
        Some(ch) => ch == 'e' || ch == 'E',
        None => false,
    }
}

fn sign_at(text: &str, at: usize) -> (found: bool)
    requires
        at <= size(text),
        between_chars(text, at as int),
    ensures
        found ==> at + 1 <= size(text) && between_chars(text, at + 1),
{
    match char_from(text, at) {
        Some(ch) => ch == '+' || ch == '-',
        None => false,
    }
}

#[verifier::external_body]
fn part(text: &str, from: usize, to: usize) -> String
    requires
        from <= to <= size(text),
        between_chars(text, from as int),
        between_chars(text, to as int),
{
    text[from..to].to_owned()
}

#[verifier::external_body]
fn number_in(text: &str, from: usize, to: usize) -> Option<f64>
    requires
        from <= to <= size(text),
        between_chars(text, from as int),
        between_chars(text, to as int),
{
    text[from..to].parse::<f64>().ok().filter(|number| number.is_finite())
}

#[verifier::external_body]
fn message() -> String {
    unimplemented!()
}

struct Node {
    keyword: String,
    values: Vec<Item>,
}

enum Item {
    Node(Node),
    String(String),
    Number(f64),
}

const MAX_WKT_LEVELS: usize = 16;

struct WktParser<'a> {
    text: &'a str,
    index: usize,
}

// verus-mirror:start crs_wkt_parser
impl<'a> WktParser<'a> {
    // verus-begin
    spec fn wf(&self) -> bool {
        &&& self.index <= size(self.text) <= isize::MAX
        &&& between_chars(self.text, self.index as int)
    }

    spec fn after(&self, before: Self) -> bool {
        &&& self.wf()
        &&& self.text == before.text
        &&& self.index >= before.index
    }

    spec fn left(&self) -> int {
        size(self.text) - self.index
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
        // prod: while self.text[self.index..]
        // prod: .chars()
        // prod: .next()
        // prod: .is_some_and(|ch| ch.is_ascii_whitespace())
        // prod: {
        // verus-begin
        while space_at(self.text, self.index)
            invariant
                self.after(*old(self)),
            decreases self.left(),
        {
        // verus-end
            self.index += 1;
        }
    }

    // prod: fn peek(&mut self) -> Option<char> {
    // verus-begin
    fn peek(&mut self) -> (result: Option<char>)
        requires
            old(self).wf(),
        ensures
            final(self).after(*old(self)),
            result == char_at(final(self).text, final(self).index as int),
    {
    // verus-end
        self.skip();
        // prod: self.text[self.index..].chars().next()
        char_from(self.text, self.index) // verus
    }

    // prod: fn bump(&mut self) -> Option<char> {
    // verus-begin
    fn bump(&mut self) -> (result: Option<char>)
        requires
            old(self).wf(),
        ensures
            final(self).after(*old(self)),
            result == char_at(old(self).text, old(self).index as int),
            result is Some ==> final(self).index > old(self).index,
    {
    // verus-end
        // prod: let ch = self.text[self.index..].chars().next()?;
        let ch = char_from(self.text, self.index)?; // verus
        self.index += ch.len_utf8();
        Some(ch)
    }

    // prod: fn node(&mut self, level: usize) -> Result<Node, String> {
    // verus-begin
    fn node(&mut self, level: usize) -> (result: Result<Node, String>)
        requires
            old(self).wf(),
            level < MAX_WKT_LEVELS,
        ensures
            final(self).after(*old(self)),
            result is Ok ==> final(self).index > old(self).index,
        decreases MAX_WKT_LEVELS - level, 0int,
    {
    // verus-end
        self.skip();
        let start = self.index;
        // prod: while self.text[self.index..]
        // prod: .chars()
        // prod: .next()
        // prod: .is_some_and(|ch| ch.is_ascii_alphanumeric() || ch == '_')
        // prod: {
        // verus-begin
        while word_at(self.text, self.index)
            invariant
                self.after(*old(self)),
                old(self).index <= start <= self.index,
                between_chars(self.text, start as int),
            decreases self.left(),
        {
        // verus-end
            self.index += 1;
        }
        if self.index == start {
            return Err("WKT is missing a keyword".to_owned());
        }
        // prod: let keyword = self.text[start..self.index].to_owned();
        let keyword = part(self.text, start, self.index); // verus
        self.skip();
        // A bare word of WKT2 (`ellipsoidal`, `north`, `metre`) is a node with no body.
        if matches!(self.peek(), Some(',' | ']')) {
            return Ok(Node {
                keyword,
                values: Vec::new(),
            });
        }
        if self.bump() != Some('[') {
            // prod: return Err(format!("WKT keyword {keyword} has no body"));
            return Err(message()); // verus
        }
        let mut values = Vec::new();
        self.skip();
        if self.peek() == Some(']') {
            self.bump();
            return Ok(Node { keyword, values });
        }
        loop
            // verus-begin
            invariant
                self.after(*old(self)),
                self.index > old(self).index,
                level < MAX_WKT_LEVELS,
            ensures
                self.after(*old(self)),
                self.index > old(self).index,
            decreases self.left(),
            // verus-end
        {
            values.push(self.item(level + 1)?);
            self.skip();
            match self.peek() {
                Some(',') => {
                    self.bump();
                }
                Some(']') => {
                    self.bump();
                    break;
                }
                // prod: _ => return Err(format!("WKT keyword {keyword} is not closed")),
                _ => return Err(message()), // verus
            }
        }
        Ok(Node { keyword, values })
    }

    // prod: fn item(&mut self, level: usize) -> Result<Item, String> {
    // verus-begin
    fn item(&mut self, level: usize) -> (result: Result<Item, String>)
        requires
            old(self).wf(),
            level <= MAX_WKT_LEVELS,
        ensures
            final(self).after(*old(self)),
            result is Ok ==> final(self).index > old(self).index,
        decreases MAX_WKT_LEVELS - level, 1int,
    {
    // verus-end
        if level == MAX_WKT_LEVELS {
            return Err("WKT has too many nesting levels".to_owned());
        }
        match self.peek() {
            Some('"') => Ok(Item::String(self.string()?)),
            Some(ch) if ch.is_ascii_alphabetic() => Ok(Item::Node(self.node(level)?)),
            Some(ch) if ch.is_ascii_digit() || ch == '-' || ch == '+' || ch == '.' => {
                Ok(Item::Number(self.number()?))
            }
            _ => Err("WKT value is not a string, number, or node".to_owned()),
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
        if self.bump() != Some('"') {
            return Err("WKT string is not quoted".to_owned());
        }
        let mut out = String::new();
        loop
            // verus-begin
            invariant
                self.after(*old(self)),
                self.index > old(self).index,
            decreases self.left(),
            // verus-end
        {
            match self.bump() {
                Some('"') => {
                    // prod: if self.text[self.index..].starts_with('"') {
                    if starts(self.text, self.index, '"') { // verus
                        self.index += 1;
                        out.push('"');
                    } else {
                        return Ok(out);
                    }
                }
                Some(ch) => out.push(ch),
                None => return Err("WKT string is not closed".to_owned()),
            }
        }
    }

    // prod: fn number(&mut self) -> Result<f64, String> {
    // verus-begin
    fn number(&mut self) -> (result: Result<f64, String>)
        requires
            old(self).wf(),
        ensures
            final(self).after(*old(self)),
            result is Ok ==> final(self).index > old(self).index,
    {
    // verus-end
        self.skip();
        let start = self.index;
        // prod: if matches!(self.text[self.index..].chars().next(), Some('+' | '-')) {
        if sign_at(self.text, self.index) { // verus
            self.index += 1;
        }
        let digits = self.index;
        // prod: while self.text[self.index..]
        // prod: .chars()
        // prod: .next()
        // prod: .is_some_and(|ch| ch.is_ascii_digit())
        // prod: {
        // verus-begin
        while digit_at(self.text, self.index)
            invariant
                self.after(*old(self)),
                old(self).index <= start <= digits <= self.index,
                between_chars(self.text, start as int),
            decreases self.left(),
        {
        // verus-end
            self.index += 1;
        }
        if self.index == digits {
            return Err("WKT number is empty".to_owned());
        }
        // prod: if self.text[self.index..].starts_with('.') {
        if starts(self.text, self.index, '.') { // verus
            self.index += 1;
            let fraction = self.index;
            // prod: while self.text[self.index..]
            // prod: .chars()
            // prod: .next()
            // prod: .is_some_and(|ch| ch.is_ascii_digit())
            // prod: {
            // verus-begin
            while digit_at(self.text, self.index)
                invariant
                    self.after(*old(self)),
                    old(self).index <= start <= fraction <= self.index,
                    between_chars(self.text, start as int),
                    start < fraction,
                decreases self.left(),
            {
            // verus-end
                self.index += 1;
            }
            if self.index == fraction {
                return Err("WKT number is empty".to_owned());
            }
        }
        // prod: if self.text[self.index..]
        // prod: .chars()
        // prod: .next()
        // prod: .is_some_and(|ch| ch == 'e' || ch == 'E')
        // prod: {
        if exponent_at(self.text, self.index) { // verus
            let mark = self.index;
            self.index += 1;
            // prod: if matches!(self.text[self.index..].chars().next(), Some('+' | '-')) {
            if sign_at(self.text, self.index) { // verus
                self.index += 1;
            }
            let exp = self.index;
            // prod: while self.text[self.index..]
            // prod: .chars()
            // prod: .next()
            // prod: .is_some_and(|ch| ch.is_ascii_digit())
            // prod: {
            // verus-begin
            while digit_at(self.text, self.index)
                invariant
                    self.after(*old(self)),
                    old(self).index <= start <= exp <= self.index,
                    between_chars(self.text, start as int),
                    start < mark < exp,
                    between_chars(self.text, mark as int),
                decreases self.left(),
            {
            // verus-end
                self.index += 1;
            }
            if self.index == exp {
                self.index = mark;
            }
        }
        // prod: self.text[start..self.index]
        // prod: .parse::<f64>()
        // prod: .ok()
        // prod: .filter(|number| number.is_finite())
        // prod: .ok_or_else(|| "WKT number is not finite".to_owned())
        number_in(self.text, start, self.index).ok_or(message()) // verus
    }
}
// verus-mirror:end crs_wkt_parser

// verus-mirror:start crs_parse_wkt
fn parse_wkt(text: &str) -> Result<Node, String> {
    let mut parser = WktParser { text, index: 0 };
    proof { a_text_starts_and_fits(text); } // verus
    let node = parser.node(0)?;
    parser.skip();
    // prod: if parser.index != parser.text.len() {
    if parser.index != length(parser.text) { // verus
        return Err("WKT has trailing text".to_owned());
    }
    Ok(node)
}
// verus-mirror:end crs_parse_wkt

struct WktNode {
    value: String,
    children: Vec<WktNode>,
}

struct FactoryError {
    kind: u8,
}

#[verifier::external_body]
fn invalid(message: &str) -> FactoryError {
    unimplemented!()
}

// verus-mirror:start wkt_import_skip_space
// prod: fn skip_space(text: &str, mut index: usize) -> usize {
// verus-begin
fn skip_space(text: &str, mut index: usize) -> (after: usize)
    requires
        index <= size(text) <= isize::MAX,
        between_chars(text, index as int),
    ensures
        index <= after <= size(text),
        between_chars(text, after as int),
{
    let ghost from = index;
// verus-end
    // prod: while text[index..]
    // prod: .chars()
    // prod: .next()
    // prod: .is_some_and(|ch| ch.is_ascii_whitespace())
    // prod: {
    // verus-begin
    while space_at(text, index)
        invariant
            from <= index <= size(text) <= isize::MAX,
            between_chars(text, index as int),
        decreases size(text) - index,
    {
    // verus-end
        index += 1;
    }
    index
}
// verus-mirror:end wkt_import_skip_space

// verus-mirror:start wkt_import_parse_node
fn parse_node(
    text: &str,
    index_start: usize,
    level: i32,
// prod: ) -> Result<(WktNode, usize), FactoryError> {
// verus-begin
) -> (result: Result<(WktNode, usize), FactoryError>)
    requires
        index_start <= size(text) <= isize::MAX,
        between_chars(text, index_start as int),
        0 <= level <= 16,
    ensures
        result matches Ok((_, next)) ==> next <= size(text) && between_chars(text, next as int),
    decreases 16 - level,
{
// verus-end
    if level == 16 {
        return Err(invalid("too many nesting levels"));
    }
    let mut index = skip_space(text, index_start);
    // prod: if index == text.len() {
    if index == length(text) { // verus
        return Err(invalid("whitespace only string"));
    }
    let mut value = String::new();
    let mut in_string = false;
    let mut printed = false;
    // prod: while index < text.len() {
    while index < length(text) // verus
        // verus-begin
        invariant
            index <= size(text) <= isize::MAX,
            between_chars(text, index as int),
        decreases size(text) - index,
    {
        // verus-end
        // prod: let rest = &text[index..];
        // prod: let ch = rest.chars().next().expect("index is on a char");
        let ch = char_in(text, index); // verus
        if !in_string && (matches!(ch, '[' | '(' | ',' | ']' | ')') || ch.is_ascii_whitespace()) {
            break;
        }
        if ch == '"' {
            if !in_string {
                in_string = true;
                printed = false;
                value.push('"');
                index += 1;
            } else if !printed {
                // prod: if rest[1..].starts_with('"') {
                if starts(text, index + 1, '"') { // verus
                    value.push('"');
                    index += 2;
                } else {
                    in_string = false;
                    value.push('"');
                    index += 1;
                }
            } else {
                value.push('"');
                index += 1;
            }
        // prod: } else if !in_string && rest.starts_with('\u{201C}') {
        } else if !in_string && starts(text, index, '\u{201C}') { // verus
            in_string = true;
            printed = true;
            value.push('"');
            index += '\u{201C}'.len_utf8();
        // prod: } else if in_string && printed && rest.starts_with('\u{201D}') {
        } else if in_string && printed && starts(text, index, '\u{201D}') { // verus
            in_string = false;
            printed = false;
            value.push('"');
            index += '\u{201D}'.len_utf8();
        } else {
            value.push(ch);
            index += ch.len_utf8();
        }
    }
    index = skip_space(text, index);
    // prod: if index == text.len() {
    if index == length(text) { // verus
        return Err(invalid(if index_start == 0 {
            "missing ["
        } else {
            "missing , or ]"
        }));
    }
    let mut node = WktNode {
        value,
        children: Vec::new(),
    };
    // prod: let ch = text[index..].chars().next().expect("index is on a char");
    let ch = char_in(text, index); // verus
    if index_start > 0 {
        if ch == ',' {
            return Ok((node, index + 1));
        }
        if ch == ']' || ch == ')' {
            return Ok((node, index));
        }
    }
    if ch != '[' && ch != '(' {
        return Err(invalid("missing ["));
    }
    index += 1;
    index = skip_space(text, index);
    // prod: while index < text.len() {
    while index < length(text) // verus
        // verus-begin
        invariant
            index <= size(text) <= isize::MAX,
            between_chars(text, index as int),
            0 <= level < 16,
        decreases size(text) - index,
    {
        // verus-end
        // prod: let closer = text[index..].chars().next().expect("index is on a char");
        let closer = char_in(text, index); // verus
        if closer == ']' || closer == ')' {
            break;
        }
        let (child, next) = parse_node(text, index, level + 1)?;
        if next <= index {
            return Err(invalid("missing ]"));
        }
        index = skip_space(text, next);
        node.children.push(child);
        // prod: if index < text.len() && text[index..].starts_with(',') {
        if index < length(text) && starts(text, index, ',') { // verus
            index += 1;
            index = skip_space(text, index);
        }
    }
    // prod: if index == text.len() || !matches!(text[index..].chars().next(), Some(']' | ')')) {
    if index == length(text) || !matches!(char_from(text, index), Some(']' | ')')) { // verus
        return Err(invalid("missing ]"));
    }
    Ok((node, index + 1))
}
// verus-mirror:end wkt_import_parse_node

} // verus!

fn main() {}
