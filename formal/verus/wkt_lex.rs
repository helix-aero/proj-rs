use vstd::prelude::*;

verus! {

const EOF: i32 = -1;

struct Context<'a> {
    input: &'a [u8],
    next: usize,
    last_success: usize,
}

fn signed(byte: u8) -> (value: i32)
    ensures
        -128 <= value <= 127,
        value == (if byte < 128 { byte as int } else { byte - 256 }),
{
    if byte < 128 { byte as i32 } else { byte as i32 - 256 }
}

#[verifier::external_body]
fn heading(message: &str) -> (text: Vec<u8>)
    ensures
        text@.len() <= isize::MAX,
{
    unimplemented!()
}

impl<'a> Context<'a> {
    spec fn byte(&self, index: int) -> u8 {
        if index < self.input@.len() {
            self.input@[index]
        } else {
            0
        }
    }

    spec fn fits(&self) -> bool {
        &&& self.input@.len() <= isize::MAX
        &&& self.next <= self.input@.len()
        &&& self.last_success <= self.input@.len()
        &&& forall|i: int| 0 <= i < self.input@.len() ==> #[trigger] self.input@[i] != 0
    }

    #[verifier::external_body]
    fn keyword(&mut self, start: usize, keywords: &[(&str, i32)]) -> (code: Option<i32>)
        ensures
            final(self).input == old(self).input,
            final(self).last_success == old(self).last_success,
            code is None ==> final(self).next == old(self).next,
            code is Some ==> start < final(self).next <= old(self).input@.len(),
    {
        unimplemented!()
    }

    // verus-mirror:start wkt_context_at
    // prod: fn at(&self, index: usize) -> u8 {
    // verus-begin
    fn at(&self, index: usize) -> (byte: u8)
        ensures
            byte == self.byte(index as int),
    {
    // verus-end
        self.input.get(index).copied().unwrap_or(0)
    }
    // verus-mirror:end wkt_context_at

    // verus-mirror:start wkt_context_single_char
    // prod: fn single_char(&mut self, start: usize) -> i32 {
    // verus-begin
    fn single_char(&mut self, start: usize) -> (token: i32)
        requires
            old(self).fits(),
            start < old(self).input@.len(),
        ensures
            final(self).input == old(self).input,
            final(self).last_success == old(self).last_success,
            final(self).next == start + 1,
            -128 <= token <= 127,
    {
    // verus-end
        self.next = start + 1;
        // prod: i32::from(i8::from_ne_bytes([self.at(start)]))
        signed(self.at(start)) // verus
    }
    // verus-mirror:end wkt_context_single_char

    // verus-mirror:start wkt_context_error
    // prod: fn error(&self, message: &str) -> Vec<u8> {
    // verus-begin
    fn error(&self, message: &str) -> (text: Vec<u8>)
        requires
            self.fits(),
    {
    // verus-end
        // prod: let mut text = format!("Parsing error : {message}. Error occurred around:\n").into_bytes();
        let mut text = heading(message); // verus
        let n = self.last_success;
        let mut start = n.saturating_sub(40);
        let mut around: Vec<u8> = Vec::new();
        let mut index = start;
        while index < n + 40 && index < self.input.len()
            // verus-begin
            invariant
                self.fits(),
                n == self.last_success,
                n <= start + 40,
                n <= index + 40,
                start <= index <= n + 40,
                start <= n + 1,
                around@.len() == index - start,
            decreases n + 40 - index,
            // verus-end
        {
            let byte = self.input[index];
            if byte == b'\r' || byte == b'\n' {
                if index > n {
                    break;
                }
                around.clear();
                start = index + 1;
            } else {
                around.push(byte);
            }
            index += 1;
        }
        text.extend_from_slice(&around);
        text.push(b'\n');
        // verus-begin
        assert(around@.len() <= 80);
        // verus-end
        text.resize(text.len() + n.saturating_sub(start), b' ');
        text.push(b'^');
        text
    }
    // verus-mirror:end wkt_context_error
}

mod wkt1 {
use super::*;

const T_STRING: i32 = 284;
const T_NUMBER: i32 = 285;
const T_IDENTIFIER: i32 = 286;

exec static KEYWORDS: [(&'static str, i32); 0] = [];

// verus-mirror:start wkt1_lex
// prod: pub(super) fn lex(context: &mut Context<'_>) -> i32 {
// verus-begin
pub(super) fn lex(context: &mut Context<'_>) -> (token: i32)
    requires
        old(context).fits(),
    ensures
        final(context).fits(),
        final(context).input == old(context).input,
        old(context).next <= final(context).last_success <= final(context).next,
        token != EOF ==> old(context).next < final(context).next,
{
// verus-end
    let mut start = context.next;
    while matches!(context.at(start), b' ' | b'\t' | 10 | 13)
        // verus-begin
        invariant
            context.fits(),
            context.input == old(context).input,
            context.next <= start <= context.input@.len(),
            context.next == old(context).next,
        decreases context.input@.len() - start,
        // verus-end
    {
        start += 1;
    }
    context.last_success = start;
    let first = context.at(start);
    if first == 0 {
        context.next = start;
        return EOF;
    }
    if let Some(code) = context.keyword(start, &KEYWORDS) {
        return code;
    }
    if first == b'"' {
        let mut end = start + 1;
        while context.at(end) != 0 && context.at(end) != b'"'
            // verus-begin
            invariant
                context.fits(),
                context.input == old(context).input,
                start < context.input@.len(),
                old(context).next <= start,
                context.last_success == start,
                start < end <= context.input@.len(),
                context.next == old(context).next,
            decreases context.input@.len() - end,
            // verus-end
        {
            end += 1;
        }
        if context.at(end) == 0 {
            context.next = end;
            return EOF;
        }
        context.next = end + 1;
        return T_STRING;
    }
    if ((first == b'-' || first == b'+') && context.at(start + 1).is_ascii_digit())
        || first.is_ascii_digit()
    {
        let mut end = start;
        if first == b'-' || first == b'+' {
            end += 1;
        }
        while context.at(end).is_ascii_digit()
            // verus-begin
            invariant
                context.fits(),
                context.input == old(context).input,
                start < context.input@.len(),
                old(context).next <= start,
                context.last_success == start,
                end > start || 48 <= first <= 57 && first == context.byte(start as int),
                start <= end <= context.input@.len(),
                context.next == old(context).next,
            decreases context.input@.len() - end,
            // verus-end
        {
            end += 1;
        }
        if context.at(end) == b'.' {
            end += 1;
            while context.at(end).is_ascii_digit()
                // verus-begin
                invariant
                    context.fits(),
                    context.input == old(context).input,
                    start < context.input@.len(),
                    old(context).next <= start,
                    context.last_success == start,
                    start < end <= context.input@.len(),
                    context.next == old(context).next,
                decreases context.input@.len() - end,
                // verus-end
            {
                end += 1;
            }
        }
        if matches!(context.at(end), b'e' | b'E') {
            end += 1;
            if matches!(context.at(end), b'-' | b'+') {
                end += 1;
            }
            while context.at(end).is_ascii_digit()
                // verus-begin
                invariant
                    context.fits(),
                    context.input == old(context).input,
                    start < context.input@.len(),
                    old(context).next <= start,
                    context.last_success == start,
                    start < end <= context.input@.len(),
                    context.next == old(context).next,
                decreases context.input@.len() - end,
                // verus-end
            {
                end += 1;
            }
        }
        context.next = end;
        return T_NUMBER;
    }
    if first.is_ascii_alphabetic() {
        let mut end = start + 1;
        while context.at(end).is_ascii_alphabetic()
            // verus-begin
            invariant
                context.fits(),
                context.input == old(context).input,
                start < context.input@.len(),
                old(context).next <= start,
                context.last_success == start,
                start < end <= context.input@.len(),
                context.next == old(context).next,
            decreases context.input@.len() - end,
            // verus-end
        {
            end += 1;
        }
        context.next = end;
        return T_IDENTIFIER;
    }
    context.single_char(start)
}
// verus-mirror:end wkt1_lex
}

mod wkt2 {
use super::*;

const T_STRING: i32 = 409;
const T_UNSIGNED_INTEGER_DIFFERENT_ONE_TWO_THREE: i32 = 410;

exec static KEYWORDS: [(&'static str, i32); 0] = [];

#[verifier::external_body]
fn printed_quote_at(input: &[u8], start: usize) -> (found: bool)
    requires
        start <= input@.len(),
    ensures
        found ==> start + 3 <= input@.len(),
{
    unimplemented!()
}

#[verifier::external_body]
fn printed_quote_end(input: &[u8], start: usize) -> (offset: Option<usize>)
    requires
        start <= input@.len(),
    ensures
        offset matches Some(offset) ==> start + offset + 3 <= input@.len(),
{
    unimplemented!()
}

// verus-mirror:start wkt2_lex
// prod: pub(super) fn lex(context: &mut Context<'_>) -> i32 {
// verus-begin
pub(super) fn lex(context: &mut Context<'_>) -> (token: i32)
    requires
        old(context).fits(),
    ensures
        final(context).fits(),
        final(context).input == old(context).input,
        old(context).next <= final(context).last_success <= final(context).next,
        token != EOF ==> old(context).next < final(context).next,
{
// verus-end
    let mut start = context.next;
    while matches!(context.at(start), b' ' | b'\t' | 10 | 13)
        // verus-begin
        invariant
            context.fits(),
            context.input == old(context).input,
            context.next <= start <= context.input@.len(),
            context.next == old(context).next,
        decreases context.input@.len() - start,
        // verus-end
    {
        start += 1;
    }
    context.last_success = start;
    let first = context.at(start);
    if first == 0 {
        context.next = start;
        return EOF;
    }
    if let Some(code) = context.keyword(start, &KEYWORDS) {
        return code;
    }
    if first.is_ascii_digit() {
        if matches!(first, b'1'..=b'3') && !context.at(start + 1).is_ascii_digit() {
            context.next = start + 1;
            return i32::from(first);
        }
        let mut end = start + 1;
        while context.at(end).is_ascii_digit()
            // verus-begin
            invariant
                context.fits(),
                context.input == old(context).input,
                start < context.input@.len(),
                old(context).next <= start,
                context.last_success == start,
                start < end <= context.input@.len(),
                context.next == old(context).next,
            decreases context.input@.len() - end,
            // verus-end
        {
            end += 1;
        }
        context.next = end;
        return T_UNSIGNED_INTEGER_DIFFERENT_ONE_TWO_THREE;
    }
    if first == b'"' {
        let mut end = start + 1;
        while context.at(end) != 0
            // verus-begin
            invariant
                context.fits(),
                context.input == old(context).input,
                start < context.input@.len(),
                old(context).next <= start,
                context.last_success == start,
                start < end <= context.input@.len(),
                context.next == old(context).next,
            decreases context.input@.len() - end,
            // verus-end
        {
            if context.at(end) == b'"' {
                if context.at(end + 1) == b'"' {
                    end += 1;
                } else {
                    break;
                }
            }
            end += 1;
        }
        if context.at(end) == 0 {
            context.next = end;
            return EOF;
        }
        context.next = end + 1;
        return T_STRING;
    }
    // prod: if context.input[start..].starts_with(START_PRINTED_QUOTE) {
    if printed_quote_at(context.input, start) { // verus
        // prod: let rest = &context.input[start..];
        // prod: let Some(offset) = rest
        // prod: .windows(END_PRINTED_QUOTE.len())
        // prod: .position(|window| window == END_PRINTED_QUOTE)
        // prod: else {
        let Some(offset) = printed_quote_end(context.input, start) else { // verus
            context.next = context.input.len();
            return EOF;
        };
        // prod: context.next = start + offset + END_PRINTED_QUOTE.len();
        context.next = start + offset + 3; // verus
        return T_STRING;
    }
    context.single_char(start)
}
// verus-mirror:end wkt2_lex
}

struct Tables {
    yyfinal: i32,
    yyntokens: i32,
    yydefact: &'static [i16],
    yypgoto: &'static [i16],
    yydefgoto: &'static [i16],
    yyr1: &'static [i16],
    yyr2: &'static [i16],
    yylast: i32,
    yymaxutok: i32,
    yyundeftok: i32,
    yypact_ninf: i32,
    yytranslate: &'static [i16],
    yypact: &'static [i16],
    yytable: &'static [i16],
    yycheck: &'static [i16],
}

spec fn entry(table: Seq<i16>, index: int) -> int {
    if 0 <= index < table.len() {
        table[index] as int
    } else {
        0
    }
}

// verus-mirror:start wkt_cell
// prod: fn cell(table: &[i16], index: i32) -> i32 {
// verus-begin
fn cell(table: &[i16], index: i32) -> (value: i32)
    ensures
        value == entry(table@, index as int),
        -32768 <= value <= 32767,
{
// verus-end
    // prod: usize::try_from(index)
    // prod: .ok()
    // prod: .and_then(|index| table.get(index))
    // prod: .map_or(0, |&value| i32::from(value))
    if 0 <= index && (index as usize) < table.len() { table[index as usize] as i32 } else { 0 } // verus
}
// verus-mirror:end wkt_cell

impl Tables {
    // verus-mirror:start wkt_tables_translate
    // prod: fn translate(&self, token: i32) -> i32 {
    // verus-begin
    fn translate(&self, token: i32) -> (symbol: i32)
        ensures
            symbol == self.yyundeftok || -32768 <= symbol <= 32767,
    {
    // verus-end
        // prod: if (0..=self.yymaxutok).contains(&token) {
        if 0 <= token && token <= self.yymaxutok { // verus
            cell(self.yytranslate, token)
        } else {
            self.yyundeftok
        }
    }
    // verus-mirror:end wkt_tables_translate

    // verus-mirror:start wkt_tables_action
    // prod: fn action(&self, state: i32, symbol: i32) -> Option<i32> {
    // verus-begin
    fn action(&self, state: i32, symbol: i32) -> (found: Option<i32>)
        requires
            -32768 <= symbol <= 32767,
        ensures
            found matches Some(value) ==> -32768 <= value <= 32767,
    {
    // verus-end
        let base = cell(self.yypact, state);
        if base == self.yypact_ninf {
            return None;
        }
        let index = base + symbol;
        // prod: ((0..=self.yylast).contains(&index) && cell(self.yycheck, index) == symbol)
        // prod: .then(|| cell(self.yytable, index))
        // verus-begin
        if 0 <= index && index <= self.yylast && cell(self.yycheck, index) == symbol {
            Some(cell(self.yytable, index))
        } else {
            None
        }
        // verus-end
    }
    // verus-mirror:end wkt_tables_action

    spec fn small(&self) -> bool {
        &&& 0 <= self.yyntokens <= 32767
        &&& 0 <= self.yylast <= 32767
        &&& 0 <= self.yyundeftok <= 32767
    }

    #[verifier::external_body]
    fn syntax_error(&self, state: i32, yytoken: i32) -> String {
        unimplemented!()
    }
}

const YYEOF: i32 = 0;

const YYEMPTY: i32 = -2;

const YYTERROR: i32 = 1;

const YYMAXDEPTH: usize = 10000;

enum Step {
    Shift(i32),
    Reduce(i32),
    Default,
}

#[derive(Clone, Copy)]
enum Grammar {
    Wkt1,
    Wkt2,
}

fn next_token(lex: Grammar, context: &mut Context<'_>) -> (token: i32)
    requires
        old(context).fits(),
    ensures
        final(context).fits(),
{
    match lex {
        Grammar::Wkt1 => wkt1::lex(context),
        Grammar::Wkt2 => wkt2::lex(context),
    }
}

fn size(length: i32) -> (size: usize)
    ensures
        size == (if length < 0 { 0 } else { length as int }),
{
    if length < 0 { 0 } else { length as usize }
}

fn at_least_one(held: usize, length: usize) -> (kept: usize)
    ensures
        kept == (if held > length { held - length } else { 1 }),
{
    if held > length { held - length } else { 1 }
}

fn positive(next: Option<i32>) -> (found: Option<i32>)
    ensures
        found matches Some(value) ==> value > 0 && next == found,
{
    match next {
        Some(value) if value > 0 => Some(value),
        _ => None,
    }
}

// verus-mirror:start wkt_yyparse
// prod: fn yyparse(
// verus-begin
#[verifier::exec_allows_no_decreases_clause]
fn yyparse(
// verus-end
    t: &Tables,
    context: &mut Context<'_>,
    // prod: lex: fn(&mut Context<'_>) -> i32,
    // prod: ) -> Option<Vec<u8>> {
    // verus-begin
    lex: Grammar,
) -> Option<Vec<u8>>
    requires
        old(context).fits(),
        t.small(),
{
    // verus-end
    let mut stack: Vec<i32> = vec![0];
    let mut yystate = 0;
    let mut yychar = YYEMPTY;
    let mut yyerrstatus = 0;
    let mut message: Option<Vec<u8>> = None;
    loop
        // verus-begin
        invariant
            context.fits(),
            t.small(),
            1 <= stack@.len() <= YYMAXDEPTH,
            forall|i: int| 0 <= i < stack@.len() ==> -32768 <= #[trigger] stack@[i] <= 32767,
            -32768 <= yystate <= 32767,
            0 <= yyerrstatus <= 3,
        // verus-end
    {
        // yysetstate
        if stack.len() >= YYMAXDEPTH {
            return Some(context.error("memory exhausted"));
        }
        if yystate == t.yyfinal {
            return None;
        }
        // yybackup
        let step = if cell(t.yypact, yystate) == t.yypact_ninf {
            Step::Default
        } else {
            if yychar == YYEMPTY {
                // prod: yychar = lex(context);
                yychar = next_token(lex, context); // verus
            }
            let yytoken = if yychar <= YYEOF {
                yychar = YYEOF;
                YYEOF
            } else {
                t.translate(yychar)
            };
            match t.action(yystate, yytoken) {
                None => Step::Default,
                Some(yyn) if yyn <= 0 => Step::Reduce(-yyn),
                Some(yyn) => Step::Shift(yyn),
            }
        };
        let rule = match step {
            Step::Shift(next) => {
                if yyerrstatus > 0 {
                    yyerrstatus -= 1;
                }
                yystate = next;
                stack.push(yystate);
                yychar = YYEMPTY;
                continue;
            }
            Step::Reduce(rule) => rule,
            Step::Default => cell(t.yydefact, yystate),
        };
        if rule != 0 {
            // yyreduce
            // prod: let length = usize::try_from(cell(t.yyr2, rule)).unwrap_or(0);
            let length = size(cell(t.yyr2, rule)); // verus
            // prod: stack.truncate(stack.len().saturating_sub(length).max(1));
            stack.truncate(at_least_one(stack.len(), length)); // verus
            // prod: let top = stack.last().copied().unwrap_or(0);
            let top = stack[stack.len() - 1]; // verus
            let lhs = cell(t.yyr1, rule) - t.yyntokens;
            let index = cell(t.yypgoto, lhs) + top;
            // prod: yystate = if (0..=t.yylast).contains(&index) && cell(t.yycheck, index) == top {
            yystate = if 0 <= index && index <= t.yylast && cell(t.yycheck, index) == top { // verus
                cell(t.yytable, index)
            } else {
                cell(t.yydefgoto, lhs)
            };
            stack.push(yystate);
            continue;
        }
        // yyerrlab
        let yytoken = if yychar == YYEMPTY {
            YYEMPTY
        } else {
            t.translate(yychar)
        };
        if yyerrstatus == 0 {
            message = Some(context.error(&t.syntax_error(yystate, yytoken)));
        }
        if yyerrstatus == 3 {
            if yychar == YYEOF {
                return message;
            }
            if yychar > YYEOF {
                yychar = YYEMPTY;
            }
        }
        // yyerrlab1: pop to a state that shifts `error`; these grammars have none.
        yyerrstatus = 3;
        // prod: let shift = loop {
        // verus-begin
        let mut shift = 0;
        loop
            invariant
                1 <= stack@.len() < YYMAXDEPTH,
                forall|i: int| 0 <= i < stack@.len() ==> -32768 <= #[trigger] stack@[i] <= 32767,
                -32768 <= yystate <= 32767,
            ensures
                -32768 <= shift <= 32767,
            decreases stack@.len(),
        {
        // verus-end
            // prod: if let Some(next) = t.action(yystate, YYTERROR).filter(|&next| next > 0) {
            if let Some(next) = positive(t.action(yystate, YYTERROR)) { // verus
                // prod: break next;
                // verus-begin
                shift = next;
                break;
                // verus-end
            }
            if stack.len() == 1 {
                return message;
            }
            stack.pop();
            // prod: yystate = stack.last().copied().unwrap_or(0);
            yystate = stack[stack.len() - 1]; // verus
        // prod: };
        } // verus
        yystate = shift;
        stack.push(yystate);
    }
}
// verus-mirror:end wkt_yyparse

} // verus!

fn main() {}
