use super::*;

fn any_input<const N: usize>() -> [u8; N] {
    let input: [u8; N] = kani::any();
    kani::assume(input.iter().all(|&byte| byte != 0));
    input
}

fn context(input: &[u8]) -> Context<'_> {
    Context {
        input,
        next: 0,
        last_success: 0,
    }
}

fn token_of(first: u8, lex: fn(&mut Context<'_>) -> i32) -> (i32, usize) {
    let mut input = any_input::<5>();
    input[0] = b' ';
    input[1] = first;
    let mut context = context(&input);
    let token = lex(&mut context);
    assert!(context.last_success == 1);
    assert!(1 < context.next && context.next <= 5);
    (token, context.next)
}

#[kani::proof]
#[kani::unwind(6)]
fn the_wkt1_lexer_reads_a_string_or_ends() {
    let (token, next) = token_of(b'"', wkt1::lex);
    assert!(token == wkt1_tables::T_STRING || (token == -1 && next == 5));
    kani::cover!(token == wkt1_tables::T_STRING && next == 3);
    kani::cover!(token == -1);
}

#[kani::proof]
#[kani::unwind(6)]
fn the_wkt1_lexer_reads_a_whole_number() {
    let first: u8 = if kani::any() { b'7' } else { b'-' };
    let (token, next) = token_of(first, wkt1::lex);
    assert!(token == wkt1_tables::T_NUMBER || (token == i32::from(b'-') && next == 2));
    kani::cover!(token == wkt1_tables::T_NUMBER && next == 5);
}

#[kani::proof]
#[kani::unwind(6)]
fn the_wkt2_lexer_reads_a_string_or_ends() {
    let (token, next) = token_of(b'"', wkt2::lex);
    assert!(token == wkt2_tables::T_STRING || (token == -1 && next == 5));
    kani::cover!(token == wkt2_tables::T_STRING && next == 5);
}

#[kani::proof]
#[kani::unwind(10)]
fn the_wkt2_lexer_reads_the_printed_quotes() {
    let mut input = any_input::<8>();
    input[..3].copy_from_slice("\u{201C}".as_bytes());
    let mut context = context(&input);
    let token = wkt2::lex(&mut context);
    assert!(context.next <= 8);
    assert!(token != wkt2_tables::T_STRING || context.next >= 6);
    kani::cover!(token == wkt2_tables::T_STRING);
}

#[kani::proof]
#[kani::unwind(6)]
fn a_keyword_stops_before_a_letter() {
    let input = any_input::<4>();
    let mut context = context(&input);
    let found = context.keyword(0, &[("AB", 1), ("ABC", 2)]);
    match found {
        Some(1) => assert!(context.next == 2 && !input[2].is_ascii_alphabetic()),
        Some(_) => assert!(context.next == 3 && !input[3].is_ascii_alphabetic()),
        None => assert!(context.next == 0),
    }
    kani::cover!(found == Some(1));
    kani::cover!(found == Some(2));
}

#[kani::proof]
fn a_single_character_is_a_signed_byte() {
    let input = any_input::<2>();
    let mut context = context(&input);
    let start: usize = kani::any();
    kani::assume(start < 2);
    let token = context.single_char(start);
    assert!(-128 <= token && token <= 127 && token != 0);
    assert!(context.next == start + 1);
}

fn no_action_leaves_the_tables(tables: &Tables) {
    let (state, token): (i32, i32) = kani::any();
    kani::assume(0 <= state && usize::try_from(state).is_ok_and(|at| at < tables.yypact.len()));
    let symbol = tables.translate(token);
    assert!(0 <= symbol && symbol < tables.yyntokens);
    let next = tables.action(state, symbol);
    if let Some(next) = next {
        assert!(next < 0 || usize::try_from(next).is_ok_and(|next| next < tables.yypact.len()));
        assert!(next > 0 || usize::try_from(-next).is_ok_and(|rule| rule < tables.yyr1.len()));
    }
    kani::cover!(next.is_some());
    kani::cover!(next.is_none());
}

#[kani::proof]
fn every_wkt1_action_names_a_state_or_a_rule() {
    no_action_leaves_the_tables(&wkt1_tables::TABLES);
}

#[kani::proof]
fn every_wkt2_action_names_a_state_or_a_rule() {
    no_action_leaves_the_tables(&wkt2_tables::TABLES);
}

fn no_reduction_leaves_the_tables(tables: &Tables) {
    let (rule, top): (i32, i32) = kani::any();
    kani::assume(0 < rule && usize::try_from(rule).is_ok_and(|rule| rule < tables.yyr1.len()));
    kani::assume(0 <= top && usize::try_from(top).is_ok_and(|top| top < tables.yypact.len()));
    let lhs = cell(tables.yyr1, rule) - tables.yyntokens;
    assert!(usize::try_from(lhs).is_ok_and(|lhs| lhs < tables.yypgoto.len()));
    assert!(tables.yypgoto.len() == tables.yydefgoto.len());
    assert!(tables.yyr1.len() == tables.yyr2.len());
    let index = cell(tables.yypgoto, lhs) + top;
    if (0..=tables.yylast).contains(&index) && cell(tables.yycheck, index) == top {
        let next = cell(tables.yytable, index);
        assert!(usize::try_from(next).is_ok_and(|next| next < tables.yypact.len()));
    }
    let default = cell(tables.yydefact, top);
    assert!(usize::try_from(default).is_ok_and(|rule| rule < tables.yyr1.len()));
}

#[kani::proof]
fn every_wkt1_reduction_stays_in_the_tables() {
    no_reduction_leaves_the_tables(&wkt1_tables::TABLES);
}

#[kani::proof]
fn every_wkt2_reduction_stays_in_the_tables() {
    no_reduction_leaves_the_tables(&wkt2_tables::TABLES);
}
