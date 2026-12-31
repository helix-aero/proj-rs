use super::*;

fn kept(body: &str) -> usize {
    let functions = [parse(body)];
    sites(&functions, &known_reads(&functions))[0].indices.len()
}

#[test]
fn a_test_of_the_length_keeps_the_index() {
    for body in [
        "fn f(a: &[u8]) -> bool { a.len() == 2 && a[1] == 0 }",
        "fn f(a: &[u8]) -> bool { a.len() != 2 || a[1] == 0 }",
        "fn f(a: &[u8]) -> u8 { if a.len() < 3 { return 0; } a[2] }",
        "fn f(a: &[u8]) -> u8 { if a.is_empty() { return 0; } a[0] }",
        "fn f(a: &[u8]) -> u8 { let n = a.len(); if n > 1 { a[1] } else { 0 } }",
        "fn f(a: &[u8]) -> u8 { if 2 <= a.len() { a[1] } else { 0 } }",
        "fn f(a: &[u8]) { for i in 0..a.len() { g(a[i]); } }",
        "fn f(a: &mut Vec<u8>) { for i in 0..a.len() { a[i] = 0; } }",
        "fn f(a: &[u8], mut i: usize) { while i < a.len() { g(a[i]); i += 1; } }",
        "fn f(a: &[u8]) -> u8 { match a.len() { 2 => a[1], _ => 0 } }",
        "fn f(a: &[u8]) -> Option<u8> { let i = a.iter().position(|x| *x == 0)?; Some(a[i]) }",
        "fn f(a: &[u8]) -> u8 { if a.is_empty() { 0 } else { a[a.len() - 1] } }",
        "fn f(s: &S) -> bool { let (p, c) = (&s.v[0], 1); p.w.len() == 1 && g(p) && p.w[0] == c }",
        "fn f() -> u8 { let a = vec![1, 2]; a[1] }",
        "fn f(mut a: Vec<u8>) -> u8 { a.push(1); a[0] }",
    ] {
        assert_eq!(kept(body), 1, "{body}");
    }
}

#[test]
fn what_every_caller_holds_is_known() {
    for body in [
        "fn f(a: &[u8]) -> u8 { a[1] } fn g(b: &[u8]) { if b.len() > 1 { f(b); } }",
        "fn f(a: &S) -> u8 { a.v[1] } fn g(b: &S, c: &S) { if b.v.len() > 1 { f(b); } if c.v.len() == 3 { f(c); } }",
        "fn f(a: &[u8], i: usize) -> u8 { a[i] } fn g(b: &[u8]) { for k in 0..b.len() { f(b, k); } }",
        "struct S; impl S { fn f(&self) -> u8 { self.v[0] } fn g(&self) { if !self.v.is_empty() { self.f(); } } }",
        "fn e(a: &[u8]) -> u8 { a[1] } fn f(a: &[u8]) { e(a); } fn g(b: &[u8]) { if b.len() > 1 { f(b); } }",
    ] {
        assert_eq!(kept(body), 1, "{body}");
    }
}

#[test]
fn a_doubt_forgets_it() {
    for body in [
        "pub fn f(a: &[u8]) -> u8 { a[1] } fn g(b: &[u8]) { if b.len() > 1 { f(b); } }",
        "fn f(a: &[u8]) -> u8 { a[1] } fn g(b: &[u8]) { if b.len() > 1 { f(b); } f(b); }",
        "fn f(a: &[u8]) -> u8 { a[2] } fn g(b: &[u8]) { if b.len() > 1 { f(b); } }",
        "fn f(a: &[u8]) -> u8 { a[1] } fn g(b: &[u8]) { if b.len() > 1 { f(b); } h(f); }",
        "fn f(a: &[u8]) -> u8 { a[1] } fn g(b: &[u8]) { if b.len() > 1 { f(b); } odd!(f(b)); }",
        "fn f(a: &[u8]) -> u8 { a[1] } fn g(b: &[u8], c: &[u8]) { if b.len() > 1 { f(c); } }",
        "trait T { fn f(&self) -> u8; } impl T for S { fn f(&self) -> u8 { self.v[1] } } fn g(b: &S) { if b.v.len() > 1 { b.f(); } }",
        "fn f(a: &mut Vec<u8>) -> u8 { a.clear(); a[1] } fn g(b: &mut Vec<u8>) { if b.len() > 1 { f(b); } }",
        "fn f(a: &[u8], i: usize) -> u8 { a[i] } fn g(b: &[u8], c: &[u8]) { for k in 0..c.len() { f(b, k); } }",
        "fn f(a: &[Vec<u8>], i: usize) -> u8 { a[i][0] } fn g(b: &[Vec<u8>], i: usize) { if !b[i].is_empty() { f(b, 1); } }",
        "fn f(a: &[u8]) -> u8 { a[1] }",
        "fn f(a: &[u8]) -> bool { a.len() == 2 && a[2] == 0 }",
        "fn f(a: &[u8]) -> bool { a.len() == 2 || a[1] == 0 }",
        "fn f(a: &mut Vec<u8>) -> u8 { if a.len() < 3 { return 0; } a.pop(); a[2] }",
        "fn f(a: &mut Vec<u8>) -> u8 { if a.len() < 3 { return 0; } g(a); a[2] }",
        "fn f(mut a: Vec<u8>) -> u8 { if a.len() < 3 { return 0; } g(&mut a); a[2] }",
        "fn f(mut a: Vec<u8>) -> u8 { if a.len() < 3 { return 0; } a = vec![]; a[2] }",
        "fn f(a: &mut S) -> u8 { if a.v.len() < 3 { return 0; } a.change(); a.v[2] }",
        "fn f(a: &mut S) -> u8 { if a.v.len() < 3 { return 0; } let S { v } = a; v.clear(); a.v[2] }",
        "fn f(a: &mut Vec<u8>) -> u8 { if a.len() < 3 { return 0; } let b = a; b.clear(); b[2] }",
        "fn f(a: &mut Vec<u8>) { let n = a.len(); if n > 2 { a.clear(); if n > 2 { g(a[2]); } } }",
        "fn f(a: &mut Vec<u8>) { for i in 0..a.len() { g(a[i]); a.pop(); } }",
        "fn f(a: &[u8], mut i: usize) { if i < a.len() { i += 1; g(a[i]); } }",
        "fn f(a: &[u8], i: usize, b: &[u8]) { if i < a.len() { let a = b; g(a[i]); } }",
        "fn f(a: &mut Vec<u8>) { if a.len() < 3 { return; } loop { g(a[2]); a.pop(); } }",
        "fn f(a: &mut Vec<u8>) { if a.len() < 3 { return; } loop { if h() { a.clear(); break; } } g(a[2]); }",
        "fn f(a: &mut Vec<u8>) { if a.len() < 3 { return; } while h() { if h() { a.clear(); continue; } } g(a[2]); }",
        "fn f(mut a: Vec<u8>) { if a.len() < 3 { return; } let mut c = || { if h() { a.clear(); return; } }; c(); g(a[2]); }",
        "fn f(mut a: Vec<u8>) { if a.len() < 3 { return; } let mut c = || { a.clear(); h()?; a.push(1); None }; c(); g(a[2]); }",
        "fn f(a: &[u8]) { for i in 0..a.len() - 1 { g(a[i]); } }",
        "fn f(a: &[u8]) { for i in 0..=a.len() { g(a[i]); } }",
        "fn f(a: &[u8]) -> u8 { a[a.len() - 1] }",
        "fn f(a: &mut Vec<Vec<u8>>, i: usize, j: usize) { if a[i].len() > 1 { a[j].clear(); g(a[i][1]); } }",
        "fn f(a: &mut Vec<Vec<u8>>, mut i: usize) { if a[i].len() > 1 { i += 1; g(a[i][1]); } }",
        "fn f(a: &mut Vec<Vec<u8>>, i: usize) { if a[i].len() > 1 { for b in a.iter_mut() { b.clear(); } g(a[i][1]); } }",
        "fn f(mut a: Vec<u8>) { if a.len() > 1 { odd!(a); g(a[1]); } }",
        "fn f(a: &mut Vec<u8>) { if a.len() > 1 { if let Some(x) = h() { a.clear(); } g(a[1]); } }",
        "fn f(a: &mut Vec<u8>) { if a.len() > 1 { h().map(|x| a.clear()); g(a[1]); } }",
        "fn f(a: &mut Vec<u8>) { if a.len() > 1 { match h() { 1 => a.clear(), _ => {} } g(a[1]); } }",
    ] {
        assert_eq!(kept(body), 0, "{body}");
    }
}

fn fitting(body: &str) -> usize {
    let functions = [parse(body)];
    sites(&functions, &known_reads(&functions))[0].sums.len()
}

#[test]
fn a_length_and_a_small_number_make_a_number() {
    for body in [
        "fn f(a: &[u8]) -> usize { a.len() + 1 }",
        "fn f(a: &[u8], mut i: usize) { while i < a.len() { i += 1; } }",
        "fn f(a: &[u8]) -> usize { if a.len() < 2 { 0 } else { a.len() - 2 } }",
        "fn f(i: usize) -> usize { if i > 0 { i - 1 } else { 0 } }",
        "fn f(a: &[u8], i: usize) { if i < a.len() { g(a.len() - i); } }",
    ] {
        assert_eq!(fitting(body), 1, "{body}");
    }
    for body in [
        "fn f(i: usize) -> usize { i + 1 }",
        "fn f(a: &[u8]) -> usize { a.len() - 1 }",
        "fn f(a: &[u8], b: usize) -> usize { a.len() + b }",
        "fn f(a: &[u8], b: usize) -> usize { a.len() + g(b * 2) }",
        "fn f(a: &[u8], i: usize) { if i < a.len() { g(i + 1 + 1); } }",
        "fn f(i: usize) -> usize { if i > 0 { i - 2 } else { 0 } }",
        "fn f(a: &[u8], mut i: usize) { if i < a.len() { i = 7; g(i + 1); } }",
        "fn f(a: &[u8]) -> usize { a.len() + odd!(1 + 1) }",
    ] {
        assert!(fitting(body) <= usize::from(body.contains("i + 1 + 1")), "{body}");
    }
}

#[test]
fn a_piece_of_a_slice_fits_an_array_of_its_size() {
    for body in [
        "const N: usize = 8; fn f(a: &[u8]) { for c in a.chunks(N) { let mut b = [0; N]; for (i, x) in c.iter().enumerate() { b[i] = *x; } } }",
        "const N: usize = 8; fn f(a: &[u8]) { for c in a.chunks(8) { let b = [0; N]; let n = c.len(); g(&b[..n]); } }",
        "const N: usize = 8; fn f(a: &mut [u8], d: &[u8]) { for (c, e) in a.chunks_mut(N).zip(d.chunks(N)) { h(c, e); } } \
         fn h(c: &mut [u8], e: &[u8]) { let mut b = [0; N]; for (i, (x, y)) in c.iter_mut().zip(e).enumerate() { *x = b[i]; } }",
        "const N: usize = 8; fn f(a: &[u8]) { for c in a.chunks(N) { let mut b = [0; N]; for (i, x) in c.iter().enumerate() { (b[i], n) = (*x, 1); } } }",
    ] {
        assert_eq!(kept(body), 1, "{body}");
    }
    for body in [
        "const N: usize = 8; fn f(a: &[u8]) { for c in a.chunks(9) { let b = [0; N]; for (i, x) in c.iter().enumerate() { g(b[i]); } } }",
        "const N: usize = 8; fn f(a: &[u8]) { for c in a.chunks(N) { let b = [0; N]; for (i, x) in a.iter().enumerate() { g(b[i]); } } }",
        "const N: usize = 8; fn f(a: &[u8]) { for c in a.chunks(N) { let c = a; let b = [0; N]; for (i, x) in c.iter().enumerate() { g(b[i]); } } }",
        "const N: usize = 8; fn f(a: &[u8]) { for mut c in a.chunks(N) { let b = [0; N]; c = a; let n = c.len(); g(&b[..n]); } }",
        "const N: usize = 8; fn f(a: &[u8]) { for mut c in a.chunks(N) { let b = [0; N]; swap(&mut c, a); let n = c.len(); g(&b[..n]); } }",
        "const N: usize = 8; fn f(a: &[u8]) { for c in a.chunks(N) { let b = [0; N]; let n = c.len(); g(b[n]); } }",
        "const N: usize = g(); mod m { const N: usize = 8; } fn f(a: &[u8]) { for c in a.chunks(8) { let b = [0; N]; for (i, x) in c.iter().enumerate() { g(b[i]); } } }",
        "const N: usize = 8; fn f<const N: usize>(a: &[u8]) { for c in a.chunks(8) { let b = [0; N]; for (i, x) in c.iter().enumerate() { g(b[i]); } } }",
        "const N: usize = 8; fn f(a: &[u8]) { for c in a.chunks(N) { let mut b = [0; N]; for (i, x) in c.iter().enumerate() { i += 1; g(b[i]); } } }",
        "const N: usize = 8; fn f(a: &[u8]) { h(a); for c in a.chunks(N) { h(c); } } fn h(c: &[u8]) { let b = [0; N]; for (i, x) in c.iter().enumerate() { g(b[i]); } }",
    ] {
        assert_eq!(kept(body), 0, "{body}");
    }
}

#[test]
fn a_text_is_cut_where_a_piece_was_found() {
    for body in [
        "fn f(a: &str) { if let Some(i) = a.find('x') { g(&a[i..]); } }",
        "fn f(a: &str) { if let Some(i) = a.find(\"to \") { g(&a[i + 3..]); } }",
        "fn f(a: &str) { if let Some(i) = a.rfind(\"to \") { g(&a[i + \"to \".len()..]); } }",
        "fn f(a: &str) { if let Some(i) = a.find(|c| c == 'x') { g(&a[..i]); } }",
        "fn f(a: &str) { if let Some(i) = a.find('x') { g(&a[..=i]); } }",
        "fn f(a: &str) -> Option<&str> { let i = a.find('x')?; Some(&a[..i]) }",
        "fn f(a: &str, b: &str) { let (Some(i), Some(j)) = (a.find('x'), b.find('y')) else { return; }; g(&b[j..]); }",
        "fn f(a: &str) { if a.starts_with(\"abc\") { g(&a[3..]); } }",
        "fn f(a: &str, b: &str) { if a.starts_with(b) { g(&a[b.len()..]); } }",
        "fn f(a: &str) { if !a.starts_with(HEAD) { return; } g(&a[HEAD.len()..]); }",
    ] {
        assert_eq!(kept(body), 1, "{body}");
    }
    for body in [
        "fn f(a: &str) { if let Some(i) = a.find('x') { g(&a[i + 2..]); } }",
        "fn f(a: &str) { if let Some(i) = a.find('\u{e9}') { g(&a[i + 1..]); } }",
        "fn f(a: &str) { if let Some(i) = a.find('\u{e9}') { g(&a[..=i]); } }",
        "fn f(a: &str) { if let Some(i) = a.find(|c| c == 'x') { g(&a[i + 1..]); } }",
        "fn f(a: &str, b: &str) { if let Some(i) = a.find('x') { g(&b[i..]); } }",
        "fn f(a: &str) { if let Some(i) = a.find('x') { g(a[i]); } }",
        "fn f(a: &str) { if let Some(i) = a.find('x') { let a = h(); g(&a[i..]); } }",
        "fn f(a: &str) { if let Some(mut i) = a.find('x') { i += 1; g(&a[i..]); } }",
        "fn f(mut a: String) { if let Some(i) = a.find('x') { a.clear(); g(&a[i..]); } }",
        "fn f(a: &str) { if let (Some(i), Some(j)) = (a.find('x'), a.find('y')) { g(&a[i..j]); } }",
        "fn f(a: &str) { if let Some(i) = a.find('x') { let (Some(i), _) = h() else { return; }; g(&a[i..]); } }",
        "fn f(a: &str) { if a.starts_with(\"abc\") { g(&a[4..]); } }",
        "fn f(a: &str) { if a.starts_with(\"\u{e9}\") { g(&a[1..]); } }",
        "fn f(a: &str, b: &str, c: &str) { if a.starts_with(b) { g(&a[c.len()..]); } }",
        "fn f(a: &str, mut b: &str) { if a.starts_with(b) { b = h(); g(&a[b.len()..]); } }",
        "fn f(a: &str, mut b: String) { if a.starts_with(b) { b.push('x'); g(&a[b.len()..]); } }",
        "fn f(a: &str, b: &str) { if b.starts_with(a) { g(&a[b.len()..]); } }",
        "fn f(a: &str, b: &str) { if !a.starts_with(b) { g(&a[b.len()..]); } }",
        "fn f(a: &str, b: &str) { if h() || a.starts_with(b) { g(&a[b.len()..]); } }",
    ] {
        assert_eq!(kept(body), 0, "{body}");
    }
}

#[test]
fn neighbours_and_equal_lengths() {
    for body in [
        "fn f(a: &[u8], b: &[u8]) { if a.len() != b.len() || a.is_empty() { return; } g(b[0]); }",
        "fn f(a: &[u8], b: &[u8]) { if a.len() == b.len() { if a.len() > 1 { g(b[1]); } } }",
        "fn f(a: &[u8]) { for i in 1..a.len() { g(a[i - 1]); } }",
        "fn f(a: &[u8]) { if a.is_empty() { return; } for i in 0..a.len() - 1 { g(a[i + 1]); } }",
        "fn f(a: &[u8], i: usize) { if i + 2 < a.len() { g(a[i + 1]); } }",
        "fn f(a: &[u8], i: usize) { if i + 2 < a.len() { g(a[i]); } }",
    ] {
        assert_eq!(kept(body), 1, "{body}");
    }
    for body in [
        "fn f(a: &[u8], b: &[u8]) { if a.len() != b.len() { if a.len() > 1 { g(b[1]); } } }",
        "fn f(a: &[u8], mut b: Vec<u8>) { if a.len() == b.len() { b.pop(); if a.len() > 1 { g(b[1]); } } }",
        "fn f(a: &[u8], b: &[u8], c: &[u8]) { if a.len() == b.len() { let b = c; if a.len() > 1 { g(b[1]); } } }",
        "fn f(a: &[u8]) { for i in 0..a.len() { g(a[i - 1]); } }",
        "fn f(a: &[u8]) { for i in 1..a.len() { g(a[i - 2]); } }",
        "fn f(a: &[u8]) { for i in 1..a.len() { g(a[i + 1]); } }",
        "fn f(a: &[u8]) { if a.is_empty() { return; } for i in 0..a.len() - 1 { g(a[i + 2]); } }",
        "fn f(a: &[u8], mut i: usize) { if i + 1 < a.len() { i += 1; g(a[i + 1]); } }",
        "fn f(a: &[u8], i: usize) { if i + 1 < a.len() { let i = h(); g(a[i]); } }",
        "fn f(a: &mut Vec<u8>, i: usize) { if i + 1 < a.len() { a.pop(); g(a[i + 1]); } }",
        "fn f(a: &[u8]) { for mut i in 1..a.len() { i = 0; g(a[i - 1]); } }",
    ] {
        assert_eq!(kept(body), 0, "{body}");
    }
}

#[test]
fn a_piece_has_the_length_it_was_cut_to() {
    for body in [
        "fn f(a: &[u8]) { let b = &a[..4]; g(b[3]); }",
        "fn f(a: &[u8]) { let b = &a[2..4]; g(b[1]); }",
        "const N: usize = 8; fn f(a: &[u8], i: usize) { let b = &a[i..i + N]; g(b[7]); }",
        "fn f(a: &[u8]) { h(&a[..4]); h(&a[..5]); } fn h(b: &[u8]) { g(b[3]); }",
    ] {
        assert_eq!(kept(body), 1, "{body}");
    }
    for body in [
        "fn f(a: &[u8]) { let b = &a[..4]; g(b[4]); }",
        "fn f(a: &[u8]) { let b = &a[2..4]; g(b[2]); }",
        "fn f(a: &[u8]) { let b = &a[2..]; g(b[0]); }",
        "fn f(a: &[u8], i: usize, j: usize) { let b = &a[i..j + 4]; g(b[0]); }",
        "fn f(a: &[u8]) { let b = &a[..4]; let b = &a[..1]; g(b[3]); }",
        "fn f(a: &[u8]) { h(&a[..4]); h(&a[..3]); } fn h(b: &[u8]) { g(b[3]); }",
        "fn f(a: &[u8]) { h(&a[..4]); h(a); } fn h(b: &[u8]) { g(b[3]); }",
    ] {
        assert_eq!(kept(body), 0, "{body}");
    }
}

#[test]
fn what_is_lent_keeps_its_length() {
    let lent = "impl C { fn parts(&self) -> &[u8] { h() } fn hold(&mut self) -> &mut Vec<u8> { h() } fn all(&self) -> Vec<u8> { h() } fn any<T>(&self) -> T { h() } }";
    for body in [
        "fn f(c: &C) { let a = c.parts(); if a.is_empty() { return; } h(a); g(a[0]); }",
        "fn f(c: &C, d: &C) { let (a, b) = (c.parts(), d.parts()); if a.len() != 2 { return; } h((a, b)); g(a[1]); }",
        "fn f(c: &C) { let a = c.all(); if a.is_empty() { return; } h(a); g(a[0]); }",
        "fn f(m: Option<Vec<u8>>) { if let Some(m) = m.filter(|m| m.len() == 16) { g(m[15]); } }",
        "fn f(a: &[u8]) { let b = vec![0; a.len()]; let Some(i) = a.iter().position(|x| h(x)) else { return; }; g(b[i]); }",
        "fn f(a: &[u8]) { let mut b = vec![0; a.len()]; for i in 0..a.len() { b[i] = 1; } }",
        "fn f() { for i in 0..3 { g([1, 2, 3][i]); } }",
        "fn f(m: Option<Vec<u8>>) { let Some(a) = m.filter(|m| m.len() >= 2) else { return; }; g(a[1]); }",
    ] {
        assert_eq!(kept(&format!("{lent} {body}")), 1, "{body}");
    }
    for body in [
        "fn f(c: &mut C) { let a = c.hold(); if a.is_empty() { return; } h(a); g(a[0]); }",
        "fn f(c: &C) { let mut a = c.parts(); if a.is_empty() { return; } h(&mut a); g(a[0]); }",
        "fn f(c: &C) { let mut a = c.all(); if a.is_empty() { return; } h(&mut a); g(a[0]); }",
        "fn f(c: &C) { let a = c.any(); if a.is_empty() { return; } h(a); g(a[0]); }",
        "fn f(a: &[u8]) { let mut b = vec![0; a.len()]; b.pop(); for i in 0..a.len() { b[i] = 1; } }",
        "fn f(a: &[u8]) { let mut b = vec![0; a.len()]; for i in 0..a.len() { b.pop(); b[i] = 1; } }",
        "fn f(mut a: Vec<u8>) { let b = vec![0; a.len()]; a.push(1); for i in 0..a.len() { g(b[i]); } }",
        "fn f() { for i in 0..4 { g([1, 2, 3][i]); } }",
        "fn f(c: &C) { let a = c.other(); if a.is_empty() { return; } h(a); g(a[0]); }",
        "fn f(c: &C) { let a = c.parts(); if a.is_empty() { return; } let a = h(); g(a[0]); }",
        "fn f(m: Option<Vec<u8>>) { if let Some(m) = m.filter(|m| m.len() == 16) { g(m[16]); } }",
        "fn f(m: Option<Vec<u8>>) { if let Some(m) = m.filter(|m| m.len() != 16) { g(m[0]); } }",
        "fn f(m: Option<Vec<u8>>, n: &[u8]) { if let Some(m) = m.filter(|m| n.len() == 16) { g(m[0]); } }",
        "fn f(m: Option<Vec<u8>>) { if let Some(m) = m.filter(|m| m.len() == 16 || h()) { g(m[0]); } }",
    ] {
        assert_eq!(kept(&format!("{lent} {body}")), 0, "{body}");
    }
}
