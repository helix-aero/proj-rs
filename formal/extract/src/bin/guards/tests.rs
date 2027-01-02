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
        "fn f(i: usize) -> usize { if i > 0 { i - 2 } else { 0 } }",
        "fn f(a: &[u8], mut i: usize) { if i < a.len() { i = h(); g(i + 1); } }",
        "fn f(a: &[u8]) -> usize { a.len() + odd!(1 + 1) }",
    ] {
        assert_eq!(fitting(body), 0, "{body}");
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

fn held(good: &[&str], bad: &[&str]) {
    for body in good {
        assert_eq!(kept(body), 1, "{body}");
    }
    for body in bad {
        assert_eq!(kept(body), 0, "{body}");
    }
}

#[test]
fn two_indices_that_begin_together_are_told_apart() {
    let functions = [parse("fn f(a: &[Vec<u8>], i: usize) { if a[i].len() > 1 { g(a[i][1]); } }")];
    let found: Vec<_> = sites(&functions, &known_reads(&functions))[0].indices.iter().copied().collect();
    assert_eq!(found, [((1, 55), (1, 62))]);
}

#[test]
fn two_indices_in_one() {
    for body in [
        "struct S { m: [[u8; 3]; 2] } fn f(s: &S) -> u8 { s.m[1][2] }",
        "fn f(a: &[u8]) { let v: Vec<usize> = (0..a.len()).collect(); for p in 0..v.len() { h(a[v[p]]); } }",
    ] {
        assert_eq!(kept(body), 2, "{body}");
    }
    for body in [
        "struct S { m: [[u8; 2]; 3] } fn f(s: &S) -> u8 { s.m[1][2] }",
        "fn f(a: &[u8]) { let v: Vec<usize> = (0..=a.len()).collect(); for p in 0..v.len() { h(a[v[p]]); } }",
        "fn f(a: &[u8], b: &[u8]) { let v: Vec<usize> = (0..a.len()).collect(); for p in 0..v.len() { h(b[v[p]]); } }",
    ] {
        assert_eq!(kept(body), 1, "{body}");
    }
}

#[test]
fn a_type_gives_the_length() {
    held(
        &[
            "fn f(a: &[u8; 3]) -> u8 { a[2] }",
            "fn f(a: &mut [u8; 3]) -> u8 { h(a); a[2] }",
            "const N: usize = 6; const M: usize = N + 1; fn f(a: &[u8; M]) { for l in 1..=N { g(a[l]); } }",
            "const N: i64 = 18; const A: [u8; 19] = h(); fn f() -> u8 { A[N as usize] }",
            "const A: [u8; 23] = h(); fn f() { for i in 0..23 { g(A[i]); } }",
            "const K: usize = 6; fn f() -> u8 { const A: [u8; 5] = h(); let m = K / 2; A[m + 1] }",
            "struct S { v: [u8; 4] } fn f(s: &S, i: usize) -> u8 { s.v[i & 3] }",
            "struct S { v: [u8; 4] } fn f(s: &S, i: usize) -> u8 { s.v[i % 4] }",
            "fn f(i: usize) -> u8 { let a = [1, 2, 3, 4]; h(i); a[i & 3] }",
            "fn f() { let mut a = [0; 3]; h(&mut a); a[2] = 1; }",
            "fn f(x: u8) -> R { let c = |x: u8| -> Result<[u8; 3], E> { h(x) }; let a = c(x)?; g(a[2]); }",
            "fn h() -> [u8; 3] { k() } fn f() -> u8 { let a = h(); a[2] }",
        ][..],
        &[
            "fn f(a: &[u8; 3]) -> u8 { a[3] }",
            "fn f(a: &[u8; N]) -> u8 { a[2] }",
            "fn f<const N: usize>(a: &[u8; N]) -> u8 { a[2] }",
            "const N: usize = 3; fn f<const N: usize>(a: &[u8; N]) -> u8 { a[2] }",
            "const N: usize = 6; const M: usize = N; fn f(a: &[u8; M]) { for l in 1..=N { g(a[l]); } }",
            "const A: [u8; 22] = h(); fn f() { for i in 0..23 { g(A[i]); } }",
            "const A: [u8; 23] = h(); mod m { const A: [u8; 2] = h(); } fn f() -> u8 { A[2] }",
            "struct S { v: [u8; 4] } struct T { v: [u8; 2] } fn f(s: &S) -> u8 { s.v[3] }",
            "struct S { v: [u8; 4] } struct T { v: Vec<u8> } fn f(s: &S) -> u8 { s.v[3] }",
            "struct S { v: [u8; 4] } fn f(s: &S, i: usize) -> u8 { s.v[i & 4] }",
            "struct S { v: [u8; 4] } fn f(s: &S, i: usize) -> u8 { s.v[i % 5] }",
            "struct S { m: [[u8; 3]; 3] } fn f(s: &S, r: Range<usize>) -> u8 { s.m[r][0] }",
            "macro_rules! m { () => { struct T { v: [u8; 2] } } } struct S { v: [u8; 4] } fn f(s: &S) -> u8 { s.v[3] }",
            "fn f(a: &[u8; 3], b: &[u8]) -> u8 { let a = b; a[2] }",
            "fn f(a: &[u8; 3], b: &[u8]) -> u8 { if let Some(a) = k(b) { a[2] } else { 0 } }",
            "fn f(a: [u8; 3]) { h(|a: &[u8]| g(a[2])); }",
            "fn f(x: u8) -> R { let c = |x: u8| -> Result<[u8; 3], E> { h(x) }; let c = k(); let a = c(x)?; g(a[2]); }",
            "fn h() -> [u8; 3] { k() } fn f(h: fn() -> Vec<u8>) -> u8 { let a = h(); a[2] }",
            "fn h() -> [u8; 3] { k() } impl S { fn h() -> Vec<u8> { k() } } fn f() -> u8 { let a = h(); a[2] }",
            "fn h() -> [u8; 3] { k() } fn f() -> u8 { let mut a = vec![]; a = k(h()); a[2] }",
        ][..],
    );
}

#[test]
fn a_slice_keeps_its_length() {
    held(
        &[
            "fn f(a: &mut [u8], i: usize) { if i < a.len() { h(a); g(a[i]); } }",
            "fn f(a: &mut [S], i: usize) { if i < a.len() { h(&mut a[0].v); k(&mut a[h()]); g(a[i]); } }",
            "fn f(mut v: Vec<u8>) { for i in 0..v.len() { h(&mut v, i); } } fn h(a: &mut [u8], i: usize) { a[i] = 0; }",
            "fn f() { let mut v: Vec<u8> = Vec::new(); if v.len() > 2 { h(&mut v); g(v[2]); } } fn h(a: &mut [u8]) { k(a); }",
        ][..],
        &[
            "fn f(a: &mut Vec<u8>, i: usize) { if i < a.len() { h(a); g(a[i]); } }",
            "fn f(mut a: &mut [u8], i: usize) { if i < a.len() { h(&mut a); g(a[i]); } }",
            "fn f(mut a: &[u8], i: usize) { if i < a.len() { a = h(); g(a[i]); } }",
            "fn f(a: &mut [Vec<u8>], i: usize) { if !a[i].is_empty() { h(a); g(a[i][0]); } }",
            "fn f(mut v: Vec<u8>) { if v.len() > 2 { h(&mut v); g(v[2]); } } fn h(a: &mut Vec<u8>) { k(a); }",
            "fn f(mut v: Vec<u8>) { if v.len() > 2 { h(&mut v); g(v[2]); } } fn h(a: &mut [u8]) { k(a); } impl S { fn h(a: &mut Vec<u8>) { k(a); } }",
            "fn f(mut v: Vec<u8>) { if v.len() > 2 { std::h(&mut v); g(v[2]); } } fn h(a: &mut [u8]) { k(a); }",
            "fn f(mut v: Vec<u8>) { if v.len() > 2 { v.h(&mut v); g(v[2]); } } fn h(a: &mut [u8], b: &mut [u8]) { k(a); }",
        ][..],
    );
}

#[test]
fn a_range_of_a_list_stays_in_it() {
    held(
        &[
            "fn f(a: &[u8]) { if a.len() >= 2 { g(&a[2..]); } }",
            "fn f(a: &[u8], i: usize) { if i < a.len() { g(&a[i..]); } }",
            "fn f(a: &[u8], i: usize) { if i < a.len() { g(&a[i + 1..]); } }",
            "fn f(a: &[u8], i: usize) { if i + 2 < a.len() { g(&a[i + 1..i + 3]); } }",
            "fn f(a: &[u8], n: usize) { if a.len() < n { return; } g(&a[..n]); }",
            "fn f(a: &[u8], n: usize) { if n <= a.len() { g(&a[n..]); } }",
            "fn f(a: &[u8]) { let n = a.len().min(h()); g(&a[..n]); }",
            "fn f(a: &[u8]) { let n = h().min(a.len()); g(&a[a.len() - n..]); }",
            "fn f(a: &[u8]) { g(&a[..a.len().min(h())]); }",
            "fn f(a: &[u8]) { let end = a.iter().position(|x| *x == 0).unwrap_or(a.len()); g(&a[..end]); }",
            "fn f(a: &[u8]) -> Option<u8> { let end = a.windows(4).position(|x| h(x))?; g(&a[end + 4..]); }",
            "fn f(a: &str) { if a.len() > 2 { g(&a.as_bytes()[..3]); } }",
            "fn f(a: String) { let b = a.as_bytes(); if a.len() > 2 { g(&b[..3]); } }",
            "fn f(a: &[u8]) { if let Some(x) = a.first() { g(&a[1..]); } }",
            "fn f(a: &[u8]) { if a.first() == Some(&b'x') { g(&a[1..]); } }",
            "fn f(v: R) { let (n, d): (usize, Vec<u8>) = v; if d.len() >= n { g(&d[..n]); } }",
        ][..],
        &[
            "fn f(a: &str) { if a.len() >= 2 { g(&a[2..]); } }",
            "fn f(a: &str, n: usize) { if n <= a.len() { g(&a[n..]); } }",
            "fn f(a: &str) { let n = a.len().min(4); g(&a[..n]); }",
            "fn f(a: S) { if a.len() >= 2 { g(&a[2..]); } }",
            "fn f(a: &[u8]) { if a.len() >= 2 { g(&a[3..]); } }",
            "fn f(a: &[u8], i: usize) { if i < a.len() { g(&a[i + 2..]); } }",
            "fn f(a: &[u8], i: usize) { if i < a.len() { g(&a[..=i + 1]); } }",
            "fn f(a: &[u8], i: usize, j: usize) { if i < a.len() && j < a.len() { g(&a[i..j]); } }",
            "fn f(a: &[u8], i: usize) { if i + 2 < a.len() { g(&a[i + 3..i + 1]); } }",
            "fn f(a: &[u8], n: usize) { if a.len() < n { g(&a[..n]); } }",
            "fn f(a: &[u8]) { let mut n = a.len().min(4); n += 1; g(&a[..n]); }",
            "fn f(a: &[u8], b: &[u8]) { let n = a.len().min(4); g(&b[..n]); }",
            "fn f(a: &[u8]) { let n = a.len().max(4); g(&a[..n]); }",
            "fn f(mut a: Vec<u8>) { let n = a.len().min(4); a.pop(); g(&a[..n]); }",
            "fn f(a: &[u8], b: &[u8]) { let end = a.iter().position(|x| *x == 0).unwrap_or(b.len()); g(&a[..end]); }",
            "fn f(a: &[u8]) { let end = a.iter().position(|x| *x == 0).unwrap_or(a.len()); g(a[end]); }",
            "fn f(a: &[u8]) -> Option<u8> { let end = a.windows(4).position(|x| h(x))?; g(&a[end + 5..]); }",
            "fn f(a: &[u8]) -> Option<u8> { let end = a.chunks(4).position(|x| h(x))?; g(&a[end + 4..]); }",
            "fn f(a: &[u8]) { if a.first() == None { g(&a[1..]); } }",
            "fn f(a: &[u8]) { if a.first() != Some(&b'x') { g(&a[1..]); } }",
            "fn f(mut a: Vec<u8>) { if a.first().copied() == Some(h(&mut a)) { g(&a[1..]); } }",
            "fn f(m: &Map) { if let Some(x) = m.get(i) { g(&m[i..]); } }",
        ][..],
    );
}

#[test]
fn a_loop_and_a_closure_count_from_the_first() {
    held(
        &[
            "fn f(a: &[u8]) { for p in a.windows(2) { g(p[1]); } }",
            "fn f(a: &[u8]) { for (i, p) in a.chunks_exact(4).enumerate() { g(p[3]); } }",
            "fn f(a: &[u8]) { a.windows(2).any(|p| h(p[1])); }",
            "fn f(a: &[u8]) { (0..a.len()).filter(|i| h(a[*i])).count(); }",
            "fn f(a: &[u8]) { (0..a.len()).map(|i| a[i]).sum(); }",
            "fn f(a: &[u8]) { a.iter().enumerate().filter_map(|(i, x)| h(&a[..i])).count(); }",
            "fn f(a: &[u8]) { for i in (0..a.len().saturating_sub(1)).rev() { g(a[i + 1]); } }",
            "fn f(a: &[u8]) { let b: Vec<u8> = a.iter().map(|x| h(x)).collect(); for i in 0..a.len() { g(b[i]); } }",
            "fn f(a: &[u8]) { let b = vec![0; a.len()]; let c = vec![0; 3]; for i in 0..a.len() { g(b[i]); } }",
            "fn f() { for (i, k) in [1, 2, 3].into_iter().enumerate() { let a = [0; 3]; g(a[i]); } }",
            "fn f(s: &S) { for c in &s.v { if c.w.len() < 2 { return; } h(c); g(&c.w[1]); } }",
        ][..],
        &[
            "fn f(a: &[u8]) { for p in a.windows(2) { g(p[2]); } }",
            "fn f(a: &[u8]) { for p in a.chunks(2) { g(p[1]); } }",
            "fn f(a: &[u8]) { for (p, i) in a.chunks_exact(4).enumerate() { g(p[3]); } }",
            "fn f(a: &[u8]) { a.chunks(2).any(|p| h(p[1])); }",
            "fn f(a: &[u8]) { (0..=a.len()).map(|i| a[i]).sum(); }",
            "fn f(a: &[u8]) { (0..a.len()).map(|i| i + 1).map(|i| a[i]).sum(); }",
            "fn f(mut a: Vec<u8>) { (0..a.len()).for_each(|i| { g(a[i]); a.pop(); }); }",
            "fn f(a: Vec<Vec<u8>>) { for (i, a) in a.iter().enumerate() { g(a[i]); } }",
            "fn f(a: Vec<Vec<u8>>) { a.iter().enumerate().any(|(i, a)| h(a[i])); }",
            "fn f(a: &[u8]) { a.iter().skip(1).enumerate().any(|(i, x)| h(a[i + 1])); }",
            "fn f(a: &[u8]) { for i in (0..a.len().saturating_sub(1)).rev() { g(a[i + 2]); } }",
            "fn f(a: &[u8]) { let b: Vec<u8> = a.iter().filter(|x| h(x)).map(k).collect(); for i in 0..a.len() { g(b[i]); } }",
            "fn f(a: &[u8]) { let b: Set<u8> = a.iter().map(|x| h(x)).collect(); for i in 0..a.len() { g(b[i]); } }",
            "fn f(a: &[u8]) { let mut b: Vec<u8> = a.iter().map(|x| h(x)).collect(); b.pop(); for i in 0..a.len() { g(b[i]); } }",
            "fn f() { for (i, k) in [1, 2, 3, 4].into_iter().enumerate() { let a = [0; 3]; g(a[i]); } }",
            "fn f(s: &mut S) { for c in &mut s.v { if c.w.len() < 2 { return; } h(c); g(&c.w[1]); } }",
            "fn f(s: &S) { for mut c in &s.v { if c.w.len() < 2 { return; } h(&mut c); g(&c.w[1]); } }",
        ][..],
    );
}

#[test]
fn an_option_holds_an_index() {
    held(
        &[
            "fn f(a: &[u8]) { a.iter().position(|x| h(x)).map(|i| a[i]); }",
            "fn f(a: &[u8]) { let n = a.iter().position(|x| h(x)); if let Some(i) = n { g(a[i]); } }",
            "fn f(a: &[u8]) { let n = a.iter().position(|x| h(x)); if let Some(i) = n.filter(|i| k(a[*i])) { g(i); } }",
            "fn f(a: &[u8]) { let mut n = None; for (i, x) in a.iter().enumerate() { if h(x) { n = Some(i); } } if let Some(i) = n { g(a[i]); } }",
            "fn f(a: &[u8]) { let mut n: Option<usize> = None; for (i, x) in a.iter().enumerate() { if n.is_none_or(|j| h(a[j])) { n = Some(i); } } }",
            "fn f(a: &[u8], i: usize) { if a.get(i).is_some_and(|x| h(x)) { g(a[i]); } }",
            "fn f(a: &[u8], i: usize) { let Some(x) = a.get(i + 1) else { return; }; g(a[i]); }",
            "fn f(a: &[u8], i: usize) { let (Some(j), Some(x)) = (i.checked_sub(1), a.get(i)) else { return; }; g(a[j]); }",
            "fn at(a: &[u8], x: u8) -> Option<usize> { a.iter().position(|y| *y == x) } fn f(a: &[u8]) { if let Some(i) = at(a, 3) { g(a[i]); } }",
            "fn at(x: u8) -> Option<usize> { match x { 4 => Some(0), 5 => Some(2), _ => None } } fn f() { let a = [0; 3]; let Some(i) = at(3) else { return; }; g(a[i]); }",
            "fn f(a: &[u8]) { h(a, a.iter().position(|x| k(x))); let n = a.iter().position(|x| k(x)); e(a, n); } fn e(a: &[u8], n: Option<usize>) { if let Some(i) = n { g(a[i]); } }",
            "fn f(m: Option<Vec<u8>>) { m.filter(|m| m.len() == 2 && h(m)).map(|n| n[1]); }",
        ][..],
        &[
            "fn f(a: &[u8], b: &[u8]) { a.iter().position(|x| h(x)).map(|i| b[i]); }",
            "fn f(a: &[u8]) { a.iter().position(|x| h(x)).map(|i| a[i + 1]); }",
            "fn f(a: &[u8]) { a.iter().position(|x| h(x)).or(k()).map(|i| a[i]); }",
            "fn f(a: &[u8]) { a.iter().position(|x| h(x)).map(|i| i + 1).map(|i| a[i]); }",
            "fn f(a: &[u8]) { a.iter().position(|x| h(x)).unwrap_or_else(|i| a[i]); }",
            "fn f(mut a: Vec<u8>) { let n = a.iter().position(|x| h(x)); a.pop(); if let Some(i) = n { g(a[i]); } }",
            "fn f(mut a: Vec<u8>) { if let Some(i) = a.iter().position(|x| h(x)).filter(|_| { a.clear(); true }) { g(a[i]); } }",
            "fn f(a: &[u8]) { let mut n = Some(7); for (i, x) in a.iter().enumerate() { if h(x) { n = Some(i); } } if let Some(i) = n { g(a[i]); } }",
            "fn f(a: &[u8]) { let mut n = None; for (i, x) in a.iter().enumerate() { if h(x) { n = Some(i + 1); } } if let Some(i) = n { g(a[i]); } }",
            "fn f(a: &[u8]) { let mut n = None; for (i, x) in a.iter().enumerate() { if h(x) { n = Some(i); } } n.replace(9); if let Some(i) = n { g(a[i]); } }",
            "fn f(a: &[u8]) { let mut n = None; h(&mut n); if let Some(i) = n { g(a[i]); } }",
            "fn f(a: &[u8], i: usize) { if a.get(i).is_none() { g(a[i]); } }",
            "fn f(a: &[u8], i: usize) { if !a.get(i).is_some_and(|x| h(x)) { g(a[i]); } }",
            "fn f(a: &[u8], i: usize) { let Some(x) = a.get(i) else { return; }; g(a[i + 1]); }",
            "fn f(a: &[u8], mut i: usize) { let Some(x) = a.get(i) else { return; }; i += 1; g(a[i]); }",
            "fn f(a: &[u8], i: usize) { if let Some(i) = a.get(i) { g(a[i]); } }",
            "fn f(a: &[u8], i: usize) { let (Some(j), Some(x)) = (i.checked_sub(1), a.get(i)) else { return; }; g(a[j + 2]); }",
            "fn at(a: &[u8], x: u8) -> Option<usize> { h(); a.iter().position(|y| *y == x) } fn f(a: &[u8]) { if let Some(i) = at(a, 3) { g(a[i]); } }",
            "fn at(a: &[u8], b: &[u8]) -> Option<usize> { a.iter().position(|y| *y == x) } fn f(a: &[u8], b: &[u8]) { if let Some(i) = at(b, a) { g(a[i]); } }",
            "fn at(x: u8) -> Option<usize> { match x { 4 => Some(0), 5 => Some(3), _ => None } } fn f() { let a = [0; 3]; let Some(i) = at(3) else { return; }; g(a[i]); }",
            "fn f(a: &[u8]) { let n = a.iter().position(|x| k(x)); e(a, n); e(a, k()); } fn e(a: &[u8], n: Option<usize>) { if let Some(i) = n { g(a[i]); } }",
            "fn f(m: Option<Vec<u8>>, l: &[u8]) { m.filter(|m| l.len() == 2).map(|n| n[1]); }",
            "fn f(m: Option<Vec<u8>>) { m.filter(|m| m.len() == 2 || h(m)).map(|n| n[1]); }",
            "fn f(m: Option<Vec<u8>>) { m.filter(|m| m.len() == 2).map(|n| h(n)).map(|n| n[1]); }",
        ][..],
    );
}

#[test]
fn a_list_of_indices() {
    held(
        &[
            "fn f(a: &[u8]) { let mut v = Vec::new(); for (i, x) in a.iter().enumerate() { v.push(i); } for i in v { g(a[i]); } }",
            "fn f(a: &[u8]) { let mut v = Vec::new(); for (i, x) in a.iter().enumerate() { v.push(i); } if let Some(i) = v.first().copied() { g(a[i]); } }",
            "fn f(a: &[u8]) { let mut v: Vec<usize> = (0..a.len()).collect(); v.drain(0..2); v.into_iter().map(|i| a[i]).sum(); }",
        ][..],
        &[
            "fn f(a: &[u8]) { let v: Vec<usize> = (0..a.len()).map(|i| i + 1).collect(); for i in v { g(a[i]); } }",
            "fn f(a: &[u8]) { let v: Vec<usize> = (0..=a.len()).collect(); for i in v { g(a[i]); } }",
            "fn f(a: &[u8]) { let mut v = Vec::new(); for (i, x) in a.iter().enumerate() { v.push(i); } v.push(9); for i in v { g(a[i]); } }",
            "fn f(a: &[u8]) { let mut v = Vec::new(); for (i, x) in a.iter().enumerate() { v.push(i); } v.extend(h()); for i in v { g(a[i]); } }",
            "fn f(a: &[u8]) { let mut v = Vec::new(); for (i, x) in a.iter().enumerate() { v.push(i); } for x in v.iter_mut() { *x += 1; } for i in v { g(a[i]); } }",
            "fn f(a: &[u8]) { let mut v = Vec::new(); for (i, x) in a.iter().enumerate() { v.push(i); } h(&mut v); for i in v { g(a[i]); } }",
            "fn f(a: &[u8]) { let mut v = vec![0]; for (i, x) in a.iter().enumerate() { v.push(i); } for i in v { g(a[i]); } }",
            "fn f(mut a: Vec<u8>) { let v: Vec<usize> = (0..a.len()).collect(); a.pop(); for i in v { g(a[i]); } }",
        ][..],
    );
}

#[test]
fn a_test_written_in_other_words() {
    held(
        &[
            "fn f(a: &[u8]) { if matches!(a.len(), 2 | 3) { g(a[1]); } }",
            "fn f(a: &[u8]) { if !(2..=3).contains(&a.len()) { return; } g(a[1]); }",
            "fn f(a: &[u8]) { let n = a.len(); if n != 3 && n != 8 { return; } if n == 3 || h(a[7]) { k(); } }",
            "fn f(a: &[u8]) { match a.len() { 2 | 3 => g(a[1]), _ => {} } }",
            "fn f(a: &[u8]) { let [x, y, ..] = a else { return; }; g(a[1]); }",
            "fn f(a: &[u8], b: &[u8]) { if let ([x], [y, z]) = (a, b) { g(b[1]); } }",
            "fn f(a: &[u8]) { let many = a.len() > 1; if many && h() { g(a[1]); } }",
            "fn f(a: &[u8], i: usize) { let last = a.len() - 1; if i < a.len() && i != last { g(a[i + 1]); } }",
            "fn f(a: &[u8]) { if a.len() < 2 { return; } let last = a.len() - 1; g(a[last]); }",
            "fn f(a: &[u8], i: usize) { if i < a.len() { if i == 0 { return; } g(a[i - 1]); } }",
            "fn f(a: &[u8]) { let mut i = 0; while i < a.len() { let p = if i == 0 { h() } else { a[i - 1] }; i += 1; } }",
            "fn f(a: &[u8], i: usize) { if i + 1 != a.len() { return; } g(a[i]); }",
            "fn f(a: &[u8], i: usize) { if i < a.len() { (i > 0).then(|| a[i - 1]); } }",
            "fn f(mut i: i64) { let a = [0; 4]; if i < 0 || i >= 3 { return; } loop { g(a[(i + 1) as usize]); i -= 1; if !(0..3).contains(&i) { return; } } }",
            "fn f(x: u8) { let a = [0; 23]; let mut n = 23usize; for i in 0..23 { if h(i) { n = i; break; } } if n == 23 { return; } g(a[n]); }",
            "fn f() { let a = [0; 3]; for i in 0..3 { let n = if i == 2 { 0 } else { i + 1 }; g(a[n]); } }",
            "fn f(m: i32) -> R { let a = [0; 12]; if !(1..=12).contains(&m) { return None; } let i = usize::try_from(m - 1).ok()?; g(a[i]); }",
            "fn f(a: &mut Vec<u8>) { if a.len() < 2 { return; } a.insert(0, 3); g(a[1]); }",
        ][..],
        &[
            "fn f(a: &[u8]) { if matches!(a.len(), 1 | 3) { g(a[1]); } }",
            "fn f(a: &[u8]) { if !matches!(a.len(), 2 | 3) { g(a[1]); } }",
            "fn f(a: &[u8]) { if matches!(a.len(), 2 | _) { g(a[1]); } }",
            "fn f(a: &[u8]) { if (2..=3).contains(&a.len()) { return; } g(a[1]); }",
            "fn f(a: &[u8]) { let n = a.len(); if n != 3 && n != 8 { return; } if n == 8 || h(a[7]) { k(); } }",
            "fn f(a: &[u8]) { let n = a.len(); if n != 3 || n != 8 { if n == 3 || h(a[7]) { k(); } } }",
            "fn f(a: &[u8]) { match a.len() { 2 | 3 => {} _ => g(a[1]) } }",
            "fn f(a: &[u8]) { let [x, ..] = a else { return; }; g(a[1]); }",
            "fn f(a: &[u8], b: &[u8]) { if let ([x], [y, z]) = (a, b) { g(a[1]); } }",
            "fn f(mut a: Vec<u8>) { let many = a.len() > 1; a.pop(); if many { g(a[1]); } }",
            "fn f(a: &[u8]) { let mut many = a.len() > 1; many = true; if many { g(a[1]); } }",
            "fn f(a: &[u8]) { let many = a.len() > 1 || h(); if many { g(a[1]); } }",
            "fn f(a: &[u8], i: usize) { let last = a.len() - 1; if i != last { g(a[i + 1]); } }",
            "fn f(a: &[u8], i: usize) { let last = a.len() - 1; if i < a.len() && i == last { g(a[i + 1]); } }",
            "fn f(mut a: Vec<u8>, i: usize) { let last = a.len() - 1; if i < a.len() { a.push(1); if i != last { g(a[i + 1]); } } }",
            "fn f(a: &[u8]) { let last = a.len() - 1; g(a[last]); }",
            "fn f(mut a: Vec<u8>) { if a.len() < 2 { return; } let last = a.len() - 1; a.pop(); g(a[last]); }",
            "fn f(i: i64) { let a = [0; 4]; if i != 0 && i < 4 { g(a[i as usize]); } }",
            "fn f(mut i: i64) { let a = [0; 4]; if i >= 4 { return; } g(a[i as usize]); }",
            "fn f(mut i: i64) { let a = [0; 4]; if i < 0 || i >= 3 { return; } loop { g(a[(i + 1) as usize]); i += 1; } }",
            "fn f(x: u8) { let a = [0; 23]; let mut n = 23usize; for i in 0..23 { if h(i) { n = i; break; } } g(a[n]); }",
            "fn f() { let a = [0; 3]; for i in 0..3 { let n = if i == 1 { 0 } else { i + 1 }; g(a[n]); } }",
            "fn f(m: i32) -> R { let a = [0; 11]; if !(1..=12).contains(&m) { return None; } let i = usize::try_from(m - 1).ok()?; g(a[i]); }",
            "fn f(a: &mut Vec<u8>) { let mut n = 0; loop { n = n + 1; if h() { break; } } let b = [0; 9]; g(b[n]); }",
            "fn f(a: &mut Vec<u8>) { if a.len() < 2 { return; } a.truncate(1); g(a[1]); }",
        ][..],
    );
}

#[test]
fn a_closure_called_with_numbers() {
    held(
        &[
            "struct S { m: [u8; 3] } fn f(s: &S) { let r = |i: usize| s.m[i]; g(r(0), r(2)); }",
            "fn f() { let a = [0; 3]; let r = |x, i| k(x, a[i]); g(r(7, 0), r(9, 2)); }",
        ][..],
        &[
            "struct S { m: [u8; 3] } fn f(s: &S) { let r = |i: usize| s.m[i]; g(r(0), r(3)); }",
            "struct S { m: [u8; 3] } fn f(s: &S, n: usize) { let r = |i: usize| s.m[i]; g(r(0), r(n)); }",
            "struct S { m: [u8; 3] } fn f(s: &S) { let r = |i: usize| s.m[i]; g(r(0), h(&r)); }",
            "struct S { m: [u8; 3] } fn f(s: &S) { let r = |i: usize| s.m[i]; g(r(0), (4..5).map(r)); }",
            "struct S { m: [u8; 3] } fn f(s: &S) { let r = |i: usize| s.m[i]; g(r(0)); odd!(r(9)); }",
        ][..],
    );
}

#[test]
fn a_text_is_cut_at_both_ends() {
    held(
        &[
            "fn f(a: &str) { let end = a.find('x').unwrap_or(a.len()); g(&a[..end]); }",
            "fn f(a: &str) { if a.len() > 1 && a.starts_with('(') && a.ends_with(')') { g(&a[1..a.len() - 1]); } }",
            "fn f(a: &str) { if let Some(i) = a.rfind(\" (\") { if a.ends_with(')') { g(&a[i + 2..a.len() - 1]); } } }",
            "fn f(a: &str) { if let Some(i) = a.find(\"=\\\"\") { g(&a[..=i]); } }",
            "fn f(a: &str) { if let Some(i) = a.find(\"=\\\"\") { g(&a[i + 1..]); } }",
            "const P: &str = \"x: \"; fn f(a: &str) { if let Some(i) = a.find(P) { g(&a[i + P.len()..]); } }",
            "fn f(a: &str, b: &str) -> Option<u8> { let i = a.find(b)? + b.len(); g(&a[i..]); }",
            "fn f(a: &str, i: usize, b: &str) -> Option<u8> { let i = a.find(b)? + b.len(); let j = h(&a[i..]) + 1; }",
            "fn f(a: &str, b: &str) { if a.get(..b.len()).is_some_and(|x| h(x)) { g(&a[b.len()..]); } }",
            "fn f(a: &str, b: &str) { a.get(..b.len()).filter(|x| h(x)).map(|_| &a[b.len()..]); }",
            "fn f(a: &str) { let head: String = a.chars().take_while(|c| h(c)).collect(); g(&a[head.len()..]); }",
            "fn f(a: &str) { match a.chars().next() { Some('=' | 'x') => g(&a[1..]), _ => {} } }",
            "fn f(a: &str) { if a.to_ascii_lowercase().starts_with(\"zone \") { g(&a[\"zone \".len()..]); } }",
            "fn f(a: &str) { if let Some(r) = a.strip_prefix(['-', '+']) { g(&a[..1]); } }",
            "fn f(a: &str) { let mut a = a.trim(); let c = a.starts_with('@'); if c { a = &a[1..]; } }",
        ][..],
        &[
            "fn f(a: &str, b: &str) { let end = a.find('x').unwrap_or(b.len()); g(&a[..end]); }",
            "fn f(a: &str) { let end = a.find('x').unwrap_or(0) + 1; g(&a[..end]); }",
            "fn f(a: &str) { if a.starts_with('(') && a.ends_with(')') { g(&a[1..a.len() - 1]); } }",
            "fn f(a: &str) { if a.len() > 1 && a.starts_with('(') { g(&a[1..a.len() - 1]); } }",
            "fn f(a: &str) { if a.len() > 1 && a.starts_with('(') && a.ends_with('\u{e9}') { g(&a[1..a.len() - 1]); } }",
            "fn f(a: &str) { if let Some(i) = a.rfind(\" )\") { if a.ends_with(')') { g(&a[i + 2..a.len() - 1]); } } }",
            "fn f(a: &str) { if let Some(i) = a.rfind(\" (\") { g(&a[i + 2..a.len() - 1]); } }",
            "fn f(a: &str) { if let Some(i) = a.find(\"\u{e9}\\\"\") { g(&a[..=i]); } }",
            "fn f(a: &str, p: &str) { if let Some(i) = a.find(p) { g(&a[..=i]); } }",
            "fn f(a: &str, mut p: String) { if let Some(i) = a.find(&p) { p.push('x'); g(&a[i + p.len()..]); } }",
            "fn f(a: &str, p: &str, q: &str) { if let Some(i) = a.find(p) { g(&a[i + q.len()..]); } }",
            "fn f(a: &str, p: [char; 3]) { if let Some(i) = a.find(p) { g(&a[i + p.len()..]); } }",
            "fn f(a: &str, b: &str, c: &str) -> Option<u8> { let i = a.find(b)? + c.len(); g(&a[i..]); }",
            "fn f(a: &str, b: &str) -> Option<u8> { let i = a.find(b)?; let j = a.find('x')?; g(&a[i..j]); }",
            "fn f(a: &str, b: &str) { if a.get(..b.len()).is_none() { g(&a[b.len()..]); } }",
            "fn f(a: &str, b: &str) { if a.get(b.len()..).is_some_and(|x| h(x)) { g(&b[..a.len()]); } }",
            "fn f(a: &str, b: &str) { let head: String = a.chars().take_while(|c| h(c)).collect(); g(&b[head.len()..]); }",
            "fn f(a: &str) { let head: String = a.chars().filter(|c| h(c)).collect(); g(&a[head.len()..]); }",
            "fn f(a: &str) { let mut head: String = a.chars().take_while(|c| h(c)).collect(); head.push('x'); g(&a[head.len()..]); }",
            "fn f(a: &str) { match a.chars().next() { Some('=' | '\u{e9}') => g(&a[1..]), _ => {} } }",
            "fn f(a: &str) { match a.chars().next() { Some('=') => {} _ => g(&a[1..]) } }",
            "fn f(a: &str) { if a.to_lowercase().starts_with(\"zone \") { g(&a[\"zone \".len()..]); } }",
            "fn f(a: &str) { if let Some(r) = a.strip_prefix(['-', '\u{e9}']) { g(&a[..1]); } }",
            "fn f(a: &str) { let mut a = a.trim(); let c = a.starts_with('@'); a = h(); if c { a = &a[1..]; } }",
        ][..],
    );
}

#[test]
fn what_is_in_memory_can_be_counted() {
    for body in [
        "fn f(a: &[u8], b: &str) -> usize { a.len() + b.len() }",
        "fn f(a: &[u8], b: &str) -> usize { h(a.len() + 2) }",
        "fn f(a: &[u8], n: usize) { if n < a.len() { h(n + a.len()); } }",
        "fn f(a: S) { for (i, x) in a.v().iter().enumerate() { g(i + 1); } }",
        "fn f(a: &str) { for (i, x) in a.split(',').enumerate() { g(i + 1); } }",
        "fn f(a: &str, n: usize) { if a.len() < n { g(n - a.len()); } }",
        "fn f(a: &str, n: usize) { let k = a.len(); if k >= n { return; } g(n - k); }",
        "fn f(a: &[u8], b: bool) -> usize { a.len() + usize::from(b) }",
        "fn f(m: i32) -> i32 { if m < 1 || h() { return 0; } m - 1 }",
    ] {
        assert_eq!(fitting(body), 1, "{body}");
    }
    assert_eq!(fitting("fn f(a: &[u8]) { let mut i = 0; while i < a.len() { i += 1; i += 1; } }"), 2);
    assert_eq!(fitting("fn f(a: &[u8], b: &[u8]) -> usize { a.len() + b.len() + 1 }"), 2);
    for body in [
        "fn f(a: &[u8], n: usize) -> usize { a.len() + n }",
        "fn f(a: &[u8]) -> usize { a.len() * 3 }",
        "fn f(n: usize) { for (i, x) in (n..).enumerate() { g(i + 1); } }",
        "fn f(n: u8) { if n < 200 { g(n + 100); } }",
        "fn f(a: &str, n: usize) { if a.len() > n { g(n - a.len()); } }",
        "fn f(a: &str, n: usize) { if a.len() != n { g(n - a.len()); } }",
        "fn f(a: &str, b: &str, n: usize) { if a.len() < n { g(n - b.len()); } }",
        "fn f(a: &str, mut n: usize) { if a.len() < n { n = 0; g(n - a.len()); } }",
        "fn f(mut a: String, n: usize) { if a.len() < n { a.push('x'); g(n - a.len()); } }",
        "fn f(m: i32) -> i32 { if m < 1 || h() { return 0; } m - 2 }",
        "fn f(m: i32) -> i32 { if m > 9 { return 0; } m - 1 }",
        "fn f(m: i32) -> i32 { if m == 0 { return 0; } m - 1 }",
        "fn f(a: &[u8], mut i: usize) { loop { i += 1; if h() { return; } } }",
    ] {
        assert_eq!(fitting(body), 0, "{body}");
    }
    assert_eq!(fitting("fn f(a: &[u8], i: usize) { if i < a.len() { g(i + 1 + 1); } }"), 2);
    assert_eq!(fitting("fn f(a: &[u8], b: &[u8], c: &[u8]) -> usize { a.len() + b.len() + c.len() }"), 1);
    assert_eq!(fitting("fn f(a: &[u8]) { let mut i = 0; while i < a.len() { i += 1; } }"), 1);
}

#[test]
fn an_index_that_moves() {
    held(
        &["fn f(a: &[u8], mut i: usize) { if i + 2 < a.len() { i += 2; g(a[i]); } }", "fn f(a: &[u8], mut i: usize) { if i < a.len() { i += 1; g(&a[i..]); } }"][..],
        &[
            "fn f(a: &[u8], mut i: usize) { if i + 2 < a.len() { i += 3; g(a[i]); } }",
            "fn f(a: &[u8], mut i: usize, n: usize) { if i + 2 < a.len() { i += n; g(a[i]); } }",
            "fn f(a: &[u8], mut i: usize) { if i + 2 < a.len() { i *= 2; g(a[i]); } }",
            "fn f(a: &[u8], mut i: usize) { if i + 2 < a.len() { i += 2; i += 1; g(a[i]); } }",
            "fn f(a: &str, mut i: usize) { if i < a.len() { i += 1; g(&a[i..]); } }",
        ][..],
    );
}

#[test]
fn a_name_is_not_the_one_it_hides() {
    held(
        &[
            "fn f(a: &[u8], i: usize) { if i < a.len() { if let Some(j) = h() { k(j); } g(a[i]); } }",
            "const N: usize = 4; fn f() { let a = [0; N]; g(a[3]); }",
        ][..],
        &[
            "fn f(a: &[u8], i: usize) { if let Some(i) = a.iter().position(|x| h(x)) { k(i); } else { return; } g(a[i]); }",
            "fn f(a: &[u8], i: usize) { match a.iter().position(|x| h(x)) { Some(i) => k(i), None => return } g(a[i]); }",
            "fn f(i: usize) { let a = [0; 3]; loop { let i = 1; break; } g(a[i]); }",
            "fn f(i: usize) { let a = [0; 3]; loop { let i = 1; if h() { break; } } g(a[i]); }",
            "fn f(mut i: usize) { let a = [0; 3]; if i > 2 { return; } loop { g(a[i]); i = h(); { let i = 1; if k() { continue; } } return; } }",
            "fn f(mut i: usize) { let a = [0; 3]; if i > 2 { return; } loop { g(a[i]); i = h(); for i in 0..2 { k(i); } } }",
            "fn f(mut a: Vec<u8>) { for i in 0..a.len() { g(a[i]); a.pop(); for i in 0..a.len() { k(); } } }",
            "fn f(a: &[Vec<u8>], i: usize) { a.get(i).map(|a| h(a[i])); }",
            "fn f(a: &[u8], b: &[u8]) { if a.len() > 1 { h().map(|a| g(a[1])); } }",
            "fn f(mut a: Vec<u8>) { let n = a.iter().position(|x| h(x)).filter(|_| { a.clear(); a.iter().position(|x| h(x)); true }); if let Some(i) = n { g(a[i]); } }",
            "use b::N; fn f() { let a = [0; N]; g(a[3]); } fn h() { const N: usize = 4; k(N); }",
            "use b::*; fn f() { let a = [0; N]; g(a[3]); } mod m { const N: usize = 4; }",
        ][..],
    );
}

#[test]
fn what_every_caller_holds_of_an_index() {
    held(
        &[
            "fn e(a: &[u8], i: usize) { g(a[i - 1]); } fn f(a: &[u8]) { for i in 1..a.len() { e(a, i); } }",
            "fn e(a: &mut [u8], i: usize) { g(a[i + 1]); } fn f(a: &mut [u8]) { let last = a.len() - 1; for i in 0..a.len() { if i != last { e(a, i); } } }",
            "fn e(a: &mut Vec<u8>, i: usize) { g(a[i]); } fn f(a: &mut Vec<u8>, i: usize) { if i < a.len() { e(&mut a, i); } }",
        ][..],
        &[
            "fn e(a: &[u8], i: usize) { g(a[i - 1]); } fn f(a: &[u8]) { for i in 0..a.len() { e(a, i); } }",
            "fn e(a: &[u8], i: usize) { g(a[i - 1]); } fn f(a: &[u8]) { for i in 1..a.len() { e(a, i); } for i in 0..a.len() { e(a, i); } }",
            "fn e(a: &mut [u8], i: usize) { g(a[i + 1]); } fn f(a: &mut [u8]) { for i in 0..a.len() { if i != 0 { e(a, i); } } }",
            "fn e(a: &mut Vec<u8>, i: usize) { a.pop(); g(a[i]); } fn f(a: &mut Vec<u8>, i: usize) { if i < a.len() { e(&mut a, i); } }",
            "fn e(a: &mut Vec<u8>, i: usize) { g(a[i]); } fn f(a: &mut Vec<u8>, i: usize) { if i < a.len() { e(&mut a, i); e(&mut a, i); } }",
        ][..],
    );
}

#[test]
fn what_is_written_elsewhere_changes_nothing_here() {
    held(
        &[
            "fn f(a: &mut Vec<u8>, s: &S) { if a.len() > 1 { *s.last() = h(); g(a[1]); } }",
            "fn f(a: &[u8], mut i: usize) { if i < a.len() { h(i); i.max(3); g(a[i]); } }",
            "struct Node; impl Node { fn child(&self) -> Option<&Node> { h() } } fn f(w: &Node) { if let Some(c) = w.child() { if c.v.is_empty() { return; } h(c); g(&c.v[0]); } }",
            "fn f(a: &[u8], n: usize) { g(&a[a.len().saturating_sub(n)..]); }",
            "fn f(r: R) { let (n, d): (usize, Vec<u8>) = r; if d.len() > 2 { g(&d[2..]); } }",
            "const N: i64 = 100; static A: [u8; 101] = h(); fn f() { g(A[N as usize]); }",
        ][..],
        &[
            "fn f(a: &mut Vec<u8>) { if a.len() > 1 { *a.all() = h(); g(a[1]); } }",
            "fn f(a: &mut Vec<u8>, s: &S) { if a.len() > 1 { *s.part(&mut a) = h(); g(a[1]); } }",
            "fn f(a: &[u8], mut i: usize) { if i < a.len() { h(&mut i); g(a[i]); } }",
            "fn f(a: &[u8], i: &mut usize) { if *i < a.len() { h(i); g(a[*i]); } }",
            "struct Node; impl Node { fn child(&mut self) -> Option<&mut Node> { h() } } fn f(w: &mut Node) { if let Some(c) = w.child() { if c.v.is_empty() { return; } h(c); g(&c.v[0]); } }",
            "struct Node; impl Node { fn child(&self) -> Option<&Node> { h() } } fn f(w: &Node) { if let Some(mut c) = w.child() { if c.v.is_empty() { return; } h(&mut c); g(&c.v[0]); } }",
            "fn f(a: &[u8], n: usize) { g(&a[n.saturating_sub(a.len())..]); }",
            "fn f(r: R) { let (n, d): (usize, S) = r; if d.len() > 2 { g(&d[2..]); } }",
            "const N: i64 = 300; static A: [u8; 101] = h(); fn f() { g(A[N as u8 as usize]); }",
            "fn f(a: &[u8], i: usize) { if i < a.len() { (i > 0 || h()).then(|| a[i - 1]); } }",
            "fn f(a: &[u8], i: usize) { if i < a.len() { (i == 0).then(|| a[i - 1]); } }",
        ][..],
    );
}

fn refused(bad: &[&str]) {
    held(&[], bad);
}

#[test]
fn the_values_of_a_tuple_are_read_one_by_one() {
    held(
        &[
            "fn f(a: &S, b: &S) { let (x, y) = (a.v.len(), b.v.len()); if x > 2 && y > 2 { g(a.v[2]); } }",
            "fn f(s: &[S], i: usize, j: usize) { let (p, c) = (&s[i].v, &s[j].v); if p.len() > 1 { g(c, p[1]); } }",
            "fn f(a: &[u8], b: &[u8]) { if a.len() > 2 { let (a, b) = (b, a); g(b[2]); } }",
            "fn f(a: Vec<u8>, c: Vec<u8>) { if a.len() > 2 { let (x, b) = (c, a); g(b[2]); } }",
            "fn f(s: &str) { let (b, n) = (s.as_bytes(), 1); if s.len() > 3 { g(b[3], n); } }",
        ],
        &[
            "fn f(mut a: Vec<u8>) { let (n, x) = (a.len(), a.pop()); if n > 2 { g(a[2]); } }",
            "fn f(a: &[u8], b: &[u8]) { let (n, a) = (a.len(), b); if n > 2 { g(a[2]); } }",
            "fn f(b: &str, c: &[u8]) { let (x, b) = (b.as_bytes(), c); if b.len() > 3 { g(x[3]); } }",
            "fn f(a: &[u8], c: &[u8]) { let (x, a) = (vec![0; a.len()], c); if a.len() > 3 { g(x[3]); } }",
            "fn f(mut a: Vec<u8>) { if a.len() > 2 { let (x, b) = (a.pop(), a); g(b[2]); } }",
            "fn f(a: &[u8], c: &[u8]) { let n = a.len(); let (n, x) = (c.len(), vec![0; n]); if c.len() > 3 { g(x[3]); } }",
            "fn f(a: &[u8; 4], mut i: usize) { i = 3; let (x, j) = ({ i += 5; 1 }, i); g(a[j]); }",
            "fn f(a: &[Vec<u8>], i: usize) { if a[i].len() > 1 { let (b, i) = (a, 0); g(b[i][1]); } }",
        ],
    );
}

#[test]
fn a_sum_in_place_is_read_in_both_orders() {
    held(
        &[
            "fn f(a: &mut Vec<u8>, b: u8) { if a.len() > 2 { a[2] += b; } }",
            "fn f(a: &mut [u8], i: usize) { if i < a.len() { a[i] *= 2; } }",
        ],
        &[
            "fn f(a: &mut Vec<u8>) { if a.len() > 2 { a[2] += a.pop().unwrap(); } }",
            "fn f(a: &mut [u8], mut i: usize) { if i < a.len() { a[i] += { i += 5; 1 }; } }",
            "fn f(a: &mut [T]) { a[2] += { assert!(a.len() > 2); 1 }; }",
        ],
    );
}

#[test]
fn a_number_minus_one_is_that_of_then() {
    held(
        &["fn f(a: &[u8], i: usize) { let o = i.checked_sub(1); if i < a.len() { if let Some(j) = o { g(a[j + 1]); } } }"],
        &[
            "fn f(a: &[u8], mut i: usize) { let o = i.checked_sub(1); i = 0; if i < a.len() { if let Some(j) = o { g(a[j + 1]); } } }",
            "fn f(a: &[u8], i: usize) { let o = i.checked_sub(1); let i = 0; if i < a.len() { if let Some(j) = o { g(a[j + 1]); } } }",
            "fn f(a: &[u8; 5], i: i32) { if i < 5 { if let Some(_) = i.checked_sub(1) { g(a[i as usize]); } } }",
        ],
    );
}

#[test]
fn what_is_not_understood_may_leave() {
    held(
        &["fn f(a: &[u8]) { loop { if a.len() > 3 { break; } h(); } g(a[3]); }"],
        &[
            "fn f(a: &[u8]) { loop { if a.len() > 3 { break; } out!(); } g(a[3]); }",
            "fn f(a: &[u8]) { loop { if a.len() > 3 { break; } unsafe { if h() { break; } } } g(a[3]); }",
            "fn e(a: &[u8]) { g(a[3]); } fn f(a: &[u8]) { loop { out!(); } e(a); } fn k(a: &[u8]) { if a.len() > 3 { e(a); } }",
        ],
    );
}

#[test]
fn a_slice_behind_a_mut_may_be_another() {
    held(
        &[
            "fn f(a: &mut [u8]) { if a.len() > 1 { h(a); g(a[1]); } }",
            "fn f(a: &mut &[u8]) { h(a); if a.len() > 1 { g(a[1]); } }",
            "fn f(a: &mut [u8; 2]) { let r = &mut *a; h(r); g(r[1]); }",
        ],
        &[
            "fn f(a: &mut &[u8]) { if a.len() > 1 { h(a); g(a[1]); } }",
            "fn f(a: &mut &mut [u8]) { if a.len() > 1 { h(a); g(a[1]); } }",
            "fn f(a: &mut &[u8], b: &mut [u8]) { if a.len() > 1 { a.read_exact(b); g(a[1]); } }",
            "fn f(s: &[u8]) { let mut s = s; let r = &mut s; if r.len() > 1 { h(r); g(r[1]); } }",
        ],
    );
}

#[test]
fn bytes_are_not_cut_as_a_text() {
    held(
        &[
            "fn f(s: &str) { if s.get(..2).is_some() { g(&s[2..]); } }",
            "fn f(s: &str, b: &str) { if s.starts_with(b) { g(&s[b.len()..]); } }",
            "fn f(s: &str) { if s.as_bytes().get(..2).is_some() { g(s.as_bytes()[1]); } }",
        ],
        &[
            "fn f(s: &str) { if s.as_bytes().get(..2).is_some() { g(&s[2..]); } }",
            "fn f(s: &str) { let b = s.as_bytes(); if b.get(..2).is_some() { g(&s[2..]); } }",
            "fn f(s: &str, t: (&[u8], u8)) { let (b, c) = t; if s.as_bytes().starts_with(b) { g(&s[b.len()..]); } }",
            "fn f(s: &str, t: &[&[u8]]) { for b in t.iter() { if s.as_bytes().starts_with(b) { g(&s[b.len()..]); } } }",
            "fn f(s: &str, t: (&[u8], u8)) { let (b, c) = t; if let Some(r) = s.as_bytes().strip_prefix(b) { g(&s[b.len()..]); } }",
        ],
    );
}

#[test]
fn a_statement_under_a_cfg_may_not_be_there() {
    held(
        &["fn f(a: &[u8]) { if a.len() < 3 { return; } #[cfg(debug_assertions)] h(a); g(a[2]); }"],
        &[
            "fn f() { #[cfg(a)] let a = [0; 2]; #[cfg(not(a))] let a = [0; 3]; g(a[2]); }",
            "fn f() { #[cfg(a)] let a = [0; 3]; #[cfg(not(a))] let a = [0; 2]; g(a[2]); }",
            "fn f(a: &[u8]) { #[cfg(debug_assertions)] if a.len() < 3 { return; } g(a[2]); }",
            "fn f(a: &[u8]) { #[cfg(debug_assertions)] assert!(a.len() > 2); g(a[2]); }",
            "fn f(a: &[u8]) { #[allow(x)] #[cfg(debug_assertions)] assert!(a.len() > 2); g(a[2]); }",
        ],
    );
}

#[test]
fn a_value_that_holds_a_mut_is_a_loan() {
    held(
        &["struct Cu<'x> { v: &'x Vec<u8> } impl S { fn cursor(&mut self) -> Cu { h() } } fn f(s: &mut S) { let c = s.cursor(); if c.v.len() > 1 { h(c); g(c.v[1]); } }"],
        &[
            "struct C<'x> { v: &'x mut Vec<u8> } impl S { fn cursor(&mut self) -> C<'_> { h() } } fn f(s: &mut S) { let c = s.cursor(); if c.v.len() > 1 { c.v.clear(); g(c.v[1]); } }",
            "struct Cu<'x> { v: &'x mut Vec<u8> } impl S { fn cursor(&mut self) -> Cu { h() } } fn f(s: &mut S) { let c = s.cursor(); if c.v.len() > 1 { c.v.clear(); g(c.v[1]); } }",
            "struct In<'x> { v: &'x mut Vec<u8> } struct Cu<'x> { w: In<'x> } impl S { fn cursor(&mut self) -> Cu { h() } } fn f(s: &mut S) { let c = s.cursor(); if c.w.v.len() > 1 { c.w.v.clear(); g(c.w.v[1]); } }",
        ],
    );
}

#[test]
fn a_name_may_be_that_of_another_function() {
    held(
        &[
            "fn fill(a: &mut [u8]) { h(a); } fn f(mut a: Vec<u8>) { if a.len() > 1 { fill(&mut a); g(a[1]); } }",
            "fn fill(a: &mut [u8]) { h(a); } fn f(mut a: Vec<u8>) { if a.len() > 1 { crate::fill(&mut a); g(a[1]); } }",
        ],
        &[
            "fn fill(a: &mut [u8]) { h(a); } fn f(mut a: Vec<u8>) { let fill = |a: &mut Vec<u8>| a.clear(); if a.len() > 1 { fill(&mut a); g(a[1]); } }",
            "fn fill(a: &mut [u8]) { h(a); } fn f(mut a: Vec<u8>) { let fill = |b: &mut Vec<u8>| b.clear(); if a.len() > 1 { fill(&mut a); g(a[1]); } }",
            "fn swap(a: &mut [u8], b: &mut [u8]) { h(a); } fn f(mut a: Vec<u8>, mut b: Vec<u8>) { if a.len() > 1 { mem::swap(&mut a, &mut b); g(a[1]); } }",
            "use std::mem::swap; fn f(mut a: Vec<u8>, mut b: Vec<u8>) { if a.len() > 1 { swap(&mut a, &mut b); g(a[1]); } } mod m { fn swap(a: &mut [u8], b: &mut [u8]) { h(a); } }",
            "struct S; impl S { fn truncate(a: &mut [u8], n: usize) {} } fn f(mut a: Vec<u8>) { if a.len() > 1 { Vec::truncate(&mut a, 0); g(a[1]); } }",
            "fn find(a: &[u8], x: u8) -> Option<usize> { a.iter().position(|y| *y == x) } fn f(a: &[u8]) { let find = |a: &[u8], x: u8| Some(99); if let Some(i) = find(a, 1) { g(a[i]); } }",
            "fn kind(x: u8) -> Option<usize> { match x { 1 => Some(1), _ => None } } fn f(a: &[u8; 3]) { let kind = |x: u8| Some(99); if let Some(i) = kind(1) { g(a[i]); } }",
            "impl S { fn sample(&self) -> [u8; 3] { h() } } use ext::sample; fn f() -> u8 { let a = sample(); a[2] }",
            "impl S { fn sample(&self) -> [u8; 3] { h() } } fn f() -> u8 { let a = sample(); a[2] }",
        ],
    );
}

#[test]
fn a_method_of_the_crate_may_change_what_that_of_a_list_reads() {
    held(
        &["struct S { v: Vec<u8> } impl S { fn first(&mut self) { self.v.clear(); } } fn f(a: &mut Vec<u8>) { if a.len() > 1 { a.first(); g(a[1]); } }"],
        &[
            "struct S { v: Vec<u8> } impl S { fn first(&mut self) { self.v.clear(); } } fn f(s: &mut S) { if s.v.len() > 1 { s.first(); g(s.v[1]); } }",
            "struct S { v: Vec<u8> } impl S { fn lines(&mut self) { self.v.pop(); } fn f(&mut self) { if self.v.len() == 2 { self.lines(); g(self.v[1]); } } }",
            "struct S; impl S { fn clone_from(&self) -> u8 { 1 } } fn f(a: &mut Vec<u8>, b: &Vec<u8>) { if a.len() > 1 { a.clone_from(b); g(a[1]); } }",
            "struct S; impl S { fn dedup_by_key(&self) -> u8 { 1 } } fn f(a: &mut Vec<u8>) { if a.len() > 1 { a.dedup_by_key(|x| *x); g(a[1]); } }",
        ],
    );
}

#[test]
fn a_name_in_capitals_is_not_always_a_constant() {
    held(
        &["const M: [u8; 2] = [0; 2]; fn f() { h(M); g(M[1]); }"],
        &[
            "fn f(mut M: Vec<u8>) { if M.len() > 1 { M.clear(); g(M[1]); } }",
            "const N: usize = 1; fn f(a: &[u8; 2], N: usize) { g(a[N]); }",
            "fn f(a: &[u8; 4]) { const N: usize = 3; { const N: usize = 9; g(a[N]); } }",
            "const N: usize = 3; fn f(a: &[u8; 4]) { if h() { const N: usize = 9; g(a[N]); } }",
        ],
    );
}

#[test]
fn a_value_of_any_type_does_not_count() {
    for body in [
        "fn f(s: &str) { if let Some(i) = s.find(|c| h(c)) { g(i + 1); } }",
        "fn f(mut s: String) { if let Some(i) = s.find(':') { g(i + 1); } }",
        "fn f(s: &str) -> usize { s.len() + 1 }",
        "fn f(mut s: String, x: String) { if let Some(i) = s.find(&x) { g(i + x.len()); } }",
        "fn f(mut s: String, x: String) { if let Some(i) = s.find(x.as_str()) { g(i + 1); } }",
    ] {
        assert_eq!(fitting(body), 1, "{body}");
    }
    for body in [
        "fn f(mut it: I, x: F) { if let Some(i) = it.find(&x) { g(i + 1); } }",
        "fn f(mut it: std::vec::IntoIter<u8>) { if let Some(x) = it.find(|x| *x > 3) { g(x + 1); } }",
        "struct S; impl S { fn len(&self) -> u8 { 255 } } fn f(s: &S) -> u8 { s.len() + 1 }",
    ] {
        assert_eq!(fitting(body), 0, "{body}");
    }
    refused(&["fn f(a: &[u8; 3]) { let k = 3 as f64; let j = k / (2 as f64) * (2 as f64); g(a[j as usize]); }"]);
}

#[test]
fn a_value_read_before_an_assignment_is_the_old_one() {
    held(
        &[
            "fn e(a: &[u8; 4], i: usize, j: u8) { g(a[i]); } fn f(a: &[u8; 4], mut i: usize) { i = 0; e(a, i, 1); }",
            "fn f(a: &[u8; 4]) { let o = Some(2); if let (x, Some(j)) = (h(), o) { g(a[j]); } }",
        ],
        &[
            "fn e(a: &[u8; 4], i: usize, j: u8) { g(a[i]); } fn f(a: &[u8; 4], mut i: usize) { i = 9; e(a, i, { i = 0; 1 }); }",
            "fn f(a: &[u8; 4]) { let mut o = Some(2); if let (x, Some(j)) = ({ o = Some(99); 1 }, o) { g(a[j]); } }",
            "fn f(a: &[u8; 4]) { let mut o = Some(2); if let (x, Some(j)) = (h(&mut o), o) { g(a[j]); } }",
            "fn f(a: &[u8; 4]) { let mut o = Some(2); if let (x, Some(j)) = (o.replace(99), o) { g(a[j]); } }",
            "const N: usize = 9; fn f(a: &[u8; 4]) { #[cfg(x)] const N: usize = 3; g(a[N]); }",
        ],
    );
    for body in [
        "fn f(mut i: usize) { i = 0; g(i - { i = 5; 1 }); }",
        "struct S; impl S { fn find(&self, x: u8) -> Option<u8> { h() } } fn f(s: &S) { if let Some(i) = s.find(3) { g(i + 1); } }",
    ] {
        assert_eq!(fitting(body), 0, "{body}");
    }
}
