//! The words of a PROJ string, as `pj_shrink`, `pj_trim_argc` and `pj_trim_argv` cut them
//! (internal.cpp).

/// PROJ's `pj_shrink` (`internal.cpp`): a `+` starting a word is dropped, blanks and `;`
/// collapse to one space, and the blanks around `=` and `,` vanish. Quoted values stay whole.
// verus-mirror:start words_shrink
pub(crate) fn shrink(text: &str) -> String {
    let mut collapsed = String::with_capacity(text.len());
    let mut blank = false;
    let mut quoted = false;
    let mut chars = text.chars().peekable();
    while let Some(mut ch) = chars.next() {
        if quoted {
            if ch == '"' && chars.peek() == Some(&'"') {
                collapsed.push(ch);
                chars.next();
            } else if ch == '"' {
                quoted = false;
            }
            collapsed.push(ch);
            continue;
        }
        if ch == '+' && (collapsed.is_empty() || blank) {
            ch = ' ';
        }
        if ch == '"' && collapsed.ends_with('=') {
            quoted = true;
            blank = false;
            collapsed.push(ch);
        } else if ch.is_whitespace() || ch == ';' {
            if !blank && !collapsed.is_empty() {
                collapsed.push(' ');
            }
            blank = true;
        } else {
            blank = false;
            collapsed.push(ch);
        }
    }
    let mut out = String::with_capacity(collapsed.len());
    for ch in collapsed.chars() {
        if out.is_empty() {
            out.push(ch);
        } else if ch == '=' || ch == ',' {
            if out.ends_with(' ') {
                out.pop();
            }
            out.push(ch);
        } else if !(ch == ' ' && (out.ends_with('=') || out.ends_with(','))) {
            out.push(ch);
        }
    }
    out.trim_end().to_owned()
}
// verus-mirror:end words_shrink

/// The words of a PROJ string, as `pj_trim_argc` and `pj_trim_argv` split them (internal.cpp):
/// blanks separate words, except inside a value opened by `="`, where `""` is a quote. Any other
/// `"` is an ordinary character, such as the seconds of `45d30'30"N`. The words keep their quotes.
// verus-mirror:start words_split
pub(crate) fn split(text: &str) -> Vec<String> {
    let mut words = Vec::new();
    let mut current = String::new();
    let mut in_string = false;
    let mut chars = text.chars().peekable();
    while let Some(ch) = chars.next() {
        if in_string {
            current.push(ch);
            if ch == '"' {
                if chars.peek() == Some(&'"') {
                    current.push('"');
                    chars.next();
                } else {
                    in_string = false;
                }
            }
        } else if ch == '=' && chars.peek() == Some(&'"') {
            current.push('=');
            current.push('"');
            chars.next();
            in_string = true;
        } else if ch.is_whitespace() {
            if !current.is_empty() {
                words.push(std::mem::take(&mut current));
            }
        } else {
            current.push(ch);
        }
    }
    if !current.is_empty() {
        words.push(current);
    }
    words
}
// verus-mirror:end words_split

/// `unquote_string` (internal.cpp): `key="a ""b"""` is `key=a "b"`; a value whose quote is not
/// closed at the end of the word keeps its text.
// verus-mirror:start words_unquote
pub(crate) fn unquote(word: String) -> String {
    let Some(equal) = word.find("=\"") else {
        return word;
    };
    if equal == 0 || !word.ends_with('"') {
        return word;
    }
    let mut out = String::with_capacity(word.len());
    out.push_str(&word[..=equal]);
    let mut chars = word[equal + 2..].chars().peekable();
    while let Some(ch) = chars.next() {
        if ch == '"' {
            if chars.peek() == Some(&'"') {
                chars.next();
            } else {
                break;
            }
        }
        out.push(ch);
    }
    out
}
// verus-mirror:end words_unquote

/// The words of `text`, shrunk and without their quotes.
pub(crate) fn words(text: &str) -> Vec<String> {
    split(&shrink(text)).into_iter().map(unquote).collect()
}

#[cfg(test)]
mod tests {
    use super::words;

    #[test]
    fn a_quote_opens_a_value_after_an_equal_sign_only() {
        assert_eq!(
            words("+proj=merc +lat_ts = 45d30'30\"N ;+towgs84=1, 2 ,3"),
            ["proj=merc", "lat_ts=45d30'30\"N", "towgs84=1,2,3"]
        );
        assert_eq!(
            words("proj=hgridshift grids=\"my  dir/a \"\"b\"\".gsb\" +inv"),
            ["proj=hgridshift", "grids=my  dir/a \"b\".gsb", "inv"]
        );
    }
}
