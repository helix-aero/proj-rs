use super::*;

#[kani::proof]
#[kani::unwind(6)]
fn json_hex4_moves_on_four_digits_only() {
    let bytes: [u8; 5] = kani::any();
    let index: usize = kani::any();
    kani::assume(index <= 5);
    let mut parser = JsonParser {
        text: "",
        bytes: &bytes,
        index,
    };
    let read = parser.hex4();
    match read {
        Ok(value) => assert!(value <= 0xffff && parser.index == index + 4),
        Err(_) => assert!(parser.index == index),
    }
    kani::cover!(read.is_ok() && index == 1);
}

#[kani::proof]
#[kani::unwind(6)]
fn json_unicode_escape_reads_one_character() {
    let mut bytes = *b"0000\\u0000";
    let digits: [u8; 4] = kani::any();
    bytes[1..3].copy_from_slice(&digits[..2]);
    bytes[0] = b'd';
    bytes[6] = b'd';
    bytes[7..9].copy_from_slice(&digits[2..]);
    let mut parser = JsonParser {
        text: "",
        bytes: &bytes,
        index: 0,
    };
    let read = parser.unicode_escape();
    assert!(parser.index == 0 || parser.index == 4 || parser.index == 6 || parser.index == 10);
    if let Ok(ch) = &read {
        assert!((parser.index == 10) == (u32::from(*ch) >= 0x1_0000));
    }
    kani::cover!(read.is_ok() && parser.index == 10);
    kani::cover!(read.is_err() && parser.index == 10);
}

#[kani::proof]
#[kani::unwind(5)]
fn json_blanks_and_marks_stay_in_the_text() {
    let bytes: [u8; 3] = kani::any();
    let mut parser = JsonParser {
        text: "",
        bytes: &bytes,
        index: 0,
    };
    parser.skip();
    let blanks = parser.index;
    let read = parser.eat(b'{');
    assert!(blanks <= 3);
    assert!(parser.index == if read.is_ok() { blanks + 1 } else { blanks });
    kani::cover!(read.is_ok() && blanks == 2);
}
