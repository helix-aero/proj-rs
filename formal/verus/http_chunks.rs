use vstd::prelude::*;

verus! {

#[verifier::external_body]
fn line_break(bytes: &[u8]) -> (at: Option<usize>)
    ensures
        at matches Some(at) ==> at + 2 <= bytes@.len() <= isize::MAX,
{
    bytes.windows(2).position(|mark| mark == b"\r\n")
}

#[verifier::external_body]
fn size_in(line: &[u8]) -> Option<usize> {
    unimplemented!()
}

// verus-mirror:start http_decode_chunks
// prod: fn decode_chunks(mut bytes: &[u8]) -> Option<Vec<u8>> {
// verus-begin
#[verifier::loop_isolation(false)]
fn decode_chunks(mut bytes: &[u8]) -> (decoded: Option<Vec<u8>>)
    ensures
        decoded matches Some(body) ==> body@.len() <= bytes@.len(),
{
    let ghost all = bytes@.len();
// verus-end
    let mut out = Vec::new();
    loop
        // verus-begin
        invariant
            out@.len() + bytes@.len() <= all,
        decreases bytes@.len(),
        // verus-end
    {
        // prod: let line_end = bytes.windows(2).position(|mark| mark == b"\r\n")?;
        let line_end = line_break(bytes)?; // verus
        // prod: let size_text = std::str::from_utf8(&bytes[..line_end]).ok()?;
        // prod: let digits = size_text.split(';').next()?.trim();
        // prod: if digits.starts_with('+') {
        // prod: return None;
        // prod: }
        // prod: let size = usize::from_str_radix(digits, 16).ok()?;
        let size = size_in(&bytes[..line_end])?; // verus
        bytes = &bytes[line_end + 2..];
        if size == 0 {
            return Some(out);
        }
        if bytes.len() < size {
            return None;
        }
        out.extend_from_slice(&bytes[..size]);
        bytes = &bytes[size..];
        // prod: if !bytes.starts_with(b"\r\n") {
        if bytes.len() < 2 || bytes[0] != 13 || bytes[1] != 10 { // verus
            return None;
        }
        bytes = &bytes[2..];
    }
}
// verus-mirror:end http_decode_chunks

} // verus!

fn main() {}
