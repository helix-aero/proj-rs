use vstd::prelude::*;

verus! {

#[verifier::external_body]
proof fn bytes_fit_in_memory(bytes: &[u8])
    ensures
        bytes@.len() <= isize::MAX,
{
}

// verus-mirror:start packbits_decode
// prod: pub(crate) fn decode(input: &[u8], expected: usize) -> Result<Vec<u8>, ()> {
// verus-begin
pub(crate) fn decode(input: &[u8], expected: usize) -> (result: Result<Vec<u8>, ()>)
    ensures
        result matches Ok(out) ==> out@.len() == expected,
{
// verus-end
    let mut out = Vec::with_capacity(expected.min(input.len().saturating_mul(64)));
    let mut index = 0;
    proof { bytes_fit_in_memory(input); } // verus
    while out.len() < expected
        // verus-begin
        invariant
            index <= input@.len() <= isize::MAX,
            out@.len() <= expected,
        decreases input@.len() - index,
        // verus-end
    {
        let header = *input.get(index).ok_or(())?;
        index += 1;
        let room = expected - out.len();
        match header {
            0..=127 => {
                let count = usize::from(header) + 1;
                let literal = input.get(index..index + count).ok_or(())?;
                out.extend_from_slice(&literal[..count.min(room)]);
                index += count;
            }
            128 => {}
            _ => {
                let count = 257 - usize::from(header);
                let byte = *input.get(index).ok_or(())?;
                index += 1;
                out.resize(out.len() + count.min(room), byte);
            }
        }
    }
    Ok(out)
}
// verus-mirror:end packbits_decode

} // verus!

fn main() {}
