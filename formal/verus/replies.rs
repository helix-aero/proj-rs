use vstd::prelude::*;

verus! {

global size_of usize == 8;

pub assume_specification<T: Clone>[ <[T]>::to_vec ](slice: &[T]) -> (copy: Vec<T>)
    ensures
        copy@.len() == slice@.len(),
;

struct Head {
    status: u16,
    headers: Vec<(String, String)>,
}

struct HttpReply {
    status: u16,
    headers: Vec<(String, String)>,
    body: Vec<u8>,
}

#[verifier::external_body]
fn end_of_head(raw: &[u8]) -> (end: Option<usize>)
    ensures
        end matches Some(end) ==> end + 4 <= raw@.len() <= isize::MAX,
{
    raw.windows(4).position(|mark| mark == b"\r\n\r\n")
}

#[verifier::external_body]
fn head_of(text: &[u8]) -> Option<Head> {
    unimplemented!()
}

#[verifier::external_body]
fn is_chunked(headers: &Vec<(String, String)>) -> bool {
    unimplemented!()
}

#[verifier::external_body]
fn length_of(headers: &Vec<(String, String)>) -> Option<Option<usize>> {
    unimplemented!()
}

#[verifier::external_body]
fn decode_chunks(body: &Vec<u8>) -> Option<Vec<u8>> {
    unimplemented!()
}

// verus-mirror:start http_split_reply
// prod: fn split_http(raw: &[u8]) -> Option<HttpReply> {
// verus-begin
fn split_http(raw: &[u8]) -> (result: Option<HttpReply>)
{
// verus-end
    // prod: let end = raw.windows(4).position(|mark| mark == b"\r\n\r\n")?;
    let end = end_of_head(raw)?; // verus
    // prod: let header_text = std::str::from_utf8(&raw[..end]).ok()?;
    // prod: let mut lines = header_text.split("\r\n");
    // prod: let status = lines.next()?.split_whitespace().nth(1)?.parse().ok()?;
    // prod: let mut headers = Vec::new();
    // prod: for line in lines {
    // prod: let Some((name, value)) = line.split_once(':') else {
    // prod: continue;
    // prod: };
    // prod: headers.push((name.trim().to_ascii_lowercase(), value.trim().to_owned()));
    // prod: }
    // verus-begin
    let Head { status, headers } = head_of(&raw[..end])?;
    // verus-end
    let mut body = raw[end + 4..].to_vec();
    // prod: if header_value(&headers, "transfer-encoding")
    // prod: .is_some_and(|value| value.to_ascii_lowercase().contains("chunked"))
    // prod: {
    if is_chunked(&headers) { // verus
        body = decode_chunks(&body)?;
    // prod: } else if let Some(length) = header_value(&headers, "content-length") {
    // prod: let length = length.parse::<usize>().ok()?;
    // verus-begin
    } else if let Some(length) = length_of(&headers) {
        let length = length?;
    // verus-end
        if body.len() < length {
            return None;
        }
        body.truncate(length);
    }
    Some(HttpReply {
        status,
        headers,
        body,
    })
}
// verus-mirror:end http_split_reply

struct File {
    code: u32,
}

impl File {
    #[verifier::external_body]
    fn holds(&self, offset: u64, bytes: &[u8]) -> bool {
        unimplemented!()
    }
}

fn holds_both_ends(bytes: &[u8], file: File, offset: u64) -> Option<(File, u64)>
    requires
        bytes@.len() <= isize::MAX,
        offset + bytes@.len() <= u64::MAX,
{
    // verus-mirror:start pages_whole_file
    // prod: let len = u64::try_from(bytes.len()).ok()?;
    let len = bytes.len() as u64; // verus
    // prod: let page = bytes.len().min(4096);
    let page = if bytes.len() < 4096 { bytes.len() } else { 4096 }; // verus
    // prod: let mut buffer = vec![0u8; page];
    let mut buffer: Vec<u8> = Vec::new(); // verus
    // prod: let first = file.read_exact_at(&mut buffer, offset).is_ok() && buffer == bytes[..page];
    let first = file.holds(offset, &bytes[..page]); // verus
    // prod: let tail = len - u64::try_from(page).ok()?;
    let tail = len - page as u64; // verus
    // prod: let last = file.read_exact_at(&mut buffer, offset + tail).is_ok()
    // prod: && buffer == bytes[bytes.len() - page..];
    let last = file.holds(offset + tail, &bytes[bytes.len() - page..]); // verus
    // prod: (first && last).then_some((file, offset))
    if first && last { Some((file, offset)) } else { None } // verus
    // verus-mirror:end pages_whole_file
}

} // verus!

fn main() {}
