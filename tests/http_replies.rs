//! What the HTTP client of the `network` feature does of a reply, seen through
//! `projsync::download`: a server on `127.0.0.1` sends the bytes of each test.
#![cfg(feature = "network")]

use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::thread;
use std::time::Duration;

fn request_of(stream: &mut TcpStream) -> String {
    let _timeout = stream.set_read_timeout(Some(Duration::from_secs(5)));
    let mut head = Vec::new();
    let mut buffer = [0_u8; 1024];
    while !head.windows(4).any(|mark| mark == b"\r\n\r\n") {
        match stream.read(&mut buffer) {
            Ok(read) if read > 0 => head.extend_from_slice(&buffer[..read]),
            _ => break,
        }
    }
    String::from_utf8_lossy(&head).into_owned()
}

/// Answers `replies` to as many connections of `listener`, one each, and gives the requests back.
fn serve(listener: TcpListener, replies: Vec<Vec<u8>>) -> thread::JoinHandle<Vec<String>> {
    thread::spawn(move || {
        replies
            .into_iter()
            .map(|reply| {
                let (mut stream, _) = listener.accept().expect("a connection");
                let request = request_of(&mut stream);
                stream.write_all(&reply).expect("the reply is sent");
                request
            })
            .collect()
    })
}

fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("proj-rs-http-{name}-{}", std::process::id()));
    let _absent = std::fs::remove_dir_all(&dir);
    dir
}

/// The file that `body`, sent in chunks, leaves on the disk, or nothing when it is refused.
fn downloaded_in_chunks(name: &str, body: &str) -> Option<Vec<u8>> {
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind 127.0.0.1");
    let port = listener.local_addr().expect("local address").port();
    let reply = format!("HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n{body}");
    let server = serve(listener, vec![reply.into_bytes()]);
    let dir = scratch(name);
    let file = proj_rs::projsync::download(&dir, &format!("http://127.0.0.1:{port}/grid.tif")).ok();
    server.join().expect("the server ends");
    let bytes = file.map(|file| std::fs::read(file).expect("the file is read"));
    let _removed = std::fs::remove_dir_all(&dir);
    bytes
}

#[test]
fn a_body_in_chunks_is_read_to_its_last_chunk() {
    assert_eq!(
        downloaded_in_chunks("whole", "3\r\nabc\r\n2;x=y\r\nde\r\n0\r\n\r\n").as_deref(),
        Some(&b"abcde"[..])
    );
}

/// RFC 9112, 7.1: the body ends with a chunk of size 0, and 8: without it the message is incomplete.
#[test]
fn a_body_in_chunks_cut_before_its_last_chunk_is_refused() {
    assert_eq!(downloaded_in_chunks("cut", "3\r\nabc\r\n"), None);
}

#[test]
fn a_chunk_of_a_size_that_no_memory_has_is_refused() {
    for size in ["ffffffffffffffff", "fffffffffffffffe", "+3"] {
        assert_eq!(
            downloaded_in_chunks("size", &format!("{size}\r\nabc\r\n0\r\n\r\n")),
            None,
            "{size}"
        );
    }
}

/// RFC 3986, 4.2 and 5.2: `//host/path` names another server and keeps the scheme.
#[test]
fn a_redirect_to_another_host_without_a_scheme_goes_to_that_host() {
    let first = TcpListener::bind("127.0.0.1:0").expect("bind 127.0.0.1");
    let second = TcpListener::bind("127.0.0.1:0").expect("bind 127.0.0.1");
    let from = first.local_addr().expect("local address").port();
    let to = second.local_addr().expect("local address").port();
    let moved = format!("HTTP/1.1 302 Found\r\nLocation: //127.0.0.1:{to}/there/grid.tif\r\n\r\n");
    let first = serve(first, vec![moved.into_bytes()]);
    let second = serve(
        second,
        vec![b"HTTP/1.1 200 OK\r\nContent-Length: 3\r\n\r\nabc".to_vec()],
    );
    let dir = scratch("redirect");
    let file = proj_rs::projsync::download(&dir, &format!("http://127.0.0.1:{from}/grid.tif"))
        .expect("the redirect is followed");
    assert_eq!(std::fs::read(file).expect("the file is read"), b"abc");
    first.join().expect("the server ends");
    let requests = second.join().expect("the server ends");
    assert!(
        requests[0].starts_with("GET /there/grid.tif "),
        "{}",
        requests[0]
    );
    let _removed = std::fs::remove_dir_all(&dir);
}

/// RFC 3986, 5.2 and 5.4: a reference without a slash in front is read from the folder of the page.
#[test]
fn a_redirect_to_a_relative_path_is_followed() {
    for (location, path) in [
        ("other.tif", "/a/b/other.tif"),
        ("./other.tif", "/a/b/other.tif"),
        ("../other.tif", "/a/other.tif"),
        ("../../../other.tif", "/other.tif"),
        ("?v=2", "/a/b/grid.tif?v=2"),
        ("c/other.tif?v=2#part", "/a/b/c/other.tif?v=2"),
        ("/top/./other.tif", "/top/other.tif"),
    ] {
        let first = TcpListener::bind("127.0.0.1:0").expect("bind 127.0.0.1");
        let port = first.local_addr().expect("local address").port();
        let moved = format!("HTTP/1.1 302 Found\r\nLocation: {location}\r\n\r\n");
        let found = b"HTTP/1.1 200 OK\r\nContent-Length: 3\r\n\r\nabc".to_vec();
        let server = serve(first, vec![moved.into_bytes(), found]);
        let dir = scratch("relative");
        proj_rs::projsync::download(&dir, &format!("http://127.0.0.1:{port}/a/b/grid.tif?v=1"))
            .expect("the redirect is followed");
        let requests = server.join().expect("the server ends");
        assert!(
            requests[1].starts_with(&format!("GET {path} ")),
            "{location}: {}",
            requests[1]
        );
        let _removed = std::fs::remove_dir_all(&dir);
    }
}

/// RFC 9110, 9.3.6: any 2xx answer to `CONNECT` opens the tunnel. The TLS handshake starts then, with
/// a record of type 22.
#[test]
fn any_success_of_the_proxy_opens_the_tunnel() {
    for (status, opens) in [
        ("200 OK", true),
        ("201 Created", true),
        ("302 Found", false),
        ("407 Proxy Authentication Required", false),
    ] {
        let listener = TcpListener::bind("127.0.0.1:0").expect("bind 127.0.0.1");
        let port = listener.local_addr().expect("local address").port();
        let proxy = thread::spawn(move || {
            let (mut stream, _) = listener.accept().expect("a connection");
            let request = request_of(&mut stream);
            stream
                .write_all(format!("HTTP/1.1 {status}\r\n\r\n").as_bytes())
                .expect("the answer is sent");
            let mut first = [0_u8; 1];
            let read = stream.read(&mut first).unwrap_or(0);
            (request, (read == 1).then_some(first[0]))
        });
        let dir = scratch("tunnel");
        let output = Command::new(env!("CARGO_BIN_EXE_projsync"))
            .args(["--endpoint", "https://grids.example", "--all"])
            .arg("--target-dir")
            .arg(&dir)
            .env("https_proxy", format!("http://127.0.0.1:{port}"))
            .env_remove("no_proxy")
            .env_remove("NO_PROXY")
            .output()
            .expect("projsync runs");
        assert!(!output.status.success());
        let (request, record) = proxy.join().expect("the proxy ends");
        assert!(
            request.starts_with("CONNECT grids.example:443 "),
            "{request}"
        );
        assert_eq!(record, opens.then_some(22), "{status}");
        let _removed = std::fs::remove_dir_all(&dir);
    }
}

/// RFC 9112, 6.3: a `Content-Length` that is no number, or two that differ, is answered 400.
#[test]
fn a_body_of_an_unreadable_length_is_refused() {
    let port = TcpListener::bind("127.0.0.1:0")
        .and_then(|free| free.local_addr())
        .expect("a free port")
        .port();
    let mut server = Command::new(env!("CARGO_BIN_EXE_proj-rs"))
        .args(["serve", "--port", &port.to_string()])
        .stdout(Stdio::null())
        .spawn()
        .expect("the server starts");
    let answer = |lengths: &[&str]| {
        let mut stream = (0..100)
            .find_map(|_| {
                TcpStream::connect(("127.0.0.1", port))
                    .map_err(|_| thread::sleep(Duration::from_millis(100)))
                    .ok()
            })
            .expect("the server listens");
        let fields: String = lengths
            .iter()
            .map(|length| format!("Content-Length: {length}\r\n"))
            .collect();
        write!(
            stream,
            "POST /api/transform/batch?src=EPSG:4326&dst=EPSG:3857 HTTP/1.1\r\n{fields}\r\n"
        )
        .expect("the request is sent");
        let mut text = String::new();
        let _read = stream.read_to_string(&mut text);
        text.lines().next().unwrap_or_default().to_owned()
    };
    let same = [answer(&[]), answer(&["0"]), answer(&["0", "0"])];
    let refused = [answer(&["12x"]), answer(&["5", "0"]), answer(&["0", "5"])];
    server.kill().expect("the server stops");
    let _stopped = server.wait();
    assert_eq!(same, ["HTTP/1.1 200 OK"; 3]);
    assert_eq!(refused, ["HTTP/1.1 400 Bad Request"; 3]);
}

/// RFC 3986, 3.2.2: an IPv6 address stands in brackets, also in the `Host` header (RFC 9110, 7.2).
#[test]
fn the_host_header_of_an_ipv6_address_has_its_brackets() {
    let Ok(listener) = TcpListener::bind("[::1]:0") else {
        eprintln!("no IPv6 on this machine: not tested");
        return;
    };
    let port = listener.local_addr().expect("local address").port();
    let reply = b"HTTP/1.1 200 OK\r\nContent-Length: 3\r\n\r\nabc".to_vec();
    let server = serve(listener, vec![reply]);
    let dir = scratch("ipv6");
    proj_rs::projsync::download(&dir, &format!("http://[::1]:{port}/grid.tif"))
        .expect("the file is there");
    let requests = server.join().expect("the server ends");
    assert!(
        requests[0].contains(&format!("\r\nHost: [::1]:{port}\r\n")),
        "{}",
        requests[0]
    );
    let _removed = std::fs::remove_dir_all(&dir);
}
