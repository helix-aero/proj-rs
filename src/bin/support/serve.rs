//! `proj-rs serve`: a page on the loopback to convert coordinates between two CRS, with a map,
//! the operation chosen and its grids, and the grids on disk. Bound to 127.0.0.1 only.

use std::collections::{BTreeSet, HashMap};
use std::fmt::Write as _;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{TcpListener, TcpStream};
use std::path::PathBuf;
use std::process::ExitCode;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, PoisonError};
use std::time::{Duration, Instant, SystemTime};

use proj_rs::unstable::ProjBuilder;
use proj_rs::{
    BBox, Cache, CatalogKind, Context, Crs, CrsEntry, CrsFilter, Network, Point, Transformer,
    WktVersion,
};

const PAGE: &str = include_str!("serve.html");
const DEFAULT_PORT: u16 = 8765;
/// A batch body: 1,000,000 lines of `x y z` fit in it.
// verus-mirror:start serve_max_body
const MAX_BODY: usize = 64 << 20;
// verus-mirror:end serve_max_body
const GRID_EXTENSIONS: &[&str] = &[
    "tif", "tiff", "gtx", "gsb", "byn", "ct2", "lla", "json", "gvb",
];

struct State {
    /// The directories and the server, not the conversions: see [`Built`].
    offline: Context,
    catalog: Vec<CrsEntry>,
    built: Mutex<Built>,
    /// Size, modification time and JSON of each grid file already described.
    grids: Mutex<HashMap<PathBuf, (u64, u64, String)>>,
}

/// The contexts of the conversions and what they built. A context keeps what it found of the grids:
/// a download starts both afresh.
struct Built {
    offline: Context,
    online: Context,
    downloads: u64,
    transformers: HashMap<(String, String, Network), Arc<Transformer>>,
}

impl Built {
    fn new(env: &Context) -> Self {
        Self {
            offline: context_like(env, Network::Disabled),
            online: context_like(env, Network::Enabled),
            downloads: 0,
            transformers: HashMap::new(),
        }
    }
}

fn context_like(env: &Context, network: Network) -> Context {
    let mut builder = Context::builder()
        .network(network)
        .endpoint(env.endpoint())
        .user_directory(env.user_directory());
    for path in env.search_paths() {
        builder = builder.search_path(path);
    }
    if network == Network::Enabled {
        builder = builder.cache(Cache::Enabled);
    }
    builder.build()
}

impl State {
    fn new() -> Self {
        let env = Context::from_environment();
        let catalog = env
            .crs_catalog()
            .list(&CrsFilter::new())
            .unwrap_or_default();
        Self {
            built: Mutex::new(Built::new(&env)),
            offline: context_like(&env, Network::Disabled),
            catalog,
            grids: Mutex::default(),
        }
    }

    fn built(&self) -> std::sync::MutexGuard<'_, Built> {
        self.built
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
    }

    /// Forgets what the conversions found of the grids, once one is downloaded.
    #[cfg(feature = "network")]
    fn grids_changed(&self) {
        let mut built = self.built();
        // verus-mirror:start serve_grids_changed
        let downloads = built.downloads + 1;
        *built = Built {
            downloads,
            ..Built::new(&self.offline)
        };
        // verus-mirror:end serve_grids_changed
    }

    fn transformer(
        &self,
        src: &str,
        dst: &str,
        network: Network,
    ) -> Result<Arc<Transformer>, String> {
        let key = (src.to_owned(), dst.to_owned(), network);
        let (ctx, downloads) = {
            let built = self.built();
            if let Some(known) = built.transformers.get(&key) {
                return Ok(Arc::clone(known));
            }
            let ctx = match network {
                Network::Enabled => &built.online,
                _ => &built.offline,
            };
            (ctx.clone(), built.downloads)
        };
        let source = Crs::from_user_input(&ctx, src).map_err(|e| format!("{src} : {e}"))?;
        let target = Crs::from_user_input(&ctx, dst).map_err(|e| format!("{dst} : {e}"))?;
        let transformer = Transformer::builder(&source, &target)
            .normalize_axis_order()
            .build()
            .map_err(|e| e.to_string())?;
        let transformer = Arc::new(transformer);
        let mut built = self.built();
        if built.downloads == downloads {
            built.transformers.insert(key, Arc::clone(&transformer));
        }
        Ok(transformer)
    }
}

pub(crate) fn run(args: &[String]) -> ExitCode {
    // verus-mirror:start serve_run_arguments
    let mut port = DEFAULT_PORT;
    let mut open = false;
    let mut it = args.iter();
    while let Some(arg) = it.next() {
        match arg.as_str() {
            "--port" => match it.next().and_then(|p| p.parse().ok()) {
                Some(p) => port = p,
                None => {
                    eprintln!("proj-rs serve: --port takes a number");
                    return ExitCode::from(1);
                }
            },
            "--open" => open = true,
            "-h" | "--help" => {
                println!(
                    "usage: proj-rs serve [--port N] [--open]\n\nServes a conversion page on http://localhost:N/ (default {DEFAULT_PORT})."
                );
                return ExitCode::SUCCESS;
            }
            other => {
                eprintln!("proj-rs serve: unknown argument '{other}'");
                return ExitCode::from(1);
            }
        }
    }
    // verus-mirror:end serve_run_arguments
    let listener = match TcpListener::bind(("127.0.0.1", port)) {
        Ok(l) => l,
        Err(e) => {
            eprintln!("proj-rs serve: cannot listen on 127.0.0.1:{port}: {e}");
            return ExitCode::from(1);
        }
    };
    let url = format!("http://127.0.0.1:{port}/");
    println!("proj-rs serve: {url} (Ctrl+C to stop)");
    if open {
        open_browser(&url);
    }
    let state = Arc::new(State::new());
    for stream in listener.incoming().flatten() {
        let state = Arc::clone(&state);
        std::thread::spawn(move || handle(&state, &stream));
    }
    ExitCode::SUCCESS
}

fn open_browser(url: &str) {
    let mut cmd = if cfg!(windows) {
        let mut c = std::process::Command::new("cmd");
        c.args(["/C", "start", "", url]);
        c
    } else if cfg!(target_os = "macos") {
        let mut c = std::process::Command::new("open");
        c.arg(url);
        c
    } else {
        let mut c = std::process::Command::new("xdg-open");
        c.arg(url);
        c
    };
    if cmd.spawn().is_err() {
        eprintln!("proj-rs serve: open {url} in a browser");
    }
}

struct Reply {
    status: &'static str,
    content_type: &'static str,
    body: Vec<u8>,
    /// Header lines added after the standard ones, each ending in `\r\n`.
    extra: String,
}

fn reply(status: &'static str, content_type: &'static str, body: impl Into<Vec<u8>>) -> Reply {
    Reply {
        status,
        content_type,
        body: body.into(),
        extra: String::new(),
    }
}

fn json(body: String) -> Reply {
    reply("200 OK", "application/json; charset=utf-8", body)
}

fn error(message: &str) -> Reply {
    reply(
        "400 Bad Request",
        "application/json; charset=utf-8",
        format!("{{\"error\":{}}}", js(message)),
    )
}

fn handle(state: &State, stream: &TcpStream) {
    let _ = stream.set_read_timeout(Some(Duration::from_secs(10)));
    let mut reader = BufReader::new(stream);
    let mut first = String::new();
    if reader.read_line(&mut first).is_err() {
        return;
    }
    let mut line = String::new();
    let mut length: Option<usize> = None;
    let mut expects_continue = false;
    while reader.read_line(&mut line).is_ok_and(|n| n > 2) {
        if let Some((name, value)) = line.split_once(':') {
            if name.eq_ignore_ascii_case("content-length") {
                let told = value.trim().parse().unwrap_or(usize::MAX);
                length = match length {
                    Some(before) if before != told => Some(usize::MAX),
                    _ => Some(told),
                };
            } else if name.eq_ignore_ascii_case("expect") {
                expects_continue = value.trim().eq_ignore_ascii_case("100-continue");
            }
        }
        line.clear();
    }
    if expects_continue {
        let mut out = stream;
        let _ = out.write_all(b"HTTP/1.1 100 Continue\r\n\r\n");
    }
    let mut parts = first.split_whitespace();
    let (method, target) = (parts.next().unwrap_or(""), parts.next().unwrap_or("/"));
    let (path, query) = target.split_once('?').unwrap_or((target, ""));
    let params = parse_query(query);
    let length = length.unwrap_or(0);
    let reply = match method {
        "GET" => route(state, path, &params),
        "POST" if path == "/api/transform/batch" && length <= MAX_BODY => {
            let mut body = vec![0_u8; length];
            match reader.read_exact(&mut body) {
                Ok(()) => batch(state, &params, &String::from_utf8_lossy(&body)),
                Err(e) => error(&e.to_string()),
            }
        }
        _ => error("unsupported request"),
    };
    let head = format!(
        "HTTP/1.1 {}\r\nContent-Type: {}\r\nContent-Length: {}\r\nCache-Control: no-store\r\nConnection: close\r\n{}\r\n",
        reply.status,
        reply.content_type,
        reply.body.len(),
        reply.extra
    );
    let mut out = stream;
    let _ = out
        .write_all(head.as_bytes())
        .and_then(|()| out.write_all(&reply.body));
}

fn route(state: &State, path: &str, p: &HashMap<String, String>) -> Reply {
    match path {
        "/" | "/index.html" => reply("200 OK", "text/html; charset=utf-8", PAGE),
        "/api/status" => json(status(state)),
        "/api/crs" => json(crs_list(state, p)),
        "/api/crs/info" => crs_info(state, p),
        "/api/transform" => transform(state, p),
        "/api/grids" => json(local_grids(state)),
        "/api/geoid" => geoid(state, p),
        "/api/grids/remote" => remote_grids(state, p),
        "/api/grids/download" => download_grid(state, p),
        _ => reply("404 Not Found", "text/plain; charset=utf-8", "not found"),
    }
}

fn status(state: &State) -> String {
    let paths: Vec<String> = state
        .offline
        .search_paths()
        .iter()
        .map(|p| js(&p.display().to_string()))
        .collect();
    format!(
        "{{\"proj\":{},\"version\":{},\"network_feature\":{},\"user_directory\":{},\"search_paths\":[{}],\"endpoint\":{},\"crs_count\":{}}}",
        js(&proj_rs::proj_version().to_string()),
        js(env!("CARGO_PKG_VERSION")),
        cfg!(feature = "network"),
        js(&state.offline.user_directory().display().to_string()),
        paths.join(","),
        js(state.offline.endpoint()),
        state.catalog.len()
    )
}

fn is_horizontal(kind: CatalogKind) -> bool {
    matches!(
        kind,
        CatalogKind::Geographic2D
            | CatalogKind::Geographic3D
            | CatalogKind::Projected
            | CatalogKind::DerivedProjected
            | CatalogKind::Geocentric
            | CatalogKind::Compound
    )
}

fn kind_name(kind: CatalogKind) -> &'static str {
    match kind {
        CatalogKind::Geographic2D => "geographic 2D",
        CatalogKind::Geographic3D => "geographic 3D",
        CatalogKind::Geocentric => "geocentric",
        CatalogKind::Projected => "projected",
        CatalogKind::DerivedProjected => "derived projected",
        CatalogKind::Vertical => "vertical",
        CatalogKind::Compound => "compound",
        CatalogKind::Engineering => "engineering",
        _ => "other",
    }
}

fn bbox_param(p: &HashMap<String, String>) -> Option<BBox> {
    let f = |k: &str| p.get(k).and_then(|v| v.parse::<f64>().ok());
    Some(BBox::new(f("west")?, f("south")?, f("east")?, f("north")?))
}

/// Longitude intervals of a box, split in two when it crosses the antimeridian.
fn spans(b: &BBox) -> Vec<(f64, f64)> {
    if b.west <= b.east {
        vec![(b.west, b.east)]
    } else {
        vec![(b.west, 180.0), (-180.0, b.east)]
    }
}

fn intersects(a: &BBox, b: &BBox) -> bool {
    a.south <= b.north
        && b.south <= a.north
        && spans(a)
            .iter()
            .any(|(w1, e1)| spans(b).iter().any(|(w2, e2)| w1 <= e2 && w2 <= e1))
}

fn bbox_json(b: Option<BBox>) -> String {
    b.map_or_else(
        || "null".to_owned(),
        |b| {
            format!(
                "[{},{},{},{}]",
                num(b.west),
                num(b.south),
                num(b.east),
                num(b.north)
            )
        },
    )
}

fn words_of(p: &HashMap<String, String>) -> Vec<String> {
    p.get("q")
        .map(|q| q.to_lowercase())
        .unwrap_or_default()
        .split_whitespace()
        .map(str::to_owned)
        .collect()
}

fn crs_list(state: &State, p: &HashMap<String, String>) -> String {
    let words = words_of(p);
    let scope = p.get("scope").map_or("horizontal", String::as_str);
    let area = bbox_param(p).or_else(|| {
        let f = |k: &str| p.get(k).and_then(|v| v.parse::<f64>().ok());
        Some(BBox::new(f("lon")?, f("lat")?, f("lon")?, f("lat")?))
    });
    let at_point = p.contains_key("lon");
    let limit = p
        .get("limit")
        .and_then(|l| l.parse().ok())
        .unwrap_or(60_usize);
    let mut seen = BTreeSet::new();
    let mut exact = Vec::new();
    let mut rest = Vec::new();
    for e in &state.catalog {
        let wanted = match scope {
            "vertical" => e.kind == CatalogKind::Vertical,
            "all" => true,
            _ => is_horizontal(e.kind),
        };
        if !wanted || e.deprecated {
            continue;
        }
        match (&area, &e.area_of_use) {
            (Some(a), Some(b)) if !intersects(a, b) => continue,
            (Some(_), None) if at_point => continue,
            _ => {}
        }
        let code = format!("{}:{}", e.authority, e.code);
        let hay = format!("{} {}", code, e.name).to_lowercase();
        if !words.iter().all(|w| hay.contains(w.as_str())) || !seen.insert(code.clone()) {
            continue;
        }
        let item = format!(
            "{{\"code\":{},\"name\":{},\"kind\":{},\"area\":{},\"bbox\":{}}}",
            js(&code),
            js(&e.name),
            js(kind_name(e.kind)),
            js(e.area_name.as_deref().unwrap_or("")),
            bbox_json(e.area_of_use)
        );
        let is_exact = words.len() == 1
            && (code.to_lowercase() == words[0] || e.code.to_lowercase() == words[0]);
        if is_exact {
            exact.push(item);
        } else {
            rest.push(item);
        }
    }
    exact.extend(rest);
    exact.truncate(limit);
    format!("[{}]", exact.join(","))
}

fn crs_info(state: &State, p: &HashMap<String, String>) -> Reply {
    let Some(code) = p.get("code") else {
        return error("code is missing");
    };
    let crs = match Crs::from_user_input(&state.offline, code) {
        Ok(c) => c,
        Err(e) => return error(&format!("{code} : {e}")),
    };
    json(format!(
        "{{\"code\":{},\"name\":{},\"kind\":{},\"area\":{},\"bbox\":{},\"proj\":{},\"wkt\":{},\"projjson\":{}}}",
        js(code),
        js(crs.name()),
        js(&format!("{:?}", crs.kind())),
        js(crs.area_name().unwrap_or("")),
        bbox_json(crs.area_of_use()),
        js(&crs.to_proj_string().unwrap_or_default()),
        js(&crs.to_wkt(WktVersion::Wkt2019).unwrap_or_default()),
        js(&crs.to_projjson().unwrap_or_default())
    ))
}

/// The grid names of a PROJ string: the values of `+grids=`, `+geoidgrids=`, `+file=` and the
/// other `*grids=` keys, with whether the `@` of an optional grid was there.
fn grids_of(proj: &str) -> Vec<(String, bool)> {
    let mut out: Vec<(String, bool)> = Vec::new();
    for token in proj.split_whitespace() {
        let Some((key, value)) = token.trim_start_matches('+').split_once('=') else {
            continue;
        };
        if !key.ends_with("grids") && key != "file" {
            continue;
        }
        for name in value.split(',') {
            let optional = name.starts_with('@');
            let name = name.trim_start_matches('@');
            if !name.is_empty() && !out.iter().any(|(n, _)| n == name) {
                out.push((name.to_owned(), optional));
            }
        }
    }
    out
}

fn grid_dirs(state: &State) -> Vec<PathBuf> {
    let mut dirs: Vec<PathBuf> = vec![state.offline.user_directory()];
    for p in state.offline.search_paths() {
        if !dirs.contains(p) {
            dirs.push(p.clone());
        }
    }
    // The directories of `PROJ_DATA` (else `PROJ_LIB`), where PROJ looks for a grid by name.
    let env = std::env::var_os("PROJ_DATA").or_else(|| std::env::var_os("PROJ_LIB"));
    for p in env.iter().flat_map(std::env::split_paths) {
        if !p.as_os_str().is_empty() && !dirs.contains(&p) {
            dirs.push(p);
        }
    }
    dirs
}

fn grid_is_local(state: &State, name: &str) -> bool {
    proj_rs::info::grid_info(name).is_some_and(|g| g.filename.is_some())
        || grid_dirs(state).iter().any(|d| d.join(name).is_file())
}

fn operation_json(state: &State, op: &proj_rs::OperationInfo) -> String {
    let grids: Vec<String> = grids_of(op.proj_string().unwrap_or(""))
        .into_iter()
        .map(|(g, optional)| {
            format!(
                "{{\"name\":{},\"optional\":{},\"local\":{}}}",
                js(&g),
                optional,
                grid_is_local(state, &g)
            )
        })
        .collect();
    format!(
        "{{\"name\":{},\"accuracy\":{},\"proj\":{},\"ballpark\":{},\"grids\":[{}]}}",
        op.name().map_or_else(|| "null".to_owned(), js),
        op.accuracy().map_or_else(|| "null".to_owned(), num),
        op.proj_string().map_or_else(|| "null".to_owned(), js),
        op.is_ballpark(),
        grids.join(",")
    )
}

fn lonlat(state: &State, crs: &str, point: Point, network: Network) -> String {
    let to_wgs84 = state
        .transformer(crs, "EPSG:4326", network)
        .and_then(|t| t.forward(point).map_err(|e| e.to_string()));
    match to_wgs84 {
        Ok(q) if q.x.is_finite() && q.y.is_finite() => format!("[{},{}]", num(q.x), num(q.y)),
        _ => "null".to_owned(),
    }
}

fn transform(state: &State, p: &HashMap<String, String>) -> Reply {
    let (Some(src), Some(dst)) = (p.get("src"), p.get("dst")) else {
        return error("src and dst are required");
    };
    let (x, y) = match (
        p.get("x").and_then(|v| angle(v)),
        p.get("y").and_then(|v| angle(v)),
    ) {
        (Some(x), Some(y)) => (x, y),
        _ => return error("x and y must be numbers, or angles such as 48°51'24\"N"),
    };
    let z = match p.get("z").filter(|v| !v.trim().is_empty()) {
        None => 0.0,
        Some(v) => match number(v) {
            Some(z) => z,
            None => return error("the height must be a number"),
        },
    };
    let epoch = match p.get("t").filter(|v| !v.trim().is_empty()) {
        None => None,
        Some(v) => match number(v) {
            Some(t) => Some(t),
            None => return error("the epoch must be a decimal year, such as 2024.5"),
        },
    };
    let network = if p.get("network").is_some_and(|n| n == "1") {
        Network::Enabled
    } else {
        Network::Disabled
    };
    let t = match state.transformer(src, dst, network) {
        Ok(t) => t,
        Err(e) => return error(&e),
    };
    let mut input = Point::xyz(x, y, z);
    if let Some(epoch) = epoch {
        input.t = epoch;
    }
    let out = match t.forward(input) {
        Ok(q) => q,
        Err(e) => return error(&e.to_string()),
    };
    let used = t
        .last_used_operation()
        .map_or_else(|| "null".to_owned(), |op| operation_json(state, &op));
    let candidates: Vec<String> = t
        .operations()
        .unwrap_or_default()
        .iter()
        .map(|op| operation_json(state, op))
        .collect();
    json(format!(
        "{{\"x\":{},\"y\":{},\"z\":{},\"used\":{},\"candidates\":[{}],\"src_lonlat\":{},\"dst_lonlat\":{}}}",
        num(out.x),
        num(out.y),
        num(out.z),
        used,
        candidates.join(","),
        lonlat(state, src, input, network),
        lonlat(state, dst, out, network)
    ))
}

/// A number as a person types it: `48.8566` or `48,8566`.
fn number(text: &str) -> Option<f64> {
    let t = text.trim();
    t.parse()
        .ok()
        .or_else(|| t.replace(',', ".").parse().ok())
        .filter(|v: &f64| v.is_finite())
}

const HEMISPHERES: &str = "NSEWnsew";

/// A coordinate as a person types it, in degrees: a decimal number, or degrees, minutes and
/// seconds read by PROJ's `dmstor` (`48°51'24"N`, `48d51'24.5"N`, `48 51 24 N`, `W 1 33 13`).
fn angle(text: &str) -> Option<f64> {
    if let Some(v) = number(text) {
        return Some(v);
    }
    let mut s: String = text
        .trim()
        .chars()
        .map(|c| match c {
            '°' | 'º' => 'd',
            '′' | '’' | '‘' | '´' => '\'',
            '″' | '”' | '“' => '"',
            ',' => '.',
            c => c,
        })
        .collect();
    // verus-mirror:start serve_hemisphere_first
    if let Some(first) = s.chars().next().filter(|c| HEMISPHERES.contains(*c)) {
        s = format!("{}{first}", s[1..].trim());
    }
    // verus-mirror:end serve_hemisphere_first
    if !s.contains(['d', 'D', '\'', '"']) {
        // verus-mirror:start serve_hemisphere_last
        let (groups, hemisphere) = match s.chars().last() {
            Some(c) if HEMISPHERES.contains(c) => {
                (s[..s.len() - 1].trim().to_owned(), c.to_string())
            }
            _ => (s.clone(), String::new()),
        };
        // verus-mirror:end serve_hemisphere_last
        let parts: Vec<&str> = groups.split_whitespace().collect();
        if parts.is_empty() || parts.len() > 3 {
            return None;
        }
        s = parts
            .iter()
            .zip(["d", "'", "\""])
            .map(|(p, m)| format!("{p}{m}"))
            .collect::<String>();
        s.push_str(&hemisphere);
    }
    if has_unsigned_group(&s) {
        return None;
    }
    let s = s.replace(' ', "");
    let (radians, end) = proj_rs::dms::dmstor_with_end(s.as_bytes());
    (end == s.len() && radians.is_finite()).then(|| radians.to_degrees())
}

/// Whether a blank stands between two numbers: `12 30'` does not say what 12 is.
fn has_unsigned_group(text: &str) -> bool {
    let words: Vec<&str> = text.split_whitespace().collect();
    words.windows(2).any(|pair| {
        pair[0].ends_with(|c: char| c.is_ascii_digit() || c == '.')
            && pair[1].starts_with(|c: char| c.is_ascii_digit() || c == '.')
    })
}

fn millis(d: Duration) -> String {
    num(d.as_secs_f64() * 1e3)
}

/// The first three fields of a line: split on tabs, or on blanks when the line has no tab.
fn fields3(line: &str) -> [Option<&str>; 3] {
    let mut out = [None; 3];
    if line.contains('\t') {
        for (slot, field) in out.iter_mut().zip(line.split('\t')) {
            *slot = Some(field);
        }
    } else {
        for (slot, field) in out.iter_mut().zip(line.split_whitespace()) {
            *slot = Some(field);
        }
    }
    out
}

/// The points of a batch body, densely, and for each line whether it held one.
fn parse_batch(
    body: &str,
    epoch: Option<f64>,
    errors: &mut Vec<String>,
) -> (Vec<Point>, Vec<bool>) {
    let mut points = Vec::new();
    let mut valid = Vec::new();
    for (i, line) in body.lines().enumerate() {
        let [x, y, z] = fields3(line);
        if let (Some(x), Some(y)) = (x.and_then(angle), y.and_then(angle)) {
            let mut pt = Point::xyz(x, y, z.and_then(number).unwrap_or(0.0));
            if let Some(epoch) = epoch {
                pt.t = epoch;
            }
            points.push(pt);
            valid.push(true);
        } else {
            valid.push(false);
            if errors.len() < 50 {
                errors.push(format!("{{\"line\":{},\"error\":\"not a point\"}}", i + 1));
            }
        }
    }
    (points, valid)
}

/// Percent-encodes `text` for a header value: the page reads it back with `decodeURIComponent`.
fn header_value(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for b in text.bytes() {
        if b.is_ascii_alphanumeric() || b"-_.~".contains(&b) {
            out.push(char::from(b));
        } else {
            let _ = write!(out, "%{b:02X}");
        }
    }
    out
}

/// Converts the points of `body`, one per line: `x`, `y` and an optional `z` (see [`fields3`]),
/// `x` and `y` read as [`angle`]. The whole set goes through `forward_slice` (the vector path); if a
/// point has no image, the lines are converted one by one so that each failure stays on its line.
/// `mode=scalar` forces the one-by-one loop, to compare.
///
/// The reply is binary: three little-endian `f64` per line (`x`, `y`, `z`, NaN where the line has
/// no image), and the operation, errors and timings in the `X-Proj-Batch` header. 1,000,000 points
/// as JSON took 190 ms to write and as long to parse in the page; as bytes, a few milliseconds.
fn batch(state: &State, p: &HashMap<String, String>, body: &str) -> Reply {
    let (Some(src), Some(dst)) = (p.get("src"), p.get("dst")) else {
        return error("src and dst are required");
    };
    let network = if p.get("network").is_some_and(|n| n == "1") {
        Network::Enabled
    } else {
        Network::Disabled
    };
    let epoch = p.get("t").and_then(|v| number(v));
    let t = match state.transformer(src, dst, network) {
        Ok(t) => t,
        Err(e) => return error(&e),
    };
    let started = Instant::now();
    let mut errors = Vec::new();
    let (mut points, valid) = parse_batch(body, epoch, &mut errors);
    let parsed = started.elapsed();

    let scalar = p.get("mode").is_some_and(|m| m == "scalar");
    let sliced = !scalar && t.forward_slice(&mut points).is_ok();
    if !sliced {
        // `forward_slice` may have changed the points before the one that failed: read them again.
        if !scalar {
            errors.clear();
            points = parse_batch(body, epoch, &mut errors).0;
        }
        // verus-mirror:start serve_batch_lines
        let lines = valid
            .iter()
            .enumerate()
            .filter(|(_, ok)| **ok)
            .map(|(i, _)| i);
        for (pt, line) in points.iter_mut().zip(lines) {
            match t.forward(*pt) {
                Ok(q) => *pt = q,
                Err(e) => {
                    *pt = Point::xyz(f64::NAN, f64::NAN, f64::NAN);
                    if errors.len() < 50 {
                        errors.push(format!(
                            "{{\"line\":{},\"error\":{}}}",
                            line + 1,
                            js(&e.to_string())
                        ));
                    }
                }
            }
        }
        // verus-mirror:end serve_batch_lines
    }
    let transformed = started.elapsed();

    // verus-mirror:start serve_batch_room
    let mut out = Vec::with_capacity(valid.len() * 24);
    // verus-mirror:end serve_batch_room
    let mut dense = points.iter();
    for ok in &valid {
        let q = if *ok { dense.next().copied() } else { None };
        let q = q.unwrap_or(Point::xyz(f64::NAN, f64::NAN, f64::NAN));
        for v in [q.x, q.y, q.z] {
            out.extend_from_slice(&v.to_le_bytes());
        }
    }
    let used = t
        .last_used_operation()
        .map_or_else(|| "null".to_owned(), |op| operation_json(state, &op));
    let serialized = started.elapsed();
    let meta = format!(
        "{{\"errors\":[{}],\"used\":{},\"timing\":{{\"path\":\"{}\",\"points\":{},\"parse_ms\":{},\"transform_ms\":{},\"serialize_ms\":{}}}}}",
        errors.join(","),
        used,
        if sliced { "slice" } else { "scalar" },
        valid.len(),
        millis(parsed),
        millis(transformed - parsed),
        millis(serialized - transformed)
    );
    let mut r = reply("200 OK", "application/octet-stream", out);
    r.extra = format!("X-Proj-Batch: {}\r\n", header_value(&meta));
    r
}

fn local_grids(state: &State) -> String {
    let mut found = Vec::new();
    for dir in grid_dirs(state) {
        let Ok(read) = std::fs::read_dir(&dir) else {
            continue;
        };
        let mut files: Vec<_> = read.flatten().filter(|e| e.path().is_file()).collect();
        files.sort_by_key(std::fs::DirEntry::file_name);
        for entry in files {
            let name = entry.file_name().to_string_lossy().into_owned();
            let ext = entry
                .path()
                .extension()
                .and_then(|e| e.to_str())
                .map(str::to_lowercase)
                .unwrap_or_default();
            if !GRID_EXTENSIONS.contains(&ext.as_str()) || name == "files.geojson" {
                continue;
            }
            let meta = entry.metadata().ok();
            let size = meta.as_ref().map_or(0, std::fs::Metadata::len);
            let modified = meta
                .and_then(|m| m.modified().ok())
                .and_then(|t| t.duration_since(SystemTime::UNIX_EPOCH).ok())
                .map_or(0, |d| d.as_secs());
            found.push(GridFile {
                path: entry.path(),
                dir: dir.clone(),
                name,
                ext,
                size,
                modified,
            });
        }
    }
    // Describing a grid reads the whole file: one worker per core, and only for new or changed files.
    let cached = |f: &GridFile| {
        let cache = state.grids.lock().unwrap_or_else(PoisonError::into_inner);
        cache
            .get(&f.path)
            .filter(|c| (c.0, c.1) == (f.size, f.modified))
            .map(|c| c.2.clone())
    };
    let next = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for _ in 0..std::thread::available_parallelism().map_or(4, std::num::NonZero::get) {
            scope.spawn(|| {
                while let Some(f) = found.get(next.fetch_add(1, Ordering::Relaxed)) {
                    if cached(f).is_none() {
                        let item = grid_item(f);
                        let mut cache = state.grids.lock().unwrap_or_else(PoisonError::into_inner);
                        cache.insert(f.path.clone(), (f.size, f.modified, item));
                    }
                }
            });
        }
    });
    let items: Vec<String> = found.iter().filter_map(cached).collect();
    format!("[{}]", items.join(","))
}

struct GridFile {
    path: PathBuf,
    dir: PathBuf,
    name: String,
    ext: String,
    size: u64,
    modified: u64,
}

fn grid_item(f: &GridFile) -> String {
    let (format_name, extent) = match proj_rs::info::grid_info(&f.name) {
        Some(g) => {
            let deg = |v: f64| {
                if v.abs() <= std::f64::consts::TAU {
                    v.to_degrees()
                } else {
                    v
                }
            };
            let extent = format!(
                "[{},{},{},{}]",
                num(deg(g.lower_left.lon)),
                num(deg(g.lower_left.lat)),
                num(deg(g.upper_right.lon)),
                num(deg(g.upper_right.lat))
            );
            (g.format, extent)
        }
        None => (f.ext.clone(), "null".to_owned()),
    };
    let vertical = proj_rs::grids::VerticalShiftGridSet::open(&f.name).is_ok();
    format!(
        "{{\"name\":{},\"dir\":{},\"size\":{},\"modified\":{},\"format\":{},\"extent\":{},\"vertical\":{}}}",
        js(&f.name),
        js(&f.dir.display().to_string()),
        f.size,
        f.modified,
        js(&format_name),
        extent,
        vertical
    )
}

/// The undulation `N` of a local vertical grid on a lon/lat grid of the whole Earth, for the
/// Geoid tab. `step` is in degrees, 0.1 to 2 (default 0.5): `h = round(180 / step)` rows from
/// the south pole to the north pole, `2h` columns from lon -180 (the 180th meridian is not
/// repeated), so the step is `180 / h`. The reply is binary: `w * h` little-endian `f32` in metres,
/// row by row from the south, NaN where the grid has no value; `X-Geoid` holds the
/// percent-encoded JSON `{w,h,lon0,lat0,step,min,max}` (`min` and `max` over the finite values).
fn geoid(state: &State, p: &HashMap<String, String>) -> Reply {
    let Some(name) = p.get("grid") else {
        return error("grid is required");
    };
    if name.contains(['/', '\\']) || name.contains("..") || !grid_is_local(state, name) {
        return error("unknown grid");
    }
    let step = p
        .get("step")
        .and_then(|s| number(s))
        .filter(|s| s.is_finite())
        .unwrap_or(0.5)
        .clamp(0.1, 2.0);
    #[expect(
        clippy::cast_possible_truncation,
        clippy::cast_sign_loss,
        clippy::as_conversions,
        reason = "180 / step is between 90 and 1800"
    )]
    // verus-mirror:start serve_geoid_size
    let h = (180.0 / step).round() as usize;
    let (w, rows) = (2 * h, h + 1);
    // verus-mirror:end serve_geoid_size
    let step = 180.0 / num_f64(h);
    let mut builder = ProjBuilder::new();
    let _ = builder.enable_network(false);
    for path in state.offline.search_paths() {
        if builder.set_search_paths(path).is_err() {
            return error("a search path is not valid UTF-8");
        }
    }
    let op = match builder.proj(&format!("+proj=vgridshift +grids={name} +multiplier=1")) {
        Ok(op) => op,
        Err(e) => return error(&format!("{name} is not a vertical grid: {e}")),
    };
    // `vgridshift` forward on a height 0 gives the shift of the grid, `N` in metres.
    // verus-mirror:start serve_geoid_values
    let values: Vec<f32> = (0..rows * w)
        .map(|i| {
            let lon = (-180.0 + step * num_f64(i % w)).to_radians();
            let lat = (-90.0 + step * num_f64(i / w)).to_radians();
            op.convert_xyz(lon, lat, 0.0)
                .map_or(f32::NAN, |(_, _, z)| undulation(z))
        })
        .collect();
    // verus-mirror:end serve_geoid_values
    let finite = || values.iter().copied().filter(|v| v.is_finite());
    let min = finite().fold(f32::INFINITY, f32::min);
    let max = finite().fold(f32::NEG_INFINITY, f32::max);
    if !min.is_finite() {
        return error(&format!("{name} has no value on the Earth grid"));
    }
    let mut r = reply(
        "200 OK",
        "application/octet-stream",
        values
            .iter()
            .flat_map(|v| v.to_le_bytes())
            .collect::<Vec<u8>>(),
    );
    let meta = format!(
        "{{\"w\":{w},\"h\":{rows},\"lon0\":-180,\"lat0\":-90,\"step\":{},\"min\":{min},\"max\":{max}}}",
        num(step)
    );
    r.extra = format!("X-Geoid: {}\r\n", header_value(&meta));
    r
}

/// `z`, the undulation in metres, as the `f32` of the reply; NaN when the point has no value.
#[expect(
    clippy::cast_possible_truncation,
    clippy::as_conversions,
    reason = "centimetres are well inside f32"
)]
fn undulation(z: f64) -> f32 {
    if z.is_finite() {
        ((z * 100.0).round() / 100.0) as f32
    } else {
        f32::NAN
    }
}

fn num_f64(n: usize) -> f64 {
    f64::from(u32::try_from(n).unwrap_or(u32::MAX))
}

#[cfg(feature = "network")]
fn index(state: &State) -> Result<proj_rs::projsync::Index, String> {
    let dir = state.offline.user_directory();
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let path = dir.join(proj_rs::projsync::INDEX_FILE_NAME);
    let fresh = std::fs::metadata(&path)
        .and_then(|m| m.modified())
        .ok()
        .and_then(|t| t.elapsed().ok())
        .is_some_and(|age| age < Duration::from_secs(86_400));
    if !fresh {
        let url = format!(
            "{}/{}",
            state.offline.endpoint().trim_end_matches('/'),
            proj_rs::projsync::INDEX_FILE_NAME
        );
        proj_rs::projsync::download(&dir, &url)
            .map_err(|e| format!("download of {} failed", e.url()))?;
    }
    let text = std::fs::read_to_string(&path).map_err(|e| e.to_string())?;
    proj_rs::projsync::Index::parse(&text).map_err(|e| format!("{e:?}"))
}

#[cfg(feature = "network")]
fn remote_grids(state: &State, p: &HashMap<String, String>) -> Reply {
    use proj_rs::projsync::Geometry;
    let index = match index(state) {
        Ok(i) => i,
        Err(e) => return error(&e),
    };
    let words = words_of(p);
    let area = bbox_param(p);
    let dirs = grid_dirs(state);
    let mut items = Vec::new();
    for e in index.entries() {
        if e.version_removed.is_some() || e.name.ends_with(".txt") {
            continue;
        }
        let bbox = match e.geometry {
            Geometry::Bounds {
                west,
                south,
                east,
                north,
            } => Some(BBox::new(west, south, east, north)),
            Geometry::World { south, north } => Some(BBox::new(-180.0, south, 180.0, north)),
            _ => None,
        };
        if let (Some(a), Some(b)) = (&area, &bbox) {
            if !intersects(a, b) {
                continue;
            }
        }
        let hay = format!(
            "{} {} {}",
            e.name,
            e.source_id.as_deref().unwrap_or(""),
            e.area_of_use.as_deref().unwrap_or("")
        )
        .to_lowercase();
        if !words.iter().all(|w| hay.contains(w.as_str())) {
            continue;
        }
        items.push(format!(
            "{{\"name\":{},\"source\":{},\"area\":{},\"size\":{},\"bbox\":{},\"local\":{}}}",
            js(&e.name),
            js(e.source_id.as_deref().unwrap_or("")),
            js(e.area_of_use.as_deref().unwrap_or("")),
            e.file_size,
            bbox_json(bbox),
            dirs.iter().any(|d| d.join(&e.name).is_file())
        ));
        if items.len() >= 300 {
            break;
        }
    }
    json(format!("[{}]", items.join(",")))
}

#[cfg(feature = "network")]
fn download_grid(state: &State, p: &HashMap<String, String>) -> Reply {
    let name = p
        .get("name")
        .filter(|n| !n.is_empty() && !n.contains(['/', '\\']) && !n.contains(".."));
    let Some(name) = name else {
        return error("a grid file name is required");
    };
    let dir = state.offline.user_directory();
    if let Err(e) = std::fs::create_dir_all(&dir) {
        return error(&format!("{}: {e}", dir.display()));
    }
    let url = format!("{}/{name}", state.offline.endpoint().trim_end_matches('/'));
    match proj_rs::projsync::download(&dir, &url) {
        Ok(path) => {
            state.grids_changed();
            json(format!("{{\"path\":{}}}", js(&path.display().to_string())))
        }
        Err(e) => error(&format!("download of {} failed", e.url())),
    }
}

#[cfg(not(feature = "network"))]
fn remote_grids(_: &State, _: &HashMap<String, String>) -> Reply {
    error("proj-rs was built without the `network` feature")
}

#[cfg(not(feature = "network"))]
fn download_grid(_: &State, _: &HashMap<String, String>) -> Reply {
    error("proj-rs was built without the `network` feature")
}

fn parse_query(query: &str) -> HashMap<String, String> {
    query
        .split('&')
        .map(|pair| pair.split_once('=').unwrap_or((pair, "")))
        .filter(|(k, _)| !k.is_empty())
        .map(|(k, v)| (percent_decode(k), percent_decode(v)))
        .collect()
}

// verus-mirror:start serve_percent_decode
fn percent_decode(text: &str) -> String {
    let bytes = text.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        let hex = (bytes[i] == b'%' && i + 2 < bytes.len())
            .then(|| std::str::from_utf8(&bytes[i + 1..i + 3]).ok())
            .flatten()
            .filter(|h| !h.starts_with('+'))
            .and_then(|h| u8::from_str_radix(h, 16).ok());
        match (bytes[i], hex) {
            (_, Some(b)) => {
                out.push(b);
                i += 2;
            }
            (b'+', None) => out.push(b' '),
            (b, None) => out.push(b),
        }
        i += 1;
    }
    String::from_utf8_lossy(&out).into_owned()
}
// verus-mirror:end serve_percent_decode

fn js(text: &str) -> String {
    let mut out = String::with_capacity(text.len() + 2);
    out.push('"');
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if u32::from(c) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", u32::from(c));
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn num(v: f64) -> String {
    if v.is_finite() {
        format!("{v}")
    } else {
        "null".to_owned()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn query_values_are_decoded() {
        let q = parse_query("src=EPSG%3A2154%2B5720&q=lambert+93&x=1,5&flag");
        assert_eq!(q["src"], "EPSG:2154+5720");
        assert_eq!(q["q"], "lambert 93");
        assert_eq!(q["x"], "1,5");
        assert_eq!(q["flag"], "");
        assert_eq!(parse_query("x=%+5")["x"], "% 5");
    }

    #[test]
    fn grids_are_read_from_a_proj_string() {
        let g = grids_of(
            "+proj=pipeline +step +proj=vgridshift +grids=@us_nga_egm08_25.tif,fr_ign_RAF20.tif +multiplier=1",
        );
        assert_eq!(
            g,
            vec![
                ("us_nga_egm08_25.tif".to_owned(), true),
                ("fr_ign_RAF20.tif".to_owned(), false)
            ]
        );
    }

    #[test]
    fn boxes_across_the_antimeridian_intersect() {
        assert!(intersects(
            &BBox::new(170.0, -50.0, -170.0, -30.0),
            &BBox::new(175.0, -45.0, 178.0, -40.0)
        ));
        assert!(!intersects(
            &BBox::new(-5.0, 41.0, 10.0, 52.0),
            &BBox::new(100.0, 0.0, 120.0, 20.0)
        ));
    }

    #[test]
    fn angles_read_as_decimal_or_degrees_minutes_seconds() {
        let close = |text: &str, want: f64| {
            let got = angle(text).unwrap_or_else(|| panic!("{text} does not read"));
            assert!((got - want).abs() < 1e-9, "{text}: {got} != {want}");
        };
        let paris = 48.0 + 51.0 / 60.0 + 24.0 / 3600.0;
        close("48.8566", 48.8566);
        close("48,8566", 48.8566);
        close("48°51'24\"N", paris);
        close("48°51′24″ N", paris);
        close("48d51'24\"", paris);
        close("48 51 24 N", paris);
        close("48 51 24", paris);
        close("N 48 51 24", paris);
        close("48 51 24 S", -paris);
        close("W 1 33 13", -(1.0 + 33.0 / 60.0 + 13.0 / 3600.0));
        close("2°21'7,92\"E", 2.0 + 21.0 / 60.0 + 7.92 / 3600.0);
        assert_eq!(angle("Paris"), None);
        assert_eq!(angle(""), None);
        assert_eq!(angle("1 2 3 4"), None);
        for unclear in ["12 30'", "48° 51 24", "48 51' 24", "48d 51 24 N"] {
            assert_eq!(angle(unclear), None, "{unclear}");
        }
        close("48° 51' 24\" N", paris);
    }

    /// A 1-degree Earth grid of the small vertical test grid: the route answers a binary body
    /// whose size and `X-Geoid` header agree, and refuses names that are not grid names.
    #[test]
    fn geoid_route_samples_a_vertical_grid() {
        let dir = std::env::temp_dir().join(format!("proj-rs-serve-geoid-{}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("scratch directory");
        let src = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("data/tests/test_vgrid_pixelisarea.tif");
        std::fs::copy(src, dir.join("vgrid.tif")).expect("copy the grid");
        let ctx = Context::builder()
            .network(Network::Disabled)
            .search_path(&dir)
            .build();
        let state = State {
            offline: context_like(&ctx, Network::Disabled),
            catalog: Vec::new(),
            built: Mutex::new(Built::new(&ctx)),
            grids: Mutex::default(),
        };
        let q = |g: &str| parse_query(&format!("grid={g}&step=1"));
        let ok = route(&state, "/api/geoid", &q("vgrid.tif"));
        assert_eq!(ok.status, "200 OK", "{}", String::from_utf8_lossy(&ok.body));
        assert_eq!(ok.body.len(), 360 * 181 * 4);
        assert!(ok
            .extra
            .starts_with("X-Geoid: %7B%22w%22%3A360%2C%22h%22%3A181"));
        for bad in ["..%2Fvgrid.tif", "nothere.tif", "a%5Cb.tif"] {
            assert_eq!(
                route(&state, "/api/geoid", &q(bad)).status,
                "400 Bad Request"
            );
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn strings_are_escaped_for_json() {
        assert_eq!(js("a\"b\\c\n"), "\"a\\\"b\\\\c\\n\"");
    }
}
