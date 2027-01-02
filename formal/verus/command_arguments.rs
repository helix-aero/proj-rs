#![feature(pattern)]
use vstd::prelude::*;
use vstd::slice::*;
use vstd::std_specs::iter::IteratorSpec;
use vstd::string::*;
use vstd::utf8::*;

macro_rules! format {
    ($($part:tt)*) => {
        message()
    };
}

macro_rules! shown {
    ($($part:tt)*) => {
        nothing()
    };
}

verus! {

global size_of usize == 8;

#[verifier::external_trait_specification]
pub trait ExPattern: Sized {
    type ExternalTraitSpecificationFor: std::str::pattern::Pattern;
}

pub assume_specification<P: std::str::pattern::Pattern>[ str::starts_with::<P> ](text: &str, wanted: P) -> bool;

pub assume_specification<P: std::str::pattern::Pattern>[ str::strip_prefix::<P> ](text: &str, wanted: P) -> Option<&str>;

pub assume_specification<P: std::str::pattern::Pattern>[ str::split_once::<P> ](text: &str, wanted: P) -> Option<(&str, &str)>;

pub assume_specification[ str::to_ascii_lowercase ](text: &str) -> String;

pub assume_specification[ String::as_bytes ](text: &String) -> (bytes: &[u8])
    ensures
        bytes@ == encode_utf8(text@),
;

pub assume_specification<T, F: FnOnce(&T) -> bool>[ Option::<T>::filter ](option: Option<T>, test: F) -> (result: Option<T>)
    requires
        option matches Some(value) ==> call_requires(test, (&value,)),
    ensures
        result matches Some(value) ==> option == Some(value) && call_ensures(test, (&value,), true),
;

#[verifier::external_body]
fn message() -> String {
    unimplemented!()
}

#[verifier::external_body]
fn nothing() {
}

pub assume_specification<I: std::slice::SliceIndex<str>>[ <str as std::ops::Index<I>>::index ](
    text: &str,
    range: I,
) -> (part: &<I as std::slice::SliceIndex<str>>::Output)
    ensures
        range.index_postcondition(text, part),
;

mod places {
    use super::*;

    pub proof fn first_scalar_ends_on_a_char(bytes: Seq<u8>)
        requires
            valid_utf8(bytes),
            bytes.len() > 0,
        ensures
            is_char_boundary(bytes, length_of_first_scalar(bytes)),
            0 < length_of_first_scalar(bytes) <= bytes.len(),
    {
        reveal_with_fuel(is_char_boundary, 2);
    }

    pub proof fn next_char(bytes: Seq<u8>, at: int)
        requires
            valid_utf8(bytes),
            is_char_boundary(bytes, at),
            0 <= at < bytes.len(),
        ensures
            bytes[at] < 0x80 ==> is_char_boundary(bytes, at + 1),
            bytes[at] == 0xC2 ==> at + 2 <= bytes.len() && is_char_boundary(bytes, at + 2),
            !is_continuation_byte(bytes[at]),
        decreases at,
    {
        is_char_boundary_iff_not_is_continuation_byte(bytes, at);
        if at == 0 {
            first_scalar_ends_on_a_char(bytes);
            reveal_with_fuel(valid_utf8, 2);
        } else {
            let first = length_of_first_scalar(bytes);
            let rest = pop_first_scalar(bytes);
            first_scalar_ends_on_a_char(bytes);
            reveal_with_fuel(is_char_boundary, 2);
            assert(at >= first) by {
                if at < first {
                    assert(!is_char_boundary(rest, at - first));
                }
            }
            assert(rest.len() == bytes.len() - first);
            assert(rest[at - first] == bytes[at]);
            next_char(rest, at - first);
        }
    }

    #[verifier::external_body]
    pub proof fn a_text_fits(text: &str)
        ensures
            text.spec_bytes().len() <= isize::MAX,
    {
    }

    pub broadcast proof fn a_text_is_whole_characters(text: &str)
        ensures
            #![trigger text.spec_bytes()]
            valid_utf8(text.spec_bytes()),
            is_char_boundary(text.spec_bytes(), 0),
            is_char_boundary(text.spec_bytes(), text.spec_bytes().len() as int),
            text.spec_bytes().len() <= isize::MAX,
    {
        a_text_fits(text);
        encode_utf8_valid_utf8(text@);
        is_char_boundary_start_end_of_seq(text.spec_bytes());
    }

    pub proof fn a_cut_of_a_part(bytes: Seq<u8>, from: int, to: int, at: int)
        requires
            valid_utf8(bytes),
            0 <= from <= to <= bytes.len(),
            is_char_boundary(bytes, from),
            is_char_boundary(bytes, to),
            0 <= at <= to - from,
            is_char_boundary(bytes[from..to], at),
        ensures
            is_char_boundary(bytes, from + at),
    {
        lemma_valid_utf8_subrange(bytes, from, to);
        if at < to - from {
            is_char_boundary_iff_not_is_continuation_byte(bytes[from..to], at);
            assert(bytes[from..to][at] == bytes[from + at]);
            is_char_boundary_iff_not_is_continuation_byte(bytes, from + at);
        }
    }
}

use places::*;

broadcast use places::a_text_is_whole_characters;

struct ExitCode;

impl ExitCode {
    const SUCCESS: ExitCode = ExitCode;

    #[verifier::external_body]
    fn from(code: u8) -> ExitCode {
        unimplemented!()
    }
}

mod gie {
    use super::*;

    struct Options {
        help: bool,
        version: bool,
        list: bool,
        verbose: usize,
        quiet: bool,
        output: Option<String>,
        files: Vec<String>,
    }

    #[verifier::external_body]
    fn no_options() -> Options {
        unimplemented!()
    }

    #[verifier::external_body]
    fn one_more(count: &mut usize) {
        *count += 1;
    }

    #[verifier::external_body]
    fn after_the_dash(arg: &String) -> (chars: std::str::Chars<'_>)
        ensures
            chars.decrease() is Some,
    {
        arg[1..].chars()
    }

    #[verifier::external_body]
    fn rest_of(chars: &mut std::str::Chars<'_>) -> String {
        chars.by_ref().collect()
    }

    // verus-mirror:start gie_parse
    fn parse(args: &[String]) -> Result<Options, String> {
        // prod: let mut options = Options::default();
        let mut options = no_options(); // verus
        let mut iter = args.iter();
        let mut only_files = false;
        while let Some(arg) = iter.next()
            // verus-begin
            invariant
                iter.decrease() is Some,
            decreases iter.decrease()->0,
            // verus-end
        {
            let ghost left = iter.decrease()->0; // verus
            if only_files || arg == "-" || !arg.starts_with('-') {
                options.files.push(arg.clone());
            } else if arg == "--" {
                only_files = true;
            } else if let Some(long) = arg.strip_prefix("--") {
                let (name, value) = match long.split_once('=') {
                    Some((name, value)) => (name, Some(value.to_owned())),
                    None => (long, None),
                };
                match name {
                    // prod: "help" =>
                    text if text == "help" => // verus
                    options.help = true,
                    // prod: "list" =>
                    text if text == "list" => // verus
                    options.list = true,
                    // prod: "version" =>
                    text if text == "version" => // verus
                    options.version = true,
                    // prod: "verbose" =>
                    text if text == "verbose" => // verus
                    // prod: options.verbose += 1,
                    one_more(&mut options.verbose), // verus
                    // prod: "quiet" =>
                    text if text == "quiet" => // verus
                    options.quiet = true,
                    // prod: "output" =>
                    text if text == "output" => // verus
                    {
                        let value = match value {
                            Some(value) => value,
                            None => iter
                                .next()
                                .cloned()
                                .ok_or_else(|| format!("Invalid option \"{name}\""))?,
                        };
                        options.output = Some(value);
                    }
                    _ => return Err(format!("Invalid option \"{name}\"")),
                }
            } else {
                // prod: let mut chars = arg[1..].chars();
                let mut chars = after_the_dash(arg); // verus
                while let Some(flag) = chars.next()
                    // verus-begin
                    invariant_except_break
                        chars.decrease() is Some,
                    invariant
                        iter.decrease() is Some,
                        iter.decrease()->0 <= left,
                    decreases chars.decrease()->0,
                    // verus-end
                {
                    match flag {
                        'h' => options.help = true,
                        'l' => options.list = true,
                        // prod: 'v' => options.verbose += 1,
                        'v' => one_more(&mut options.verbose), // verus
                        'q' => options.quiet = true,
                        'o' => {
                            // prod: let rest: String = chars.by_ref().collect();
                            let rest: String = rest_of(&mut chars); // verus
                            let value = if rest.is_empty() {
                                iter.next()
                                    .cloned()
                                    .ok_or_else(|| "Invalid option \"o\"".to_owned())?
                            } else {
                                rest
                            };
                            options.output = Some(value);
                            break;
                        }
                        other => return Err(format!("Invalid option \"{other}\"")),
                    }
                }
            }
        }
        Ok(options)
    }
    // verus-mirror:end gie_parse
}

mod serve {
    use super::*;

    const DEFAULT_PORT: u16 = 8765;

    #[verifier::external_body]
    fn port_of(text: &String) -> Option<u16> {
        text.parse().ok()
    }

    fn run(args: &[String]) -> ExitCode {
    // verus-mirror:start serve_run_arguments
    let mut port = DEFAULT_PORT;
    let mut open = false;
    let mut it = args.iter();
    while let Some(arg) = it.next()
        // verus-begin
        invariant
            it.decrease() is Some,
        decreases it.decrease()->0,
        // verus-end
    {
        match arg.as_str() {
            // prod: "--port" =>
            text if text == "--port" => // verus
            // prod: match it.next().and_then(|p| p.parse().ok()) {
            match it.next().and_then(|p| port_of(p)) { // verus
                Some(p) => port = p,
                None => {
                    // prod: eprintln!("proj-rs serve: --port takes a number");
                    shown!("proj-rs serve: --port takes a number"); // verus
                    return ExitCode::from(1);
                }
            },
            // prod: "--open" =>
            text if text == "--open" => // verus
            open = true,
            // prod: "-h" | "--help" =>
            text if text == "-h" || text == "--help" => // verus
            {
                // prod: println!(
                shown!( // verus
                    "usage: proj-rs serve [--port N] [--open]\n\nServes a conversion page on http://localhost:N/ (default {DEFAULT_PORT})."
                );
                return ExitCode::SUCCESS;
            }
            other => {
                // prod: eprintln!("proj-rs serve: unknown argument '{other}'");
                shown!("proj-rs serve: unknown argument '{other}'"); // verus
                return ExitCode::from(1);
            }
        }
    }
    // verus-mirror:end serve_run_arguments
        ExitCode::SUCCESS
    }
}

mod projsync {
    use super::*;

    #[verifier::external_body]
    struct PathBuf;

    impl PathBuf {
        #[verifier::external_body]
        fn from(text: String) -> PathBuf {
            unimplemented!()
        }
    }

    struct Bbox;

    enum SpatialTest {
        Contains,
        Intersects,
    }

    enum WorldCoverage {
        Include,
        Exclude,
    }

    enum VersionFiltering {
        Apply,
        Ignore,
    }

    enum Chatter {
        Normal,
        Quiet,
    }

    struct Query {
        source_id: String,
        area_of_use: String,
        file: String,
        bbox: Option<Bbox>,
        all: bool,
        spatial_test: SpatialTest,
        world_coverage: WorldCoverage,
        version_filtering: VersionFiltering,
    }

    struct Options {
        endpoint: Option<String>,
        target_dir: Option<PathBuf>,
        local_index: Option<PathBuf>,
        list_files: bool,
        dry_run: bool,
        chatter: Chatter,
        verbose: bool,
        query: Query,
    }

    impl Options {
        #[verifier::external_body]
        fn default() -> Options {
            unimplemented!()
        }
    }

    #[verifier::external_body]
    fn usage_error() -> ExitCode {
        unimplemented!()
    }

    #[verifier::external_body]
    fn warn(text: &str) {
    }

    #[verifier::external_body]
    fn say(text: &str) {
    }

    #[verifier::external_body]
    fn system_data_directory() -> Option<PathBuf> {
        unimplemented!()
    }

    #[verifier::external_body]
    fn parse_bbox(text: &str) -> Result<Bbox, ExitCode> {
        unimplemented!()
    }

    // verus-mirror:start projsync_parse
    fn parse(args: &[String]) -> Result<Options, ExitCode> {
        let mut options = Options::default();
        let mut bbox: Option<Bbox> = None;
        let mut iter = args.iter();
        while let Some(arg) = iter.next()
            // verus-begin
            invariant
                iter.decrease() is Some,
            decreases iter.decrease()->0,
            // verus-end
        {
            // prod: let mut value = || iter.next().cloned();
            match arg.as_str() {
                // prod: "--endpoint" =>
                text if text == "--endpoint" => // verus
                // prod: options.endpoint = Some(value().ok_or_else(usage_error)?),
                options.endpoint = Some(iter.next().cloned().ok_or_else(usage_error)?), // verus
                // prod: "--user-writable-directory" | "--user-directory" =>
                text if text == "--user-writable-directory" || text == "--user-directory" => // verus
                {}
                // prod: "--system-directory" =>
                text if text == "--system-directory" => // verus
                // prod: options.target_dir = proj_rs::system_data_directory(),
                options.target_dir = system_data_directory(), // verus
                // prod: "--target-dir" =>
                text if text == "--target-dir" => // verus
                {
                    // prod: options.target_dir = Some(PathBuf::from(value().ok_or_else(usage_error)?));
                    options.target_dir = Some(PathBuf::from(iter.next().cloned().ok_or_else(usage_error)?)); // verus
                }
                // prod: "--local-geojson-file" =>
                text if text == "--local-geojson-file" => // verus
                {
                    // prod: options.local_index = Some(PathBuf::from(value().ok_or_else(usage_error)?));
                    options.local_index = Some(PathBuf::from(iter.next().cloned().ok_or_else(usage_error)?)); // verus
                }
                // prod: "--list-files" =>
                text if text == "--list-files" => // verus
                options.list_files = true,
                // prod: "--source-id" =>
                text if text == "--source-id" => // verus
                // prod: options.query.source_id = value().ok_or_else(usage_error)?,
                options.query.source_id = iter.next().cloned().ok_or_else(usage_error)?, // verus
                // prod: "--area-of-use" =>
                text if text == "--area-of-use" => // verus
                // prod: options.query.area_of_use = value().ok_or_else(usage_error)?,
                options.query.area_of_use = iter.next().cloned().ok_or_else(usage_error)?, // verus
                // prod: "--file" =>
                text if text == "--file" => // verus
                // prod: options.query.file = value().ok_or_else(usage_error)?,
                options.query.file = iter.next().cloned().ok_or_else(usage_error)?, // verus
                // prod: "--bbox" =>
                text if text == "--bbox" => // verus
                {
                    // prod: let text = value().ok_or_else(usage_error)?;
                    let text = iter.next().cloned().ok_or_else(usage_error)?; // verus
                    bbox = Some(parse_bbox(&text)?);
                }
                // prod: "--spatial-test" =>
                text if text == "--spatial-test" => // verus
                {
                    // prod: let text = value().ok_or_else(usage_error)?;
                    let text = iter.next().cloned().ok_or_else(usage_error)?; // verus
                    options.query.spatial_test = match text.to_ascii_lowercase().as_str() {
                        // prod: "contains" =>
                        text if text == "contains" => // verus
                        SpatialTest::Contains,
                        // prod: "intersects" =>
                        text if text == "intersects" => // verus
                        SpatialTest::Intersects,
                        _ => {
                            warn(&format!(
                                "Unrecognized value for option --spatial-test: {text}"
                            ));
                            return Err(usage_error());
                        }
                    };
                }
                // prod: "--dry-run" =>
                text if text == "--dry-run" => // verus
                options.dry_run = true,
                // prod: "--exclude-world-coverage" =>
                text if text == "--exclude-world-coverage" => // verus
                {
                    options.query.world_coverage = WorldCoverage::Exclude;
                }
                // prod: "--all" =>
                text if text == "--all" => // verus
                options.query.all = true,
                // prod: "--no-version-filtering" =>
                text if text == "--no-version-filtering" => // verus
                {
                    options.query.version_filtering = VersionFiltering::Ignore;
                }
                // prod: "-q" | "--quiet" =>
                text if text == "-q" || text == "--quiet" => // verus
                options.chatter = Chatter::Quiet,
                // prod: "--verbose" =>
                text if text == "--verbose" => // verus
                options.verbose = true,
                // prod: "--version" =>
                text if text == "--version" => // verus
                {
                    say(&format!(
                        "projsync {} (Rust port of PROJ 9.9.1)",
                        env!("CARGO_PKG_VERSION")
                    ));
                    return Err(ExitCode::SUCCESS);
                }
                // prod: "--help" =>
                text if text == "--help" => // verus
                {
                    // prod: let _ = write!(io::stdout().lock(), "{USAGE}");
                    shown!(io::stdout().lock(), "{USAGE}"); // verus
                    return Err(ExitCode::SUCCESS);
                }
                _ => return Err(usage_error()),
            }
        }
        options.query.bbox = bbox;
        let asked = options.list_files
            || !options.query.file.is_empty()
            || !options.query.source_id.is_empty()
            || !options.query.area_of_use.is_empty()
            || options.query.bbox.is_some()
            || options.query.all;
        if !asked {
            warn(
                "At least one of --list-files, --file, --source-id, --area-of-use, --bbox or \
                 --all must be specified.\n",
            );
            return Err(usage_error());
        }
        Ok(options)
    }
    // verus-mirror:end projsync_parse
}

mod gpu_bench {
    use super::*;

    struct Options {
        sizes: Vec<usize>,
        cpu_points: usize,
    }

    #[verifier::external_body]
    struct Args {
        inner: std::iter::Skip<std::env::Args>,
    }

    impl Args {
        uninterp spec fn left(&self) -> nat;

        #[verifier::external_body]
        fn next(&mut self) -> (arg: Option<String>)
            ensures
                arg is Some ==> final(self).left() < old(self).left(),
                final(self).left() <= old(self).left(),
        {
            self.inner.next()
        }
    }

    #[verifier::external_body]
    fn arguments() -> Args {
        Args { inner: std::env::args().skip(1) }
    }

    #[verifier::external_body]
    fn refused() {
        unimplemented!()
    }

    #[verifier::external_body]
    fn point_counts(list: Option<String>) -> Vec<usize> {
        unimplemented!()
    }

    // verus-mirror:start gpu_bench_parse_args
    fn parse_args() -> Options {
        let mut options = Options {
            sizes: vec![100_000, 1_000_000, 4_000_000],
            cpu_points: 1_000_000,
        };
        // prod: let mut args = std::env::args().skip(1);
        let mut args = arguments(); // verus
        while let Some(arg) = args.next()
            // verus-begin
            decreases args.left(),
            // verus-end
        {
            match arg.as_str() {
                // prod: "--quick" =>
                text if text == "--quick" => // verus
                {
                    options.sizes = vec![100_000, 1_000_000];
                    options.cpu_points = 200_000;
                }
                // prod: "--big" =>
                text if text == "--big" => // verus
                options.sizes = vec![1_000_000, 4_000_000, 16_000_000],
                // prod: "--sizes" =>
                text if text == "--sizes" => // verus
                {
                    // prod: options.sizes = args
                    // prod: .next()
                    // prod: .expect("--sizes takes a comma list")
                    // prod: .split(',')
                    // prod: .map(|size| size.trim().parse().expect("a point count"))
                    // prod: .collect();
                    options.sizes = point_counts(args.next()); // verus
                }
                // prod: other => panic!("unknown option {other}: --quick --big --sizes a,b,c"),
                _ => refused(), // verus
            }
        }
        options
    }
    // verus-mirror:end gpu_bench_parse_args
}

fn main() {
}

} // verus!
