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

pub assume_specification<'a, P: std::str::pattern::Pattern>[ str::trim_start_matches::<P> ](text: &'a str, wanted: P) -> &'a str;

#[verifier::external_trait_specification]
pub trait ExFromStr: Sized {
    type ExternalTraitSpecificationFor: std::str::FromStr;

    type Err;
}

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExParseFloatError(std::num::ParseFloatError);

pub assume_specification<F: std::str::FromStr>[ str::parse::<F> ](text: &str) -> Result<F, <F as std::str::FromStr>::Err>;

pub assume_specification[ char::to_digit ](letter: char, radix: u32) -> Option<u32>;

#[verifier::external_body]
fn joined(parts: &Vec<String>) -> String {
    parts.join(" ")
}

mod cs2cs {
    use super::*;

    struct NumFmt;

    struct Area;

    struct Options {
        inverse: bool,
        echo: bool,
        reverse_in: bool,
        reverse_out: bool,
        monitor: bool,
        allow_ballpark: bool,
        promote_3d: bool,
        dms_wide: bool,
        list: bool,
        dms_fract: i32,
        tag: char,
        error_text: String,
        number_fmt: Option<NumFmt>,
        debug_level: Option<i32>,
        area_name: Option<String>,
        bbox: Option<Area>,
        authority: Option<String>,
        accuracy: Option<f64>,
        only_best: Option<bool>,
        source_epoch: Option<f64>,
        target_epoch: Option<f64>,
        source: String,
        target: String,
        files: Vec<String>,
    }

    struct AppError;

    enum Cluster {
        Stay,
        List,
    }

    #[verifier::external_body]
    fn fail<T>(code: i32, message: T) -> AppError {
        unimplemented!()
    }

    #[verifier::external_body]
    fn fail_plain<T>(code: i32, message: T) -> AppError {
        unimplemented!()
    }

    #[verifier::external_body]
    fn characters(text: &str) -> (chars: Vec<char>)
        ensures
            chars@.len() <= isize::MAX,
    {
        text.chars().collect()
    }

    #[verifier::external_body]
    fn atoi(text: &str) -> i32 {
        unimplemented!()
    }

    #[verifier::external_body]
    fn parse_bbox(text: &str) -> Result<Area, AppError> {
        unimplemented!()
    }

    #[verifier::external_body]
    fn parse_locale_f64(text: &str) -> Result<f64, String> {
        unimplemented!()
    }

    #[verifier::external_body]
    fn parse_num_fmt(text: &str) -> Option<NumFmt> {
        unimplemented!()
    }

    // verus-mirror:start cs2cs_cluster
    // prod: fn cluster(
    // prod: arg: &str,
    // prod: i: &mut usize,
    // prod: args: &[String],
    // prod: opts: &mut Options,
    // prod: raw_fmt: &mut Option<String>,
    // prod: ) -> Result<Cluster, AppError> {
    // verus-begin
    fn cluster(
        arg: &str,
        i: &mut usize,
        args: &[String],
        opts: &mut Options,
        raw_fmt: &mut Option<String>,
    ) -> (result: Result<Cluster, AppError>)
        requires
            *old(i) < args@.len() <= usize::MAX,
        ensures
            result is Ok ==> *old(i) <= *final(i) < args@.len(),
    {
    // verus-end
        // prod: let chars: Vec<char> = arg.chars().collect();
        let chars: Vec<char> = characters(arg); // verus
        let mut j = 0;
        loop
        // verus-begin
        invariant_except_break
            *i == *old(i),
            j <= chars@.len(),
        invariant
            *old(i) < args@.len() <= usize::MAX,
            chars@.len() <= isize::MAX,
            *old(i) <= *i < args@.len(),
        decreases chars@.len() - j,
        // verus-end
    {
            j += 1;
            if j >= chars.len() {
                if arg == "-" {
                    opts.files.push("-".to_owned());
                }
                break;
            }
            match chars[j] {
                'v' => opts.monitor = true,
                'I' => opts.inverse = true,
                'E' => opts.echo = true,
                'r' => opts.reverse_in = true,
                's' => opts.reverse_out = true,
                't' => {
                    let Some(tag) = chars.get(j + 1).copied() else {
                        return Err(fail(1, "missing -t col. 1 tag"));
                    };
                    opts.tag = tag;
                    j += 1;
                }
                'l' => {
                    let next = chars.get(j + 1).copied().unwrap_or('\0');
                    if next == '\0' || matches!(next, 'p' | 'P' | '=' | 'e' | 'u' | 'm') {
                        opts.list = true;
                        return Ok(Cluster::List);
                    }
                    return Err(fail(1, format!("invalid list option: l{next}")));
                }
                'e' => {
                    *i += 1;
                    let value = args
                        .get(*i)
                        .ok_or_else(|| fail(1, "missing argument for -e"))?;
                    opts.error_text = value.clone();
                    break;
                }
                'W' | 'w' => {
                    let digit = chars.get(j + 1).copied().unwrap_or('\0');
                    let after = chars.get(j + 2).copied().unwrap_or('\0');
                    if digit.is_ascii_digit()
                        && digit <= '8'
                        && (after == '\0' || !after.is_ascii_digit())
                    {
                        opts.dms_fract = i32::try_from(digit.to_digit(10).unwrap_or(0)).unwrap_or(0);
                        opts.dms_wide = chars[j] == 'W';
                        j += 1;
                    } else {
                        return Err(fail(1, "-W argument missing or not in range [0,8]"));
                    }
                }
                'f' => {
                    *i += 1;
                    let value = args
                        .get(*i)
                        .ok_or_else(|| fail(1, "missing argument for -f"))?;
                    *raw_fmt = Some(value.clone());
                    break;
                }
                'D' => {
                    *i += 1;
                    let value = args
                        .get(*i)
                        .ok_or_else(|| fail(1, "missing argument for -D"))?;
                    opts.debug_level = Some(atoi(value));
                    break;
                }
                'd' => {
                    *i += 1;
                    let value = args
                        .get(*i)
                        .ok_or_else(|| fail(1, "missing argument for -d"))?;
                    let digits = atoi(value);
                    *raw_fmt = Some(format!("%.{digits}f"));
                    break;
                }
                other => return Err(fail(1, format!("invalid option: -{other}"))),
            }
        }
        Ok(Cluster::Stay)
    }
    // verus-mirror:end cs2cs_cluster

    // verus-mirror:start cs2cs_parse
    fn parse(prog: &str, args: &[String]) -> Result<Options, AppError> {
        let mut opts = Options {
            inverse: prog.starts_with("inv"),
            echo: false,
            reverse_in: false,
            reverse_out: false,
            monitor: false,
            allow_ballpark: true,
            promote_3d: false,
            dms_wide: false,
            list: false,
            dms_fract: 3,
            tag: '#',
            error_text: "*\t*".to_owned(),
            number_fmt: None,
            debug_level: None,
            area_name: None,
            bbox: None,
            authority: None,
            accuracy: None,
            only_best: None,
            source_epoch: None,
            target_epoch: None,
            source: String::new(),
            target: String::new(),
            files: Vec::new(),
        };
        let proj4 = args.iter().any(|arg| arg.starts_with('+'));
        let mut have_to = false;
        let mut raw_fmt: Option<String> = None;
        let mut i = 0;
        while i < args.len()
            // verus-begin
            invariant
                args@.len() <= usize::MAX,
            decreases args@.len() - i,
            // verus-end
        {
            let ghost started = i; // verus
            let arg = args[i].as_str();
            if arg == "--area" {
                i += 1;
                let value = args
                    .get(i)
                    .ok_or_else(|| fail(1, "missing argument for --area"))?;
                opts.area_name = Some(value.clone());
            } else if arg == "--bbox" {
                i += 1;
                let value = args
                    .get(i)
                    .ok_or_else(|| fail(1, "missing argument for --bbox"))?;
                opts.bbox = Some(parse_bbox(value)?);
            } else if arg == "--authority" {
                i += 1;
                let value = args
                    .get(i)
                    .ok_or_else(|| fail(1, "missing argument for --authority"))?;
                opts.authority = Some(value.clone());
            } else if arg == "--accuracy" {
                i += 1;
                let value = args
                    .get(i)
                    .ok_or_else(|| fail(1, "missing argument for --accuracy"))?;
                opts.accuracy = Some(parse_locale_f64(value).map_err(|message| {
                    fail_plain(1, format!("Invalid value for option --accuracy: {message}"))
                })?);
            } else if arg == "--no-ballpark" {
                opts.allow_ballpark = false;
            } else if arg == "--only-best" || arg == "--only-best=yes" {
                opts.only_best = Some(true);
            } else if arg == "--only-best=no" {
                opts.only_best = Some(false);
            } else if arg == "--3d" {
                opts.promote_3d = true;
            } else if arg == "--s_epoch" {
                i += 1;
                let value = args
                    .get(i)
                    .ok_or_else(|| fail(1, "missing argument for --s_epoch"))?;
                opts.source_epoch = Some(
                    parse_locale_f64(value)
                        .map_err(|message| fail(3, format!("invalid --s_epoch: {message}")))?,
                );
            } else if arg == "--t_epoch" {
                i += 1;
                let value = args
                    .get(i)
                    .ok_or_else(|| fail(1, "missing argument for --t_epoch"))?;
                opts.target_epoch = Some(
                    parse_locale_f64(value)
                        .map_err(|message| fail(3, format!("invalid --t_epoch: {message}")))?,
                );
            } else if arg.starts_with('-') {
                match cluster(arg, &mut i, args, &mut opts, &mut raw_fmt)? {
                    Cluster::Stay => {}
                    Cluster::List => return Ok(opts),
                }
            } else if !proj4 {
                if opts.source.is_empty() {
                    opts.source = arg.to_owned();
                } else if opts.target.is_empty() {
                    opts.target = arg.to_owned();
                } else {
                    opts.files.push(arg.to_owned());
                }
            } else if arg == "+to" {
                have_to = true;
            } else if arg.starts_with('+') {
                let slot = if have_to {
                    &mut opts.target
                } else {
                    &mut opts.source
                };
                if !slot.is_empty() {
                    slot.push(' ');
                }
                slot.push_str(arg);
            } else if !have_to {
                opts.source = arg.to_owned();
            } else if opts.target.is_empty() {
                opts.target = arg.to_owned();
            } else {
                opts.files.push(arg.to_owned());
            }
            i += 1;
        }
        if let Some(fmt) = raw_fmt {
            opts.number_fmt =
                Some(parse_num_fmt(&fmt).ok_or_else(|| fail(3, "invalid format string"))?);
        }
        Ok(opts)
    }
    // verus-mirror:end cs2cs_parse
}

mod proj_cli {
    use super::*;

    #[derive(Clone, Copy, PartialEq, Eq, Structural)]
    enum Direction {
        Forward,
        Inverse,
    }

    #[derive(Clone, Copy, PartialEq, Eq, Structural)]
    enum Monitor {
        Off,
        List,
        Figure,
    }

    enum Width {
        Trimmed,
        Fixed,
    }

    struct Dms;

    impl Dms {
        #[verifier::external_body]
        fn default() -> Dms {
            Dms
        }

        #[verifier::external_body]
        fn set(&mut self, decimals: usize, width: Width) {
        }
    }

    struct Reversal {
        input: bool,
        output: bool,
    }

    impl Reversal {
        fn default() -> Reversal {
            Reversal { input: false, output: false }
        }
    }

    struct Binary {
        input: bool,
        output: bool,
    }

    impl Binary {
        fn default() -> Binary {
            Binary { input: false, output: false }
        }
    }

    struct Options {
        inverse: bool,
        echo: bool,
        factors: bool,
        oform: Option<String>,
        tag: Option<u8>,
        dms: Dms,
        definition: String,
        crs: Option<String>,
        reversal: Reversal,
        binary: Binary,
        error_text: String,
        prescale: Option<f64>,
        postscale: Option<f64>,
        list: Option<String>,
        monitor: Monitor,
    }

    #[verifier::external_body]
    fn left_of(chars: &std::str::Chars<'_>) -> String {
        chars.as_str().to_owned()
    }

    #[verifier::external_body]
    fn ascii(letter: char) -> Option<u8> {
        u8::try_from(letter).ok()
    }

    #[verifier::external_body]
    fn scale_argument(text: &str) -> Result<f64, String> {
        unimplemented!()
    }

    #[verifier::external_body]
    fn atoi(text: &str) -> i32 {
        unimplemented!()
    }

    #[verifier::external_body]
    fn format_number(spec: &str, value: f64) -> Option<String> {
        unimplemented!()
    }

    impl Options {
        // verus-mirror:start proj_parse
        fn parse(args: &[String], direction: Direction) -> Result<Self, String> {
            let _count = args.len(); // verus
            let mut options = Self {
                inverse: direction == Direction::Inverse,
                echo: false,
                factors: false,
                oform: None,
                tag: None,
                dms: Dms::default(),
                definition: String::new(),
                crs: None,
                reversal: Reversal::default(),
                binary: Binary::default(),
                error_text: "*\t*".to_owned(),
                prescale: None,
                postscale: None,
                list: None,
                monitor: Monitor::Off,
            };
            let mut scale = None;
            let mut plus = Vec::new();
            let mut index = 0;
            while index < args.len()
                // verus-begin
                invariant
                    args@.len() <= usize::MAX,
                decreases args@.len() - index,
                // verus-end
            {
                let ghost started = index; // verus
                let arg = args[index].as_str();
                if arg == "-h" || arg == "--help" {
                    // The usage is printed by `run`, before parsing.
                // prod: } else if let Some(letters) = arg.strip_prefix('-').filter(|rest| !rest.is_empty()) {
                } else if let Some(letters) = arg.strip_prefix('-').filter(|rest: &&str| !rest.is_empty()) { // verus
                    let mut chars = letters.chars();
                    while let Some(letter) = chars.next()
                        // verus-begin
                        invariant_except_break
                            chars.decrease() is Some,
                        invariant
                            started <= index < args@.len() <= usize::MAX,
                        decreases chars.decrease()->0,
                        // verus-end
                    {
                        match letter {
                            'E' => options.echo = true,
                            'I' => options.inverse = true,
                            'S' => options.factors = true,
                            'v' if options.monitor == Monitor::Off => options.monitor = Monitor::List,
                            'v' => {}
                            'V' => options.monitor = Monitor::Figure,
                            'b' => {
                                options.binary.input = true;
                                options.binary.output = true;
                            }
                            'i' => options.binary.input = true,
                            'o' => options.binary.output = true,
                            'r' => options.reversal.input = true,
                            's' => options.reversal.output = true,
                            'l' => {
                                // `-l` lists and exits: the rest of the switch is its argument.
                                // prod: options.list = Some(chars.as_str().to_owned());
                                options.list = Some(left_of(&chars)); // verus
                                return Ok(options);
                            }
                            'e' => {
                                index += 1;
                                options.error_text = args
                                    .get(index)
                                    .ok_or_else(|| "missing argument for -e".to_owned())?
                                    .clone();
                            }
                            'm' => {
                                index += 1;
                                let value = args
                                    .get(index)
                                    .ok_or_else(|| "missing argument for -m".to_owned())?;
                                scale = Some(scale_argument(value)?);
                            }
                            'd' => {
                                index += 1;
                                let digits = args
                                    .get(index)
                                    .ok_or_else(|| "missing argument for -d".to_owned())?;
                                let format = format!("%.{}f", atoi(digits));
                                if format_number(&format, 0.0).is_none() {
                                    return Err(format!("invalid format string {format}"));
                                }
                                options.oform = Some(format);
                                // `proj.cpp` ends the switches of this argument here.
                                break;
                            }
                            'f' => {
                                index += 1;
                                let value = args
                                    .get(index)
                                    .ok_or_else(|| "missing -f value".to_owned())?;
                                if format_number(value, 0.0).is_none() {
                                    return Err(format!("invalid format string {value}"));
                                }
                                options.oform = Some(value.clone());
                            }
                            't' => {
                                let tag = chars
                                    .next()
                                    .ok_or_else(|| "missing -t col. 1 tag".to_owned())?;
                                options.tag = Some(
                                    // prod: u8::try_from(tag).map_err(|_| "tag must be ASCII".to_owned())?,
                                    ascii(tag).ok_or_else(|| "tag must be ASCII".to_owned())?, // verus
                                );
                            }
                            'w' | 'W' => {
                                let digit = chars
                                    .next()
                                    .and_then(|c| c.to_digit(10))
                                    .ok_or_else(|| "-W argument missing or non-digit".to_owned())?;
                                let width = if letter == 'W' {
                                    Width::Fixed
                                } else {
                                    Width::Trimmed
                                };
                                options.dms.set(usize::try_from(digit).unwrap_or(0), width);
                            }
                            other => return Err(format!("invalid option: -{other}")),
                        }
                    }
                } else if arg.starts_with('+') {
                    plus.push(arg.to_owned());
                } else if options.crs.is_none() && plus.is_empty() {
                    options.crs = Some(arg.to_owned());
                } else {
                    return Err(format!("unexpected argument {arg}"));
                }
                index += 1;
            }
            // prod: options.definition = plus.join(" ");
            options.definition = joined(&plus); // verus
            // `proj.cpp`: an inverse scales its input by the reciprocal, which is the
            // factor of the output of the forward projection.
            if let Some(factor) = scale {
                if options.inverse {
                    options.prescale = Some(1.0 / factor);
                } else {
                    options.postscale = Some(factor);
                }
            }
            Ok(options)
        }
        // verus-mirror:end proj_parse
    }
}

mod cct {
    use super::*;

    struct Options {
        help: bool,
        version: bool,
        inverse: bool,
        decimals: Option<usize>,
        z: Option<f64>,
        t: Option<f64>,
        columns: [usize; 4],
        comment: usize,
        skip_lines: i64,
        output: Option<String>,
        definition: String,
        files: Vec<String>,
    }

    fn value_of(args: &[String], index: &mut usize, attached: Option<&str>) -> (value: Result<String, String>)
        requires
            *old(index) < args@.len() <= usize::MAX,
        ensures
            value is Ok ==> *old(index) <= *final(index) < args@.len(),
    {
        if let Some(text) = attached {
            return Ok(text.to_owned());
        }
        *index += 1;
        args.get(*index).cloned().ok_or_else(|| message())
    }

    fn one_if(given: bool) -> (count: usize)
        ensures
            count <= 1,
    {
        if given {
            1
        } else {
            0
        }
    }

    #[verifier::external_body]
    fn option_of(arg: &str) -> Result<Option<(char, Option<&str>)>, String> {
        unimplemented!()
    }

    #[verifier::external_body]
    fn number_option(key: char, text: &str) -> Result<f64, String> {
        unimplemented!()
    }

    #[verifier::external_body]
    fn decimal_count(text: &str) -> Option<usize> {
        unimplemented!()
    }

    #[verifier::external_body]
    fn line_count(text: &str) -> Option<i64> {
        text.parse().ok()
    }

    #[verifier::external_body]
    fn columns_in(text: &str) -> Vec<usize> {
        text.split(',').map_while(|column| column.trim().parse().ok()).collect()
    }

    #[verifier::external_body]
    fn fill(columns: &mut [usize; 4], given: Vec<usize>) {
        for (slot, column) in columns.iter_mut().zip(given) {
            *slot = column;
        }
    }

    #[verifier::external_body]
    fn after_the_last(columns: &[usize; 4]) -> usize {
        columns.iter().max().map_or(1, |last| last.saturating_add(1))
    }

    impl Options {
        // verus-mirror:start cct_parse
        fn parse(args: &[String]) -> Result<Self, String> {
            let _count = args.len(); // verus
            let mut help = false;
            let mut version = false;
            let mut inverse = false;
            let mut decimals = None;
            let mut z = None;
            let mut t = None;
            let mut columns = None;
            let mut skip_lines = 0;
            let mut output = None;
            let mut parts = Vec::new();
            let mut files = Vec::new();
            let mut index = 0;
            while index < args.len()
                // verus-begin
                invariant
                    args@.len() <= usize::MAX,
                decreases args@.len() - index,
                // verus-end
            {
                let ghost started = index; // verus
                let arg = args[index].as_str();
                if let Some((key, attached)) = option_of(arg)? {
                    // prod: let mut value = || {
                    // prod: if let Some(text) = attached {
                    // prod: return Ok(text.to_owned());
                    // prod: }
                    // prod: index += 1;
                    // prod: args.get(index)
                    // prod: .cloned()
                    // prod: .ok_or_else(|| format!("missing -{key} value"))
                    // prod: };
                    match key {
                        'd' => {
                            // prod: let text = value()?;
                            let text = value_of(args, &mut index, attached)?; // verus
                            // prod: decimals = Some(
                                // prod: text.parse()
                                    // prod: .ok()
                                    // prod: .filter(|count| *count <= MAX_DECIMALS)
                                    // prod: .ok_or_else(|| format!("-d {text} is not a decimal count"))?,
                            // prod: );
                            decimals = Some(decimal_count(&text).ok_or_else(|| format!(""))?); // verus
                        }
                        // prod: 'z' => z = Some(number_option('z', &value()?)?),
                        'z' => z = Some(number_option('z', &value_of(args, &mut index, attached)?)?), // verus
                        // prod: 't' => t = Some(number_option('t', &value()?)?),
                        't' => t = Some(number_option('t', &value_of(args, &mut index, attached)?)?), // verus
                        // prod: 'c' => columns = Some(value()?),
                        'c' => columns = Some(value_of(args, &mut index, attached)?), // verus
                        's' => {
                            // prod: let text = value()?;
                            let text = value_of(args, &mut index, attached)?; // verus
                            // prod: skip_lines = text
                                // prod: .parse()
                                // prod: .map_err(|_| format!("-s {text} is not a line count"))?;
                            skip_lines = line_count(&text).ok_or_else(|| format!(""))?; // verus
                        }
                        // prod: 'o' => output = Some(value()?),
                        'o' => output = Some(value_of(args, &mut index, attached)?), // verus
                        _ => {
                            for flag in arg.trim_start_matches('-').chars() {
                                match (key, flag) {
                                    ('V', _) => version = true,
                                    ('h', _) | ('f', 'h') => help = true,
                                    ('I', _) | ('f', 'I') => inverse = true,
                                    _ => {}
                                }
                            }
                        }
                    }
                    index += 1;
                    continue;
                }
                match arg {
                    other if parts.is_empty() || other.starts_with('+') => parts.push(other.to_owned()),
                    other => files.push(other.to_owned()),
                }
                index += 1;
            }
            if !help && !version && parts.is_empty() {
                return Err("missing +proj definition".to_owned());
            }
            // prod: let wanted = 4 - usize::from(z.is_some()) - usize::from(t.is_some());
            let wanted = 4 - one_if(z.is_some()) - one_if(t.is_some()); // verus
            let (columns, comment) = match columns {
                None => ([1, 2, 3, 4], wanted + 1),
                Some(text) => {
                    // prod: let given: Vec<usize> = text
                        // prod: .split(',')
                        // prod: .map_while(|column| column.trim().parse().ok())
                        // prod: .collect();
                    let given: Vec<usize> = columns_in(&text); // verus
                    if given.len() != wanted {
                        return Err(format!("Too few input columns given: '{text}'"));
                    }
                    let mut columns = [0; 4];
                    // prod: for (slot, column) in columns.iter_mut().zip(given) {
                        // prod: *slot = column;
                    // prod: }
                    fill(&mut columns, given); // verus
                    (
                        columns,
                        // prod: columns
                            // prod: .iter()
                            // prod: .max()
                            // prod: .map_or(1, |last| last.saturating_add(1)),
                        after_the_last(&columns), // verus
                    )
                }
            };
            Ok(Self {
                help,
                version,
                inverse,
                decimals,
                z,
                t,
                columns,
                comment,
                skip_lines,
                output,
                // prod: definition: parts.join(" "),
                definition: joined(&parts), // verus
                files,
            })
        }
        // verus-mirror:end cct_parse
    }
}

pub enum GridAvailabilityUse {
    IgnoreGridAvailability,
    DiscardIfMissing,
    UseForSorting,
    KnownAvailable,
}

pub enum CrsExtentUse {
    Ignore,
    Both,
    Intersection,
    Smallest,
}

pub enum AlternativeGridNames {
    Proj,
    Official,
}

mod projinfo {
    use super::*;

    enum SpatialTest {
        Contains,
        Intersects,
    }

    enum Dialect {
        Proj,
        Wkt2_2015,
        Wkt2_2019,
        Wkt1Gdal,
        Wkt1Esri,
        ProjJson,
        Sql,
    }

    struct ObjectKind;

    #[verifier::external_body]
    fn classify_kind(text: &str) -> Result<ObjectKind, String> {
        unimplemented!()
    }

    #[verifier::external_body]
    fn classify_dialect(text: &str) -> Result<Option<Dialect>, String> {
        unimplemented!()
    }

    #[verifier::external_body]
    fn list_of(text: &str) -> Vec<String> {
        text.split(',').map(str::to_owned).collect()
    }

    #[verifier::external_body]
    fn pieces(text: &str) -> Vec<&str> {
        text.split(',').collect()
    }

    #[verifier::external_body]
    fn is_all(piece: &str) -> bool {
        piece.eq_ignore_ascii_case("all")
    }

    #[verifier::external_body]
    fn pair_of(text: &str) -> Option<(String, String)> {
        unimplemented!()
    }

    fn parse(args: &[String]) -> Result<(), String>
        requires
            args@.len() <= isize::MAX,
    {
        // verus-mirror:start projinfo_parse_arguments
        let mut help = false;
        let mut version = false;
        let mut quiet = false;
        let mut proj = false;
        let mut wkt2015 = false;
        let mut wkt = false;
        let mut wkt1 = false;
        let mut wkt1_esri = false;
        let mut json = false;
        let mut saw_format = false;
        let mut source = None;
        let mut target = None;
        let mut single_line = false;
        let mut summary = false;
        let mut searchpaths = false;
        let mut remote_data = false;
        let mut dump_db_structure = false;
        let mut kind = None;
        let mut list_crs = None;
        let mut authorities = Vec::new();
        let mut area = None;
        let mut bbox = None;
        let mut spatial_test = None;
        let mut crs_extent_use = None;
        let mut grid_check = None;
        let mut accuracy = None;
        let mut source_epoch = None;
        let mut target_epoch = None;
        let mut hide_ballpark = false;
        let mut alternative_grid_names = crate::AlternativeGridNames::Proj;
        let mut promote_3d = false;
        let mut normalize_axis_order = false;
        let mut output_id = None;
        let mut all = false;
        let mut sql = false;
        let mut positionals: Vec<String> = Vec::new();
        let mut index = 0;
        while index < args.len()
            // verus-begin
            invariant
                args@.len() <= isize::MAX,
            decreases if index < args@.len() { args@.len() - index } else { 0 },
            // verus-end
        {
            let arg = args[index].as_str();
            if arg == "-h" || arg == "--help" || arg == "-?" {
                help = true;
            } else if arg == "--version" {
                version = true;
            } else if arg == "-q" || arg == "--quiet" {
                quiet = true;
            } else if arg == "--single-line" {
                single_line = true;
            } else if arg == "--summary" {
                summary = true;
            } else if arg == "--hide-ballpark" {
                hide_ballpark = true;
            } else if arg == "--no-proj-grid-alternatives" {
                alternative_grid_names = crate::AlternativeGridNames::Official;
            } else if arg == "--3d" {
                promote_3d = true;
            } else if arg == "--grid-check" {
                index += 1;
                let value = args
                    .get(index)
                    .ok_or_else(|| format!("missing value for {arg}"))?;
                grid_check = Some(match value.to_ascii_lowercase().as_str() {
                    // prod: "none" =>
                    text if text == "none" => // verus
                    crate::GridAvailabilityUse::IgnoreGridAvailability,
                    // prod: "discard_missing" =>
                    text if text == "discard_missing" => // verus
                    crate::GridAvailabilityUse::DiscardIfMissing,
                    // prod: "sort" =>
                    text if text == "sort" => // verus
                    crate::GridAvailabilityUse::UseForSorting,
                    // prod: "known_available" =>
                    text if text == "known_available" => // verus
                    crate::GridAvailabilityUse::KnownAvailable,
                    _ => {
                        return Err(format!(
                            "Unrecognized value for option --grid-check: {value}"
                        ))
                    }
                });
            // prod: } else if matches!(arg, "--s_epoch" | "--t_epoch") {
            } else if (arg == "--s_epoch" || arg == "--t_epoch") { // verus
                index += 1;
                let value = args
                    .get(index)
                    .ok_or_else(|| format!("missing value for {arg}"))?;
                let epoch = value
                    .parse::<f64>()
                    .map_err(|_| format!("Invalid value for option {arg}: {value}"))?;
                if arg == "--s_epoch" {
                    source_epoch = Some(epoch);
                } else {
                    target_epoch = Some(epoch);
                }
            // prod: } else if matches!(arg, "--pivot-crs" | "--main-db-path" | "--aux-db-path") {
            } else if (arg == "--pivot-crs" || arg == "--main-db-path" || arg == "--aux-db-path") { // verus
                index += 1;
            } else if arg == "--normalize-axis-order" {
                normalize_axis_order = true;
            // prod: } else if matches!(
                // prod: arg,
                // prod: "--show-superseded"
                    // prod: | "--boundcrs-to-wgs84"
                    // prod: | "--allow-ellipsoidal-height-as-vertical-crs"
                    // prod: | "--identify"
                    // prod: | "--c-ify"
            // prod: ) {
            } else if arg == "--show-superseded" || arg == "--boundcrs-to-wgs84" || arg == "--allow-ellipsoidal-height-as-vertical-crs" || arg == "--identify" || arg == "--c-ify" { // verus
            } else if arg == "--crs-extent-use" {
                index += 1;
                let value = args
                    .get(index)
                    .ok_or_else(|| format!("missing value for {arg}"))?;
                crs_extent_use = Some(match value.to_ascii_lowercase().as_str() {
                    // prod: "none" =>
                    text if text == "none" => // verus
                    crate::CrsExtentUse::Ignore,
                    // prod: "both" =>
                    text if text == "both" => // verus
                    crate::CrsExtentUse::Both,
                    // prod: "intersection" =>
                    text if text == "intersection" => // verus
                    crate::CrsExtentUse::Intersection,
                    // prod: "smallest" =>
                    text if text == "smallest" => // verus
                    crate::CrsExtentUse::Smallest,
                    _ => {
                        return Err(format!(
                            "Unrecognized value for option --crs-extent-use: {value}"
                        ))
                    }
                });
            } else if arg == "--accuracy" {
                index += 1;
                let value = args
                    .get(index)
                    .ok_or_else(|| format!("missing value for {arg}"))?;
                accuracy = Some(
                    value
                        .parse::<f64>()
                        .map_err(|_| format!("Invalid value for option --accuracy: {value}"))?,
                );
            } else if arg == "--output-id" {
                index += 1;
                let value = args
                    .get(index)
                    .ok_or_else(|| format!("missing value for {arg}"))?;
                // prod: let tokens: Vec<&str> = value.split(':').collect();
                let tokens = pair_of(value); // verus
                // prod: let [authority, code] = tokens.as_slice() else {
                let Some((authority, code)) = tokens else { // verus
                    return Err("Invalid value for option --output-id".to_owned());
                };
                // prod: output_id = Some(((*authority).to_owned(), (*code).to_owned()));
                output_id = Some((authority, code)); // verus
            } else if arg == "--searchpaths" {
                searchpaths = true;
            } else if arg == "--remote-data" {
                remote_data = true;
            } else if arg == "--dump-db-structure" {
                dump_db_structure = true;
            } else if arg == "--list-crs" {
                list_crs = Some(match args.get(index + 1) {
                    Some(next) if !next.starts_with('-') => {
                        index += 1;
                        next.clone()
                    }
                    _ => String::new(),
                });
            } else if arg == "-k" {
                index += 1;
                let value = args
                    .get(index)
                    .ok_or_else(|| "missing value for -k".to_owned())?;
                kind = Some(classify_kind(value)?);
            } else if arg == "--area" {
                index += 1;
                area = Some(
                    args.get(index)
                        .ok_or_else(|| format!("missing value for {arg}"))?
                        .clone(),
                );
            } else if arg == "--bbox" {
                index += 1;
                bbox = Some(
                    args.get(index)
                        .ok_or_else(|| format!("missing value for {arg}"))?
                        .clone(),
                );
            } else if arg == "--authority" {
                index += 1;
                let value = args
                    .get(index)
                    .ok_or_else(|| format!("missing value for {arg}"))?;
                // prod: authorities = value.split(',').map(str::to_owned).collect();
                authorities = list_of(value); // verus
            } else if arg == "--spatial-test" {
                index += 1;
                let value = args
                    .get(index)
                    .ok_or_else(|| format!("missing value for {arg}"))?;
                spatial_test = Some(match value.to_ascii_lowercase().as_str() {
                    // prod: "contains" =>
                    text if text == "contains" => // verus
                    SpatialTest::Contains,
                    // prod: "intersects" =>
                    text if text == "intersects" => // verus
                    SpatialTest::Intersects,
                    _ => {
                        return Err(format!(
                            "Unrecognized value for option --spatial-test: {value}"
                        ))
                    }
                });
            } else if arg == "-s" || arg == "--source-crs" {
                index += 1;
                source = Some(
                    args.get(index)
                        .ok_or_else(|| format!("missing value for {arg}"))?
                        .clone(),
                );
            } else if arg == "-t" || arg == "--target-crs" {
                index += 1;
                target = Some(
                    args.get(index)
                        .ok_or_else(|| format!("missing value for {arg}"))?
                        .clone(),
                );
            } else if arg == "-o" {
                index += 1;
                let value = args
                    .get(index)
                    .ok_or_else(|| "missing value for -o".to_owned())?;
                saw_format = true;
                // prod: for piece in value.split(',') {
                for piece in pieces(value) { // verus
                    // prod: if piece.eq_ignore_ascii_case("all") {
                    if is_all(piece) { // verus
                        all = true;
                        sql = true;
                        proj = true;
                        wkt2015 = true;
                        wkt = true;
                        wkt1 = true;
                        wkt1_esri = true;
                        json = true;
                        continue;
                    }
                    match classify_dialect(piece)? {
                        Some(Dialect::Proj) => proj = true,
                        Some(Dialect::Wkt2_2015) => wkt2015 = true,
                        Some(Dialect::Wkt2_2019) => wkt = true,
                        Some(Dialect::Wkt1Gdal) => wkt1 = true,
                        Some(Dialect::Wkt1Esri) => wkt1_esri = true,
                        Some(Dialect::ProjJson) => json = true,
                        Some(Dialect::Sql) => sql = true,
                        None => {
                            proj = true;
                            wkt = true;
                        }
                    }
                }
            } else if arg.starts_with('-') {
                return Err(format!("unrecognized option {arg}"));
            } else {
                positionals.push(arg.to_owned());
            }
            index += 1;
        }
        // verus-mirror:end projinfo_parse_arguments
        Ok(())
    }
}

fn main() {
}

} // verus!
