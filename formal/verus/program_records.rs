use vstd::prelude::*;

verus! {

global size_of usize == 8;

pub assume_specification<T: Clone>[ <[T]>::to_vec ](slice: &[T]) -> (copy: Vec<T>)
    ensures
        copy@.len() == slice@.len(),
;

const MAX_LINE: usize = 200;

#[verifier::external_body]
fn dmstor(text: &[u8]) -> (read: (f64, usize))
    ensures
        read.1 <= text@.len(),
{
    unimplemented!()
}

#[verifier::external_body]
fn c_strtod(text: &[u8]) -> (read: (f64, usize))
    ensures
        read.1 <= text@.len(),
{
    unimplemented!()
}

#[verifier::external_body]
fn from_place(input: &[u8], pos: usize) -> (rest: Option<&[u8]>)
    ensures
        rest matches Some(rest) ==> pos <= input@.len() && rest@ == input@.subrange(pos as int, input@.len() as int),
        rest is None ==> pos > input@.len(),
{
    input.get(pos..)
}

#[verifier::external_body]
fn end_of_line(text: &[u8]) -> (at: Option<usize>)
    ensures
        at matches Some(at) ==> at < text@.len(),
{
    text.iter().position(|&c| c == b'\n')
}

struct Reversal {
    input: bool,
    output: bool,
}

struct Binary {
    input: bool,
    output: bool,
}

struct Options {
    inverse: bool,
    echo: bool,
    reversal: Reversal,
    binary: Binary,
    prescale: Option<f64>,
    postscale: Option<f64>,
    tag: u8,
}

impl Options {
    fn tag(&self) -> u8 {
        self.tag
    }
}

struct Job {
    degrees: bool,
}

impl Job {
    #[verifier::external_body]
    fn project(&self, u: f64, v: f64) -> Result<(f64, f64), ()> {
        unimplemented!()
    }

    #[verifier::external_body]
    fn unproject(&self, x: f64, y: f64) -> Result<(f64, f64), ()> {
        unimplemented!()
    }
}

struct Measure {
    value: Option<(f64, f64)>,
}

#[verifier::external_body]
fn measure(u: f64, v: f64, options: &Options, job: &Job, error_seen: &mut bool) -> Measure {
    unimplemented!()
}

#[verifier::external_body]
fn binary_out(measure: &Measure) -> [u8; 16] {
    unimplemented!()
}

#[verifier::external_body]
fn text_of(measure: &Measure, options: &Options, job: &Job) -> Vec<u8> {
    unimplemented!()
}

#[verifier::external_body]
fn block(lam: f64, phi: f64, x: f64, y: f64, job: &Job, options: &Options) -> Option<Vec<u8>> {
    unimplemented!()
}

#[verifier::external_body]
fn ends_with_newline(line: &Vec<u8>) -> bool {
    line.last() == Some(&b'\n')
}

#[verifier::external_body]
fn is_newline(text: &[u8]) -> bool {
    text == b"\n"
}

#[verifier::external_body]
fn message(text: &str) -> String {
    text.to_owned()
}

// verus-mirror:start proj_next_line
// prod: fn next_line(input: &[u8], pos: &mut usize) -> Option<Vec<u8>> {
// verus-begin
fn next_line(input: &[u8], pos: &mut usize) -> (result: Option<Vec<u8>>)
    requires
        input@.len() <= isize::MAX,
    ensures
        result is None ==> *final(pos) == *old(pos),
        result matches Some(line) ==> *old(pos) < *final(pos) <= input@.len() && 0 < line@.len() <= MAX_LINE,
{
// verus-end
    // prod: let rest = input.get(*pos..)?;
    let rest = from_place(input, *pos)?; // verus
    // prod: if rest.is_empty() {
    if rest.len() == 0 { // verus
        return None;
    }
    let limit = rest.len().min(MAX_LINE - 1);
    // prod: let (mut line, cut) = match rest[..limit].iter().position(|&c| c == b'\n') {
    let (mut line, cut) = match end_of_line(&rest[..limit]) { // verus
        Some(index) => (rest[..=index].to_vec(), false),
        None => (rest[..limit].to_vec(), true),
    };
    *pos += line.len();
    if cut {
        line.push(b'\n');
        while let Some(&c) = input.get(*pos)
            // verus-begin
            invariant
                *old(pos) < *pos <= input@.len() <= isize::MAX,
            decreases input@.len() - *pos,
            // verus-end
        {
            *pos += 1;
            if c == b'\n' {
                break;
            }
        }
    }
    Some(line)
}
// verus-mirror:end proj_next_line

// verus-mirror:start proj_record
// prod: fn record(line: &[u8], options: &Options, job: &Job, error_seen: &mut bool) -> Vec<u8> {
// verus-begin
fn record(line: &[u8], options: &Options, job: &Job, error_seen: &mut bool) -> (result: Vec<u8>)
    requires
        line@.len() <= isize::MAX,
{
// verus-end
    let mut s = 0;
    let (first, used) = if options.inverse {
        c_strtod(&line[s..])
    } else {
        dmstor(&line[s..])
    };
    s += used;
    let (second, used) = if options.inverse {
        c_strtod(&line[s..])
    } else {
        dmstor(&line[s..])
    };
    s += used;
    // `-r`: the first number read is the second coordinate.
    let (u, v) = if options.reversal.input {
        (second, first)
    } else {
        (first, second)
    };
    let measure = measure(u, v, options, job, error_seen);
    if options.binary.output {
        // prod: return binary_out(&measure).to_vec();
        let bytes = binary_out(&measure); // verus
        return bytes.as_slice().to_vec(); // verus
    }
    let mut out = Vec::new();
    if options.echo {
        out.extend_from_slice(&line[..s]);
        out.push(b'\t');
    }
    // prod: out.extend_from_slice(text_out(&measure, options, job).as_bytes());
    out.extend_from_slice(text_of(&measure, options, job).as_slice()); // verus
    out.extend_from_slice(&line[s..]);
    out
}
// verus-mirror:end proj_record

// verus-mirror:start monitor_read_pair
// prod: fn read_pair(text: &[u8], read: fn(&[u8]) -> (f64, usize)) -> (f64, f64, &[u8]) {
// verus-begin
fn read_pair<'a, F: Fn(&[u8]) -> (f64, usize)>(text: &'a [u8], read: F) -> (f64, f64, &'a [u8])
    requires
        text@.len() <= isize::MAX,
        forall|text: &[u8]| #[trigger] call_requires(read, (text,)),
        forall|text: &[u8], out: (f64, usize)| #[trigger] call_ensures(read, (text,), out) ==> out.1 <= text@.len(),
{
// verus-end
    let (first, used) = read(text);
    let (second, more) = read(&text[used..]);
    (first, second, &text[used + more..])
}
// verus-mirror:end monitor_read_pair

// verus-mirror:start monitor_verbose_lines
// prod: pub(super) fn verbose_lines(
// prod: input: &[u8],
// prod: options: &Options,
// prod: job: &Job,
// prod: out: &mut Vec<u8>,
// prod: errors: &mut Vec<String>,
// prod: ) {
// verus-begin
fn verbose_lines(
    input: &[u8],
    options: &Options,
    job: &Job,
    out: &mut Vec<u8>,
    errors: &mut Vec<String>,
)
    requires
        input@.len() <= isize::MAX,
{
// verus-end
    let mut pos = 0;
    // prod: while let Some(mut line) = super::next_line(input, &mut pos) {
    // verus-begin
    while let Some(mut line) = next_line(input, &mut pos)
        invariant
            input@.len() <= isize::MAX,
        decreases input@.len() - pos,
    {
    // verus-end
        // prod: if line.last() != Some(&b'\n') {
        if !ends_with_newline(&line) { // verus
            line.push(b'\n');
        }
        if line.first() == Some(&options.tag()) {
            out.extend_from_slice(&line);
            continue;
        }
        let (inverse, start) = match line.first() {
            Some(b'I' | b'i') => (true, 1),
            _ => (options.inverse, 0),
        };
        // prod: let reader: fn(&[u8]) -> (f64, usize) = if inverse { c_strtod } else { dmstor };
        // verus-begin
        let reader = |text: &[u8]| -> (read: (f64, usize))
            ensures read.1 <= text@.len(),
            { if inverse { c_strtod(text) } else { dmstor(text) } };
        // verus-end
        let (first, second, rest) = read_pair(&line[start..], reader);
        let (u, v) = if options.reversal.input {
            (second, first)
        } else {
            (first, second)
        };
        let point = if inverse {
            let (x, y) = match options.prescale {
                Some(factor) => (u * factor, v * factor),
                None => (u, v),
            };
            job.unproject(x, y).map(|(lam, phi)| (lam, phi, x, y))
        } else {
            job.project(u, v).map(|(x, y)| {
                let (x, y) = match options.postscale {
                    Some(factor) => (x * factor, y * factor),
                    None => (x, y),
                };
                (u, v, x, y)
            })
        };
        let Ok((lam, phi, x, y)) = point else {
            // prod: errors.push("point cannot be projected".to_owned());
            errors.push(message("point cannot be projected")); // verus
            continue;
        };
        let Some(block) = block(lam, phi, x, y, job, options) else {
            // prod: errors.push("failed to compute factors".to_owned());
            errors.push(message("failed to compute factors")); // verus
            continue;
        };
        // prod: if rest != b"\n" {
        if !is_newline(rest) { // verus
            out.extend_from_slice(rest);
        }
        // prod: out.extend_from_slice(block.as_bytes());
        out.extend_from_slice(block.as_slice()); // verus
    }
}
// verus-mirror:end monitor_verbose_lines

mod geod_cli {
    use super::*;

    struct Options {
        inverse: bool,
        pos_azi: bool,
        tag: u8,
    }

    impl Options {
        fn tag(&self) -> u8 {
            self.tag
        }
    }

    struct Calc {
        phi1: f64,
        lam1: f64,
        phi2: f64,
        lam2: f64,
        al12: f64,
        al21: f64,
        distance: f64,
        to_meter: f64,
    }

    impl Calc {
        #[verifier::external_body]
        fn pre(&mut self) {
            unimplemented!()
        }

        #[verifier::external_body]
        fn forward(&mut self) {
            unimplemented!()
        }

        #[verifier::external_body]
        fn inverse(&mut self) {
            unimplemented!()
        }
    }

    #[verifier::external_body]
    const PI: f64 = std::f64::consts::PI;

    #[verifier::external_body]
    fn text_of_record(options: &Options, calc: &Calc) -> Vec<u8> {
        unimplemented!()
    }

    fn next_angle(line: &[u8], s: &mut usize) -> f64
        requires
            *old(s) <= line@.len() <= isize::MAX,
        ensures
            *old(s) <= *final(s) <= line@.len(),
    {
        let (value, used) = dmstor(&line[*s..]);
        *s += used;
        value
    }

    // verus-mirror:start geod_next_line
    // prod: fn next_line(input: &[u8], pos: &mut usize) -> Option<Vec<u8>> {
    // verus-begin
    fn next_line(input: &[u8], pos: &mut usize) -> (result: Option<Vec<u8>>)
        requires
            input@.len() <= isize::MAX,
        ensures
            result is None ==> *final(pos) == *old(pos),
            result matches Some(line) ==> *old(pos) < *final(pos) <= input@.len() && 0 < line@.len() <= MAX_LINE,
    {
    // verus-end
        // prod: let rest = input.get(*pos..)?;
        let rest = from_place(input, *pos)?; // verus
        // prod: if rest.is_empty() {
        if rest.len() == 0 { // verus
            return None;
        }
        let limit = rest.len().min(MAX_LINE - 1);
        // prod: let (mut line, cut) = match rest[..limit].iter().position(|&c| c == b'\n') {
        let (mut line, cut) = match end_of_line(&rest[..limit]) { // verus
            Some(index) => (rest[..=index].to_vec(), false),
            None => (rest[..limit].to_vec(), true),
        };
        *pos += line.len();
        if cut {
            line.push(b'\n');
            while let Some(&c) = input.get(*pos)
                // verus-begin
                invariant
                    *old(pos) < *pos <= input@.len() <= isize::MAX,
                decreases input@.len() - *pos,
                // verus-end
            {
                *pos += 1;
                if c == b'\n' {
                    break;
                }
            }
        }
        Some(line)
    }
    // verus-mirror:end geod_next_line

    // verus-mirror:start geod_parse_record
    // prod: fn parse_record(line: &[u8], options: &Options, calc: &mut Calc) -> usize {
    // verus-begin
    fn parse_record(line: &[u8], options: &Options, calc: &mut Calc) -> (result: usize)
        requires
            line@.len() <= isize::MAX,
        ensures
            result <= line@.len(),
    {
    // verus-end
        let mut s = 0;
        // prod: let take_angle = |s: &mut usize| {
        // prod: let (value, used) = dmstor(&line[*s..]);
        // prod: *s += used;
        // prod: value
        // prod: };
        // prod: calc.phi1 = take_angle(&mut s);
        calc.phi1 = next_angle(line, &mut s); // verus
        // prod: calc.lam1 = take_angle(&mut s);
        calc.lam1 = next_angle(line, &mut s); // verus
        if options.inverse {
            // prod: calc.phi2 = take_angle(&mut s);
        calc.phi2 = next_angle(line, &mut s); // verus
            // prod: calc.lam2 = take_angle(&mut s);
        calc.lam2 = next_angle(line, &mut s); // verus
            calc.inverse();
        } else {
            // prod: calc.al12 = take_angle(&mut s);
        calc.al12 = next_angle(line, &mut s); // verus
            let (distance, used) = c_strtod(&line[s..]);
            s += used;
            calc.distance = distance * calc.to_meter;
            calc.pre();
            calc.forward();
        }
        if options.pos_azi {
            if calc.al12 < 0.0 {
                calc.al12 += 2.0 * PI;
            }
            if calc.al21 < 0.0 {
                calc.al21 += 2.0 * PI;
            }
        }
        s
    }
    // verus-mirror:end geod_parse_record

    // verus-mirror:start geod_process
    // prod: fn process(input: &[u8], options: &Options, calc: &mut Calc) -> Vec<u8> {
    // verus-begin
    fn process(input: &[u8], options: &Options, calc: &mut Calc) -> (result: Vec<u8>)
        requires
            input@.len() <= isize::MAX,
    {
    // verus-end
        let mut out = Vec::new();
        let mut pos = 0;
        while let Some(line) = next_line(input, &mut pos)
            // verus-begin
            invariant
                input@.len() <= isize::MAX,
            decreases input@.len() - pos,
            // verus-end
        {
            if line.first() == Some(&options.tag()) {
                out.extend_from_slice(&line);
                continue;
            }
            let mut rest = parse_record(&line, options, calc);
            // A blank line is read as whitespace up to its newline: geod.cpp backs up onto it.
            if rest == line.len() {
                rest -= 1;
            }
            // prod: out.extend_from_slice(record_text(options, calc).as_bytes());
            out.extend_from_slice(text_of_record(options, calc).as_slice()); // verus
            out.extend_from_slice(&line[rest..]);
        }
        out
    }
    // verus-mirror:end geod_process
}

} // verus!

fn main() {}
