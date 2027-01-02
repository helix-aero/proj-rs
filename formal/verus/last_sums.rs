use vstd::prelude::*;
use vstd::slice::*;

verus! {

global size_of usize == 8;

#[verifier::external_body]
fn sort(values: &mut [f64])
    ensures
        final(values)@.len() == old(values)@.len(),
{
    values.sort_by(f64::total_cmp);
}

mod bench {
use super::*;

// verus-mirror:start bench_sizes
const CATALOGUE_N: usize = 128;

const N: usize = 1_000_000;
// verus-mirror:end bench_sizes

#[verifier::external_body]
fn pairs(count: usize) -> (pairs: (Vec<f64>, Vec<f64>))
    ensures
        pairs.0@.len() == count,
        pairs.1@.len() == count,
{
    unimplemented!()
}

fn grid() -> (pairs: (Vec<f64>, Vec<f64>))
    ensures
        pairs.0@.len() >= CATALOGUE_N,
        pairs.1@.len() >= CATALOGUE_N,
{
    // verus-mirror:start bench_grid_points
    // prod: (0..N)
    // prod: .map(|_| {
    // prod: (
    // prod: lon.0 + unit() * (lon.1 - lon.0),
    // prod: lat.0 + unit() * (lat.1 - lat.0),
    // prod: )
    // prod: })
    // prod: .unzip()
    pairs(N) // verus
    // verus-mirror:end bench_grid_points
}

fn catalogue_cases() -> usize {
    // verus-mirror:start bench_catalogue_points
    // prod: let (lon, lat) = grid(5, (2.0, 4.0), (43.0, 48.0));
    let (lon, lat) = grid(); // verus
    // prod: let lon = &lon[..CATALOGUE_N];
    // prod: let lat = &lat[..CATALOGUE_N];
    let lon = &lon.as_slice()[..CATALOGUE_N]; // verus
    let lat = &lat.as_slice()[..CATALOGUE_N]; // verus
    // verus-mirror:end bench_catalogue_points
    lon.len() + lat.len()
}

// verus-mirror:start bench_median
// prod: fn median(values: &mut [f64]) -> f64 {
// verus-begin
fn median(values: &mut [f64]) -> f64
    requires
        old(values)@.len() > 0,
{
// verus-end
    // prod: values.sort_by(f64::total_cmp);
    sort(values); // verus
    values[values.len() / 2]
}
// verus-mirror:end bench_median
}

mod gpu_bench {
use super::*;

// verus-mirror:start gpu_bench_median
// prod: fn median(values: &mut [f64]) -> f64 {
// verus-begin
fn median(values: &mut [f64]) -> f64
    requires
        old(values)@.len() > 0,
{
// verus-end
    // prod: values.sort_by(f64::total_cmp);
    sort(values); // verus
    values[values.len() / 2]
}
// verus-mirror:end gpu_bench_median

#[verifier::external_body]
fn largest(sizes: &Vec<usize>) -> (largest: usize)
    ensures
        forall|i: int| 0 <= i < sizes@.len() ==> #[trigger] sizes@[i] <= largest,
{
    sizes.iter().copied().max().unwrap_or(0)
}

#[verifier::external_body]
fn cycle(points: &Vec<(f64, f64)>, count: usize) -> (cycled: Vec<(f64, f64)>)
    ensures
        points@.len() > 0 ==> cycled@.len() == count,
{
    points.iter().copied().cycle().take(count).collect()
}

fn min(left: usize, right: usize) -> (least: usize)
    ensures
        least <= left,
{
    if left <= right { left } else { right }
}

#[verifier::external_body]
fn measured(points: &[(f64, f64)]) {
}

fn run(sizes: &Vec<usize>, base: &Vec<(f64, f64)>, chunk_points: usize)
    requires
        base@.len() > 0,
{
    // verus-mirror:start gpu_bench_largest
    // prod: let max_n = options.sizes.iter().copied().max().unwrap_or(0);
    let max_n = largest(sizes); // verus
    // verus-mirror:end gpu_bench_largest
        // verus-mirror:start gpu_bench_cycle
        // prod: let bench = cycle(&base, max_n);
        let bench = cycle(base, max_n); // verus
        // verus-mirror:end gpu_bench_cycle
            // verus-mirror:start gpu_bench_on_device
            // prod: for &size in &options.sizes {
            // verus-begin
            for at in 0..sizes.len()
                invariant
                    bench@.len() == max_n,
                    forall|i: int| 0 <= i < sizes@.len() ==> #[trigger] sizes@[i] <= max_n,
            {
                let size = sizes[at];
            // verus-end
                // prod: let on_device = &bench[..size.min(gpu.chunk_points())];
                let on_device = &bench.as_slice()[..min(size, chunk_points)]; // verus
                // verus-mirror:end gpu_bench_on_device
                measured(on_device);
                    // verus-mirror:start gpu_bench_buffer
                    // prod: let mut buffer = bench[..size].to_vec();
                    let buffer = &bench.as_slice()[..size]; // verus
                    // verus-mirror:end gpu_bench_buffer
                measured(buffer);
            }
}
}

mod gie {
use super::*;

pub struct Counts {
    pub passed: u64,
    pub failed: u64,
    pub skipped: u64,
}

impl Counts {
    pub open spec fn total(&self) -> int {
        self.passed + self.failed + self.skipped
    }
}

#[verifier::external_body]
fn parse(args: &[String]) -> Result<u32, String> {
    unimplemented!()
}

#[verifier::external_body]
fn shown(passed: u64, failed: u64, skipped: u64, all: u64) {
}

fn run_with(args: Vec<String>) -> Option<u32>
    requires
        args@.len() > 0,
{
    // verus-mirror:start gie_arguments
    if args.len() == 1 {
        // prod: print!("{}", usage(&program));
        // prod: return ExitCode::SUCCESS;
        return None; // verus
    }
    // prod: let options = match parse(&args[1..]) {
    let options = match parse(&args.as_slice()[1..]) { // verus
        Ok(options) => options,
        // prod: Err(message) => {
        // prod: eprintln!("{message}");
        // prod: return ExitCode::from(1);
        // prod: }
        Err(message) => return None, // verus
    };
    // verus-mirror:end gie_arguments
    Some(options)
}

fn add_file(grand: &mut Counts, counts: &Counts)
    requires
        old(grand).total() + counts.total() <= u64::MAX,
    ensures
        final(grand).total() == old(grand).total() + counts.total(),
{
        // verus-mirror:start gie_grand_total
        grand.passed += counts.passed;
        grand.failed += counts.failed;
        grand.skipped += counts.skipped;
        // verus-mirror:end gie_grand_total
}

fn show_total(grand: &Counts)
    requires
        grand.total() <= u64::MAX,
{
            // verus-mirror:start gie_show_total
            // prod: let _ = writeln!(
                // prod: out,
                // prod: "{}Grand total: {}. Success: {}, Skipped: {}, Failure: {}",
                // prod: delim(),
                let all = // verus
                grand.passed + grand.failed + grand.skipped
                ; shown( // verus
                // prod: ,
                grand.passed,
                grand.skipped,
                grand.failed
                , all // verus
            );
            // verus-mirror:end gie_show_total
}
}

mod tiles {
use super::*;

#[verifier::external_body]
proof fn a_list_of_f32_fits_in_memory(list: Seq<f32>)
    ensures
        list.len() * 4 <= isize::MAX,
{
}

fn load(values: Vec<f32>) -> usize {
        // verus-mirror:start tiles_loaded_bytes
        proof { a_list_of_f32_fits_in_memory(values@); } // verus
        // prod: let bytes = values.len() * std::mem::size_of::<f32>();
        let bytes = values.len() * 4; // verus
        // verus-mirror:end tiles_loaded_bytes
        bytes
}

struct Geometry {
    tile_w: usize,
    tile_h: usize,
    chunk_spp: usize,
}

struct LazyIfd {
    geo: Geometry,
}

impl LazyIfd {
    fn row_samples(&self) -> usize
        requires
            self.geo.tile_h >= 1,
            self.geo.tile_w * self.geo.tile_h * self.geo.chunk_spp <= usize::MAX,
    {
            proof { assert(self.geo.tile_w * self.geo.chunk_spp <= self.geo.tile_w * self.geo.tile_h * self.geo.chunk_spp) by (nonlinear_arith) requires self.geo.tile_h >= 1, self.geo.tile_w >= 0, self.geo.chunk_spp >= 0; }
            let row_samples =
            // verus-mirror:start tiles_row_samples
            // prod: row_samples: self.geo.tile_w * self.geo.chunk_spp,
            self.geo.tile_w * self.geo.chunk_spp // verus
            // verus-mirror:end tiles_row_samples
            ;
            row_samples
    }
}

fn whole_rows(values: &Vec<f32>, row_len: usize, rows_len: usize) -> (result: Result<(), ()>)
    ensures
        result is Ok ==> row_len > 0 && values@.len() >= rows_len,
{
        // verus-mirror:start tiles_whole_rows
        if row_len == 0 || values.len() < rows_len || values.len() % row_len != 0 {
            return Err(());
        }
        // verus-mirror:end tiles_whole_rows
        Ok(())
}
}

mod small {
use super::*;

enum FactoryError {
    Invalid(String),
}

#[verifier::external_body]
fn refused() -> FactoryError {
    unimplemented!()
}

#[verifier::external_body]
fn message() -> String {
    unimplemented!()
}

#[verifier::external_body]
fn digits(text: &str) -> i64
{
    text.chars().take_while(char::is_ascii_digit).collect::<String>().parse().unwrap_or(0)
}

#[verifier::external_body]
fn suffix_of(place: usize) -> String {
    place.to_string()
}

fn usages(domains: &[u32], mut usage_code: String) -> String
{
        // verus-mirror:start insert_usages_loop
        // prod: for (position, domain) in domains.iter().enumerate() {
        for position in 0..domains.len() { let length = domains.len(); // verus
        // verus-mirror:end insert_usages_loop
            // verus-mirror:start insert_usage_position
            if domains.len() > 1 {
                // prod: usage_code.push('_');
                // prod: usage_code.push_str(&(position + 1).to_string());
                usage_code.push_str(suffix_of(position + 1).as_str()); // verus
            }
            // verus-mirror:end insert_usage_position
        }
    usage_code
}

fn components(first: u32, second: u32, known: bool) -> usize {
        let mut last = 0;
        // verus-mirror:start insert_components_loop
        // prod: for (position, component) in [first, second].into_iter().enumerate() {
        for position in 0..2usize { // verus
        // verus-mirror:end insert_components_loop
                    // verus-mirror:start insert_component_position
                    // prod: let component_code = self.part_code(&object, auth, || {
                    // prod: format!("COMPONENT_{code}_{}", position + 1)
                    // prod: })?;
                    last = position + 1; // verus
                    // verus-mirror:end insert_component_position
        }
    last
}

fn year_of(text: &str) -> (year: i64) {
        // verus-mirror:start factory_frame_year
        // prod: let year = |text: &str| {
            // prod: let value: i64 = text
                // prod: .chars()
                // prod: .take_while(char::is_ascii_digit)
                // prod: .collect::<String>()
                // prod: .parse()
                // prod: .unwrap_or(0);
            let value: i64 = digits(text); // verus
            // prod: if (80..=99).contains(&value) {
            if 80 <= value && value <= 99 { // verus
                value + 1900
            } else {
                value
            }
        // prod: };
        // verus-mirror:end factory_frame_year
}

#[verifier::external_body]
fn is_told(direction: u32) -> bool {
    unimplemented!()
}

fn explicit_directions(steps_rows: Vec<u32>) -> (told: usize)
    ensures
        told <= steps_rows@.len(),
{
        // verus-mirror:start factory_explicit_directions
        let mut explicit_direction = 0_usize;
        // prod: for step in steps_rows {
        // verus-begin
        for at in 0..steps_rows.len()
            invariant
                explicit_direction <= at,
        {
            let length = steps_rows.len();
        // verus-end
            // prod: let direction = step[2].text();
            // prod: if direction == "forward" || direction == "reverse" {
            if is_told(steps_rows[at]) { // verus
                explicit_direction += 1;
            }
            // verus-mirror:end factory_explicit_directions
        }
    explicit_direction
}

#[verifier::external_body]
fn is_word(words: &Vec<u32>, at: usize, word: &str) -> bool {
    unimplemented!()
}

fn reject_nested_pipeline(words: &Vec<u32>) -> Result<(), FactoryError>
    requires
        words@.len() <= i32::MAX,
{
    // verus-mirror:start buildop_reject_nested
    // prod: let mut pipelines = 0;
    let mut pipelines: i32 = 0; // verus
    let mut saw_step = false;
    // prod: for token in text.split_whitespace() {
    // prod: let token = token.trim_start_matches('+');
    // verus-begin
    for at in 0..words.len()
        invariant
            words@.len() <= i32::MAX,
            0 <= pipelines <= at,
    {
    // verus-end
        // prod: if token == "step" {
        if is_word(words, at, "step") { // verus
            saw_step = true;
        }
        // prod: if token == "proj=pipeline" {
        if is_word(words, at, "proj=pipeline") { // verus
            pipelines += 1;
            if pipelines > 1 && saw_step {
                // prod: return Err(FactoryError::Unsupported(
                // prod: "PROJBasedOperation::create() failed: nested pipeline".to_owned(),
                // prod: ));
                return Err(refused()); // verus
            }
        }
    }
    Ok(())
    // verus-mirror:end buildop_reject_nested
}

const MAX_INDENTATION: usize = 255;

struct Writer {
    pretty: bool,
    indent: usize,
    indent_width: usize,
    stack: Vec<Frame>,
}

struct Frame {
    has_child: bool,
    expect_value: bool,
}

#[verifier::external_body]
fn blanks(count: usize) {
}

impl Writer {
    spec fn held(&self) -> bool {
        &&& self.indent <= isize::MAX / 255
        &&& self.indent_width <= MAX_INDENTATION
    }

    // verus-mirror:start json_newline
    // prod: fn newline(&mut self) {
    // verus-begin
    fn newline(&mut self)
        requires
            old(self).held(),
    {
    // verus-end
        if !self.pretty {
            return;
        }
        // prod: self.out.push('\n');
        // prod: self.out
        // prod: .extend(std::iter::repeat_n(' ', self.indent * self.indent_width));
        proof { assert(self.indent * self.indent_width <= self.indent * 255) by (nonlinear_arith) requires self.indent_width <= 255, self.indent >= 0; } // verus
        blanks(self.indent * self.indent_width); // verus
    }
    // verus-mirror:end json_newline

    #[verifier::external_body]
    fn before_value(&mut self)
        ensures
            final(self).indent == old(self).indent,
    {
        unimplemented!()
    }

    // verus-mirror:start json_start_object
    // prod: fn start_object(&mut self) {
    // verus-begin
    fn start_object(&mut self)
        requires
            old(self).indent < usize::MAX,
        ensures
            final(self).indent == old(self).indent + 1,
    {
    // verus-end
        self.before_value();
        // prod: self.out.push('{');
        self.indent += 1;
        self.stack.push(Frame {
            has_child: false,
            expect_value: false,
        });
    }
    // verus-mirror:end json_start_object

    // verus-mirror:start json_start_array
    // prod: fn start_array(&mut self) {
    // verus-begin
    fn start_array(&mut self)
        requires
            old(self).indent < usize::MAX,
        ensures
            final(self).indent == old(self).indent + 1,
    {
    // verus-end
        self.before_value();
        // prod: self.out.push('[');
        self.indent += 1;
        self.stack.push(Frame {
            has_child: false,
            expect_value: false,
        });
    }
    // verus-mirror:end json_start_array
}

#[verifier::external_body]
fn zone_of(longitude: f64) -> (index: Option<i32>)
    ensures
        index matches Some(index) ==> 0 <= index <= 60,
{
    unimplemented!()
}

#[verifier::external_body]
fn text_of(number: i32) -> String {
    number.to_string()
}

fn auto_zone(longitude: f64) -> Result<i32, FactoryError> {
            // verus-mirror:start json_auto_zone
            if !(longitude >= -180.0 && longitude < 180.0) {
                // prod: return Err(wms_invalid());
                return Err(refused()); // verus
            }
            // prod: let zone_index = finite_integer::<i32>(((longitude + 180.0) / 6.0).floor())
            // prod: .ok_or_else(wms_invalid)?;
            let Some(zone_index) = zone_of(longitude) else { return Err(refused()) }; // verus
            let zone = zone_index + 1;
            // verus-mirror:end json_auto_zone
            Ok(zone)
}

fn southern_code(parsed: Option<i32>, mut code: String) -> String {
                    // verus-mirror:start json_utm_south_code
                    // prod: if let Ok(zone @ 1..=60) = digits.parse::<i32>() {
                    if let Some(zone @ 1..=60) = parsed { // verus
                        // prod: code = (16100 + zone).to_string();
                        code = text_of(16100 + zone); // verus
                    }
                    // verus-mirror:end json_utm_south_code
    code
}

fn axis_orders(axes: Vec<u32>) -> Vec<usize> {
        let mut orders = Vec::new();
        // verus-mirror:start wkt_axis_orders
        // prod: for (index, axis_node) in parent.children_named("AXIS").into_iter().enumerate() {
        for index in 0..axes.len() { let length = axes.len(); // verus
            // prod: let frame = if ci_eq(parent_name, "GEOCCS") {
            // prod: AxisFrame::Geocentric
            // prod: } else {
            // prod: AxisFrame::Other
            // prod: };
            // prod: axes.push(self.build_axis(axis_node, fallback.clone(), unit_kind, frame, index + 1)?);
            orders.push(index + 1); // verus
        }
        // verus-mirror:end wkt_axis_orders
    orders
}

fn operation_numbers(operations: Vec<u32>, summary: bool) -> Vec<usize> {
    let mut numbers = Vec::new();
    // verus-mirror:start projinfo_operation_loop
    // prod: for (index, operation) in operations.into_iter().enumerate() {
    for index in 0..operations.len() { let length = operations.len(); // verus
    // verus-mirror:end projinfo_operation_loop
        // verus-mirror:start projinfo_operation_number
        // prod: out.push_str(&format!(
            // prod: "-------------------------------------\nOperation No. {}:\n\n{heading}\n\n{}\n",
            // prod: index + 1,
            numbers.push(index + 1); // verus
        // verus-mirror:end projinfo_operation_number
    }
    numbers
}

struct WktFormatter {
    indent_level: i32,
    stack_has_child: Vec<bool>,
    stack_empty: Vec<bool>,
    stack_has_id: Vec<bool>,
    output_id: Vec<bool>,
    usage_disabled: usize,
}

#[verifier::external_body]
fn is_empty(text: &str) -> bool {
    text.is_empty()
}

impl WktFormatter {
    fn open_node(&mut self, keyword: &str)
        requires
            old(self).stack_has_child@.len() == old(self).indent_level < i32::MAX,
        ensures
            final(self).stack_has_child@.len() == final(self).indent_level == old(self).indent_level + 1,
    {
        // verus-mirror:start wkt_open_node
        self.indent_level += 1;
        self.stack_has_child.push(false);
        // prod: self.stack_empty.push(keyword.is_empty());
        self.stack_empty.push(is_empty(keyword)); // verus
        // verus-mirror:end wkt_open_node
    }

    // verus-mirror:start wkt_end_node
    // prod: fn end_node(&mut self) {
    // verus-begin
    fn end_node(&mut self)
        requires
            old(self).stack_has_child@.len() == old(self).indent_level > 0,
        ensures
            final(self).stack_has_child@.len() == final(self).indent_level == old(self).indent_level - 1,
    {
    // verus-end
        self.stack_has_id.pop();
        self.output_id.pop();
        self.indent_level -= 1;
        let empty = self.stack_empty.pop().unwrap_or(false);
        self.stack_has_child.pop();
        // prod: if !empty {
        // prod: self.result.push(']');
        // prod: }
    }
    // verus-mirror:end wkt_end_node
}

#[verifier::external_body]
fn export_body(formatter: &mut WktFormatter) -> (result: Result<(), FactoryError>)
    ensures
        final(formatter).usage_disabled == old(formatter).usage_disabled,
{
    unimplemented!()
}

fn export_concatenated(no_domain: bool, formatter: &mut WktFormatter) -> (result: Result<(), FactoryError>)
    requires
        old(formatter).usage_disabled < usize::MAX,
    ensures
        final(formatter).usage_disabled == old(formatter).usage_disabled,
{
    // verus-mirror:start wkt_concatenated_usage
    // prod: let disabled = usize::from(!concatenated.identified.domains.is_empty());
    let disabled: usize = if no_domain { 0 } else { 1 }; // verus
    formatter.usage_disabled += disabled;
    // prod: let exported = export_concatenated_body(concatenated, source, target, formatter);
    let exported = export_body(formatter); // verus
    formatter.usage_disabled -= disabled;
    // verus-mirror:end wkt_concatenated_usage
    exported
}

fn export_source_and_target(usage_disabled: usize, formatter: &mut WktFormatter) -> (result: Result<(), FactoryError>)
    requires
        old(formatter).usage_disabled + usage_disabled <= usize::MAX,
    ensures
        final(formatter).usage_disabled == old(formatter).usage_disabled,
{
    // verus-mirror:start wkt_source_and_target_usage
    formatter.usage_disabled += usage_disabled;
    let mut result = Ok(());
    // prod: for (keyword, crs) in [("SOURCECRS", source), ("TARGETCRS", target)] {
    // prod: let Some(crs) = crs else {
    // prod: continue;
    // prod: };
    // prod: formatter.start_node(keyword, NodeId::Absent);
    // prod: let fake_no_id = can_export_id && !crs.identifiers().is_empty();
    // prod: if fake_no_id {
    // prod: formatter.stack_has_id.push(false);
    // prod: }
    // prod: result = export_crs(crs, formatter);
    // prod: if fake_no_id {
    // prod: formatter.stack_has_id.pop();
    // prod: }
    // prod: formatter.end_node();
    // prod: if result.is_err() {
    // prod: break;
    // prod: }
    // prod: }
    result = export_body(formatter); // verus
    formatter.usage_disabled -= usage_disabled;
    result
    // verus-mirror:end wkt_source_and_target_usage
}

struct PipelineFormatter {
    omit_z_unit_depth: usize,
    omit_horizontal_depth: usize,
}

impl PipelineFormatter {
    // verus-mirror:start pipeline_push_omit_z
    // prod: pub(crate) fn push_omit_z_unit_conversion(&mut self) {
    // verus-begin
    fn push_omit_z_unit_conversion(&mut self)
        requires
            old(self).omit_z_unit_depth < usize::MAX,
    {
    // verus-end
        self.omit_z_unit_depth += 1;
    }
    // verus-mirror:end pipeline_push_omit_z

    // verus-mirror:start pipeline_push_omit_horizontal
    // prod: pub(crate) fn push_omit_horizontal_in_vertical(&mut self) {
    // verus-begin
    fn push_omit_horizontal_in_vertical(&mut self)
        requires
            old(self).omit_horizontal_depth < usize::MAX,
    {
    // verus-end
        self.omit_horizontal_depth += 1;
    }
    // verus-mirror:end pipeline_push_omit_horizontal
}

enum ProjStringLayout {
    Single,
    Multi { indentation_width: usize, max_line_length: usize },
}

fn min(left: usize, right: usize) -> (least: usize)
    ensures
        least <= right,
{
    if left <= right { left } else { right }
}

fn layout_of(layout: ProjStringLayout) -> (result: (bool, usize, usize))
    ensures
        result.1 <= MAX_INDENTATION,
{
        // verus-mirror:start pipeline_render_layout
        let (multi, indentation, max_line_length) = match layout {
            // prod: ProjStringLayout::Single => (false, 0, usize::MAX),
            ProjStringLayout::Single => (false, 0usize, usize::MAX), // verus
            ProjStringLayout::Multi {
                indentation_width,
                max_line_length,
            } => (
                true,
                // prod: indentation_width.min(MAX_INDENTATION),
                min(indentation_width, MAX_INDENTATION), // verus
                max_line_length,
            ),
        };
        // verus-mirror:end pipeline_render_layout
        (multi, indentation, max_line_length)
}

fn cut_line(multi: bool, line: usize, kv: usize, max_line_length: usize, indent: usize) -> (width: usize)
    requires
        line <= isize::MAX,
        kv <= isize::MAX,
        indent <= MAX_INDENTATION,
{
        let mut width = line;
                // verus-mirror:start pipeline_render_cut
                // prod: if multi && line.len() + kv.len() > max_line_length {
                if multi && line + kv > max_line_length { // verus
                    // prod: if !result.is_empty() {
                    // prod: result.push('\n');
                    // prod: }
                    // prod: result.push_str(&line);
                    // prod: line = " ".repeat(indent + "+step ".len());
                    width = indent + 6; // verus
                // verus-mirror:end pipeline_render_cut
                }
        width
}

const STEPS: u32 = 20;

fn room_for_samples() -> usize {
    // verus-mirror:start select_sample_room
    // prod: let mut samples = Vec::with_capacity(4 * (usize::try_from(STEPS).unwrap_or(0) + 1));
    let room = 4 * (STEPS as usize + 1); // verus
    // verus-mirror:end select_sample_room
    room
}

struct RemoteFile {
    short_replies: u32,
    version: Option<u32>,
}

impl RemoteFile {
    fn short_reply(&mut self) -> bool
        requires
            old(self).short_replies < u32::MAX,
    {
        // verus-mirror:start network_short_replies
        self.short_replies += 1;
        if self.short_replies < 2 || self.version.is_none() {
            // prod: return;
            return false; // verus
        }
        // verus-mirror:end network_short_replies
        true
    }
}

#[verifier::external_body]
fn begin_exclusive() -> Result<(), u32> {
    unimplemented!()
}

#[verifier::external_body]
fn is_busy(error: &u32) -> bool {
    unimplemented!()
}

#[verifier::external_body]
fn wait(attempt: u32) {
}

fn open_cache(max_attempts: u32) -> Option<u32> {
        // verus-mirror:start network_cache_lock
        let mut attempt = 0_u32;
        loop
            // verus-begin
            invariant
                attempt <= max_attempts,
            decreases max_attempts - attempt,
            // verus-end
        {
            // prod: match conn.execute_batch("BEGIN EXCLUSIVE") {
            match begin_exclusive() { // verus
                Ok(()) => break,
                Err(error) if is_busy(&error) => {
                    if attempt >= max_attempts {
                        return None;
                    }
                    // prod: thread::sleep(retry_delay(attempt));
                    wait(attempt); // verus
                    attempt += 1;
                }
                Err(_) => return None,
            }
        }
        // verus-mirror:end network_cache_lock
        Some(attempt)
}

#[verifier::external_body]
struct Input {
    bytes: Vec<u8>,
}

impl Input {
    uninterp spec fn left(&self) -> nat;

    #[verifier::external_body]
    fn read_until(&mut self, mark: u8, buffer: &mut Vec<u8>) -> (read: Result<usize, u32>)
        ensures
            read matches Ok(read) ==> final(self).left() == old(self).left() - read,
    {
        unimplemented!()
    }
}

struct Progress {
    skip_lines: i64,
}

#[verifier::external_body]
fn converted(line: &Vec<u8>, index: usize, record: usize) -> bool {
    unimplemented!()
}

fn transcribe(progress: &mut Progress, input: &mut Input) -> bool
    requires
        old(input).left() < usize::MAX,
{
    let mut buffer: Vec<u8> = Vec::new();
    // verus-mirror:start cct_transcribe_loop
    let mut record = 0_usize;
    loop
        // verus-begin
        invariant
            record + input.left() < usize::MAX,
        decreases input.left(),
        // verus-end
    {
        buffer.clear();
        // prod: match input.read_until(b'\n', &mut buffer) {
        match input.read_until(10, &mut buffer) { // verus
            Ok(0) => break,
            Ok(_) => {}
            Err(_) => {
                // prod: eprintln!("cct: could not read input");
                // prod: return ExitCode::from(1);
                return false; // verus
            }
        }
        // prod: let text = String::from_utf8_lossy(&buffer);
        // prod: let line = match text.strip_prefix('\u{feff}') {
        // prod: Some(rest) if record == 0 => rest,
        // prod: _ => &text,
        // prod: };
        let index = record;
        record += 1;
        if progress.skip_lines > 0 {
            progress.skip_lines -= 1;
            continue;
        }
            // prod: let bare = line.strip_suffix('\n').unwrap_or(line);
            // prod: let first = column(bare, 1);
            // prod: if first.is_empty() || first.starts_with('#') {
            // prod: if emit(&mut output, bare).is_err() {
            // prod: return ExitCode::from(1);
            // prod: }
            // prod: continue;
            // prod: }
            // prod: let Some(mut coord) = parse_coord(bare, options) else {
            // prod: eprintln!(
            // prod: "cct: Could not parse file '{}' line {record}",
            // prod: progress.file
            // prod: );
            // prod: let text = format!("# Record {index} UNREADABLE: {bare}\n");
            // prod: if emit(&mut output, &text).is_err() {
            // prod: return ExitCode::from(1);
            // prod: }
            // prod: continue;
            // prod: };
            // prod: if operation.angular_input(options.inverse) {
            // prod: coord.x = coord.x.to_radians();
            // prod: coord.y = coord.y.to_radians();
            // prod: }
            // prod: let transformed = if [coord.x, coord.y, coord.z, coord.t]
            // prod: .iter()
            // prod: .any(|value| value.is_nan())
            // prod: {
            // prod: // `proj_trans` gives back a point that is NaN everywhere.
            // prod: Ok(Xyzt {
            // prod: x: f64::NAN,
            // prod: y: f64::NAN,
            // prod: z: f64::NAN,
            // prod: t: f64::NAN,
            // prod: })
            // prod: } else if options.inverse {
            // prod: operation.inverse(coord)
            // prod: } else {
            // prod: operation.forward(coord)
            // prod: };
            // prod: let mut got = match transformed {
            // prod: Ok(got) if got.x != f64::INFINITY => got,
            // prod: other => {
            // prod: let code = other.err().map_or(errno::PROJ_ERR_COORD_TRANSFM, |error| {
            // prod: Error::from(error).code()
            // prod: });
            // prod: let why = errno::error_string(code).unwrap_or_default();
            // prod: let text = format!("# Record {index} TRANSFORMATION ERROR: {bare}\n ({why})");
            // prod: if emit(&mut output, &text).is_err() {
            // prod: return ExitCode::from(1);
            // prod: }
            // prod: continue;
            // prod: }
            // prod: };
            // prod: if operation.angular_output(options.inverse) {
            // prod: got.x = got.x.to_degrees();
            // prod: got.y = got.y.to_degrees();
            // prod: }
            // prod: let comment = column(bare, options.comment);
            // prod: let mut text = format_point(got, columns, decimals_angles, decimals_distances);
            // prod: if !comment.is_empty() {
            // prod: text.push(' ');
            // prod: text.push_str(comment);
            // prod: }
            // prod: if emit(&mut output, &text).is_err() {
            // prod: return ExitCode::from(1);
            // prod: }
        if !converted(&buffer, index, record) { return false; } // verus
    }
    // verus-mirror:end cct_transcribe_loop
    true
}

#[verifier::external_body]
struct Depth {
    depth: std::cell::Cell<u32>,
}

impl Depth {
    uninterp spec fn held(&self) -> u32;

    #[verifier::external_body]
    fn get(&self) -> (depth: u32)
        ensures
            depth == self.held(),
    {
        self.depth.get()
    }

    #[verifier::external_body]
    fn set(&self, depth: u32) {
        self.depth.set(depth);
    }
}

fn suspend(depth: &Depth)
    requires
        depth.held() < u32::MAX,
{
    // verus-mirror:start grid_info_suspended
    // prod: SUSPENDED.with(|depth| depth.set(depth.get() + 1));
    depth.set(depth.get() + 1); // verus
    // verus-mirror:end grid_info_suspended
}

fn leave_untouched(depth: &Depth)
    requires
        depth.held() < u32::MAX,
{
    // verus-mirror:start grid_info_untouched
    // prod: UNTOUCHED.with(|depth| depth.set(depth.get() + 1));
    depth.set(depth.get() + 1); // verus
    // verus-mirror:end grid_info_untouched
}

// verus-mirror:start serve_max_body
const MAX_BODY: usize = 64 << 20;
// verus-mirror:end serve_max_body

fn room_for_answer(valid: &Vec<bool>, body: usize) -> usize
    requires
        body <= 3 * MAX_BODY,
        valid@.len() <= body,
{
    // verus-mirror:start serve_batch_room
    // prod: let mut out = Vec::with_capacity(valid.len() * 24);
    proof { assert(64usize << 20 == 67108864) by (compute); } // verus
    let room = valid.len() * 24; // verus
    // verus-mirror:end serve_batch_room
    room
}

struct Nested {
    depth: usize,
}

fn enter_session(session: &mut Nested) -> (first: bool)
    requires
        old(session).depth < usize::MAX,
    ensures
        final(session).depth == old(session).depth + 1,
{
        // verus-mirror:start projdb_enter_session
        session.depth += 1;
        session.depth == 1
        // verus-mirror:end projdb_enter_session
}

fn leave_session(session: &mut Nested)
    requires
        old(session).depth > 0,
    ensures
        final(session).depth == old(session).depth - 1,
{
            // verus-mirror:start projdb_leave_session
            session.depth -= 1;
            // verus-mirror:end projdb_leave_session
}

fn sexagesimal_width(fract: i32, fract_usize: usize) -> usize
    requires
        0 <= fract <= 8,
        fract_usize == fract,
{
        // verus-mirror:start cs2cs_second_width
        // prod: let sec_width = fract_usize + 2 + usize::from(fract > 0);
        let sec_width = fract_usize + 2 + (if fract > 0 { 1usize } else { 0usize }); // verus
        // verus-mirror:end cs2cs_second_width
        sec_width
}

fn clamped(fract: i32) -> (kept: i32)
    ensures
        0 <= kept <= 8,
{
    // verus-mirror:start cs2cs_second_decimals
    // prod: let fract = fract.clamp(0, 8);
    let fract: i32 = if fract < 0 { 0 } else if fract > 8 { 8 } else { fract }; // verus
    // verus-mirror:end cs2cs_second_decimals
    fract
}

#[verifier::external_body]
fn horizontal_of(code: &str) -> Option<String> {
    unimplemented!()
}

fn layout_of_type(code: &str, depth: u8) -> u32
    decreases 6 - depth,
{
        // verus-mirror:start cs2cs_layout_depth
        if depth > 4 {
            // prod: return Side::other();
            return 0; // verus
        }
        // verus-mirror:end cs2cs_layout_depth
            if let Some(horiz_code) = horizontal_of(code) {
                    // verus-mirror:start cs2cs_layout_below
                    let horizontal =
                        // prod: self.layout_of_type(db, &horiz_auth, &horiz_code, &horiz_kind, depth + 1);
                        layout_of_type(horiz_code.as_str(), depth + 1); // verus
                    // verus-mirror:end cs2cs_layout_below
                    return horizontal;
            }
        0
}

#[verifier::external_body]
fn is_official(row: &u32) -> bool {
    unimplemented!()
}

#[verifier::external_body]
fn is_alias(row: &u32) -> bool {
    unimplemented!()
}

#[verifier::external_body]
fn is_passed_over(row: &u32) -> bool {
    unimplemented!()
}

fn exact_names(rows: Vec<u32>, exact: bool, one_class: bool) -> (usize, usize) {
        // verus-mirror:start factory_exact_counts
        let mut exact_official = 0usize;
        let mut exact_alias = 0usize;
        // prod: let mut first_class: Option<u16> = None;
        // prod: let mut one_class = true;
        // prod: for row in rows {
        // verus-begin
        for at in 0..rows.len()
            invariant
                exact_official + exact_alias <= at,
                at <= rows@.len(),
        {
            let row = &rows[at];
            let length = rows.len();
            if is_passed_over(row) {
                continue;
            }
        // verus-end
        // verus-mirror:end factory_exact_counts
            // verus-mirror:start factory_exact_count
            // prod: if equivalent_object_name(object.name(), name) {
            if is_official(row) { // verus
                exact_official += 1;
            // prod: } else if equivalent_object_name(&row.matched_name, name) {
            } else if is_alias(row) { // verus
                exact_alias += 1;
            }
            // verus-mirror:end factory_exact_count
        }
        // verus-mirror:start factory_exact_test
        // prod: if mode == NameMatch::Exact && exact_official + exact_alias >= 1 && one_class {
        if exact && exact_official + exact_alias >= 1 && one_class { // verus
            let alias_only = exact_official == 0;
            // verus-mirror:end factory_exact_test
        }
    (exact_official, exact_alias)
}
}

} // verus!

fn main() {}
