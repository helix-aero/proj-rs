//! The ISO 19111 pipeline behind [`crate::Proj::new_known_crs`].
//!
//! `new_known_crs` takes the operation `cs2cs` takes: the best operation of
//! [`crate::iso19111::best_pipeline`], written as a PROJ pipeline. That pipeline reads the source
//! CRS in its own axis order and units, and writes the target the same way. The
//! facade boundary is the one georust `proj` has: longitude then latitude for a
//! geographic CRS, easting then northing for a projected one, in the CRS units. This
//! module swaps the two axes on each side where the CRS writes latitude or northing
//! first.
//!
//! A pair that the selection cannot write (no operation, a missing grid, a CRS that
//! is neither geographic, projected, engineering nor vertical) returns `None`, and the creation fails.

use std::sync::OnceLock;

use crate::engine::{Coord, Operation, TransformError};
use crate::height_axis::HeightAxis;
use crate::iso19111::{
    facade_candidates, must_axis_order_be_switched, same_datum_noop, set_step_years, with_epochs,
    AlternativeError, Alternatives, Axis, CoordinateOperation, CoordinateSystem, Crs,
    FacadeCandidates, FacadeRequest, FactoryError, GeodeticCRS, Item, LogLine, NORMALIZED_SUFFIX,
};
use crate::proj::{Direction, ForceOver, PairError, ProjError};

/// The text `proj_pj_info` gives for a set of candidates that no point has picked yet
/// (`info.cpp:190-191`).
const DEFERRED_TEXT: &str = "unavailable until proj_trans is called";

/// Which axis a CRS writes first in the pipeline.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Lead {
    /// Latitude or northing.
    LatOrNorthing,
    /// Longitude or easting.
    LonOrEasting,
}

/// One side of a pipeline: the axis it writes first, and whether it is geographic.
#[derive(Clone, Copy, Debug)]
struct Side {
    lead: Lead,
    geographic: bool,
    height: HeightAxis,
}

impl Side {
    /// A side of a pair of vertical CRS: its horizontal coordinates pass through.
    const VERTICAL: Self = Self {
        lead: Lead::LonOrEasting,
        geographic: false,
        height: HeightAxis::Up,
    };

    fn of(crs: &Crs) -> Self {
        let lead = if must_axis_order_be_switched(crs) {
            Lead::LatOrNorthing
        } else {
            Lead::LonOrEasting
        };
        Self {
            lead,
            geographic: is_geographic(crs),
            height: HeightAxis::Up,
        }
    }

    fn with_height(self, height: HeightAxis) -> Self {
        Self { height, ..self }
    }

    /// The coordinate with its first two axes in pipeline order: latitude or northing
    /// first when this side writes that axis first, and its third axis up. The change is its own
    /// inverse, so one function serves both directions.
    // verus-mirror:start iso_in_pipeline_order
    fn in_pipeline_order(self, coord: Coord) -> Coord {
        let z = self.height.apply(coord.z);
        match self.lead {
            Lead::LatOrNorthing => Coord {
                x: coord.y,
                y: coord.x,
                z,
                t: coord.t,
            },
            Lead::LonOrEasting => Coord { z, ..coord },
        }
    }
    // verus-mirror:end iso_in_pipeline_order
}

/// What a pair transforms with: one operation, or the candidates `proj_trans` chooses from point
/// by point (`alternatives.rs`).
#[derive(Clone, Debug)]
enum Route {
    /// `proj_create_crs_to_crs` returns one operation.
    Single(Operation),
    /// Several candidates, cloned with the pipeline as its `Body` is.
    Alternatives(Box<Alternatives>),
}

/// The ISO pipeline of one pair, with the axis order of each side.
#[derive(Clone, Debug)]
pub(crate) struct IsoPipeline {
    route: Route,
    source: Side,
    target: Side,
    /// The ISO operation of the first candidate, as PROJ's `P` reports it.
    chosen: CoordinateOperation,
    /// What `proj_pj_info` reports before a point: the only operation, or the single instantiable
    /// candidate (`info.cpp:168-196`). `None` is PROJ's deferred text.
    reported: Option<Reported>,
    /// `None` for a pair with no epoch, whose points keep their own time.
    times: Option<Times>,
}

/// The coordinate times the epochs of a pair give, computed once for all its points.
#[derive(Clone, Copy, Debug)]
struct Times {
    /// `hasCoordinateEpoch`: the only epoch of a pair replaces the time of each point.
    point: Option<f64>,
    /// The source and target years `normalizeForVisualization` writes at the ends of an operation
    /// that has none in its own text. `None` for a pair it does not switch.
    normalized: (Option<f64>, Option<f64>),
}

/// Whether `normalizeForVisualization` puts an axis reversal at one end of the operation.
fn is_switched(source: Side, target: Side) -> bool {
    [source, target]
        .iter()
        .any(|side| side.lead == Lead::LatOrNorthing)
}

impl Times {
    fn new(epochs: (Option<f64>, Option<f64>), source: Side, target: Side) -> Option<Self> {
        let (first, last) = epochs;
        first.or(last)?;
        Some(Self {
            point: first.xor(last),
            normalized: if is_switched(source, target) {
                set_step_years(first, last)
            } else {
                (None, None)
            },
        })
    }
}

/// An operation of the pair with its PROJ string.
#[derive(Clone, Debug)]
struct Reported {
    operation: CoordinateOperation,
    definition: String,
}

/// The ISO pipeline from `from` to `to`, with a coordinate epoch and the `over` flag of
/// `FORCE_OVER`, or `None` when the selection fails.
///
/// A compound CRS (a horizontal part and a vertical one) is read by its horizontal part:
/// the axis order and the units come from there. Its vertical part is in the pipeline.
///
/// The epochs of `request` take part in the search, and each candidate writes them as
/// `+proj=set +v_4=<epoch>` steps at the ends of its pipeline: a Helmert then reads that time. No
/// epoch leaves the coordinate time at 0, which is what an undated `proj_trans` passes.
///
/// A side with no horizontal axis (a vertical CRS) is read in the order of the other side, as
/// `normalizeForVisualization` does.
///
/// `over` is set on every candidate, as `crs_to_crs.cpp:671` and `:743` set `op.pj->over`:
/// each projection of the candidate's pipeline then keeps its longitudes
/// (`Operation::create_over`).
///
/// A third axis down (`+axis=end`), which the CRS of a PROJ string does not keep, is read here and
/// kept on its side of the pair.
pub(crate) fn iso_pipeline_at(
    from: &str,
    to: &str,
    over: ForceOver,
    request: &FacadeRequest,
) -> Option<IsoPipeline> {
    let (source_height, from) = HeightAxis::split(from);
    let (target_height, to) = HeightAxis::split(to);
    let pipeline = upward_pipeline_at(&from, &to, over, request)?;
    Some(IsoPipeline {
        source: pipeline.source.with_height(source_height),
        target: pipeline.target.with_height(target_height),
        ..pipeline
    })
}

/// [`iso_pipeline_at`] for two CRS whose third axis is up.
fn upward_pipeline_at(
    from: &str,
    to: &str,
    over: ForceOver,
    request: &FacadeRequest,
) -> Option<IsoPipeline> {
    let _session = crate::projdb::session();
    // A CRS to itself is PROJ's null geographic offset (`+proj=noop`), not a list of candidates.
    let moves = crate::proj_meta::changes_epoch(from, to, request.epochs);
    if from.trim() == to.trim() && request.filter.accuracy.is_none() && !moves {
        if let Some(pipeline) = null_offset_pipeline(from, to, request.epochs) {
            return Some(pipeline);
        }
    }
    let candidates = match facade_candidates(from, to, request) {
        Ok(candidates) => candidates,
        // Only an empty candidate list: a same-datum pair has no registered operation, and PROJ
        // still builds its null geographic offset, which is the pipeline `def()` reports. A list
        // emptied by the filter is refused, as `proj_create_operations` gives no operation.
        Err(FactoryError::Format(message)) if message.starts_with("no operation from ") => {
            return null_offset_pipeline(from, to, request.epochs);
        }
        Err(_) => return None,
    };
    let FacadeCandidates {
        mut items,
        first,
        source_axes,
        target_axes,
        first_axis,
        source,
        target,
    } = candidates;
    let (source, target) = sides(&source, &target)?;
    // The facade builds every candidate now, under the context active here, as it always did:
    // the selection builds them at their first use (`select.rs`), and `last_used_operation` reads
    // `item.operation` of a facade candidate directly. The `FORCE_OVER` branch below replaces the
    // pipelines it rebuilds.
    for item in &items {
        let _ = item.pipeline(None);
    }
    let reported = reported_candidate(&items);
    if over == ForceOver::Yes {
        // The candidates were built with their grids deferred (`select.rs`); the same build with
        // the flag keeps that, so a candidate with a missing grid stays a candidate.
        for item in &mut items {
            if let Some(definition) = &item.definition {
                item.operation = OnceLock::from(
                    crate::network::with_candidate_grids(|| {
                        Operation::create_over(definition, over)
                    })
                    .ok(),
                );
            }
        }
    }
    let route = match items.len() {
        0 => return None,
        1 => {
            // One instantiable candidate is PROJ's single operation, approximate or not: the
            // default warning policy returns it at once (crs_to_crs.cpp:617-647). A candidate whose
            // grids are missing is not built yet: the discard rerun it needs is not in the list.
            let item = items.pop()?;
            if !item.instantiable {
                return None;
            }
            Route::Single(item.pipeline(None).cloned()?)
        }
        _ => Route::Alternatives(Box::new(Alternatives::new(
            items,
            None,
            request.policy,
            source_axes,
            target_axes,
            first_axis,
        ))),
    };
    Some(IsoPipeline {
        route,
        source,
        target,
        chosen: first,
        reported,
        times: Times::new(request.epochs, source, target),
    })
}

/// The two sides of a pair. `None` for a CRS the facade boundary does not cover.
fn sides(source: &Crs, target: &Crs) -> Option<(Side, Side)> {
    let side = |crs: &Crs| {
        horizontal_part(crs)
            .filter(|crs| is_horizontal(crs))
            .map(Side::of)
    };
    match (source, target) {
        (Crs::Vertical(_), Crs::Vertical(_)) => Some((Side::VERTICAL, Side::VERTICAL)),
        (Crs::Vertical(_), _) => side(target).map(|side| (side, side)),
        (_, Crs::Vertical(_)) => side(source).map(|side| (side, side)),
        _ => Some((side(source)?, side(target)?)),
    }
}

/// The operation `proj_pj_info` reports for the candidates of a pair: the only
/// candidate's, or the one instantiable candidate's (`info.cpp:168-196`). `None` when several can
/// be built, which PROJ reports as deferred until `proj_trans` picks one.
fn reported_candidate(items: &[Item]) -> Option<Reported> {
    let item = match items {
        [only] => only,
        _ => {
            let mut instantiable = items.iter().filter(|item| item.instantiable);
            match (instantiable.next(), instantiable.next()) {
                (Some(item), None) => item,
                _ => return None,
            }
        }
    };
    Some(Reported {
        operation: item.iso.clone(),
        definition: item.definition.clone()?,
    })
}

/// The pipeline of a same-datum pair: PROJ's null geographic offset.
fn null_offset_pipeline(
    from: &str,
    to: &str,
    epochs: (Option<f64>, Option<f64>),
) -> Option<IsoPipeline> {
    let choice = same_datum_noop(from, to).ok()?;
    let (source, target) = (choice.source, choice.target);
    let source_horizontal = horizontal_part(&source).filter(|crs| is_horizontal(crs))?;
    let target_horizontal = horizontal_part(&target).filter(|crs| is_horizontal(crs))?;
    // The null geographic offset of two geographic CRS is a conversion: its PROJ string carries
    // no epoch, and PROJ reports `proj=noop` whatever the epochs (measured on C PROJ 9.9.0).
    let years = match epochs {
        (Some(year), None) | (None, Some(year)) => Some((year, year)),
        (Some(first), Some(last)) => Some((first, last)),
        (None, None) => None,
    };
    let years = years.filter(|_| {
        !matches!(
            source_horizontal,
            Crs::Geographic(_) | Crs::Geodetic(GeodeticCRS::Geographic(_))
        )
    });
    let definition = match years {
        Some((first, last)) => with_epoch_steps(
            &choice.definition,
            (&format_year(first), &format_year(last)),
        ),
        None => choice.definition.clone(),
    };
    let operation = Operation::create(&definition).ok()?;
    let offset = with_epochs(choice.operation, epochs.0, epochs.1);
    let (source, target) = (Side::of(source_horizontal), Side::of(target_horizontal));
    Some(IsoPipeline {
        route: Route::Single(operation),
        source,
        target,
        chosen: offset.clone(),
        reported: Some(Reported {
            operation: offset,
            definition,
        }),
        times: Times::new(epochs, source, target),
    })
}

/// `proj=set v_4=<first>` as the first step and `proj=set v_4=<last>` as the last one. A bare
/// operation is wrapped in a pipeline.
fn with_epoch_steps(definition: &str, (year, last): (&str, &str)) -> String {
    let plus = definition
        .split_whitespace()
        .any(|token| token.starts_with('+'));
    let mark = |token: &str| {
        if plus {
            format!("+{token}")
        } else {
            token.to_owned()
        }
    };
    let tokens: Vec<String> = definition
        .split_whitespace()
        .map(|token| token.strip_prefix('+').unwrap_or(token).to_owned())
        .collect();
    let set = [
        "step".to_owned(),
        "proj=set".to_owned(),
        format!("v_4={year}"),
    ];
    let mut out = Vec::new();
    if tokens.first().map(String::as_str) == Some("proj=noop") {
        // PROJ's formatter drops a `noop` step between other steps.
        out.push(mark("proj=pipeline"));
        for token in &set {
            out.push(mark(token));
        }
    } else if tokens.first().map(String::as_str) == Some("proj=pipeline") {
        out.push(mark("proj=pipeline"));
        for token in &set {
            out.push(mark(token));
        }
        for token in tokens.iter().skip(1) {
            out.push(mark(token));
        }
    } else {
        out.push(mark("proj=pipeline"));
        for token in &set {
            out.push(mark(token));
        }
        out.push(mark("step"));
        for token in &tokens {
            out.push(mark(token));
        }
    }
    let closing = [
        "step".to_owned(),
        "proj=set".to_owned(),
        format!("v_4={last}"),
    ];
    for token in &closing {
        out.push(mark(token));
    }
    out.join(" ")
}

/// A pipeline without the `proj=set v_4=<year>` steps [`with_epoch_steps`] writes, and the two
/// years. A text that does not start and end with one is returned as it is.
fn without_epoch_steps(definition: &str) -> (String, Option<(String, String)>) {
    let tokens = bare_tokens(definition);
    let tokens: Vec<&str> = tokens.iter().map(String::as_str).collect();
    if let ["proj=pipeline", "step", "proj=set", first, body @ .., "step", "proj=set", last] =
        tokens.as_slice()
    {
        if let (Some(first), Some(last)) = (first.strip_prefix("v_4="), last.strip_prefix("v_4=")) {
            let undated = if body.is_empty() {
                "proj=noop".to_owned()
            } else {
                format!("proj=pipeline {}", body.join(" "))
            };
            return (undated, Some((first.to_owned(), last.to_owned())));
        }
    }
    (definition.to_owned(), None)
}

fn format_year(year: f64) -> String {
    if year.is_finite() && year.fract() == 0.0 {
        format!("{year:.0}")
    } else {
        format!("{year}")
    }
}

/// The horizontal CRS of a pair side: the CRS itself, or the first component of a
/// compound CRS of two components.
fn horizontal_part(crs: &Crs) -> Option<&Crs> {
    match crs {
        Crs::Compound(compound) => match compound.components() {
            [horizontal, _vertical] => horizontal_part(horizontal),
            _ => None,
        },
        // A BoundCRS (`+towgs84=`) has the axes of its base CRS.
        Crs::Bound(bound) => horizontal_part(bound.source_crs()),
        other => Some(other),
    }
}

/// A geographic, projected or Cartesian engineering CRS: the kinds whose two horizontal axes the
/// facade boundary covers.
fn is_horizontal(crs: &Crs) -> bool {
    is_geographic(crs)
        || matches!(
            crs,
            Crs::Projected(_)
                | Crs::DerivedProjected(_)
                | Crs::Geodetic(GeodeticCRS::Geocentric(_))
        )
        || engineering_axes(crs).is_some()
}

fn engineering_axes(crs: &Crs) -> Option<&[Axis]> {
    match crs {
        Crs::Engineering(engineering) => match engineering.coordinate_system() {
            CoordinateSystem::Cartesian(cartesian) => Some(cartesian.axes()),
            _ => None,
        },
        _ => None,
    }
}

/// Whether `proj_normalize_for_visualization` swaps the two horizontal axes of `crs`: the CRS
/// writes latitude, northing, or a polar axis pair first. The native façade swaps them at that
/// end of the pipeline when the caller asks for the GIS order.
pub(crate) fn swaps_for_visualization(crs: &Crs) -> bool {
    horizontal_part(crs)
        .filter(|part| is_horizontal(part))
        .is_some_and(must_axis_order_be_switched)
}

fn is_geographic(crs: &Crs) -> bool {
    matches!(
        crs,
        Crs::Geographic(_) | Crs::Geodetic(GeodeticCRS::Geographic(_))
    )
}

impl IsoPipeline {
    /// The ISO operation this pipeline was written from.
    pub(crate) fn chosen(&self) -> &CoordinateOperation {
        &self.chosen
    }

    /// The operation PROJ returns for this pair when one candidate is left
    /// (`crs_to_crs.cpp:622-647`, `:775-780`). `None` for a set of candidates.
    pub(crate) fn single_operation(&self) -> Option<&CoordinateOperation> {
        match &self.route {
            Route::Single(_) => Some(&self.chosen),
            Route::Alternatives(_) => None,
        }
    }

    /// `proj_get_name` of this pair: the operation's name for one operation. A set of candidates
    /// is PROJ's dummy `P`, which has no ISO object, so it has no name.
    pub(crate) fn operation_name(&self) -> Option<String> {
        match &self.route {
            Route::Single(_) => Some(self.chosen.name().to_owned()),
            Route::Alternatives(_) => None,
        }
    }

    /// `proj_get_source_crs` of this pair: the first candidate's source CRS.
    pub(crate) fn source_crs(&self) -> Option<Crs> {
        self.chosen.source_crs().cloned()
    }

    /// `proj_get_target_crs` of this pair: the first candidate's target CRS.
    pub(crate) fn target_crs(&self) -> Option<Crs> {
        self.chosen.target_crs().cloned()
    }

    /// The candidate the last point of `proj_trans` used (`P->iCurCoordOp`), if any.
    pub(crate) fn current_item(&self) -> Option<&Item> {
        match &self.route {
            Route::Alternatives(alternatives) => alternatives.current_item(),
            Route::Single(_) => None,
        }
    }

    /// Whether the pair has several candidates, from which a point chooses one.
    pub(crate) fn is_alternatives(&self) -> bool {
        matches!(self.route, Route::Alternatives(_))
    }

    /// `proj_is_equivalent_to` with `PJ_COMP_STRICT` for two pipelines: the candidate lists are
    /// compared as PROJ compares them, a single operation by its text, epochs included.
    pub(crate) fn is_equivalent_to(&self, other: &Self) -> bool {
        match (&self.route, &other.route) {
            (Route::Alternatives(a), Route::Alternatives(b)) => a.is_equivalent_to(b),
            (Route::Single(_), Route::Single(_)) => {
                let text = |pair: &Self| pair.reported.as_ref().map(|it| it.definition.clone());
                text(self) == text(other)
            }
            _ => false,
        }
    }

    /// `proj_pj_info().description` of this pair: the name of the candidate the last point
    /// used (`info.cpp` 170-171). Before a point, a single operation is the one it was written
    /// from; a set of candidates reports the one instantiable candidate (`info.cpp:168-196`), and
    /// the deferred text when there are several.
    pub(crate) fn description(&self) -> &str {
        if let Some(item) = self.current_item() {
            return &item.name;
        }
        match (&self.route, &self.reported) {
            (Route::Single(_), _) => self.chosen.name(),
            (Route::Alternatives(_), Some(reported)) => reported.operation.name(),
            (Route::Alternatives(_), None) => DEFERRED_TEXT,
        }
    }

    /// [`Self::description`] after `proj_normalize_for_visualization`: the operation has the
    /// suffix of the normalized axis order when one of its ends is switched.
    pub(crate) fn normalized_description(&self) -> String {
        let description = self.description();
        if self.is_switched() && description != DEFERRED_TEXT {
            format!("{description}{NORMALIZED_SUFFIX}")
        } else {
            description.to_owned()
        }
    }

    fn is_switched(&self) -> bool {
        is_switched(self.source, self.target)
    }

    /// The years `normalizeForVisualization` writes at the ends of an operation that has none in
    /// its own text (a conversion, a ballpark offset): the concatenated operation it builds
    /// carries the epochs of the pair.
    fn added_years(&self) -> Option<(String, String)> {
        let (source, target) = self.times?.normalized;
        Some((format_year(source?), format_year(target?)))
    }

    /// The coordinate time a normalized pair gives in `way` direction, when its pipeline ends with
    /// a year that only the normalization writes.
    pub(crate) fn normalized_time(&self, way: Direction) -> Option<f64> {
        let (source, target) = self.times?.normalized;
        let year = match way {
            Direction::Forward => target,
            Direction::Inverse => source,
        }?;
        let definition = match self.current_item() {
            Some(item) => item.definition.as_ref()?,
            None => &self.reported.as_ref()?.definition,
        };
        without_epoch_steps(definition).1.is_none().then_some(year)
    }

    /// `proj_pj_info().definition` of this pair, after `proj_normalize_for_visualization`.
    ///
    /// One instantiable operation is that pipeline. In the normalized order (what
    /// [`Self::reported_definition`] gives, and what `new_known_crs` stores, since it normalizes),
    /// the axis swap a lat-first or northing-first side contributes is not in the string.
    /// Several instantiable operations are the text PROJ stores until `proj_trans`
    /// picks one: `unavailable until proj_trans is called`. Once a point has been
    /// transformed, the candidate that point used is reported instead, as PROJ does
    /// (`info.cpp` 170-171). An epoch adds `proj=set v_4=<year>` at both ends.
    pub(crate) fn reported_definition(&self) -> Result<String, ProjError> {
        self.definition_text(AxisOrder::Normalized)
    }

    /// The text of this pair in the order `proj_create_crs_to_crs` gives, before
    /// normalization: [`Self::reported_definition`] with the swap of each lat-first side back at
    /// its end of the pipeline, as the C test `proj_create_crs_to_crs_PULKOVO42_ETRS89` reads.
    pub(crate) fn authority_definition(&self) -> Result<String, ProjError> {
        self.definition_text(AxisOrder::Authority)
    }

    fn definition_text(&self, order: AxisOrder) -> Result<String, ProjError> {
        let (reported, operation) = match (self.current_item(), &self.reported) {
            (Some(item), _) => {
                let definition = item.definition.as_ref().ok_or(ProjError::Definition)?;
                (definition, &item.iso)
            }
            (None, Some(reported)) => (&reported.definition, &reported.operation),
            (None, None) => return Ok(DEFERRED_TEXT.to_owned()),
        };
        let (undated, years) = without_epoch_steps(reported);
        let visualized = visualization_definition(&undated, self.source, self.target);
        let authority = || with_authority_swaps(&visualized, self.source, self.target);
        let finish = |text: &str| {
            crate::proj_info::parameters_of_operation(text).map_err(|_| ProjError::Definition)
        };
        let dated = |text: String, years: &Option<(String, String)>| match years {
            Some((first, last)) => with_epoch_steps(&text, (first, last)),
            None => text,
        };
        let heights = |text: String| with_height_axes(text, self.source, self.target);
        if order == AxisOrder::Authority {
            return Ok(heights(dated(finish(&authority())?, &years)));
        }
        if years.is_some() && self.is_switched() && !is_step_list(operation) {
            // The operation is one step of the normalized one and keeps its own `set` steps,
            // which PROJ's formatter does not simplify with the swaps around them.
            let inner = dated(finish(&authority())?, &years);
            return Ok(heights(dated(
                with_authority_swaps(&inner, self.source, self.target),
                &years,
            )));
        }
        Ok(heights(dated(
            finish(&visualized)?,
            &years.or_else(|| self.added_years()),
        )))
    }

    /// One point in `way` direction, facade order on both sides. The third axis passes
    /// through the pipeline, as `z` does in its geocentric steps.
    pub(crate) fn map(&self, coord: Coord, way: Direction) -> Result<Coord, TransformError> {
        if self.times.is_some() {
            return self.map_dated(coord, way);
        }
        self.map_undated(coord, way, &mut Vec::new())
            .map_err(step_error)
    }

    /// [`Self::map`] for a pair with an epoch. Not inlined: next to the rewrite of the time, LLVM
    /// keeps the coordinate of every point in memory, dated or not, and a point costs 2 ns more.
    #[inline(never)]
    fn map_dated(&self, coord: Coord, way: Direction) -> Result<Coord, TransformError> {
        let out = self
            .map_logged(coord, way, &mut Vec::new())
            .map_err(step_error)?;
        Ok(Coord {
            t: self.normalized_time(way).unwrap_or(out.t),
            ..out
        })
    }

    fn at_epoch(&self, coord: Coord) -> Coord {
        match self.times.and_then(|times| times.point) {
            Some(t) => Coord { t, ..coord },
            None => coord,
        }
    }

    /// [`Self::map`] with the lines `proj_trans` logs appended to `log`. A candidate that fails
    /// under `ONLY_BEST=YES` is PROJ's `PROJ_ERR_COORD_TRANSFM_NO_OPERATION` (`trans.cpp:285-291`).
    pub(crate) fn map_logged(
        &self,
        coord: Coord,
        way: Direction,
        log: &mut Vec<LogLine>,
    ) -> Result<Coord, PairError> {
        self.map_undated(self.at_epoch(coord), way, log)
    }

    /// One point at its own time, facade order on both sides.
    fn map_undated(
        &self,
        coord: Coord,
        way: Direction,
        log: &mut Vec<LogLine>,
    ) -> Result<Coord, PairError> {
        let (from, to) = match way {
            Direction::Forward => (self.source, self.target),
            Direction::Inverse => (self.target, self.source),
        };
        let out = self.run(from.in_pipeline_order(coord), way, log)?;
        Ok(to.in_pipeline_order(out))
    }

    /// A slice in `way` direction, facade order on both sides, in place. The contract of
    /// [`crate::engine::Step::forward_batch`]: a point that fails keeps its slot in `failed`.
    ///
    /// A single operation takes the slice at once, so its vector steps see all the points. The
    /// candidates of `proj_trans` are chosen per point, so they go one at a time.
    // verus-mirror:start iso_map_batch
    pub(crate) fn map_batch(
        &self,
        coords: &mut [Coord],
        way: Direction,
        failed: &mut [Option<TransformError>],
    ) {
        match &self.route {
            Route::Single(operation) => {
                let (from, to) = match way {
                    Direction::Forward => (self.source, self.target),
                    Direction::Inverse => (self.target, self.source),
                };
                if self.times.is_some() {
                    for coord in coords.iter_mut() {
                        *coord = self.at_epoch(*coord);
                    }
                }
                for coord in coords.iter_mut() {
                    *coord = from.in_pipeline_order(*coord);
                }
                match way {
                    Direction::Forward => operation.forward_batch(coords, failed),
                    Direction::Inverse => operation.inverse_batch(coords, failed),
                }
                for coord in coords.iter_mut() {
                    *coord = to.in_pipeline_order(*coord);
                }
                if let Some(time) = self.normalized_time(way) {
                    for coord in coords.iter_mut() {
                        coord.t = time;
                    }
                }
            }
            Route::Alternatives(_) => {
                for (coord, failed) in coords.iter_mut().zip(failed) {
                    if failed.is_none() {
                        match self.map(*coord, way) {
                            Ok(out) => *coord = out,
                            Err(error) => *failed = Some(error),
                        }
                    }
                }
            }
        }
    }
    // verus-mirror:end iso_map_batch

    /// The GPU program of a single operation with the axis swap of each side, as
    /// [`Self::map_batch`] applies them. `false` for a transform that picks its operation per
    /// point, and for one with a step the GPU has no kernel for.
    #[cfg(feature = "gpu")]
    pub(crate) fn lower_gpu(&self, way: Direction, program: &mut crate::gpu::GpuProgram) -> bool {
        use crate::gpu::{GpuOp, Swap};
        let Route::Single(operation) = &self.route else {
            return false;
        };
        let (from, to) = match way {
            Direction::Forward => (self.source, self.target),
            Direction::Inverse => (self.target, self.source),
        };
        let swap = |side: Side| {
            (side.lead == Lead::LatOrNorthing).then(|| GpuOp::affine(Swap::Yes, 1.0, 1.0))
        };
        if let Some(op) = swap(from) {
            program.push(op);
        }
        if !operation.lower_gpu(way, program) {
            return false;
        }
        if let Some(op) = swap(to) {
            program.push(op);
        }
        true
    }

    /// `proj_trans` for one point in `way`, in the pipeline's own axis order. The lines PROJ logs
    /// while it runs are appended to `log` (`Alternatives::forward_logged`), with the error line
    /// of a refused point (`Operation::failure_message`).
    fn run(
        &self,
        coord: Coord,
        way: Direction,
        log: &mut Vec<LogLine>,
    ) -> Result<Coord, PairError> {
        match &self.route {
            Route::Single(operation) => {
                let done = match way {
                    Direction::Forward => operation.forward(coord),
                    Direction::Inverse => operation.inverse(coord),
                };
                if done.is_err() {
                    if let Some(text) = operation.failure_message(coord, way) {
                        log.push(LogLine::error(text));
                    }
                }
                done.map_err(PairError::Step)
            }
            Route::Alternatives(alternatives) => alternatives
                .transform_logged(coord, way, log)
                .map_err(|error| match error {
                    // `pj_warn_about_missing_grid` logs it at error level under `ONLY_BEST=YES`.
                    AlternativeError::MissingGrid(message) => {
                        log.push(LogLine::error(message));
                        PairError::NoOperation
                    }
                    AlternativeError::NoOperation => PairError::Step(TransformError::OutsideDomain),
                    AlternativeError::Network => {
                        PairError::Step(TransformError::NetworkUnavailable)
                    }
                    AlternativeError::Fallback(error) => PairError::Step(error),
                }),
        }
    }

    /// Number of candidates kept for `proj_trans` to choose from, 0 for a single operation.
    /// Whether the source and the target write latitude or northing first.
    pub(crate) fn axis_swaps(&self) -> (bool, bool) {
        (
            self.source.lead == Lead::LatOrNorthing,
            self.target.lead == Lead::LatOrNorthing,
        )
    }

    pub(crate) fn alternative_count(&self) -> usize {
        match &self.route {
            Route::Alternatives(alternatives) => alternatives.len(),
            Route::Single(_) => 0,
        }
    }

    /// Whether the output of `way` writes degrees: the target of a forward transform, the
    /// source of an inverse one.
    pub(crate) fn degree_output(&self, way: Direction) -> bool {
        match way {
            Direction::Forward => self.target.geographic,
            Direction::Inverse => self.source.geographic,
        }
    }

    /// Whether the inverse direction exists, as for a native operation.
    ///
    /// The probe is not a `proj_trans`: the candidate it picks, and the warning state it may
    /// clear, are put back afterwards, so a later point still sees what `proj_trans` left.
    pub(crate) fn has_inverse(&self) -> bool {
        let saved = match &self.route {
            Route::Alternatives(alternatives) => Some(alternatives.save_state()),
            Route::Single(_) => None,
        };
        let mut log = Vec::new();
        let probe = self.run(Coord::xy(0.0, 0.0), Direction::Inverse, &mut log);
        if let (Route::Alternatives(alternatives), Some(saved)) = (&self.route, saved) {
            alternatives.restore_state(saved, &log);
        }
        !matches!(probe, Err(PairError::Step(TransformError::NoInverse)))
    }
}

/// The step failure of a pair. No operation is a point outside every grid.
fn step_error(error: PairError) -> TransformError {
    match error {
        PairError::Step(error) => error,
        PairError::NoOperation => TransformError::OutsideGrid,
    }
}

/// Whether `normalizeForVisualization` takes the steps of `operation` one by one. A PROJ-based
/// operation is a single operation in PROJ.
fn is_step_list(operation: &CoordinateOperation) -> bool {
    matches!(operation, CoordinateOperation::Concatenated(list) if !list.is_proj_based())
}

/// The text of a pair that only swaps its two horizontal axes.
const LONE_SWAP: [&str; 2] = ["proj=axisswap", "order=2,1"];

/// The text of a pair that changes nothing.
const LONE_NOOP: &str = "proj=noop";

/// The PROJ string `proj_normalize_for_visualization` leaves in `proj_pj_info`.
///
/// A side whose first axis is latitude or northing contributes
/// `step proj=axisswap order=2,1` at that end of the authority pipeline. The
/// normalized object drops those steps. Measured on PROJ 9.8.1: `EPSG:4326` to
/// `EPSG:3857` loses the leading swap and keeps the unit conversion and `webmerc`. A pair that
/// only swaps the axes (`EPSG:4326` to `OGC:CRS84`) has nothing left: `proj=noop`.
fn visualization_definition(definition: &str, source: Side, target: Side) -> String {
    let mut tokens = bare_tokens(definition);
    if tokens == LONE_SWAP && source.lead != target.lead {
        return LONE_NOOP.to_owned();
    }
    if source.lead == Lead::LatOrNorthing {
        tokens = drop_leading_swap(tokens);
    }
    if target.lead == Lead::LatOrNorthing {
        tokens = drop_trailing_swap(tokens);
    }
    tokens.join(" ")
}

/// The axis order a pair's pipeline text is written in.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum AxisOrder {
    /// The order of the object this crate builds: the swap of a lat-first side is not in the text.
    Normalized,
    /// The order `proj_create_crs_to_crs` gives: the swap of a lat-first side is in the text.
    Authority,
}

/// The swaps `proj_create_crs_to_crs` puts at the ends of a pipeline: `axisswap order=2,1` first
/// when the source writes latitude first, last when the target does. A text that is not a
/// pipeline has none, but for `proj=noop` between two sides of different orders.
fn with_authority_swaps(visualized: &str, source: Side, target: Side) -> String {
    if visualized == LONE_NOOP && source.lead != target.lead {
        return LONE_SWAP.join(" ");
    }
    let tokens = bare_tokens(visualized);
    if tokens.first().map(String::as_str) != Some("proj=pipeline") {
        return visualized.to_owned();
    }
    let swap = ["step", "proj=axisswap", "order=2,1"];
    let mut out = vec!["proj=pipeline".to_owned()];
    if source.lead == Lead::LatOrNorthing {
        out.extend(swap.map(str::to_owned));
    }
    out.extend(tokens.into_iter().skip(1));
    if target.lead == Lead::LatOrNorthing {
        out.extend(swap.map(str::to_owned));
    }
    out.join(" ")
}

/// `definition` between the steps that turn the third axis of a side that points down.
fn with_height_axes(definition: String, source: Side, target: Side) -> String {
    if (source.height, target.height) == (HeightAxis::Up, HeightAxis::Up) {
        return definition;
    }
    let turned = |side: Side| match side.height {
        HeightAxis::Up => "",
        HeightAxis::Down => " step proj=axisswap order=1,2,-3",
    };
    let steps = match definition.strip_prefix("proj=pipeline ") {
        Some(steps) => steps.to_owned(),
        None => format!("step {definition}"),
    };
    format!("proj=pipeline{} {steps}{}", turned(source), turned(target))
}

fn bare_tokens(definition: &str) -> Vec<String> {
    definition
        .split_whitespace()
        .map(|token| token.strip_prefix('+').unwrap_or(token).to_owned())
        .collect()
}

fn drop_leading_swap(mut tokens: Vec<String>) -> Vec<String> {
    if tokens.len() >= 4
        && tokens[0] == "proj=pipeline"
        && tokens[1] == "step"
        && tokens[2] == "proj=axisswap"
        && tokens[3] == "order=2,1"
    {
        let rest = tokens.split_off(4);
        if rest.first().map(String::as_str) == Some("step") {
            let mut out = vec!["proj=pipeline".to_owned()];
            out.extend(rest);
            return out;
        }
        return rest;
    }
    tokens
}

fn drop_trailing_swap(mut tokens: Vec<String>) -> Vec<String> {
    let len = tokens.len();
    if len >= 3
        && tokens[len - 3] == "step"
        && tokens[len - 2] == "proj=axisswap"
        && tokens[len - 1] == "order=2,1"
    {
        tokens.truncate(len - 3);
    }
    tokens
}
