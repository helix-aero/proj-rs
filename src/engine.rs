#![allow(
    clippy::pedantic,
    reason = "parameter rules and formulae follow PROJ's proj_create and fwd.cpp"
)]

//! PROJ strings, the shared frame (`lam0`, false offsets, metres) and the
//! operation a pipeline step calls.
//!
//! A classic projection kernel returns coordinates in units of the semi-major
//! axis. The frame then applies `a`, the false origin and `to_meter`, which is
//! what `src/fwd.cpp` does for `PJ_IO_UNITS_CLASSIC`.

use crate::angle::adjlon;
use crate::context::Context;
use crate::ellipsoid::PJ_ELLPS;
use crate::fmath;
use crate::proj::{Direction, ForceOver};
use crate::proj_words;

use crate::tmerc_approx::ApproxTmerc;
use crate::{
    Ellipsoid, EllipsoidError, Geographic, Hemisphere, Lcc, Mercator, Projected, ProjectionError,
    Tmerc, UtmZone,
};
use std::f64::consts::{FRAC_PI_2, PI};
use std::fmt;
use std::sync::Mutex;

// The vector path of a `Classic` step over a slice.
#[path = "projections/classic_batch.rs"]
mod classic_batch;

#[path = "projections/datum_ops.rs"]
mod datum_ops;

#[cfg(test)]
#[path = "projections/batch_check.rs"]
pub(crate) mod batch_check;

// `cart` over a slice, four points at a time.
#[path = "projections/cart_batch.rs"]
mod cart_batch;

// The execution plan of a pipeline: affine steps folded into one.
#[path = "projections/plan.rs"]
mod plan;

// The line PROJ logs when `fwd_prepare` refuses a point.
#[path = "projections/failure_log.rs"]
mod failure_log;
pub(crate) use plan::{Affine, StackOp};

// NKG URNs are database coordinate operations, not `+proj` names.
#[path = "projections/nkg.rs"]
mod nkg;

// `+towgs84`, `+nadgrids`, `+geoidgrids`, and `+axis` around a classic step.
#[path = "projections/framed.rs"]
mod framed;
#[path = "projections/legacy.rs"]
mod legacy;

const EPS_LAT: f64 = 1e-12;

/// Whether an [`Operation`] keeps the datum shift its definition implies.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DatumMode {
    /// The shift is part of the operation.
    Shift,
    /// Only the projection: `pj_fwd`, as `proj` runs it.
    Projection,
}

/// Four-dimensional coordinate. Angular axes are radians inside an operation.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Coord {
    /// First axis.
    pub x: f64,
    /// Second axis.
    pub y: f64,
    /// Third axis. Zero when the caller gave only two dimensions.
    pub z: f64,
    /// Time, in years when a test supplies it.
    pub t: f64,
}

impl Coord {
    /// Two-dimensional coordinate, height and time zero.
    #[must_use]
    pub fn xy(x: f64, y: f64) -> Self {
        Self {
            x,
            y,
            z: 0.0,
            t: 0.0,
        }
    }
}

/// The operation string names something this crate does not build.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CreateError {
    /// `+proj` is not a ported operation.
    UnknownProj(String),
    /// A parameter is not accepted by this operation.
    UnknownParameter(String),
    /// A parameter value is outside the domain PROJ rejects at creation.
    IllegalValue(&'static str),
    /// A required parameter is absent.
    MissingArgument(&'static str),
    /// The operation needs a grid, a datum shift, or another deferred piece.
    Unsupported(&'static str),
    /// A pipeline step runs inverted and has no inverse (`pipeline.cpp:539-546`): its name.
    NoInverse(String),
    /// Refused as PROJ refuses it: the error code `pj_init` or the operation's setup leaves on
    /// the context, and the line it logs after the step's name.
    Rejected {
        /// The `PROJ_ERR_*` code.
        code: i32,
        /// The line PROJ logs after the step's name.
        text: String,
    },
    /// No ellipsoid or sphere can be made of the shape parameters (`pj_ell_set`): PROJ logs
    /// `pj_init_ctx: Must specify ellipsoid or sphere`.
    NoShape,
    /// The PROJ string parser refuses the text before any step is built
    /// (`PROJStringSyntaxParser`): PROJ's message alone, `PROJ_ERR_INVALID_OP_WRONG_SYNTAX`.
    Syntax(String),
}

impl CreateError {
    /// A refusal with PROJ's code and text.
    pub(crate) fn rejected(code: i32, text: impl Into<String>) -> Self {
        Self::Rejected {
            code,
            text: text.into(),
        }
    }

    /// Whether a grid or another file of the operation is absent or unreadable.
    pub(crate) fn is_missing_file(&self) -> bool {
        match self {
            Self::Unsupported(what) => *what == "grid",
            Self::Rejected { code, .. } => {
                *code == crate::errno::PROJ_ERR_INVALID_OP_FILE_NOT_FOUND_OR_INVALID
            }
            _ => false,
        }
    }

    /// `PROJ_ERR_INVALID_OP_ILLEGAL_ARG_VALUE` with PROJ's text.
    pub(crate) fn illegal(text: impl Into<String>) -> Self {
        Self::rejected(crate::errno::PROJ_ERR_INVALID_OP_ILLEGAL_ARG_VALUE, text)
    }

    /// `PROJ_ERR_INVALID_OP_MISSING_ARG` with PROJ's text.
    pub(crate) fn missing(text: impl Into<String>) -> Self {
        Self::rejected(crate::errno::PROJ_ERR_INVALID_OP_MISSING_ARG, text)
    }

    /// `PROJ_ERR_INVALID_OP_FILE_NOT_FOUND_OR_INVALID` with PROJ's text.
    pub(crate) fn file(text: impl Into<String>) -> Self {
        Self::rejected(
            crate::errno::PROJ_ERR_INVALID_OP_FILE_NOT_FOUND_OR_INVALID,
            text,
        )
    }
}

impl fmt::Display for CreateError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnknownProj(name) => write!(f, "unknown +proj={name}"),
            Self::UnknownParameter(name) => write!(f, "unknown parameter +{name}"),
            Self::IllegalValue(name) => write!(f, "illegal value for +{name}"),
            Self::MissingArgument(name) => write!(f, "missing +{name}"),
            Self::Unsupported(what) => write!(f, "{what} is not built"),
            Self::NoInverse(name) => {
                write!(f, "Pipeline: Inverse operation for {name} is not available")
            }
            Self::Rejected { text, .. } | Self::Syntax(text) => f.write_str(text),
            Self::NoShape => f.write_str("Must specify ellipsoid or sphere"),
        }
    }
}

impl std::error::Error for CreateError {}

/// A coordinate transform failed.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TransformError {
    /// PROJ would return `HUGE_VAL` and `coord_transfm_outside_projection_domain`.
    OutsideDomain,
    /// PROJ `coord_transfm_outside_grid`: the point is not covered by a shift grid.
    OutsideGrid,
    /// PROJ `PROJ_ERR_COORD_TRANSFM_MISSING_TIME`.
    MissingTime,
    /// This direction is not defined.
    NoInverse,
    /// Latitude or longitude is not usable: PROJ `PROJ_ERR_COORD_TRANSFM_INVALID_COORD`.
    InvalidCoord,
    /// A coordinate was not finite.
    NonFinite,
    /// A shift grid is not on disk and the network did not give it at transform time:
    /// PROJ `PROJ_ERR_OTHER_NETWORK_ERROR`.
    NetworkUnavailable,
}

impl fmt::Display for TransformError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::OutsideDomain => "point is outside the projection domain",
            Self::OutsideGrid => "point is outside the grid",
            Self::MissingTime => "coordinate is missing a time",
            Self::NoInverse => "inverse is not available",
            Self::InvalidCoord => "coordinate is invalid",
            Self::NonFinite => "coordinate is not finite",
            Self::NetworkUnavailable => "a grid could not be downloaded",
        })
    }
}

impl std::error::Error for TransformError {}

impl From<ProjectionError> for TransformError {
    fn from(error: ProjectionError) -> Self {
        match error {
            ProjectionError::OutsideDomain
            | ProjectionError::InvalidLatitude
            | ProjectionError::InvalidParallel
            | ProjectionError::DegenerateCone => Self::OutsideDomain,
            ProjectionError::NonFinite => Self::NonFinite,
            ProjectionError::InvalidScale | ProjectionError::InvalidZone => Self::InvalidCoord,
        }
    }
}

/// Parsed `+key=value` list, kept as PROJ's `paralist`: every token in order, duplicates
/// included. A lookup reads the first visible token of its key and marks it used, as
/// `pj_param_exists` does. A hidden token is listed but never read.
#[derive(Clone, Debug)]
pub(crate) struct Params {
    items: Vec<Item>,
}

#[derive(Debug)]
struct Item {
    key: String,
    value: Option<String>,
    text: String,
    visible: bool,
    /// Atomic, not a `Cell`: a `Params` is kept inside a step, which must be `Sync`.
    used: std::sync::atomic::AtomicBool,
}

impl Clone for Item {
    fn clone(&self) -> Self {
        Self {
            key: self.key.clone(),
            value: self.value.clone(),
            text: self.text.clone(),
            visible: self.visible,
            used: std::sync::atomic::AtomicBool::new(self.is_used()),
        }
    }
}

/// One parameter of an [`Operation`], as `proj -v` lists it (`pj_pr_list`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParamUse {
    /// The parameter without its `+`: `ellps=GRS80`, `break_cs2cs_recursion`.
    pub text: String,
    /// Whether the operation read the parameter. An unread one is listed as not used.
    pub used: bool,
}

impl Item {
    fn new(key: &str, value: Option<String>, text: &str, visible: bool) -> Self {
        Self {
            key: key.to_owned(),
            value,
            text: text.to_owned(),
            visible,
            used: std::sync::atomic::AtomicBool::new(false),
        }
    }

    fn mark_used(&self) {
        self.used.store(true, std::sync::atomic::Ordering::Relaxed);
    }

    fn is_used(&self) -> bool {
        self.used.load(std::sync::atomic::Ordering::Relaxed)
    }
}

impl Params {
    /// Parse a PROJ string. `+` is optional. `#` starts a comment.
    ///
    /// # Errors
    ///
    /// [`CreateError::IllegalValue`] when a token is not `key` or `key=value`.
    pub(crate) fn parse(input: &str) -> Result<Self, CreateError> {
        let input = proj_words::shrink(input);
        let mut items: Vec<Item> = Vec::new();
        let line = input.split('#').next().unwrap_or("");
        for raw in proj_words::split(line) {
            let word = proj_words::unquote(raw.clone());
            let token = word.trim_start_matches('+');
            if token.is_empty() {
                continue;
            }
            let text = raw.trim_start_matches('+');
            if let Some((key, value)) = token.split_once('=') {
                if key.is_empty() {
                    return Err(CreateError::IllegalValue("parameter"));
                }
                items.push(Item::new(key, Some(value.to_owned()), text, true));
            } else {
                items.push(Item::new(token, None, text, true));
            }
        }
        Ok(Self { items })
    }

    /// The first visible token of `key`, marked as read.
    fn read(&self, key: &str) -> Option<&Item> {
        let item = self.lookup(key)?;
        item.mark_used();
        Some(item)
    }

    /// The first visible token of `key`, without marking it.
    fn lookup(&self, key: &str) -> Option<&Item> {
        self.items
            .iter()
            .find(|item| item.visible && item.key == key)
    }

    /// Whether `key` is visible, without marking it: a check the code makes for itself, not a
    /// read of the parameter.
    fn contains(&self, key: &str) -> bool {
        self.lookup(key).is_some()
    }

    fn first_visible(&self) -> impl Iterator<Item = &Item> {
        self.items.iter().enumerate().filter_map(|(index, item)| {
            let shadowed = self.items[..index]
                .iter()
                .any(|earlier| earlier.visible && earlier.key == item.key);
            (item.visible && !shadowed).then_some(item)
        })
    }

    /// Mark as read each token whose text is one of `texts`, as `ob_tran` takes the reads of the
    /// object it rotates (ob_tran.cpp:210-222).
    pub(crate) fn mark_read_texts<'a>(&self, texts: impl IntoIterator<Item = &'a str>) {
        let texts: Vec<&str> = texts.into_iter().collect();
        for item in &self.items {
            if texts.contains(&item.text.as_str()) {
                item.mark_used();
            }
        }
    }

    /// Keys in first-seen order.
    pub(crate) fn entries(&self) -> impl Iterator<Item = (&str, Option<&str>)> {
        self.first_visible()
            .map(|item| (item.key.as_str(), item.value.as_deref()))
    }

    fn pairs(&self) -> Vec<(String, Option<String>)> {
        self.first_visible()
            .map(|item| (item.key.clone(), item.value.clone()))
            .collect()
    }

    /// Append a token to the list, at the end, as PROJ's expansions do. A hidden token is
    /// listed but not read. Returns its position.
    // verus-mirror:start engine_params_append
    fn append(&mut self, text: &str, visible: bool) -> usize {
        let (key, value) = match text.split_once('=') {
            Some((key, value)) => (key, Some(value.to_owned())),
            None => (text, None),
        };
        self.items.push(Item::new(key, value, text, visible));
        self.items.len() - 1
    }
    // verus-mirror:end engine_params_append

    /// Drop every token of `key`: the `init` that an expansion replaces.
    fn remove(&mut self, key: &str) {
        self.items.retain(|item| item.key != key);
    }

    /// Keep every token of `key` in the list, but out of the lookups: a projection reads no datum
    /// shift, and PROJ's `pj_datum_set` has already read it.
    fn hide(&mut self, key: &str) {
        for item in &mut self.items {
            if item.key == key {
                item.visible = false;
            }
        }
    }

    /// The reads of `pj_datum_set` and `pj_init`, which happen with or without a datum name: the
    /// first `nadgrids`, else the first `towgs84`, and the first `geoidgrids`.
    fn read_datum_keys(&self) {
        let first = |key: &str| self.items.iter().find(|item| item.key == key);
        if let Some(item) = first("nadgrids").or_else(|| first("towgs84")) {
            item.mark_used();
        }
        if let Some(item) = first("geoidgrids") {
            item.mark_used();
        }
    }

    fn listing(&self) -> Vec<ParamUse> {
        self.items
            .iter()
            .map(|item| ParamUse {
                text: item.text.clone(),
                used: item.is_used(),
            })
            .collect()
    }

    /// The key is present, with or without a value. A lookup, so it marks the token as read.
    #[must_use]
    pub(crate) fn flag(&self, key: &str) -> bool {
        self.read(key).is_some()
    }

    /// A boolean key, PROJ's `pj_param` type `b`: true for `+key`, `+key=T` and `+key=t`, false when it
    /// is absent and for any other value.
    #[must_use]
    pub(crate) fn is_on(&self, key: &str) -> bool {
        self.switch(key).unwrap_or(false)
    }

    /// [`Self::is_on`] where PROJ refuses the operation when the value is neither `T` nor `F`: its
    /// `errno` is still set at the end of the creation.
    ///
    /// # Errors
    ///
    /// [`CreateError::Rejected`] with `PROJ_ERR_INVALID_OP_ILLEGAL_ARG_VALUE`.
    pub(crate) fn switch(&self, key: &str) -> Result<bool, CreateError> {
        let Some(item) = self.read(key) else {
            return Ok(false);
        };
        match item.value.as_deref().unwrap_or("").as_bytes().first() {
            None | Some(b'T' | b't') => Ok(true),
            Some(b'F' | b'f') => Ok(false),
            Some(_) => Err(CreateError::rejected(
                crate::errno::PROJ_ERR_INVALID_OP_ILLEGAL_ARG_VALUE,
                "",
            )),
        }
    }

    /// Raw text after `=`, empty for a key without a value (`pj_param` type `s`).
    #[must_use]
    pub(crate) fn text(&self, key: &str) -> Option<&str> {
        self.read(key)
            .map(|item| item.value.as_deref().unwrap_or(""))
    }

    /// Numeric parameter. A key without a value is 0 (`pj_atof`).
    ///
    /// # Errors
    ///
    /// [`CreateError::IllegalValue`] when the text is not a number. PROJ reads the number the text
    /// begins with, or 0: `1_000` is 1 there.
    pub(crate) fn number(&self, key: &str) -> Result<Option<f64>, CreateError> {
        let Some(text) = self.text(key) else {
            return Ok(None);
        };
        if text.is_empty() {
            return Ok(Some(0.0));
        }
        proj_number(text)
            .filter(|value| value.is_finite() && !text.contains('_'))
            .map(Some)
            .ok_or(CreateError::IllegalValue(leak_key(key)))
    }

    /// Angle parameter, decimal degrees or DMS, returned in radians.
    ///
    /// # Errors
    ///
    /// [`CreateError::IllegalValue`] when the text is not an angle.
    pub(crate) fn radians(&self, key: &str) -> Result<Option<f64>, CreateError> {
        let Some(text) = self.text(key) else {
            return Ok(None);
        };
        let text = text.trim();
        if text.is_empty() {
            return Ok(Some(0.0));
        }
        let (value, end) = crate::dms::dmstor_with_end(text.as_bytes());
        // PROJ ignores what follows the angle. Here only these marks of minutes may.
        let rest = text.as_bytes().get(end..).unwrap_or_default();
        if matches!(rest, b"" | b"m" | b"M" | b"mn" | b"r") && value.is_finite() {
            Ok(Some(value))
        } else {
            Err(CreateError::IllegalValue(leak_key(key)))
        }
    }

    /// Integer parameter.
    ///
    /// # Errors
    ///
    /// [`CreateError::IllegalValue`] when the text is not an integer.
    pub(crate) fn integer(&self, key: &str) -> Result<Option<i32>, CreateError> {
        let Some(text) = self.text(key) else {
            return Ok(None);
        };
        // `pj_param` type `i` takes digits only: a sign is refused too.
        if !text.bytes().all(|byte| byte.is_ascii_digit()) {
            return Err(CreateError::IllegalValue(leak_key(key)));
        }
        let Some(value) = self.number(key)? else {
            return Err(CreateError::IllegalValue(leak_key(key)));
        };
        if value.fract() != 0.0 || value < f64::from(i32::MIN) || value > f64::from(i32::MAX) {
            return Err(CreateError::IllegalValue(leak_key(key)));
        }
        #[expect(
            clippy::cast_possible_truncation,
            clippy::as_conversions,
            reason = "the range was checked against i32"
        )]
        Ok(Some(value as i32))
    }

    fn keys(&self) -> impl Iterator<Item = &str> {
        self.first_visible().map(|item| item.key.as_str())
    }
}

fn leak_key(key: &str) -> &'static str {
    match key {
        "lat_0" => "lat_0",
        "lat_1" => "lat_1",
        "lat_2" => "lat_2",
        "lon_0" => "lon_0",
        "k" | "k_0" => "k_0",
        "x_0" => "x_0",
        "y_0" => "y_0",
        "a" | "R" => "a",
        "b" => "b",
        "rf" => "rf",
        "f" => "f",
        "es" => "es",
        "e" => "e",
        "ellps" => "ellps",
        "zone" => "zone",
        "pm" => "pm",
        "units" => "units",
        "to_meter" => "to_meter",
        _ => "parameter",
    }
}

/// Ellipsoid plus the offsets applied around every classic kernel.
#[derive(Clone, Debug)]
pub(crate) struct Frame {
    /// Ellipsoid used by the kernel and by angular tolerances.
    pub earth: Ellipsoid,
    /// `e²` that `pj_factors` reads (`P->es`): 0 when the setup forces a sphere.
    pub factor_es: f64,
    /// `1 - e²` that `pj_factors` reads (`P->one_es`). A setup that changes `P->es` alone, as
    /// `alsk` and `gs50` do, leaves it at the value of the input ellipsoid.
    pub factor_one_es: f64,
    /// Central meridian, radians.
    pub lam0: f64,
    /// Latitude of origin, radians.
    pub phi0: f64,
    /// False easting, metres, added before the unit conversion.
    pub x0: f64,
    /// False northing, metres.
    pub y0: f64,
    /// False height.
    pub z0: f64,
    /// Scale factor at the origin.
    pub k0: f64,
    /// Metres per horizontal unit.
    pub to_meter: f64,
    /// Inverse of [`Self::to_meter`].
    pub fr_meter: f64,
    /// Metres per vertical unit.
    pub vto_meter: f64,
    /// Inverse of [`Self::vto_meter`].
    pub vfr_meter: f64,
    /// Keep longitudes outside ]−π, π].
    pub over: bool,
    /// Input latitude is geocentric.
    pub geoc: bool,
    /// Prime meridian, radians east of Greenwich.
    pub from_greenwich: f64,
    /// Longitude wrap centre, radians. `None` keeps the principal range.
    pub lon_wrap: Option<f64>,
    pub prepare: Prepare,
}

/// `skip_fwd_prepare` and `skip_inv_prepare`: `unitconvert` sets them, and `skip_prep_fin`
/// (`create.cpp`) on each step that emulates `cs2cs` around another one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Prepare {
    Run,
    Skip,
}

impl Frame {
    fn from_params(params: &Params) -> Result<Self, CreateError> {
        if let Some(axis) = params.text("axis") {
            if axis.len() != 3 || !axis.bytes().all(|letter| b"ewnsud".contains(&letter)) {
                return Err(CreateError::illegal("Invalid value for axis"));
            }
        }
        let earth = earth_from_params(params)?;
        let lam0 = params.radians("lon_0")?.unwrap_or(0.0);
        let phi0 = params.radians("lat_0")?.unwrap_or(0.0);
        if phi0.abs() > FRAC_PI_2 {
            return Err(CreateError::IllegalValue("lat_0"));
        }
        let k0 = if params.flag("k_0") {
            params.number("k_0")?.unwrap_or(1.0)
        } else if params.flag("k") {
            params.number("k")?.unwrap_or(1.0)
        } else {
            1.0
        };
        if k0 <= 0.0 {
            return Err(CreateError::IllegalValue("k_0"));
        }
        let to_meter = linear_unit(params, "units", "to_meter")?;
        let (vto_meter, vfr_meter) = if params.flag("vunits") || params.flag("vto_meter") {
            let v = linear_unit(params, "vunits", "vto_meter")?;
            (v, 1.0 / v)
        } else {
            (to_meter, 1.0 / to_meter)
        };
        let from_greenwich = prime_meridian(params)?;
        let earth = spherify(params, earth)?;
        let factor_es =
            if crate::projections::forces_sphere_factors(params.text("proj").unwrap_or("")) {
                0.0
            } else {
                earth.es()
            };
        let lon_wrap = if params.flag("lon_wrap") {
            let center = params.radians("lon_wrap")?.unwrap_or(0.0);
            // init.cpp: `!(fabs(center) < 10 * 2 * pi)`, which is also false for NaN.
            if !(center.abs() < 20.0 * PI) {
                return Err(CreateError::illegal("Invalid value for lon_wrap"));
            }
            Some(center)
        } else {
            None
        };
        Ok(Self {
            earth,
            factor_es,
            factor_one_es: earth.one_es(),
            lam0,
            phi0,
            x0: params.number("x_0")?.unwrap_or(0.0),
            y0: params.number("y_0")?.unwrap_or(0.0),
            z0: params.number("z_0")?.unwrap_or(0.0),
            k0,
            to_meter,
            fr_meter: 1.0 / to_meter,
            vto_meter,
            vfr_meter,
            over: params.is_on("over"),
            // `pj_geocentric_latitude` looks at `P->es`, which some setups set to 0.
            geoc: params.is_on("geoc") && factor_es != 0.0,
            from_greenwich,
            lon_wrap,
            prepare: Prepare::Run,
        })
    }
}

/// The operations that need no ellipsoid (`need_ellps` of `proj_internal.h`).
const WITHOUT_ELLIPSOID: &[&str] = &[
    "affine",
    "axisswap",
    "geocent",
    "geogoffset",
    "gridshift",
    "helmert",
    "hgridshift",
    "molobadekas",
    "noop",
    "pipeline",
    "pop",
    "push",
    "set",
    "unitconvert",
    "vgridshift",
    "xyzgridshift",
];

/// The ellipsoid of `pj_init`: that of `pj_ellipsoid`, or the WGS84 one for an operation that needs
/// none and has no size.
fn earth_from_params(params: &Params) -> Result<Ellipsoid, CreateError> {
    let earth = given_ellipsoid(params);
    let name = params.text("proj").unwrap_or("");
    if earth.is_err() && WITHOUT_ELLIPSOID.contains(&name) && !has_size(params) {
        let f = 1.0 / 298.257_223_563;
        return Ellipsoid::try_from_a_es(6_378_137.0, f * (2.0 - f)).map_err(ell_err);
    }
    earth
}

/// Whether `pj_ellipsoid` leaves a size (`P->a != 0`), even when an error follows it.
fn has_size(params: &Params) -> bool {
    let given = |key: &str| matches!(params.number(key), Ok(Some(size)) if size != 0.0);
    if params.flag("R") {
        return given("R");
    }
    let named = params
        .text("ellps")
        .is_some_and(|name| named_ellipsoid(name).is_ok());
    named || given("a")
}

/// `pj_ellipsoid`.
fn given_ellipsoid(params: &Params) -> Result<Ellipsoid, CreateError> {
    // `R` overrules everything, `ellps` included.
    if params.flag("R") {
        let radius = params.number("R")?.unwrap_or(0.0);
        return Ellipsoid::try_from_a_es(radius, 0.0).map_err(ell_err);
    }
    let named = if let Some(name) = params.text("ellps") {
        named_ellipsoid(name)?
    } else if !DEFAULTS_INHIBITED.iter().any(|key| params.flag(key)) {
        Ellipsoid::grs80()
    } else if params.flag("a") {
        // A sphere, to which `a` gives a size.
        Ellipsoid::try_from_a_es(1.0, 0.0).map_err(ell_err)?
    } else {
        return Err(CreateError::NoShape);
    };
    let a = params.number("a")?.unwrap_or(named.a());
    if a.is_nan() || a <= 0.0 {
        return Err(CreateError::NoShape);
    }
    let es = shape_es(params, named.es(), a)?;
    Ellipsoid::try_from_a_es(a, es).map_err(ell_err)
}

fn shape_in_range(value: f64) -> bool {
    #[expect(
        clippy::manual_range_contains,
        reason = "zero is a valid sphere flattening and must be included"
    )]
    {
        value >= 0.0 && value < 1.0
    }
}

fn shape_es(params: &Params, previous_es: f64, previous_a: f64) -> Result<f64, CreateError> {
    if let Some(rf) = params.number("rf")? {
        if rf <= 1.0 {
            return Err(CreateError::NoShape);
        }
        let f = 1.0 / rf;
        return Ok(f * (2.0 - f));
    }
    if let Some(f) = params.number("f")? {
        if !shape_in_range(f) {
            return Err(CreateError::NoShape);
        }
        return Ok(f * (2.0 - f));
    }
    if let Some(es) = params.number("es")? {
        if !shape_in_range(es) {
            return Err(CreateError::NoShape);
        }
        return Ok(es);
    }
    if let Some(e) = params.number("e")? {
        if !shape_in_range(e) {
            return Err(CreateError::NoShape);
        }
        return Ok(e * e);
    }
    let previous = previous_a;
    if let Some(b) = params.number("b")? {
        let a = params.number("a")?.unwrap_or(previous);
        if b <= 0.0 || a <= 0.0 {
            return Err(CreateError::NoShape);
        }
        if b == a {
            return Ok(0.0);
        }
        let f = (a - b) / a;
        return Ok(f * (2.0 - f));
    }
    Ok(previous_es)
}

fn ell_err(error: EllipsoidError) -> CreateError {
    match error {
        EllipsoidError::NonFiniteParameter
        | EllipsoidError::NonPositiveSemiMajorAxis
        | EllipsoidError::InvalidFlattening => CreateError::NoShape,
    }
}

fn spherify(params: &Params, earth: Ellipsoid) -> Result<Ellipsoid, CreateError> {
    let es = earth.es();
    let a = earth.a();
    let b = earth.b();
    let radius = if params.flag("R_A") {
        a * (1.0 - es * (1.0 / 6.0 + es * (17.0 / 360.0 + es * 67.0 / 3024.0)))
    } else if params.flag("R_V") {
        a * (1.0 - es * (1.0 / 6.0 + es * (5.0 / 72.0 + es * 55.0 / 1296.0)))
    } else if params.flag("R_a") {
        (a + b) / 2.0
    } else if params.flag("R_g") {
        (a * b).sqrt()
    } else if params.flag("R_h") {
        2.0 * a * b / (a + b)
    } else if params.flag("R_lat_a") || params.flag("R_lat_g") {
        // `ellps_spherification` walks R_A, R_V, R_a, R_g, R_h, R_lat_a,
        // R_lat_g, R_C and keeps the first hit. R_lat_a wins over R_lat_g.
        let (key, kind) = if params.flag("R_lat_a") {
            ("R_lat_a", LatitudeMean::Arithmetic)
        } else {
            ("R_lat_g", LatitudeMean::Geometric)
        };
        latitude_radius(params, a, es, key, kind)?
    } else if params.flag("R_C") {
        // The geometric mean of the two radii of curvature at `lat_0`.
        let sine = params.radians("lat_0")?.unwrap_or(0.0).sin();
        a * (1.0 - es).sqrt() / (1.0 - es * sine * sine)
    } else {
        return Ok(earth);
    };
    Ellipsoid::try_from_a_es(radius, 0.0).map_err(ell_err)
}

/// Which mean of the meridional and prime-vertical radii `R_lat_*` asks for.
enum LatitudeMean {
    Arithmetic,
    Geometric,
}

/// Sphere radius at one latitude. PROJ `ellps_spherification` cases 5 and 6.
fn latitude_radius(
    params: &Params,
    a: f64,
    es: f64,
    key: &'static str,
    kind: LatitudeMean,
) -> Result<f64, CreateError> {
    let phi = match params.radians(key) {
        Ok(Some(phi)) => phi,
        // A bare flag has no `=`. PROJ then runs dmstor on the key text, which
        // returns 0.
        Ok(None) => 0.0,
        Err(_) => return Err(CreateError::IllegalValue(key)),
    };
    // Same test as `fabs(t) > M_HALFPI`. NaN fails it in C++ and falls through;
    // a non-finite radius is rejected below.
    if phi.abs() > FRAC_PI_2 {
        return Err(CreateError::IllegalValue(key));
    }
    let sinphi = phi.sin();
    let t = 1.0 - es * sinphi * sinphi;
    if t == 0.0 {
        return Err(CreateError::IllegalValue(key));
    }
    let radius = match kind {
        // (M + N) / 2, with M the meridional radius and N the prime vertical.
        LatitudeMean::Arithmetic => a * (1.0 - es + t) / (2.0 * t * t.sqrt()),
        // sqrt(M * N).
        LatitudeMean::Geometric => a * (1.0 - es).sqrt() / t,
    };
    if !radius.is_finite() || radius <= 0.0 {
        return Err(CreateError::IllegalValue(key));
    }
    Ok(radius)
}

enum DatumShift {
    Towgs84(&'static str),
    Nadgrids(&'static str),
}

fn datum_record(name: &str) -> Option<(&'static str, DatumShift)> {
    Some(match name {
        "WGS84" => ("WGS84", DatumShift::Towgs84("0,0,0")),
        "NAD83" => ("GRS80", DatumShift::Towgs84("0,0,0")),
        "GGRS87" => ("GRS80", DatumShift::Towgs84("-199.87,74.79,246.62")),
        "NAD27" => (
            "clrk66",
            DatumShift::Nadgrids("@conus,@alaska,@ntv2_0.gsb,@ntv1_can.dat"),
        ),
        "potsdam" => ("bessel", DatumShift::Nadgrids("@BETA2007.gsb")),
        "carthage" => ("clrk80ign", DatumShift::Towgs84("-263.0,6.0,431.0")),
        "hermannskogel" => (
            "bessel",
            DatumShift::Towgs84("577.326,90.129,463.919,5.137,1.474,5.297,2.4232"),
        ),
        "ire65" => (
            "mod_airy",
            DatumShift::Towgs84("482.530,-130.596,564.557,-1.042,-0.214,-0.631,8.15"),
        ),
        "nzgd49" => (
            "intl",
            DatumShift::Towgs84("59.47,-5.04,187.44,0.47,-0.1,1.024,-4.5993"),
        ),
        "OSGB36" => (
            "airy",
            DatumShift::Towgs84("446.448,-125.157,542.060,0.1502,0.2470,0.8421,-20.4894"),
        ),
        _ => return None,
    })
}

fn prepare_params(params: &mut Params) -> Result<(), CreateError> {
    expand_init(params)?;
    expand_datum(params)?;
    Ok(())
}

/// `init.cpp` appends the expansion of `+init=` to the list. A token the list already has
/// stays listed, but hidden: the first one is the one that is read.
fn expand_init(params: &mut Params) -> Result<(), CreateError> {
    let Some(spec) = params.text("init").map(str::to_owned) else {
        return Ok(());
    };
    let definition = crate::crs::init_definition(&spec)?;
    let extra = Params::parse(&definition)?;
    for item in extra.items {
        let visible = !params.contains(&item.key);
        params.items.push(Item {
            visible,
            used: std::sync::atomic::AtomicBool::new(false),
            ..item
        });
    }
    params.remove("init");
    Ok(())
}

/// `pj_datum_set` appends the ellipsoid and the shift of `+datum=`, then reads the shift keys.
/// The appended tokens are visible only where the list has no earlier one of their key.
fn expand_datum(params: &mut Params) -> Result<(), CreateError> {
    if let Some(name) = params.text("datum").map(str::to_owned) {
        let Some((ellps, shift)) = datum_record(&name) else {
            return Err(CreateError::IllegalValue("datum"));
        };
        let visible = !params.contains("ellps");
        params.append(&format!("ellps={ellps}"), visible);
        match shift {
            DatumShift::Towgs84(text) => {
                let visible = !params.contains("towgs84");
                params.append(&format!("towgs84={text}"), visible);
            }
            DatumShift::Nadgrids(text) => {
                let visible = !params.contains("nadgrids");
                params.append(&format!("nadgrids={text}"), visible);
            }
        }
    }
    params.read_datum_keys();
    Ok(())
}

/// The keys that keep `ellps=GRS80` from being the default.
const DEFAULTS_INHIBITED: &[&str] = &["no_defs", "datum", "ellps", "a", "b", "rf", "f", "e", "es"];

/// `append_default_ellipsoid_to_paralist`: without `no_defs`, a datum, an ellipsoid or a shape,
/// `ellps=GRS80` is appended, listed but not visible. `pj_ellipsoid` reads it, unless `R` is
/// there to overrule it.
// verus-mirror:start engine_default_ellipsoid
fn append_default_ellipsoid(params: &mut Params) {
    if DEFAULTS_INHIBITED.iter().any(|key| params.flag(key)) {
        return;
    }
    let index = params.append("ellps=GRS80", false);
    if !params.contains("R") {
        params.items[index].mark_used();
    }
}
// verus-mirror:end engine_default_ellipsoid

fn named_ellipsoid(name: &str) -> Result<Ellipsoid, CreateError> {
    let Some((_, _, first, second, rf)) = PJ_ELLPS.iter().find(|(id, ..)| *id == name) else {
        return Err(CreateError::NoShape);
    };
    let built = if *rf {
        let f = 1.0 / second;
        Ellipsoid::try_from_a_es(*first, f * (2.0 - f))
    } else if *first == *second {
        Ellipsoid::try_from_a_es(*first, 0.0)
    } else {
        let f = (first - second) / first;
        Ellipsoid::try_from_a_es(*first, f * (2.0 - f))
    };
    built.map_err(ell_err)
}

fn linear_unit(params: &Params, units_key: &str, meter_key: &str) -> Result<f64, CreateError> {
    const UNITS: &[(&str, f64)] = &[
        ("km", 1000.0),
        ("m", 1.0),
        ("dm", 0.1),
        ("cm", 0.01),
        ("mm", 0.001),
        ("kmi", 1852.0),
        ("in", 0.0254),
        ("ft", 0.3048),
        ("yd", 0.9144),
        ("mi", 1609.344),
        ("fath", 1.8288),
        ("ch", 20.1168),
        ("link", 0.201_168),
        ("us-in", 100.0 / 3937.0),
        ("us-ft", 1200.0 / 3937.0),
        ("us-yd", 3600.0 / 3937.0),
        ("us-ch", 79200.0 / 3937.0),
        ("us-mi", 6_336_000.0 / 3937.0),
        ("ind-yd", 0.914_395_23),
        ("ind-ft", 0.304_798_41),
        ("ind-ch", 20.116_695_06),
    ];
    let text = if let Some(name) = params.text(units_key) {
        UNITS
            .iter()
            .find(|(id, _)| *id == name)
            .map(|(_, factor)| *factor)
            .ok_or_else(|| CreateError::illegal(format!("Invalid value for {units_key}")))?
    } else if let Some(raw) = params.text(meter_key) {
        meter_ratio(raw, meter_key)?
    } else {
        1.0
    };
    if !(text > 0.0) {
        return Err(CreateError::illegal(format!(
            "Invalid value for {meter_key}"
        )));
    }
    Ok(text)
}

/// `to_meter` or `vto_meter` as `pj_init` reads it (init.cpp:694-711): `pj_strtod`, then a
/// denominator after `/`, which must not be 0. A text that is not a number reads as 0.
fn meter_ratio(text: &str, key: &str) -> Result<f64, CreateError> {
    let (num, den) = text.split_once('/').unwrap_or((text, ""));
    let value = proj_number(num).unwrap_or(0.0);
    if text.contains('/') {
        let denom = proj_number(den).unwrap_or(0.0);
        if denom == 0.0 {
            return Err(CreateError::illegal(format!(
                "Invalid value for {key} donominator"
            )));
        }
        return Ok(value / denom);
    }
    Ok(value)
}

fn prime_meridian(params: &Params) -> Result<f64, CreateError> {
    let Some(name) = params.text("pm") else {
        return Ok(0.0);
    };
    const MERIDIANS: &[(&str, &str)] = &[
        ("greenwich", "0dE"),
        ("lisbon", "9d07'54.862\"W"),
        ("paris", "2d20'14.025\"E"),
        ("bogota", "74d04'51.3\"W"),
        ("madrid", "3d41'16.58\"W"),
        ("rome", "12d27'8.4\"E"),
        ("bern", "7d26'22.5\"E"),
        ("jakarta", "106d48'27.79\"E"),
        ("ferro", "17d40'W"),
        ("brussels", "4d22'4.71\"E"),
        ("stockholm", "18d3'29.8\"E"),
        ("athens", "23d42'58.815\"E"),
        ("oslo", "10d43'22.5\"E"),
        ("copenhagen", "12d34'40.35\"E"),
    ];
    match MERIDIANS.iter().find(|(id, _)| *id == name) {
        Some((_, text)) => parse_dms_degrees(text).map(f64::to_radians),
        None if name.is_empty() => None,
        None => params.radians("pm").ok().flatten(),
    }
    .ok_or_else(|| CreateError::illegal("Invalid value for pm"))
}

/// What a step reads or writes. Pipelines refuse to join different kinds.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum IoKind {
    /// Radians. `gie` converts degrees on this side.
    Angular,
    /// Degrees. `gie` leaves the numbers alone. Not the same as [`Self::Angular`].
    Degrees,
    Projected,
    Cartesian,
    /// Same unit as the neighbouring step. Axis swap uses this.
    Any,
}

/// Four independent coordinate stacks owned by one pipeline.
///
/// PROJ keeps these on the pipeline object (`pipeline.cpp`, `stack[4]`). A
/// push or pop with no pipeline parent does not see this and leaves the
/// coordinate unchanged.
#[derive(Debug)]
pub(crate) struct PipelineStack {
    axes: [Vec<f64>; 4],
}

impl PipelineStack {
    fn new() -> Self {
        Self {
            axes: [Vec::new(), Vec::new(), Vec::new(), Vec::new()],
        }
    }

    /// Save one axis. `axis` is 0..4.
    pub(crate) fn push_axis(&mut self, axis: usize, value: f64) {
        self.axes[axis].push(value);
    }

    /// Pop one axis. An empty axis returns [`None`] and the coordinate stays.
    pub(crate) fn pop_axis(&mut self, axis: usize) -> Option<f64> {
        self.axes[axis].pop()
    }
}

/// One forward or inverse step.
pub(crate) trait Step: Send + Sync {
    /// Forward transform. Angular axes are radians.
    ///
    /// # Errors
    ///
    /// [`TransformError`] when the point is outside the domain.
    fn forward(&self, coord: Coord) -> Result<Coord, TransformError>;

    /// Inverse transform.
    ///
    /// # Errors
    ///
    /// [`TransformError`] when the point is outside the domain or the inverse
    /// does not exist.
    fn inverse(&self, coord: Coord) -> Result<Coord, TransformError>;

    /// Forward input is longitude / latitude.
    fn angular_input_forward(&self) -> bool {
        self.input_kind() == IoKind::Angular
    }

    /// Forward output is longitude / latitude.
    fn angular_output_forward(&self) -> bool {
        self.output_kind() == IoKind::Angular
    }

    /// Forward input is degrees. `gie` does not convert this side.
    fn degree_input_forward(&self) -> bool {
        self.input_kind() == IoKind::Degrees
    }

    /// Forward output is degrees. `gie` converts this side before a geodesic distance.
    fn degree_output_forward(&self) -> bool {
        self.output_kind() == IoKind::Degrees
    }

    /// For a pipeline, the line PROJ logs when it refuses `coord` ([`Operation::failure_message`]),
    /// inside `Some`. `None` for any other step.
    fn pipeline_failure(&self, _coord: Coord, _inverse_chain: bool) -> Option<Option<String>> {
        None
    }

    /// Unit of the forward input.
    fn input_kind(&self) -> IoKind;

    /// Unit of the forward output.
    fn output_kind(&self) -> IoKind;

    /// Semi-major axis and `e²` used when an angular error is turned into metres.
    fn distance_ellipsoid(&self) -> (f64, f64);

    /// Metres in one unit of the forward output: `to_meter` of the frame, 0.3048 for
    /// `+units=ft`. `pj_deriv` differentiates the raw projection, which is in metres, so the
    /// factors of [`Operation::factors`] scale the output by this before they divide by `a`.
    fn output_to_metre(&self) -> f64 {
        1.0
    }

    /// The frame and the unit-ellipsoid forward of a projection, the inputs of `pj_factors`.
    /// [`None`] for a step without one: its factors differentiate the output in metres.
    fn unit_projection(&self) -> Option<UnitProjection<'_>> {
        None
    }

    /// `true` when this step computes the third axis from its input, as PROJ's `fwd3d`
    /// and `inv3d` do (`sch`, `cart`). A 2D step passes the height through.
    fn computes_height(&self) -> bool {
        false
    }

    /// `true` when this step reads the pipeline coordinate stack.
    fn needs_pipeline_stack(&self) -> bool {
        false
    }

    /// This step, forward or `inverse`, as a signed scaled permutation of the four axes, when it
    /// is exactly that and nothing else: it never fails, reads no parameter of the point, and
    /// does not wrap or clamp. A pipeline folds runs of such steps into one. [`None`] otherwise.
    fn affine(&self, inverse: bool) -> Option<Affine> {
        let _ = inverse;
        None
    }

    /// This step, forward or `inverse`, as a push or pop of the pipeline stack and nothing else.
    /// A pipeline that keeps a stack runs such a step over a slice at once. [`None`] otherwise.
    fn stack_op(&self, inverse: bool) -> Option<StackOp> {
        let _ = inverse;
        None
    }

    /// This step as GPU operations, appended to `program`. `false` when it has none: a step with
    /// a grid, a datum shift, a projection the GPU does not cover. The caller then drops the
    /// program and the transform runs on the CPU.
    #[cfg(feature = "gpu")]
    fn lower_gpu(&self, way: crate::proj::Direction, program: &mut crate::gpu::GpuProgram) -> bool {
        let _ = (way, program);
        false
    }

    /// Forward while a pipeline holds the coordinate stack.
    ///
    /// # Errors
    ///
    /// [`TransformError`] from [`Self::forward`] when this step ignores the stack.
    fn forward_in_pipeline(
        &self,
        coord: Coord,
        stack: &mut PipelineStack,
    ) -> Result<Coord, TransformError> {
        let _ = stack;
        self.forward(coord)
    }

    /// Inverse while a pipeline holds the coordinate stack.
    ///
    /// # Errors
    ///
    /// [`TransformError`] from [`Self::inverse`] when this step ignores the stack.
    fn inverse_in_pipeline(
        &self,
        coord: Coord,
        stack: &mut PipelineStack,
    ) -> Result<Coord, TransformError> {
        let _ = stack;
        self.inverse(coord)
    }

    /// Forward on a slice, in place. A point whose `failed` slot is empty is transformed; one
    /// the step refuses keeps its input and gets the error in `failed`. A point already failed is
    /// left alone, so a later step never sees it and the error is the first step's, as it is
    /// when the points go through one at a time.
    ///
    /// The default is that loop. A step with a vector path overrides it.
    ///
    /// # Panics
    ///
    /// Panics when the two slices differ in length.
    // verus-mirror:start step_forward_batch
    fn forward_batch(&self, coords: &mut [Coord], failed: &mut [Option<TransformError>]) {
        assert_eq!(coords.len(), failed.len(), "one slot per point");
        for (coord, failed) in coords.iter_mut().zip(failed) {
            if failed.is_none() {
                match self.forward(*coord) {
                    Ok(out) => *coord = out,
                    Err(error) => *failed = Some(error),
                }
            }
        }
    }
    // verus-mirror:end step_forward_batch

    /// Inverse on a slice, in place. Same contract as [`Self::forward_batch`].
    ///
    /// # Panics
    ///
    /// Panics when the two slices differ in length.
    // verus-mirror:start step_inverse_batch
    fn inverse_batch(&self, coords: &mut [Coord], failed: &mut [Option<TransformError>]) {
        assert_eq!(coords.len(), failed.len(), "one slot per point");
        for (coord, failed) in coords.iter_mut().zip(failed) {
            if failed.is_none() {
                match self.inverse(*coord) {
                    Ok(out) => *coord = out,
                    Err(error) => *failed = Some(error),
                }
            }
        }
    }
    // verus-mirror:end step_inverse_batch
}

/// A built operation.
#[derive(Clone)]
pub struct Operation {
    step: std::sync::Arc<dyn Step>,
    /// The `+proj=` name of the definition, PROJ's `short_name`.
    name: std::sync::Arc<str>,
    /// Shared, so that cloning an operation (one per candidate) copies a pointer, not the context.
    context: std::sync::Arc<Context>,
    /// What `proj -v` lists; shared, like the context.
    parameters: std::sync::Arc<[ParamUse]>,
    reads_height: bool,
}

/// Whether creation refuses a key that no projection reads. PROJ accepts such a key.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum UnknownKeys {
    Refuse,
    Keep,
}

impl fmt::Debug for Operation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("Operation")
    }
}

impl Operation {
    /// Build an operation from a PROJ string.
    ///
    /// # Errors
    ///
    /// [`CreateError`] when `+proj` or a parameter is unknown or illegal.
    /// Nothing is returned that would transform a coordinate anyway.
    ///
    /// `urn:ogc:def:coordinateOperation:NKG::` is read from `proj.db`. A step
    /// that needs a grid is [`CreateError::Unsupported`], not a coordinate.
    pub fn create(definition: &str) -> Result<Self, CreateError> {
        Self::create_with(
            definition,
            DatumMode::Shift,
            ForceOver::No,
            UnknownKeys::Refuse,
        )
    }

    /// [`Operation::create`] with the `over` flag of `FORCE_OVER`: every projection of the
    /// definition keeps its longitudes outside ]-180, 180], as `pj_init` sets `P->over` on each
    /// object it builds while `ctx->forceOver` is set (`init.cpp:603-605`). A pipeline passes the
    /// flag to each step through its header, as its steps inherit the header's parameters.
    pub(crate) fn create_over(definition: &str, over: ForceOver) -> Result<Self, CreateError> {
        Self::create_with(definition, DatumMode::Shift, over, UnknownKeys::Refuse)
    }

    /// The projection of `definition` alone, as PROJ's `proj` applies it.
    ///
    /// The same definition as [`Operation::create`], without its datum shift:
    /// `+towgs84`, `+nadgrids` and `+geoidgrids`, which `+datum=` and `+init=`
    /// may add, are dropped. The ellipsoid of the datum is kept. PROJ's forward
    /// projection (`pj_fwd`) applies no datum shift.
    ///
    /// # Errors
    ///
    /// The same errors as [`Operation::create`].
    pub fn create_projection(definition: &str) -> Result<Self, CreateError> {
        Self::create_with(
            definition,
            DatumMode::Projection,
            ForceOver::No,
            UnknownKeys::Refuse,
        )
    }

    /// [`Operation::create`] that keeps a key no step reads, listed by [`Operation::parameters`] as
    /// not used: the `pj_create_internal` call of `createFromPROJString` (io.cpp:12799-12803).
    pub(crate) fn create_keeping_unknown(definition: &str) -> Result<Self, CreateError> {
        Self::create_with(
            definition,
            DatumMode::Shift,
            ForceOver::No,
            UnknownKeys::Keep,
        )
    }

    /// [`Operation::create_projection`] that keeps a key no projection reads, as PROJ does: such a
    /// key is listed by [`Operation::parameters`] as not used. `proj -v` and `proj -V` use it.
    ///
    /// # Errors
    ///
    /// The same errors as [`Operation::create`], except an unknown key.
    pub fn create_projection_keeping_unknown(definition: &str) -> Result<Self, CreateError> {
        Self::create_with(
            definition,
            DatumMode::Projection,
            ForceOver::No,
            UnknownKeys::Keep,
        )
    }

    /// The parameters of the definition in PROJ's order, each with whether the operation read it.
    /// Empty for a pipeline and for an NKG operation, which PROJ lists differently.
    #[must_use]
    pub fn parameters(&self) -> &[ParamUse] {
        &self.parameters
    }

    fn create_with(
        definition: &str,
        datum: DatumMode,
        over: ForceOver,
        unknown: UnknownKeys,
    ) -> Result<Self, CreateError> {
        // `+init=FILE:SECTION` names a dictionary line; it is replaced by that line first.
        let expanded = crate::crs::expand_dictionary_init(definition)?;
        let definition = expanded.as_deref().unwrap_or(definition);
        if let Some(step) = nkg::from_definition(definition)? {
            return Ok(Self {
                step: std::sync::Arc::from(step),
                name: std::sync::Arc::from("pipeline"),
                context: std::sync::Arc::new(Context::new()),
                parameters: std::sync::Arc::from(Vec::new()),
                reads_height: true,
            });
        }
        let mut params = Params::parse(definition)?;
        // `proj` adds this flag to the definition, and PROJ reads it: `proj -v` lists it as used.
        let _ = params.flag("break_cs2cs_recursion");
        // `+init=epsg:CODE` expands to a proj string before the name is required.
        expand_init(&mut params)?;
        let name = params.text("proj").unwrap_or("").to_owned();
        if name.is_empty() {
            return Err(if definition.contains("proj=") {
                CreateError::MissingArgument("proj")
            } else {
                CreateError::IllegalValue("proj")
            });
        }
        if name == "pipeline" {
            let pipeline = build_pipeline(definition, over, unknown)?;
            let reads_height = pipeline.steps.iter().any(|step| reads_height(&step.name));
            return Ok(Self {
                step: std::sync::Arc::from(pipeline),
                name: std::sync::Arc::from("pipeline"),
                context: std::sync::Arc::new(Context::new()),
                parameters: std::sync::Arc::from(Vec::new()),
                reads_height,
            });
        }
        if datum == DatumMode::Shift && has_word(definition, &["inv", "omit_fwd", "omit_inv"]) {
            // `PROJStringParser` makes it the one step of a pipeline; `proj` ignores it.
            let definition = format!("+proj=pipeline +step {definition}");
            return Self::create_with(&definition, datum, over, unknown);
        }
        if over == ForceOver::Yes {
            params.append("over", true);
        }
        prepare_params(&mut params)?;
        append_default_ellipsoid(&mut params);
        // `pj_init` reads `+axis` for every object it builds (init.cpp).
        let _ = params.flag("axis");
        if datum == DatumMode::Projection {
            for key in ["towgs84", "nadgrids", "geoidgrids"] {
                params.hide(key);
            }
            // `pj_fwd` and `pj_inv` swap no axes: `proj` lists `+axis` as used and ignores it.
            params.hide("axis");
        }
        let name = params.text("proj").unwrap_or("").to_owned();
        if name.is_empty() {
            return Err(CreateError::MissingArgument("proj"));
        }
        let mut frame = Frame::from_params(&params)?;
        if datum == DatumMode::Shift && params.flag("break_cs2cs_recursion") {
            frame.prepare = Prepare::Skip;
        }
        let step = finish_step(&name, &params, &frame, unknown)?;
        Ok(Self {
            step,
            name: std::sync::Arc::from(name.as_str()),
            context: std::sync::Arc::new(Context::new()),
            parameters: std::sync::Arc::from(params.listing()),
            reads_height: reads_height(&name),
        })
    }

    /// An infinite longitude, latitude, easting or northing is no place. A missing height is
    /// `HUGE_VAL` in PROJ, and passes through an operation that only changes units and axes.
    fn refuse_no_place(&self, coord: Coord) -> Result<(), TransformError> {
        refuse_infinite(Coord {
            z: if self.reads_height { coord.z } else { 0.0 },
            ..coord
        })
    }

    fn refuse_no_places(&self, coords: &[Coord], failed: &mut [Option<TransformError>]) {
        for (coord, failed) in coords.iter().zip(failed.iter_mut()) {
            if failed.is_none() {
                *failed = self.refuse_no_place(*coord).err();
            }
        }
    }

    /// The context of this operation, PROJ's `P->ctx`. A new operation holds the process
    /// default, `Context::new()`, as `proj_create(PJ_DEFAULT_CTX, ...)` does.
    ///
    /// The operation keeps the context; a transform does not read it yet. The `proj.db`
    /// reads of `+init=epsg:` and of the NKG operations use the embedded database, not this
    /// context's.
    #[must_use]
    pub fn context(&self) -> &Context {
        &self.context
    }

    /// `proj_context_set(P, ctx)`: the context this operation keeps from now on. The
    /// operation keeps its own copy, so the caller may drop `context` afterwards, as
    /// `proj_context_destroy` allows. PROJ's `NULL` is `Context::new()`.
    pub fn set_context(&mut self, context: Context) {
        self.context = std::sync::Arc::new(context);
    }

    /// Forward transform.
    ///
    /// # Errors
    ///
    /// [`TransformError`] from the underlying step.
    pub fn forward(&self, coord: Coord) -> Result<Coord, TransformError> {
        self.refuse_no_place(coord)?;
        self.step.forward(coord)
    }

    /// Inverse transform.
    ///
    /// # Errors
    ///
    /// [`TransformError`] from the underlying step.
    pub fn inverse(&self, coord: Coord) -> Result<Coord, TransformError> {
        self.refuse_no_place(coord)?;
        self.step.inverse(coord)
    }

    /// The line PROJ logs at error level when [`Self::forward`] (or [`Self::inverse`] with
    /// [`Direction::Inverse`]) refuses `coord`: `<step>: Invalid latitude` when `fwd_prepare` of a
    /// step refuses it. `None` when PROJ logs nothing for that failure.
    pub(crate) fn failure_message(&self, coord: Coord, way: Direction) -> Option<String> {
        let inverse_chain = way == Direction::Inverse;
        // The point is run again to find the step that refused it: a deferred grid that did not
        // open is tried again, and its `Cannot open <url>` was already sent by the run itself
        // (PROJ opens a deferred grid once, `hgridshift.cpp:33-40`).
        let failure =
            crate::log_channel::muted(|| self.step.pipeline_failure(coord, inverse_chain));
        match failure {
            Some(line) => line,
            None if inverse_chain => None,
            None => failure_log::operation_failure(&self.name, self.step.as_ref(), coord),
        }
    }

    /// This operation as GPU operations, see [`Step::lower_gpu`].
    #[cfg(feature = "gpu")]
    pub(crate) fn lower_gpu(
        &self,
        way: crate::proj::Direction,
        program: &mut crate::gpu::GpuProgram,
    ) -> bool {
        self.step.lower_gpu(way, program)
    }

    /// Forward on a slice, see [`Step::forward_batch`].
    pub(crate) fn forward_batch(
        &self,
        coords: &mut [Coord],
        failed: &mut [Option<TransformError>],
    ) {
        self.refuse_no_places(coords, failed);
        self.step.forward_batch(coords, failed);
    }

    /// Inverse on a slice, see [`Step::forward_batch`].
    pub(crate) fn inverse_batch(
        &self,
        coords: &mut [Coord],
        failed: &mut [Option<TransformError>],
    ) {
        self.refuse_no_places(coords, failed);
        self.step.inverse_batch(coords, failed);
    }

    /// Whether the inverse direction exists (`has_inverse` of `proj_pj_info`). No grid is read.
    #[must_use]
    pub fn has_inverse(&self) -> bool {
        let probe = crate::network::with_inverse_probe(|| self.inverse(Coord::xy(0.0, 0.0)));
        !matches!(probe, Err(TransformError::NoInverse))
    }

    /// Whether this direction reads longitude and latitude.
    #[must_use]
    pub fn angular_input(&self, inverse: bool) -> bool {
        if inverse {
            self.step.angular_output_forward()
        } else {
            self.step.angular_input_forward()
        }
    }

    /// Whether this direction writes longitude and latitude.
    #[must_use]
    pub fn angular_output(&self, inverse: bool) -> bool {
        if inverse {
            self.step.angular_input_forward()
        } else {
            self.step.angular_output_forward()
        }
    }

    /// Whether this direction writes degrees rather than radians.
    #[must_use]
    pub fn degree_output(&self, inverse: bool) -> bool {
        if inverse {
            self.step.degree_input_forward()
        } else {
            self.step.degree_output_forward()
        }
    }

    /// Ellipsoid used to turn an angular miss into metres.
    #[must_use]
    pub fn distance_ellipsoid(&self) -> (f64, f64) {
        self.step.distance_ellipsoid()
    }

    /// Metres in one unit of this operation's forward output, see `Step::output_to_metre`.
    pub(crate) fn output_to_metre(&self) -> f64 {
        self.step.output_to_metre()
    }

    /// The projection and its unit-ellipsoid forward, see `Step::unit_projection`.
    pub(crate) fn unit_projection(&self) -> Option<UnitProjection<'_>> {
        self.step.unit_projection()
    }

    /// Whether the operation computes the third axis from its input, as PROJ's
    /// `fwd3d` does. `+proj=sch` and `+proj=cart` do; a 2D projection passes the height on.
    #[must_use]
    pub fn computes_height(&self) -> bool {
        self.step.computes_height()
    }
}

/// Transform between two EPSG CRS, in the axis order stored in `proj.db`.
///
/// Built by [`CrsPipeline::create`]. Inputs are degrees or metres. A degree
/// output is still degrees, so a geodesic check converts it first.
#[derive(Clone, Debug)]
pub struct CrsPipeline {
    /// Pipeline. Every step is an operation this crate already builds.
    pub operation: Operation,
    /// Destination first axis is latitude or northing.
    pub lat_or_northing_first: bool,
}

impl CrsPipeline {
    /// Look the pair up in `proj.db` and emit a pipeline.
    ///
    /// # Errors
    ///
    /// [`CreateError::Unsupported`] when a step is a grid, a deformation
    /// model, or a method this crate does not build. No coordinate is returned
    /// for that pair.
    pub fn create(source: &str, target: &str) -> Result<Self, CreateError> {
        let (definition, lat_or_northing_first) = crate::crs::epsg_pipeline(source, target)?;
        let operation = Operation::create(&definition)?;
        Ok(Self {
            operation,
            lat_or_northing_first,
        })
    }
}

type BuildFn = fn(&Params, &Frame) -> Result<Box<dyn Step>, CreateError>;

struct Built {
    name: &'static str,
    keys: &'static [&'static str],
    build: BuildFn,
}

fn catalogue() -> &'static [Built] {
    CATALOGUE
}

type SharedStep = std::sync::Arc<dyn Step>;

fn finish_step(
    name: &str,
    params: &Params,
    frame: &Frame,
    unknown: UnknownKeys,
) -> Result<SharedStep, CreateError> {
    let wrapped = legacy::applies(params, frame);
    // The geocentric latitude is read before the datum shift, which the wrapper holds.
    let geodetic = (wrapped && frame.geoc).then(|| Frame {
        geoc: false,
        ..frame.clone()
    });
    let inner_frame = geodetic.as_ref().unwrap_or(frame);
    let inner = build_step(name, params, inner_frame)?;
    if unknown == UnknownKeys::Refuse {
        check_keys(name, params)?;
    }
    let inner = framed::wrap(name, inner, inner_frame);
    if wrapped {
        legacy::wrap(name, inner, params, frame)
    } else {
        Ok(inner)
    }
}

fn build_step(name: &str, params: &Params, frame: &Frame) -> Result<SharedStep, CreateError> {
    if let Some(spec) = catalogue().iter().find(|spec| spec.name == name) {
        return Ok(std::sync::Arc::from((spec.build)(params, frame)?));
    }
    if let Some(step) = datum_ops::build(name, params, frame)? {
        return Ok(std::sync::Arc::from(step));
    }
    if let Some(step) = crate::projections::build(name, params, frame)? {
        return Ok(std::sync::Arc::from(step));
    }
    Err(CreateError::UnknownProj(name.to_owned()))
}

fn own_keys(name: &str) -> Option<&'static [&'static str]> {
    catalogue()
        .iter()
        .find(|spec| spec.name == name)
        .map(|spec| spec.keys)
        .or_else(|| datum_ops::extra_keys(name))
        .or_else(|| crate::projections::extra_keys(name))
}

fn check_keys(name: &str, params: &Params) -> Result<(), CreateError> {
    let Some(extra) = own_keys(name) else {
        return Ok(());
    };
    let rotated = if name == "ob_tran" {
        params.text("o_proj").and_then(own_keys).unwrap_or(&[])
    } else {
        &[]
    };
    for key in params.keys() {
        if GLOBAL_KEYS.contains(&key) || extra.contains(&key) || rotated.contains(&key) {
            continue;
        }
        return Err(CreateError::UnknownParameter(key.to_owned()));
    }
    Ok(())
}

pub(crate) const GLOBAL_KEYS: &[&str] = &[
    "proj",
    "ellps",
    "datum",
    "a",
    "b",
    "rf",
    "f",
    "es",
    "e",
    "R",
    "r_a",
    "R_A",
    "R_V",
    "R_a",
    "R_g",
    "R_h",
    "R_lat_a",
    "R_lat_g",
    "R_C",
    "lon_0",
    "lat_0",
    "x_0",
    "y_0",
    "z_0",
    "t_0",
    "k",
    "k_0",
    "units",
    "to_meter",
    "vunits",
    "vto_meter",
    "no_defs",
    "nodefs",
    "wktext",
    "type",
    "pm",
    "axis",
    "over",
    "geoc",
    "lon_wrap",
    "inv",
    "omit_fwd",
    "omit_inv",
    "step",
    "towgs84",
    "nadgrids",
    "geoidgrids",
    "break_cs2cs_recursion",
];

const CATALOGUE: &[Built] = &[
    Built {
        name: "tmerc",
        keys: &["approx", "algo"],
        build: build_tmerc,
    },
    Built {
        name: "etmerc",
        keys: &[],
        build: build_etmerc,
    },
    Built {
        name: "utm",
        keys: &["zone", "south", "approx", "algo"],
        build: build_utm,
    },
    Built {
        name: "lcc",
        keys: &["lat_1", "lat_2"],
        build: build_lcc,
    },
    Built {
        name: "merc",
        keys: &["lat_ts"],
        build: build_merc,
    },
    Built {
        name: "helmert",
        keys: datum_ops::HELMERT_KEYS,
        build: build_helmert,
    },
    Built {
        name: "cart",
        keys: &[],
        build: build_cart,
    },
    Built {
        name: "geocent",
        keys: &[],
        build: build_geocent,
    },
    Built {
        name: "longlat",
        keys: &[],
        build: build_longlat,
    },
    Built {
        name: "latlong",
        keys: &[],
        build: build_longlat,
    },
    Built {
        name: "latlon",
        keys: &[],
        build: build_longlat,
    },
    Built {
        name: "lonlat",
        keys: &[],
        build: build_longlat,
    },
];

#[derive(Clone, Copy)]
struct SphereTmerc {
    a: f64,
    k0: f64,
    lam0: f64,
    phi0: f64,
    x0: f64,
    y0: f64,
}

fn sphere_tmerc_forward(
    sphere: &SphereTmerc,
    lon: f64,
    lat: f64,
) -> Result<Projected, ProjectionError> {
    let SphereTmerc {
        a,
        k0,
        lam0,
        phi0,
        x0,
        y0,
    } = *sphere;
    const EPS10: f64 = 1e-10;
    let lam = adjlon(adjlon(lon) - lam0);
    let phi = lat.clamp(-FRAC_PI_2, FRAC_PI_2);
    let cosphi = phi.cos();
    let b = cosphi * lam.sin();
    if (b.abs() - 1.0).abs() <= EPS10 {
        return Err(ProjectionError::OutsideDomain);
    }
    let x = k0 * fmath::asinh(lam.sin() / fmath::hypot(phi.tan(), lam.cos()));
    let angle = phi.sin().atan2(cosphi * lam.cos());
    let angle = k0 * (angle - phi0);
    Ok(Projected {
        east: a * x + x0,
        north: a * angle + y0,
    })
}

fn sphere_tmerc_inverse(
    sphere: &SphereTmerc,
    xy: Projected,
) -> Result<Geographic, ProjectionError> {
    let SphereTmerc {
        a,
        k0,
        lam0,
        phi0,
        x0,
        y0,
    } = *sphere;
    let x = (xy.east - x0) / a;
    let y = (xy.north - y0) / a;
    let g = fmath::sinh(x / k0);
    if g.is_infinite() {
        return Err(ProjectionError::OutsideDomain);
    }
    let d = phi0 + y / k0;
    let cos_d = d.cos();
    let phi = d.sin().atan2(fmath::hypot(g, cos_d));
    let lam = g.atan2(cos_d);
    Ok(Geographic {
        lon_deg: adjlon(lam + lam0).to_degrees(),
        lat_deg: phi.to_degrees(),
    })
}

enum TmercAlgo {
    Exact,
    Evenden,
    Auto,
}

fn tmerc_algo(params: &Params) -> Result<TmercAlgo, CreateError> {
    // Without `+algo`, `getAlgoFromParams` clears the error a bad `+approx` or `+south` left.
    let approx = if params.flag("algo") {
        params.switch("south")?;
        params.switch("approx")?
    } else {
        params.is_on("approx")
    };
    if approx {
        return Ok(TmercAlgo::Evenden);
    }
    match params.text("algo") {
        None => Ok(TmercAlgo::Exact),
        Some("evenden_snyder") => Ok(TmercAlgo::Evenden),
        Some("poder_engsager") => Ok(TmercAlgo::Exact),
        Some("auto") => Ok(TmercAlgo::Auto),
        Some(_) => Err(CreateError::IllegalValue("algo")),
    }
}

fn auto_is_exact_only(es: f64, phi0: f64, k0: f64) -> bool {
    es > 0.1 || phi0 != 0.0 || (k0 - 1.0).abs() > 0.01
}

/// Transverse Mercator exacte dans le cadre de `Classic` : méridien central et faux sont
/// ceux du cadre, comme `fwd_prepare` et `fwd_finalize` de PROJ.
fn classic_tmerc(frame: &Frame) -> Box<dyn Step> {
    let kernel = Tmerc::from_radians(frame.earth, 0.0, frame.phi0, frame.k0, 0.0, 0.0);
    let batch = TmercBatch(kernel.clone());
    Box::new(Classic::new(frame.clone(), kernel).with_batch(batch))
}

/// Transverse Mercator approchée dans le cadre de `Classic`, comme `tmerc` avec `+approx`.
fn classic_approx(frame: &Frame) -> Box<dyn Step> {
    let kernel = ApproxTmerc::from_radians(frame.earth, 0.0, frame.phi0, frame.k0, 0.0, 0.0);
    Box::new(Classic::new(frame.clone(), kernel))
}

fn native_auto(
    frame: &Frame,
    exact: Tmerc,
    approx: ApproxTmerc,
    lam0: f64,
    x0: f64,
    y0: f64,
    ra: f64,
) -> Box<dyn Step> {
    let inverse_exact = exact.clone();
    Box::new(NativeProjected::new(
        frame,
        move |lon, lat| {
            let lam = adjlon(adjlon(lon) - lam0);
            if lam.abs() > 3.0_f64.to_radians() {
                exact.forward_rad(lon, lat)
            } else {
                approx.forward(lon, lat)
            }
        },
        move |xy| {
            let x = (xy.east - x0) * ra;
            let y = (xy.north - y0) * ra;
            if x.abs() > 0.053 - 0.022 * y * y {
                inverse_exact.inverse(xy)
            } else {
                approx.inverse(xy)
            }
        },
    ))
}

fn sphere_tmerc_step(frame: &Frame) -> Box<dyn Step> {
    let sphere = SphereTmerc {
        a: frame.earth.a(),
        k0: frame.k0,
        lam0: frame.lam0,
        phi0: frame.phi0,
        x0: frame.x0,
        y0: frame.y0,
    };
    let inverse = sphere;
    Box::new(NativeProjected::new(
        frame,
        move |lon, lat| sphere_tmerc_forward(&sphere, lon, lat),
        move |xy| sphere_tmerc_inverse(&inverse, xy),
    ))
}

fn exact_from_frame(frame: &Frame) -> Result<Tmerc, CreateError> {
    Tmerc::try_new(
        frame.earth,
        frame.lam0.to_degrees(),
        frame.phi0.to_degrees(),
        frame.k0,
        frame.x0,
        frame.y0,
    )
    .map_err(|_| CreateError::IllegalValue("tmerc"))
}

fn approx_from_degrees(
    frame: &Frame,
    lon0_deg: f64,
    lat0_deg: f64,
    k0: f64,
    x0: f64,
    y0: f64,
) -> Result<ApproxTmerc, CreateError> {
    ApproxTmerc::try_new(frame.earth, lon0_deg, lat0_deg, k0, x0, y0)
        .map_err(|_| CreateError::IllegalValue("tmerc"))
}

fn build_tmerc(params: &Params, frame: &Frame) -> Result<Box<dyn Step>, CreateError> {
    let algo = tmerc_algo(params)?;
    if frame.earth.es() == 0.0 {
        return Ok(sphere_tmerc_step(frame));
    }
    match algo {
        TmercAlgo::Evenden => Ok(classic_approx(frame)),
        TmercAlgo::Exact => Ok(classic_tmerc(frame)),
        TmercAlgo::Auto if auto_is_exact_only(frame.earth.es(), frame.phi0, frame.k0) => {
            Ok(classic_tmerc(frame))
        }
        TmercAlgo::Auto => {
            let exact = exact_from_frame(frame)?;
            let approx = approx_from_degrees(
                frame,
                frame.lam0.to_degrees(),
                frame.phi0.to_degrees(),
                frame.k0,
                frame.x0,
                frame.y0,
            )?;
            Ok(native_auto(
                frame,
                exact,
                approx,
                frame.lam0,
                frame.x0,
                frame.y0,
                frame.earth.ra(),
            ))
        }
    }
}

fn build_etmerc(_params: &Params, frame: &Frame) -> Result<Box<dyn Step>, CreateError> {
    if frame.earth.es() == 0.0 {
        return Err(CreateError::illegal(
            "Invalid value for eccentricity: it should not be zero",
        ));
    }
    Ok(classic_tmerc(frame))
}

fn build_utm(params: &Params, frame: &Frame) -> Result<Box<dyn Step>, CreateError> {
    if frame.earth.es() == 0.0 {
        return Err(CreateError::illegal(
            "Invalid value for eccentricity: it should not be zero",
        ));
    }
    if !(-1000.0..=1000.0).contains(&frame.lam0) {
        return Err(CreateError::illegal("Invalid value for lon_0"));
    }
    let invalid_zone = || CreateError::illegal("Invalid value for zone");
    // `PJ_PROJECTION(utm)` (tmerc.cpp:644-661): without `+zone`, the zone of the nearest central
    // meridian to `lon_0`.
    let zone = match params.text("zone") {
        Some(_) => params
            .integer("zone")
            .map_err(|_| invalid_zone())?
            .ok_or_else(invalid_zone)?,
        None => {
            // verus-mirror:start engine_build_utm_zone
            let index = ((adjlon(frame.lam0) + PI) * 30.0 / PI).floor();
            (0..60_i32)
                .rev()
                .find(|&zone| f64::from(zone) <= index)
                .unwrap_or(0)
                + 1
            // verus-mirror:end engine_build_utm_zone
        }
    };
    let zone = u32::try_from(zone).map_err(|_| invalid_zone())?;
    let zone = UtmZone::try_new(zone).map_err(|_| invalid_zone())?;
    let hemisphere = if params.is_on("south") {
        Hemisphere::South
    } else {
        Hemisphere::North
    };
    let algo = tmerc_algo(params)?;
    let lon0 = (f64::from(zone.number()) - 0.5) * 6.0 - 180.0;
    let y0 = match hemisphere {
        Hemisphere::North => 0.0,
        Hemisphere::South => 10_000_000.0,
    };
    let lam0 = crate::tmerc::utm_central_meridian(zone);
    let k0 = 0.9996;
    let exact =
        || Tmerc::utm(zone, hemisphere, frame.earth).map_err(|_| CreateError::IllegalValue("zone"));
    let approx = || approx_from_degrees(frame, lon0, 0.0, k0, 500_000.0, y0);
    let mut utm_frame = frame.clone();
    utm_frame.lam0 = lam0;
    utm_frame.phi0 = 0.0;
    utm_frame.k0 = k0;
    utm_frame.x0 = 500_000.0;
    utm_frame.y0 = y0;
    match algo {
        TmercAlgo::Evenden => Ok(classic_approx(&utm_frame)),
        TmercAlgo::Exact => Ok(classic_tmerc(&utm_frame)),
        TmercAlgo::Auto if auto_is_exact_only(frame.earth.es(), 0.0, k0) => {
            Ok(classic_tmerc(&utm_frame))
        }
        TmercAlgo::Auto => Ok(native_auto(
            frame,
            exact()?,
            approx()?,
            lam0,
            500_000.0,
            y0,
            frame.earth.ra(),
        )),
    }
}

fn build_lcc(params: &Params, frame: &Frame) -> Result<Box<dyn Step>, CreateError> {
    let lat1 = params.radians("lat_1")?.unwrap_or(0.0);
    let lat2 = params.radians("lat_2")?;
    // `lcc.cpp`: with no `lat_2` and no `lat_0`, the origin latitude is `lat_1`.
    let phi0 = if lat2.is_none() && params.radians("lat_0")?.is_none() {
        lat1
    } else {
        frame.phi0
    };
    let lat2 = lat2.unwrap_or(lat1);
    // `PJ_PROJECTION(lcc)` (lcc.cpp:97-160): the checks and texts in PROJ's order.
    const EPS10: f64 = 1e-10;
    if (lat1 + lat2).abs() < EPS10 {
        return Err(CreateError::illegal(
            "Invalid value for lat_1 and lat_2: |lat_1 + lat_2| should be > 0",
        ));
    }
    if lat1.cos().abs() < EPS10 || lat1.abs() >= FRAC_PI_2 {
        return Err(CreateError::illegal(
            "Invalid value for lat_1: |lat_1| should be < 90°",
        ));
    }
    if lat2.cos().abs() < EPS10 || lat2.abs() >= FRAC_PI_2 {
        return Err(CreateError::illegal(
            "Invalid value for lat_2: |lat_2| should be < 90°",
        ));
    }
    let lcc = Lcc::from_radians(frame.earth, 0.0, phi0, lat1, lat2, frame.k0).map_err(|_| {
        if frame.earth.es() == 0.0 {
            CreateError::illegal("Invalid value for lat_1 and lat_2: |lat_1 + lat_2| should be > 0")
        } else {
            CreateError::illegal("Invalid value for eccentricity")
        }
    })?;
    let batch = LccBatch(lcc.clone());
    Ok(Box::new(Classic::new(frame.clone(), lcc).with_batch(batch)))
}

fn build_merc(params: &Params, frame: &Frame) -> Result<Box<dyn Step>, CreateError> {
    let mut k0 = frame.k0;
    if let Some(lat_ts) = params.radians("lat_ts")? {
        if lat_ts.abs() >= FRAC_PI_2 {
            return Err(CreateError::illegal(
                "Invalid value for lat_ts: |lat_ts| should be <= 90°",
            ));
        }
        k0 = if frame.earth.es() == 0.0 {
            lat_ts.cos()
        } else {
            crate::projmath::msfn(lat_ts.sin(), lat_ts.cos(), frame.earth.es())
        };
    }
    // Origine nulle : le méridien central et les faux viennent du cadre, comme dans PROJ.
    let merc = if frame.earth.es() == 0.0 {
        Mercator::try_sphere(frame.earth.a(), 0.0, k0, 0.0, 0.0)
            .map_err(|_| CreateError::IllegalValue("k_0"))?
    } else {
        Mercator::try_ellipsoid(frame.earth, 0.0, k0, 0.0, 0.0)
            .map_err(|_| CreateError::IllegalValue("k_0"))?
    };
    Ok(Box::new(
        Classic::new(frame.clone(), merc).with_batch(MercBatch(merc)),
    ))
}

fn build_helmert(params: &Params, frame: &Frame) -> Result<Box<dyn Step>, CreateError> {
    datum_ops::build("helmert", params, frame)?.ok_or(CreateError::IllegalValue("helmert"))
}

fn build_cart(_params: &Params, frame: &Frame) -> Result<Box<dyn Step>, CreateError> {
    Ok(Box::new(CartStep {
        frame: frame.clone(),
    }))
}

/// `proj` adds `break_cs2cs_recursion`, and PROJ then builds no cartesian step for `geocent`:
/// it stays the identity on the 2D interface. `cs2cs` and `cct` keep the 3D conversion.
fn build_geocent(params: &Params, frame: &Frame) -> Result<Box<dyn Step>, CreateError> {
    if params.flag("break_cs2cs_recursion") {
        return Ok(Box::new(GeocentIdentity {
            frame: frame.clone(),
        }));
    }
    build_cart(params, frame)
}

fn build_longlat(_params: &Params, frame: &Frame) -> Result<Box<dyn Step>, CreateError> {
    Ok(Box::new(LongLat {
        frame: frame.clone(),
    }))
}

/// Kernel whose `(x, y)` are in units of the semi-major axis.
pub(crate) trait Kernel: Send + Sync {
    /// Forward. `lam` is already relative to the central meridian.
    ///
    /// # Errors
    ///
    /// [`TransformError::OutsideDomain`] when the point has no image.
    fn forward(&self, lam: f64, phi: f64) -> Result<(f64, f64), TransformError>;

    /// Inverse, arguments in units of the semi-major axis.
    ///
    /// # Errors
    ///
    /// [`TransformError::OutsideDomain`] or [`TransformError::NoInverse`].
    fn inverse(&self, x: f64, y: f64) -> Result<(f64, f64), TransformError>;

    /// The kernel as a GPU operation, `None` when the GPU has none for it.
    #[cfg(feature = "gpu")]
    fn gpu_kernel(&self, way: crate::proj::Direction) -> Option<crate::gpu::GpuOp> {
        let _ = way;
        None
    }
}

/// PROJ's `P->fwd` on the unit ellipsoid: the output is in units of the semi-major axis, with no
/// false origin and no unit conversion. `lam` is relative to [`Self::lam0`].
pub(crate) trait UnitForward: Send + Sync {
    /// Central meridian, radians, that `pj_factors` removes before the differentiation.
    fn lam0(&self) -> f64;

    /// # Errors
    ///
    /// [`TransformError::OutsideDomain`] when the point has no image.
    fn unit_forward(&self, lam: f64, phi: f64) -> Result<(f64, f64), TransformError>;

    /// `P->inv`, the other way.
    ///
    /// # Errors
    ///
    /// [`TransformError::OutsideDomain`] or [`TransformError::NoInverse`].
    fn unit_inverse(&self, x: f64, y: f64) -> Result<(f64, f64), TransformError>;
}

/// A projection as `pj_factors` sees it: its frame and its unit forward.
pub(crate) struct UnitProjection<'a> {
    pub(crate) frame: &'a Frame,
    pub(crate) forward: &'a dyn UnitForward,
}

struct Classic<K> {
    frame: Frame,
    kernel: K,
    /// The vector path of the kernel, built with a zero origin as the kernel is.
    batch: Option<Box<dyn ProjectedBatch>>,
}

impl<K: Kernel> Classic<K> {
    fn new(frame: Frame, kernel: K) -> Self {
        Self {
            frame,
            kernel,
            batch: None,
        }
    }

    /// Adds the vector path. With `+over` the scalar path keeps the longitude unwrapped, which
    /// the vector kernels do not: no vector path then.
    fn with_batch(mut self, batch: impl ProjectedBatch + 'static) -> Self {
        if !self.frame.over {
            self.batch = Some(Box::new(batch));
        }
        self
    }

    fn vectorized(&self) -> Option<classic_batch::Vectorized<'_>>
    where
        K: 'static,
    {
        Some(classic_batch::Vectorized {
            frame: &self.frame,
            scalar: self,
            batch: self.batch.as_deref()?,
        })
    }
}

impl<K: Kernel + 'static> UnitForward for Classic<K> {
    fn lam0(&self) -> f64 {
        self.frame.lam0
    }

    fn unit_forward(&self, lam: f64, phi: f64) -> Result<(f64, f64), TransformError> {
        self.kernel.forward(lam, phi)
    }

    fn unit_inverse(&self, x: f64, y: f64) -> Result<(f64, f64), TransformError> {
        self.kernel.inverse(x, y)
    }
}

impl Kernel for Mercator {
    #[cfg(feature = "gpu")]
    fn gpu_kernel(&self, way: crate::proj::Direction) -> Option<crate::gpu::GpuOp> {
        self.gpu_op(way)
    }

    fn forward(&self, lam: f64, phi: f64) -> Result<(f64, f64), TransformError> {
        Ok(self.fwd_unit(lam, phi))
    }

    fn inverse(&self, x: f64, y: f64) -> Result<(f64, f64), TransformError> {
        self.inv_unit(x, y).map_err(Into::into)
    }
}

impl Kernel for Lcc {
    #[cfg(feature = "gpu")]
    fn gpu_kernel(&self, way: crate::proj::Direction) -> Option<crate::gpu::GpuOp> {
        Some(self.gpu_op(way))
    }

    fn forward(&self, lam: f64, phi: f64) -> Result<(f64, f64), TransformError> {
        self.fwd_unit(lam, phi).map_err(Into::into)
    }

    fn inverse(&self, x: f64, y: f64) -> Result<(f64, f64), TransformError> {
        self.inv_unit(x, y).map_err(Into::into)
    }
}

impl Kernel for ApproxTmerc {
    fn forward(&self, lam: f64, phi: f64) -> Result<(f64, f64), TransformError> {
        self.fwd_unit(lam, phi).map_err(Into::into)
    }

    fn inverse(&self, x: f64, y: f64) -> Result<(f64, f64), TransformError> {
        Ok(self.inv_unit(x, y))
    }
}

impl Kernel for Tmerc {
    #[cfg(feature = "gpu")]
    fn gpu_kernel(&self, way: crate::proj::Direction) -> Option<crate::gpu::GpuOp> {
        Some(self.gpu_op(way))
    }

    fn forward(&self, lam: f64, phi: f64) -> Result<(f64, f64), TransformError> {
        self.fwd_unit(lam, phi).map_err(Into::into)
    }

    fn inverse(&self, x: f64, y: f64) -> Result<(f64, f64), TransformError> {
        self.inv_unit(x, y).map_err(Into::into)
    }
}

impl<K: Kernel + 'static> Step for Classic<K> {
    fn unit_projection(&self) -> Option<UnitProjection<'_>> {
        Some(UnitProjection {
            frame: &self.frame,
            forward: self,
        })
    }

    fn forward(&self, coord: Coord) -> Result<Coord, TransformError> {
        // PROJ returns NaN coordinates for a NaN input. It does not set errno.
        if coord.x.is_nan() || coord.y.is_nan() {
            return Ok(Coord {
                x: f64::NAN,
                y: f64::NAN,
                z: coord.z,
                t: coord.t,
            });
        }
        refuse_infinite(coord)?;
        let (lam, phi) = prepare_forward(&self.frame, coord.x, coord.y)?;
        let (x, y) = self.kernel.forward(lam, phi)?;
        Ok(Coord {
            x: self.frame.fr_meter * (self.frame.earth.a() * x + self.frame.x0),
            y: self.frame.fr_meter * (self.frame.earth.a() * y + self.frame.y0),
            z: self.frame.vfr_meter * (coord.z + self.frame.z0),
            t: coord.t,
        })
    }

    fn inverse(&self, coord: Coord) -> Result<Coord, TransformError> {
        if coord.x.is_nan() || coord.y.is_nan() {
            return Ok(Coord {
                x: f64::NAN,
                y: f64::NAN,
                z: coord.z,
                t: coord.t,
            });
        }
        refuse_infinite(coord)?;
        let x = (self.frame.to_meter * coord.x - self.frame.x0) * self.frame.earth.ra();
        let y = (self.frame.to_meter * coord.y - self.frame.y0) * self.frame.earth.ra();
        let (mut lam, mut phi) = self.kernel.inverse(x, y)?;
        lam = lam + self.frame.from_greenwich + self.frame.lam0;
        if !self.frame.over {
            lam = adjlon(lam);
        }
        if self.frame.geoc {
            phi = geographic_to_geocentric(phi, self.frame.factor_one_es);
        }
        Ok(Coord {
            x: lam,
            y: phi,
            z: self.frame.vto_meter * coord.z - self.frame.z0,
            t: coord.t,
        })
    }

    fn input_kind(&self) -> IoKind {
        IoKind::Angular
    }

    fn output_kind(&self) -> IoKind {
        IoKind::Projected
    }

    fn distance_ellipsoid(&self) -> (f64, f64) {
        (self.frame.earth.a(), self.frame.earth.es())
    }

    /// The frame of `fwd_prepare` and `fwd_finalize` around the kernel. Not with `+over`, a
    /// geocentric latitude, nor a vertical origin the array API cannot see: those run on the CPU.
    #[cfg(feature = "gpu")]
    fn lower_gpu(&self, way: crate::proj::Direction, program: &mut crate::gpu::GpuProgram) -> bool {
        use crate::gpu::{GpuOp, Opcode};
        use crate::proj::Direction;
        let frame = &self.frame;
        if frame.over || frame.geoc {
            return false;
        }
        let Some(kernel) = self.kernel.gpu_kernel(way) else {
            return false;
        };
        let offset = frame.from_greenwich + frame.lam0;
        if way == Direction::Inverse {
            program.push(GpuOp::new(
                Opcode::PrepInv,
                vec![frame.to_meter, frame.x0, frame.y0, frame.earth.ra()],
            ));
            program.push(kernel);
            program.push(GpuOp::new(Opcode::FinishInv, vec![offset]));
        } else {
            program.push(GpuOp::new(Opcode::PrepFwd, vec![offset]));
            program.push(kernel);
            program.push(GpuOp::new(
                Opcode::FinishFwd,
                vec![
                    frame.fr_meter * frame.earth.a(),
                    frame.fr_meter * frame.x0,
                    frame.fr_meter * frame.y0,
                ],
            ));
        }
        true
    }

    fn forward_batch(&self, coords: &mut [Coord], failed: &mut [Option<TransformError>]) {
        match self.vectorized() {
            Some(step) => classic_batch::forward(&step, coords, failed),
            None => classic_batch::one_by_one(coords, failed, |coord| self.forward(coord)),
        }
    }

    fn inverse_batch(&self, coords: &mut [Coord], failed: &mut [Option<TransformError>]) {
        match self.vectorized() {
            Some(step) => classic_batch::inverse(&step, coords, failed),
            None => classic_batch::one_by_one(coords, failed, |coord| self.inverse(coord)),
        }
    }

    fn output_to_metre(&self) -> f64 {
        self.frame.to_meter
    }
}

/// `fwd_prepare` of PROJ 9.9.0 (`fwd.cpp`): a latitude beyond the pole by more than
/// `EPS_LAT` is `PROJ_ERR_COORD_TRANSFM_INVALID_COORD`, and one within it is clamped to the
/// pole.
pub(crate) fn latitude_gate(lat: f64) -> Result<f64, TransformError> {
    if lat.abs() <= FRAC_PI_2 {
        return Ok(lat);
    }
    if lat > 0.0 {
        if lat - FRAC_PI_2 > EPS_LAT {
            return Err(TransformError::InvalidCoord);
        }
        Ok(FRAC_PI_2)
    } else if lat + FRAC_PI_2 < -EPS_LAT {
        Err(TransformError::InvalidCoord)
    } else {
        Ok(-FRAC_PI_2)
    }
}

/// Angular forward prepare: latitude gate, `lon_0`, prime meridian, geocentric latitude.
pub(crate) fn prepare_forward(
    frame: &Frame,
    mut lon: f64,
    mut lat: f64,
) -> Result<(f64, f64), TransformError> {
    if !lon.is_finite() || !lat.is_finite() {
        return Err(TransformError::NonFinite);
    }
    if frame.prepare == Prepare::Skip {
        return Ok((lon, lat));
    }
    lat = latitude_gate(lat)?;
    if lon.abs() > PI {
        if lon.abs() > 10.0 {
            return Err(TransformError::InvalidCoord);
        }
        if !frame.over {
            lon = adjlon(lon);
        }
    }
    if frame.geoc {
        lat = geocentric_to_geographic(lat, frame.factor_one_es);
    }
    lon = (lon - frame.from_greenwich) - frame.lam0;
    if !frame.over {
        lon = adjlon(lon);
    }
    Ok((lon, lat))
}

/// `skip_fwd_prepare` and `skip_inv_prepare` are set on `unitconvert` and `axisswap` alone.
fn reads_height(name: &str) -> bool {
    !matches!(name, "unitconvert" | "axisswap")
}

/// `fwd_prepare` and `inv_prepare` refuse `HUGE_VAL`; `-HUGE_VAL` is refused here too.
pub(crate) fn refuse_infinite(coord: Coord) -> Result<(), TransformError> {
    if coord.x.is_infinite() || coord.y.is_infinite() || coord.z.is_infinite() {
        return Err(TransformError::OutsideDomain);
    }
    Ok(())
}

/// `fwd_finalize` for radian output: `center + adjlon(lam - center)`.
pub(crate) fn wrap_longitude(center: Option<f64>, lam: f64) -> f64 {
    let Some(center) = center else {
        return lam;
    };
    if !lam.is_finite() {
        return lam;
    }
    center + adjlon(lam - center)
}

/// Inverse finalize for a radian output: put `lon_0` and the prime meridian back.
pub(crate) fn finish_angular(frame: &Frame, mut lam: f64, mut phi: f64) -> (f64, f64) {
    lam = lam + frame.from_greenwich + frame.lam0;
    if !frame.over {
        lam = adjlon(lam);
    }
    if frame.geoc {
        phi = geographic_to_geocentric(phi, frame.factor_one_es);
    }
    (lam, phi)
}

/// Geographic latitude to geocentric: `atan((1 - e^2) tan phi)`.
pub(crate) fn geographic_to_geocentric(phi: f64, one_es: f64) -> f64 {
    let limit = FRAC_PI_2 - 1e-9;
    if phi > limit || phi < -limit || one_es == 1.0 {
        phi
    } else {
        (one_es * phi.tan()).atan()
    }
}

pub(crate) fn geocentric_to_geographic(phi: f64, one_es: f64) -> f64 {
    let limit = FRAC_PI_2 - 1e-9;
    if phi > limit || phi < -limit || one_es == 1.0 {
        phi
    } else {
        (phi.tan() / one_es).atan()
    }
}

/// Points a vector kernel handles per call: the arrays that hold them live on the stack.
const BATCH_CHUNK: usize = 256;

/// The vector path of a [`Classic`] kernel (`crate::simd`), over the points of one chunk, with a
/// zero origin: radians relative to the central meridian in, metres without the false origin
/// out; metres in, degrees relative to the central meridian out.
pub(crate) trait ProjectedBatch: Send + Sync {
    /// Radians to metres, `NaN` for a point the projection refuses.
    fn forward(&self, lon_rad: &[f64], lat_rad: &[f64], east: &mut [f64], north: &mut [f64]);

    /// Metres to degrees, `NaN` for a point the projection refuses.
    fn inverse(&self, east: &[f64], north: &[f64], lon_deg: &mut [f64], lat_deg: &mut [f64]);
}

/// Transverse Mercator, exact algorithm: radians in.
struct TmercBatch(Tmerc);

impl ProjectedBatch for TmercBatch {
    fn forward(&self, lon_rad: &[f64], lat_rad: &[f64], east: &mut [f64], north: &mut [f64]) {
        self.0.forward_rad_batch(lon_rad, lat_rad, east, north);
    }

    fn inverse(&self, east: &[f64], north: &[f64], lon_deg: &mut [f64], lat_deg: &mut [f64]) {
        self.0.inverse_batch(east, north, lon_deg, lat_deg);
    }
}

/// Radians to degrees for a projection whose batch takes degrees, as the scalar closure of
/// `build_lcc` and `build_merc` does with `to_degrees`.
fn to_degrees_chunk(radians: &[f64], degrees: &mut [f64; BATCH_CHUNK]) {
    for (degree, radian) in degrees.iter_mut().zip(radians) {
        *degree = radian.to_degrees();
    }
}

/// Lambert conformal conic.
struct LccBatch(Lcc);

impl ProjectedBatch for LccBatch {
    fn forward(&self, lon_rad: &[f64], lat_rad: &[f64], east: &mut [f64], north: &mut [f64]) {
        // verus-mirror:start lcc_batch_forward
        let (mut lon_deg, mut lat_deg) = ([0.0; BATCH_CHUNK], [0.0; BATCH_CHUNK]);
        to_degrees_chunk(lon_rad, &mut lon_deg);
        to_degrees_chunk(lat_rad, &mut lat_deg);
        let count = lon_rad.len();
        self.0
            .forward_batch(&lon_deg[..count], &lat_deg[..count], east, north);
        // verus-mirror:end lcc_batch_forward
    }

    fn inverse(&self, east: &[f64], north: &[f64], lon_deg: &mut [f64], lat_deg: &mut [f64]) {
        self.0.inverse_batch(east, north, lon_deg, lat_deg);
    }
}

/// Mercator, without `+over`.
struct MercBatch(Mercator);

impl ProjectedBatch for MercBatch {
    fn forward(&self, lon_rad: &[f64], lat_rad: &[f64], east: &mut [f64], north: &mut [f64]) {
        // verus-mirror:start merc_batch_forward
        let (mut lon_deg, mut lat_deg) = ([0.0; BATCH_CHUNK], [0.0; BATCH_CHUNK]);
        to_degrees_chunk(lon_rad, &mut lon_deg);
        to_degrees_chunk(lat_rad, &mut lat_deg);
        let count = lon_rad.len();
        self.0
            .forward_batch(&lon_deg[..count], &lat_deg[..count], east, north);
        // verus-mirror:end merc_batch_forward
    }

    fn inverse(&self, east: &[f64], north: &[f64], lon_deg: &mut [f64], lat_deg: &mut [f64]) {
        self.0.inverse_batch(east, north, lon_deg, lat_deg);
    }
}

struct NativeProjected<F, I> {
    frame: Frame,
    forward_xy: F,
    inverse_xy: I,
}

impl<F, I> NativeProjected<F, I>
where
    F: Fn(f64, f64) -> Result<Projected, ProjectionError> + Send + Sync,
    I: Fn(Projected) -> Result<Geographic, ProjectionError> + Send + Sync,
{
    fn new(frame: &Frame, forward_xy: F, inverse_xy: I) -> Self {
        Self {
            frame: frame.clone(),
            forward_xy,
            inverse_xy,
        }
    }
}

impl<F, I> Step for NativeProjected<F, I>
where
    F: Fn(f64, f64) -> Result<Projected, ProjectionError> + Send + Sync,
    I: Fn(Projected) -> Result<Geographic, ProjectionError> + Send + Sync,
{
    fn forward(&self, coord: Coord) -> Result<Coord, TransformError> {
        if coord.x.is_nan() || coord.y.is_nan() {
            return Ok(Coord {
                x: f64::NAN,
                y: f64::NAN,
                z: coord.z,
                t: coord.t,
            });
        }
        refuse_infinite(coord)?;
        // `pm=` is subtracted before the kernel, as in `fwd_prepare`.
        // The latitude gate of `fwd_prepare` applies to every forward projection.
        let lat = latitude_gate(coord.y)?;
        let projected = (self.forward_xy)(coord.x - self.frame.from_greenwich, lat)?;
        Ok(Coord {
            x: self.frame.fr_meter * projected.east,
            y: self.frame.fr_meter * projected.north,
            z: self.frame.vfr_meter * (coord.z + self.frame.z0),
            t: coord.t,
        })
    }

    fn inverse(&self, coord: Coord) -> Result<Coord, TransformError> {
        refuse_infinite(coord)?;
        let geographic = (self.inverse_xy)(Projected {
            east: self.frame.to_meter * coord.x,
            north: self.frame.to_meter * coord.y,
        })?;
        Ok(Coord {
            x: geographic.lon_deg.to_radians() + self.frame.from_greenwich,
            y: geographic.lat_deg.to_radians(),
            z: self.frame.vto_meter * coord.z - self.frame.z0,
            t: coord.t,
        })
    }

    fn input_kind(&self) -> IoKind {
        IoKind::Angular
    }

    fn output_kind(&self) -> IoKind {
        IoKind::Projected
    }

    fn distance_ellipsoid(&self) -> (f64, f64) {
        (self.frame.earth.a(), self.frame.earth.es())
    }

    fn output_to_metre(&self) -> f64 {
        self.frame.to_meter
    }
}

struct CartStep {
    frame: Frame,
}

impl Step for CartStep {
    fn forward(&self, coord: Coord) -> Result<Coord, TransformError> {
        let (lam, phi) = prepare_forward(&self.frame, coord.x, coord.y)?;
        let (x, y, z) = geodetic_to_cartesian(self.frame.earth, lam, phi, coord.z);
        Ok(Coord {
            x: self.frame.fr_meter * x,
            y: self.frame.fr_meter * y,
            z: self.frame.fr_meter * z,
            t: coord.t,
        })
    }

    fn inverse(&self, coord: Coord) -> Result<Coord, TransformError> {
        let (mut lam, mut phi, z) = cartesian_to_geodetic(
            self.frame.earth,
            self.frame.to_meter * coord.x,
            self.frame.to_meter * coord.y,
            self.frame.to_meter * coord.z,
        );
        lam = lam + self.frame.from_greenwich + self.frame.lam0;
        if !self.frame.over {
            lam = adjlon(lam);
        }
        if self.frame.geoc {
            phi = geographic_to_geocentric(phi, self.frame.factor_one_es);
        }
        Ok(Coord {
            x: lam,
            y: phi,
            z,
            t: coord.t,
        })
    }

    fn input_kind(&self) -> IoKind {
        IoKind::Angular
    }

    fn output_kind(&self) -> IoKind {
        IoKind::Cartesian
    }

    fn distance_ellipsoid(&self) -> (f64, f64) {
        (self.frame.earth.a(), self.frame.earth.es())
    }

    /// Geocentric X, Y, Z is three-dimensional: its inverse returns the geodetic height.
    fn computes_height(&self) -> bool {
        true
    }

    fn forward_batch(&self, coords: &mut [Coord], failed: &mut [Option<TransformError>]) {
        cart_batch::forward(self, coords, failed);
    }

    fn inverse_batch(&self, coords: &mut [Coord], failed: &mut [Option<TransformError>]) {
        cart_batch::inverse(self, coords, failed);
    }

    fn unit_projection(&self) -> Option<UnitProjection<'_>> {
        Some(UnitProjection {
            frame: &self.frame,
            forward: self,
        })
    }
}

impl UnitForward for CartStep {
    fn lam0(&self) -> f64 {
        self.frame.lam0
    }

    /// PROJ's `P->fwd` of `cart` is in metres: no `fr_meter`, no division by `a`.
    fn unit_forward(&self, lam: f64, phi: f64) -> Result<(f64, f64), TransformError> {
        let (x, y, _) = geodetic_to_cartesian(self.frame.earth, lam, phi, 0.0);
        Ok((x, y))
    }

    fn unit_inverse(&self, x: f64, y: f64) -> Result<(f64, f64), TransformError> {
        let (lam, phi, _) = cartesian_to_geodetic(self.frame.earth, x, y, 0.0);
        Ok((lam, phi))
    }
}

pub(crate) fn geodetic_to_cartesian(
    earth: Ellipsoid,
    lam: f64,
    phi: f64,
    height: f64,
) -> (f64, f64, f64) {
    let sinphi = phi.sin();
    let cosphi = phi.cos();
    let n = if earth.es() == 0.0 {
        earth.a()
    } else {
        earth.a() / (1.0 - earth.es() * sinphi * sinphi).sqrt()
    };
    let x = (n + height) * cosphi * lam.cos();
    let y = (n + height) * cosphi * lam.sin();
    let z = (n * (1.0 - earth.es()) + height) * sinphi;
    (x, y, z)
}

pub(crate) fn cartesian_to_geodetic(earth: Ellipsoid, x: f64, y: f64, z: f64) -> (f64, f64, f64) {
    let x_div = x * earth.ra();
    let y_div = y * earth.ra();
    let z_div = z * earth.ra();
    let p_div = (x_div * x_div + y_div * y_div).sqrt();
    let b_div = 1.0 - earth.flattening();
    let p_b = p_div * b_div;
    let norm = (z_div * z_div + p_b * p_b).sqrt();
    // PROJ's `cart.cpp` multiplies by the reciprocal of each norm. The rounding
    // of that decides the sign of a height that is zero, as for the pole.
    let (c, s) = if norm != 0.0 {
        let inv_norm = 1.0 / norm;
        (p_b * inv_norm, z_div * inv_norm)
    } else {
        (1.0, 0.0)
    };
    let y_phi = z_div + earth.e2s() * b_div * s * s * s;
    let x_phi = p_div - earth.es() * c * c * c;
    let norm_phi = (y_phi * y_phi + x_phi * x_phi).sqrt();
    let (cosphi, sinphi, phi) = if x_phi <= 0.0 {
        let sign = if z >= 0.0 { 1.0 } else { -1.0 };
        (0.0, sign, sign * FRAC_PI_2)
    } else if norm_phi != 0.0 {
        let inv_norm_phi = 1.0 / norm_phi;
        let cosphi = x_phi * inv_norm_phi;
        let sinphi = y_phi * inv_norm_phi;
        (cosphi, sinphi, (y_phi / x_phi).atan())
    } else {
        (1.0, 0.0, 0.0)
    };
    let lam = y_div.atan2(x_div);
    let height = if cosphi < 1e-6 {
        let r = geocentric_radius(earth.a(), b_div, cosphi, sinphi);
        z.abs() - r
    } else {
        let n = if earth.es() == 0.0 {
            earth.a()
        } else {
            earth.a() / (1.0 - earth.es() * sinphi * sinphi).sqrt()
        };
        earth.a() * p_div / cosphi - n
    };
    (lam, phi, height)
}

fn geocentric_radius(a: f64, b_div_a: f64, cosphi: f64, sinphi: f64) -> f64 {
    let cos2 = cosphi * cosphi;
    let sin2 = sinphi * sinphi;
    let b2 = b_div_a * b_div_a;
    let b2sin2 = b2 * sin2;
    a * ((cos2 + b2 * b2sin2) / (cos2 + b2sin2)).sqrt()
}

/// PROJ's `geocent` as the `proj` app runs it: `P->fwd` is the identity on radians, and the
/// output is scaled by the frame's units (`fwd_finalize`, `CARTESIAN`).
struct GeocentIdentity {
    frame: Frame,
}

impl UnitForward for GeocentIdentity {
    fn lam0(&self) -> f64 {
        self.frame.lam0
    }

    fn unit_forward(&self, lam: f64, phi: f64) -> Result<(f64, f64), TransformError> {
        Ok((lam, phi))
    }

    fn unit_inverse(&self, x: f64, y: f64) -> Result<(f64, f64), TransformError> {
        Ok((x, y))
    }
}

impl Step for GeocentIdentity {
    fn forward(&self, coord: Coord) -> Result<Coord, TransformError> {
        let (lam, phi) = prepare_forward(&self.frame, coord.x, coord.y)?;
        Ok(Coord {
            x: self.frame.fr_meter * lam,
            y: self.frame.fr_meter * phi,
            z: self.frame.fr_meter * coord.z,
            t: coord.t,
        })
    }

    fn inverse(&self, coord: Coord) -> Result<Coord, TransformError> {
        let mut phi = self.frame.to_meter * coord.y;
        if self.frame.geoc {
            phi = geographic_to_geocentric(phi, self.frame.factor_one_es);
        }
        let mut lam = self.frame.to_meter * coord.x + self.frame.from_greenwich + self.frame.lam0;
        if !self.frame.over {
            lam = adjlon(lam);
        }
        Ok(Coord {
            x: lam,
            y: phi,
            z: self.frame.vto_meter * (self.frame.to_meter * coord.z) - self.frame.z0,
            t: coord.t,
        })
    }

    fn input_kind(&self) -> IoKind {
        IoKind::Angular
    }

    fn output_kind(&self) -> IoKind {
        IoKind::Cartesian
    }

    fn distance_ellipsoid(&self) -> (f64, f64) {
        (self.frame.earth.a(), self.frame.earth.es())
    }

    fn unit_projection(&self) -> Option<UnitProjection<'_>> {
        Some(UnitProjection {
            frame: &self.frame,
            forward: self,
        })
    }
}

struct LongLat {
    frame: Frame,
}

impl Step for LongLat {
    fn forward(&self, coord: Coord) -> Result<Coord, TransformError> {
        let (lam, phi) = prepare_forward(&self.frame, coord.x, coord.y)?;
        Ok(Coord {
            x: wrap_longitude(self.frame.lon_wrap, lam),
            y: phi,
            z: self.frame.vfr_meter * (coord.z + self.frame.z0),
            t: coord.t,
        })
    }

    fn inverse(&self, coord: Coord) -> Result<Coord, TransformError> {
        let mut phi = coord.y;
        if self.frame.geoc {
            phi = geographic_to_geocentric(phi, self.frame.factor_one_es);
        }
        let mut lam = coord.x + self.frame.from_greenwich + self.frame.lam0;
        if !self.frame.over {
            lam = adjlon(lam);
        }
        Ok(Coord {
            x: lam,
            y: phi,
            z: self.frame.vto_meter * coord.z - self.frame.z0,
            t: coord.t,
        })
    }

    fn input_kind(&self) -> IoKind {
        IoKind::Angular
    }

    fn output_kind(&self) -> IoKind {
        IoKind::Angular
    }

    fn distance_ellipsoid(&self) -> (f64, f64) {
        (self.frame.earth.a(), self.frame.earth.es())
    }
}

struct PipeStep {
    /// The `+proj=` name: PROJ's `short_name`, which prefixes the lines the step logs.
    name: String,
    inverted: bool,
    omit_fwd: bool,
    omit_inv: bool,
    inner: std::sync::Arc<dyn Step>,
}

struct Pipeline {
    /// The units of the first step and of the last one (`step_kinds`).
    reads: IoKind,
    writes: IoKind,
    /// The steps as the definition lists them.
    steps: Vec<PipeStep>,
    /// What runs, forward and inverse (`plan`): the steps with their affine runs folded.
    forward_plan: Vec<plan::Exec>,
    inverse_plan: Vec<plan::Exec>,
    stack: Mutex<PipelineStack>,
    uses_stack: bool,
    /// A slice can go through each direction at once: see `plan::stack_balanced`.
    batch_stack_forward: bool,
    batch_stack_inverse: bool,
    a: f64,
    es: f64,
}

impl Pipeline {
    fn lock_stack(&self) -> std::sync::MutexGuard<'_, PipelineStack> {
        self.stack
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
    }
}

impl Step for Pipeline {
    fn pipeline_failure(&self, coord: Coord, inverse_chain: bool) -> Option<Option<String>> {
        Some(failure_log::pipeline_failure(
            &self.steps,
            coord,
            inverse_chain,
        ))
    }

    /// The plan, when no step reads the coordinate stack: that state is per point.
    #[cfg(feature = "gpu")]
    fn lower_gpu(&self, way: crate::proj::Direction, program: &mut crate::gpu::GpuProgram) -> bool {
        if self.uses_stack {
            return false;
        }
        let plan = if way == crate::proj::Direction::Inverse {
            &self.inverse_plan
        } else {
            &self.forward_plan
        };
        plan::lower_gpu(plan, program)
    }

    fn forward(&self, coord: Coord) -> Result<Coord, TransformError> {
        if !self.uses_stack {
            return plan::run(&self.forward_plan, coord);
        }
        plan::run_in_pipeline(&self.forward_plan, coord, &mut self.lock_stack())
    }

    fn inverse(&self, coord: Coord) -> Result<Coord, TransformError> {
        if !self.uses_stack {
            return plan::run(&self.inverse_plan, coord);
        }
        plan::run_in_pipeline(&self.inverse_plan, coord, &mut self.lock_stack())
    }

    /// Step by step over the whole slice, so a step with a vector path sees all the points at
    /// once. A `push` or `pop` runs over the slice too (`plan::BatchStack`). A pipeline whose
    /// stack is read by another kind of step, or whose pushes and pops do not pair up (the stack
    /// then carries values from one point to the next), sends the points through one at a time.
    // verus-mirror:start pipeline_forward_batch
    fn forward_batch(&self, coords: &mut [Coord], failed: &mut [Option<TransformError>]) {
        if self.uses_stack && !self.batch_stack_forward {
            for (coord, failed) in coords.iter_mut().zip(failed) {
                if failed.is_none() {
                    match self.forward(*coord) {
                        Ok(out) => *coord = out,
                        Err(error) => *failed = Some(error),
                    }
                }
            }
            return;
        }
        plan::run_batch(&self.forward_plan, coords, failed);
    }
    // verus-mirror:end pipeline_forward_batch

    // verus-mirror:start pipeline_inverse_batch
    fn inverse_batch(&self, coords: &mut [Coord], failed: &mut [Option<TransformError>]) {
        if self.uses_stack && !self.batch_stack_inverse {
            for (coord, failed) in coords.iter_mut().zip(failed) {
                if failed.is_none() {
                    match self.inverse(*coord) {
                        Ok(out) => *coord = out,
                        Err(error) => *failed = Some(error),
                    }
                }
            }
            return;
        }
        plan::run_batch(&self.inverse_plan, coords, failed);
    }
    // verus-mirror:end pipeline_inverse_batch

    fn input_kind(&self) -> IoKind {
        self.reads
    }

    fn output_kind(&self) -> IoKind {
        self.writes
    }

    fn distance_ellipsoid(&self) -> (f64, f64) {
        (self.a, self.es)
    }
}

fn build_pipeline(
    definition: &str,
    over: ForceOver,
    unknown: UnknownKeys,
) -> Result<Pipeline, CreateError> {
    let parts = split_pipeline(definition);
    // verus-mirror:start engine_pipeline_header
    if !parts[0].contains("proj=pipeline") || step_precedes_pipeline(definition) {
        return Err(CreateError::Syntax(
            "+step found outside pipeline".to_owned(),
        ));
    }
    if parts.len() < 2 {
        return Err(CreateError::rejected(
            crate::errno::PROJ_ERR_INVALID_OP_WRONG_SYNTAX,
            "",
        ));
    }
    // `pipeline.cpp:439-452`: the header may not name an operation.
    let header = proj_words::words(&parts[0]);
    // verus-mirror:end engine_pipeline_header
    let header_words: Vec<&str> = header
        .iter()
        .map(|word| word.trim_start_matches('+'))
        .collect();
    if header_words
        .iter()
        .filter(|word| word.starts_with("proj="))
        .count()
        > 1
    {
        return Err(CreateError::rejected(
            crate::errno::PROJ_ERR_INVALID_OP_WRONG_SYNTAX,
            "Pipeline: proj= operator before first step not allowed",
        ));
    }
    if header_words.iter().any(|word| word.starts_with("o_proj=")) {
        return Err(CreateError::rejected(
            crate::errno::PROJ_ERR_INVALID_OP_WRONG_SYNTAX,
            "Pipeline: o_proj= operator before first step not allowed",
        ));
    }
    let mut header_params = Params::parse(&parts[0])?;
    header_params.switch("over")?;
    header_params.switch("geoc")?;
    if over == ForceOver::Yes {
        // Each step inherits the header's parameters below, so every projection step gets `over`.
        header_params.append("over", true);
    }
    let frame = Frame::from_params(&header_params).unwrap_or_else(|_| {
        Frame::from_params(&Params::parse("+proj=pipeline +ellps=GRS80").expect("GRS80 pipeline"))
            .expect("GRS80 frame")
    });
    let mut steps = Vec::new();
    for chunk in parts.iter().skip(1) {
        let mut step_params = Params::parse(chunk)?;
        for (key, value) in header_params.pairs() {
            if key == "proj" || key == "step" || key == "inv" {
                continue;
            }
            if !step_params.flag(&key) {
                let text = match value {
                    Some(value) => format!("{key}={value}"),
                    None => key,
                };
                step_params.append(&text, true);
            }
        }
        prepare_params(&mut step_params)?;
        let inverted = has_inv(chunk);
        let omit_fwd = step_params.switch("omit_fwd")?;
        let omit_inv = step_params.switch("omit_inv")?;
        let name = step_params.text("proj").unwrap_or("").to_owned();
        if name == "pipeline" {
            return Err(CreateError::Syntax(
                "nested pipeline not supported".to_owned(),
            ));
        }
        if name.is_empty() {
            return Err(CreateError::MissingArgument("proj"));
        }
        let step_frame = Frame::from_params(&step_params)?;
        let step = finish_step(&name, &step_params, &step_frame, unknown)?;
        steps.push(PipeStep {
            name: name.clone(),
            inverted,
            omit_fwd,
            omit_inv,
            inner: step,
        });
    }
    // `+inv` on the pipeline inverts the whole chain: reverse order and toggle
    // each step. A step that already carries `+inv` is toggled back.
    // `omit_fwd` and `omit_inv` name the direction the caller asks for: they stay.
    if has_inv(&parts[0]) {
        steps.reverse();
        for step in &mut steps {
            step.inverted = !step.inverted;
        }
    }
    if steps.is_empty() {
        return Err(CreateError::rejected(
            crate::errno::PROJ_ERR_INVALID_OP_WRONG_SYNTAX,
            "",
        ));
    }
    // `pipeline.cpp:533-555`: a step run inverted needs an inverse ("Inverse operation for %s is
    // not available"). The probe reads no grid.
    for step in &steps {
        if step.omit_fwd || !step.inverted || step.inner.needs_pipeline_stack() {
            continue;
        }
        let probe = crate::network::with_inverse_probe(|| step.inner.inverse(Coord::xy(0.0, 0.0)));
        if matches!(probe, Err(TransformError::NoInverse)) {
            return Err(CreateError::NoInverse(step.name.clone()));
        }
    }
    let uses_stack = steps.iter().any(|step| step.inner.needs_pipeline_stack());
    let kinds = step_kinds(&steps);
    for (index, pair) in kinds.windows(2).enumerate() {
        if !kinds_compatible(pair[0].1, pair[1].0) {
            return Err(CreateError::rejected(
                crate::errno::PROJ_ERR_INVALID_OP_WRONG_SYNTAX,
                format!(
                    "Pipeline: Mismatched units between step {} and {}",
                    index + 1,
                    index + 2
                ),
            ));
        }
    }
    let forward_plan = plan::plan(&steps, false);
    let inverse_plan = plan::plan(&steps, true);
    Ok(Pipeline {
        batch_stack_forward: plan::stack_balanced(&forward_plan),
        batch_stack_inverse: plan::stack_balanced(&inverse_plan),
        forward_plan,
        inverse_plan,
        reads: kinds.first().map_or(IoKind::Any, |kind| kind.0),
        writes: kinds.last().map_or(IoKind::Any, |kind| kind.1),
        steps,
        stack: Mutex::new(PipelineStack::new()),
        uses_stack,
        a: frame.earth.a(),
        es: frame.earth.es(),
    })
}

/// The word `inv` alone: `inv=F` is another word to PROJ.
fn has_inv(definition: &str) -> bool {
    has_word(definition, &["inv"])
}

fn has_word(definition: &str, wanted: &[&str]) -> bool {
    proj_words::words(definition)
        .iter()
        .any(|word| wanted.contains(&word.trim_start_matches('+')))
}

fn step_precedes_pipeline(definition: &str) -> bool {
    let words = proj_words::words(definition);
    let tokens: Vec<&str> = words
        .iter()
        .map(|token| token.trim_start_matches('+'))
        .collect();
    let step = tokens.iter().position(|token| *token == "step");
    let pipeline = tokens
        .iter()
        .position(|token| token.starts_with("proj=pipeline"));
    match (step, pipeline) {
        (Some(step_at), Some(pipeline_at)) => step_at < pipeline_at,
        (Some(_), None) => true,
        _ => false,
    }
}

fn kinds_compatible(left: IoKind, right: IoKind) -> bool {
    left == IoKind::Any || right == IoKind::Any || left == right
}

/// What each step reads and writes. A step without a unit on both sides takes the one of the step after it, else of the step
/// before it (`pipeline.cpp:571-609`). One that has a unit on a single side, as `unitconvert` from grads to radians, keeps the
/// other side unknown.
fn step_kinds(steps: &[PipeStep]) -> Vec<(IoKind, IoKind)> {
    const UNKNOWN: (IoKind, IoKind) = (IoKind::Any, IoKind::Any);
    let mut kinds: Vec<(IoKind, IoKind)> = steps
        .iter()
        .map(|step| {
            let inner = step.inner.as_ref();
            (
                kind_in(step.inverted, inner),
                kind_out(step.inverted, inner),
            )
        })
        .collect();
    for index in (1..kinds.len()).rev() {
        if kinds[index - 1] == UNKNOWN {
            kinds[index - 1] = (kinds[index].0, kinds[index].0);
        }
    }
    for index in 1..kinds.len() {
        if kinds[index] == UNKNOWN {
            kinds[index] = (kinds[index - 1].1, kinds[index - 1].1);
        }
    }
    kinds
}

fn kind_in(inverted: bool, step: &dyn Step) -> IoKind {
    if inverted {
        step.output_kind()
    } else {
        step.input_kind()
    }
}

fn kind_out(inverted: bool, step: &dyn Step) -> IoKind {
    if inverted {
        step.input_kind()
    } else {
        step.output_kind()
    }
}

fn split_pipeline(definition: &str) -> Vec<String> {
    let mut parts = vec![String::new()];
    for token in proj_words::split(&proj_words::shrink(definition)) {
        if token.trim_start_matches('+') == "step" {
            parts.push(String::new());
            continue;
        }
        let last = parts
            .last_mut()
            .expect("pipeline parts always has one string");
        if !last.is_empty() {
            last.push(' ');
        }
        last.push_str(&token);
    }
    parts.retain(|part| !part.is_empty());
    parts
}

/// Geodesic-scale distance between two radian positions, plus height.
#[must_use]
pub fn lpz_dist(a: f64, es: f64, left: Coord, right: Coord) -> f64 {
    if !left.x.is_finite() || !right.x.is_finite() {
        return f64::INFINITY;
    }
    let phi = 0.5 * (left.y + right.y);
    let sinphi = phi.sin();
    let one = 1.0 - es * sinphi * sinphi;
    let meridional = a * (1.0 - es) / (one * one.sqrt());
    let parallel = a * phi.cos() / one.sqrt();
    let east = adjlon(right.x - left.x) * parallel;
    let north = (right.y - left.y) * meridional;
    (east * east + north * north + (right.z - left.z).powi(2)).sqrt()
}

/// Euclidean distance, ignoring time.
#[must_use]
pub fn xyz_dist(left: Coord, right: Coord) -> f64 {
    let dx = left.x - right.x;
    let dy = left.y - right.y;
    let dz = left.z - right.z;
    (dx * dx + dy * dy + dz * dz).sqrt()
}

/// Read a PROJ number. Underscores between digits are ignored.
#[must_use]
// verus-mirror:start engine_proj_number
pub(crate) fn proj_number(text: &str) -> Option<f64> {
    let text = text.trim();
    if text.is_empty() {
        return None;
    }
    let mut filtered = String::new();
    for ch in text.chars() {
        if ch != '_' {
            filtered.push(ch);
        }
    }
    let mut end = 0;
    let bytes = filtered.as_bytes();
    if bytes.first() == Some(&b'+') || bytes.first() == Some(&b'-') {
        end = 1;
    }
    let mut saw_digit = false;
    let mut saw_dot = false;
    while end < bytes.len() {
        match bytes[end] {
            b'0'..=b'9' => {
                saw_digit = true;
                end += 1;
            }
            b'.' if !saw_dot => {
                saw_dot = true;
                end += 1;
            }
            b'e' | b'E' if saw_digit => {
                end += 1;
                if end < bytes.len() && (bytes[end] == b'+' || bytes[end] == b'-') {
                    end += 1;
                }
                let exp = end;
                while end < bytes.len() && bytes[end].is_ascii_digit() {
                    end += 1;
                }
                if end == exp {
                    end -= 1;
                    if bytes.get(end) == Some(&b'+') || bytes.get(end) == Some(&b'-') {
                        end -= 1;
                    }
                }
                break;
            }
            _ => break,
        }
    }
    // C's `strtod` reads `0x10` as 16.
    let digits = filtered.trim_start_matches(['+', '-']);
    let hexadecimal = digits.starts_with("0x") || digits.starts_with("0X");
    if !saw_digit || hexadecimal {
        return None;
    }
    filtered[..end].parse().ok()
}
// verus-mirror:end engine_proj_number

/// Decimal degrees, including a DMS suffix. The sign of a trailing hemisphere wins.
#[must_use]
pub(crate) fn parse_dms_degrees(text: &str) -> Option<f64> {
    assemble_dms(text.trim())
}

// verus-mirror:start engine_assemble_dms
fn assemble_dms(text: &str) -> Option<f64> {
    let (signed, rest) = take_number(text.trim())?;
    let sign = if signed.is_sign_negative() { -1.0 } else { 1.0 };
    let mut degrees = signed.abs();
    let rest = rest.trim_start();
    if rest.is_empty() {
        return Some(signed);
    }
    let bytes = rest.as_bytes();
    if bytes[0] != b'd' && bytes[0] != b'D' {
        return hemisphere_only(signed, rest);
    }
    let mut cursor = rest[1..].trim_start();
    if let Some((minutes, next)) = take_number(cursor) {
        degrees += minutes.abs() / 60.0;
        cursor = next.trim_start();
        if cursor.starts_with('\'') || cursor.starts_with('m') || cursor.starts_with('M') {
            cursor = cursor[1..].trim_start();
        }
        if let Some((seconds, next)) = take_number(cursor) {
            degrees += seconds.abs() / 3600.0;
            cursor = next.trim_start();
            // A lone `S` is south, not the seconds marker. `45.6S` is the gie case.
            if cursor.starts_with('"')
                || ((cursor.starts_with('s') || cursor.starts_with('S'))
                    && hemisphere(cursor).is_none())
            {
                cursor = cursor[1..].trim_start();
            }
        }
    }
    if let Some(hemi) = hemisphere(cursor) {
        return Some(degrees.abs() * hemi);
    }
    if !cursor.is_empty() {
        return None;
    }
    Some(degrees * sign)
}
// verus-mirror:end engine_assemble_dms

fn hemisphere_only(signed: f64, rest: &str) -> Option<f64> {
    hemisphere(rest).map(|hemi| signed.abs() * hemi)
}

fn hemisphere(text: &str) -> Option<f64> {
    match text.trim() {
        "" => None,
        "N" | "n" | "E" | "e" => Some(1.0),
        "S" | "s" | "W" | "w" => Some(-1.0),
        _ => None,
    }
}

// verus-mirror:start engine_take_number
fn take_number(text: &str) -> Option<(f64, &str)> {
    let trimmed = text.trim_start();
    let offset = text.len() - trimmed.len();
    let mut end = 0;
    let bytes = trimmed.as_bytes();
    if bytes.first() == Some(&b'+') || bytes.first() == Some(&b'-') {
        end = 1;
    }
    let mut saw = false;
    let mut dot = false;
    while end < bytes.len() {
        match bytes[end] {
            b'0'..=b'9' => {
                saw = true;
                end += 1;
            }
            b'_' => end += 1,
            b'.' if !dot => {
                dot = true;
                end += 1;
            }
            b'e' | b'E' if saw => {
                let mark = end;
                end += 1;
                if end < bytes.len() && (bytes[end] == b'+' || bytes[end] == b'-') {
                    end += 1;
                }
                let exp = end;
                while end < bytes.len() && bytes[end].is_ascii_digit() {
                    end += 1;
                }
                if end == exp {
                    end = mark;
                }
                break;
            }
            _ => break,
        }
    }
    if !saw {
        return None;
    }
    let value = proj_number(&trimmed[..end])?;
    Some((value, &text[offset + end..]))
}
// verus-mirror:end engine_take_number

/// Parse one gie coordinate token list into up to four values.
///
/// # Errors
///
/// Returns nothing when fewer than two numbers are present. Callers treat that
/// as a malformed expectation.
// verus-mirror:start engine_parse_gie_coord
pub fn parse_gie_coord(text: &str) -> Option<(Coord, usize)> {
    let mut coord = Coord {
        x: 0.0,
        y: 0.0,
        z: 0.0,
        t: 0.0,
    };
    let mut count = 0;
    for token in text.split_whitespace() {
        if count == 4 {
            break;
        }
        let value = if token == "HUGE_VAL" {
            f64::INFINITY
        } else if token.eq_ignore_ascii_case("nan") {
            f64::NAN
        } else if token.contains('d')
            || token.contains('D')
            || token.contains('\'')
            || token.contains('"')
        {
            let Some(parsed) = assemble_dms(token) else {
                break;
            };
            parsed
        } else {
            let Some(parsed) = proj_number(token) else {
                break;
            };
            parsed
        };
        match count {
            0 => coord.x = value,
            1 => coord.y = value,
            2 => coord.z = value,
            _ => coord.t = value,
        }
        count += 1;
    }
    if count < 2 {
        None
    } else {
        Some((coord, count))
    }
}
// verus-mirror:end engine_parse_gie_coord

/// Build a classic step from a kernel. Projection modules use this.
pub(crate) fn classic_step<K: Kernel + 'static>(frame: &Frame, kernel: K) -> Box<dyn Step> {
    Box::new(Classic::new(frame.clone(), kernel))
}

/// [`classic_step`] with a vector path (`ProjectedBatch`, zero origin).
pub(crate) fn classic_step_batch<K: Kernel + 'static>(
    frame: &Frame,
    kernel: K,
    batch: impl ProjectedBatch + 'static,
) -> Box<dyn Step> {
    Box::new(Classic::new(frame.clone(), kernel).with_batch(batch))
}

/// Shared authalic helpers re-exported for projection modules.
pub(crate) use crate::projmath::{
    authalic_inverse as authalic_lat_inverse, authalic_q, msfn as proj_msfn,
};

#[cfg(kani)]
#[path = "../formal/kani/engine.rs"]
mod kani_proofs;

#[cfg(test)]
mod tests {
    use super::*;

    /// A vector path that is not the projection's: `7, 9` for a point east of the meridian and
    /// `NaN` (a refused point) for one on it or west of it. A value that cannot come from the scalar
    /// closures below proves which path produced it.
    struct MarkedBatch;

    impl ProjectedBatch for MarkedBatch {
        fn forward(&self, lon_rad: &[f64], _: &[f64], east: &mut [f64], north: &mut [f64]) {
            for (slot, lon) in lon_rad.iter().enumerate() {
                let (e, n) = if *lon <= 0.0 {
                    (f64::NAN, f64::NAN)
                } else {
                    (7.0, 9.0)
                };
                east[slot] = e;
                north[slot] = n;
            }
        }

        fn inverse(&self, east: &[f64], _: &[f64], lon_deg: &mut [f64], lat_deg: &mut [f64]) {
            for (slot, e) in east.iter().enumerate() {
                let (lon, lat) = if *e < 0.0 {
                    (f64::NAN, f64::NAN)
                } else {
                    (7.0, 9.0)
                };
                lon_deg[slot] = lon;
                lat_deg[slot] = lat;
            }
        }
    }

    /// A kernel that answers `1, 2` in units of the semi-major axis forward, and `3°, 4°`
    /// inverse, and refuses the meridian itself, so a refused point has an error.
    struct MarkedKernel;

    impl Kernel for MarkedKernel {
        fn forward(&self, lam: f64, _: f64) -> Result<(f64, f64), TransformError> {
            if lam == 0.0 {
                Err(TransformError::OutsideDomain)
            } else {
                Ok((1.0, 2.0))
            }
        }

        fn inverse(&self, _: f64, _: f64) -> Result<(f64, f64), TransformError> {
            Ok((3.0_f64.to_radians(), 4.0_f64.to_radians()))
        }
    }

    /// The `Classic` frame of `+proj=merc +ellps=GRS80`, around the marked kernel and the marked
    /// vector path.
    fn marked_step() -> Classic<MarkedKernel> {
        let frame = Frame::from_params(&Params::parse("+proj=merc +ellps=GRS80").expect("params"))
            .expect("frame");
        Classic::new(frame, MarkedKernel).with_batch(MarkedBatch)
    }

    /// What the scalar kernel gives through the frame: `1, 2` times the semi-major axis.
    fn scalar_answer(step: &Classic<MarkedKernel>) -> (f64, f64) {
        let a = step.frame.earth.a();
        (a, 2.0 * a)
    }

    #[test]
    fn a_classic_step_with_a_vector_path_uses_it_for_a_slice() {
        let step = marked_step();
        let mut coords = [Coord::xy(0.5, 0.1), Coord::xy(0.7, 0.2)];
        let mut failed = [None, None];
        step.forward_batch(&mut coords, &mut failed);
        assert_eq!(failed, [None, None]);
        // `7, 9` is the vector path's: the scalar kernel gives `a, 2a`.
        assert_eq!((coords[0].x, coords[0].y), (7.0, 9.0));
        assert_eq!((coords[1].x, coords[1].y), (7.0, 9.0));
        // One point at a time takes the scalar path.
        let one = step.forward(Coord::xy(0.5, 0.1)).expect("one point");
        assert_eq!((one.x, one.y), scalar_answer(&step));
    }

    #[test]
    fn a_point_the_vector_path_refuses_gets_the_scalar_answer_or_its_error() {
        let step = marked_step();
        // West of the meridian: the vector path writes NaN, the scalar kernel answers `a, 2a`.
        // On the meridian: NaN again, and the scalar kernel refuses with its own error.
        let mut coords = [
            Coord::xy(-0.5, 0.1),
            Coord::xy(0.0, 0.1),
            Coord::xy(0.5, 0.1),
        ];
        let mut failed = [None, None, None];
        step.forward_batch(&mut coords, &mut failed);
        assert_eq!((coords[0].x, coords[0].y), scalar_answer(&step));
        assert_eq!(failed[0], None);
        assert_eq!(failed[1], Some(TransformError::OutsideDomain));
        assert_eq!((coords[2].x, coords[2].y), (7.0, 9.0));
    }

    #[test]
    fn a_point_already_failed_is_not_transformed_again() {
        let step = marked_step();
        let mut coords = [Coord::xy(0.5, 0.1), Coord::xy(0.6, 0.1)];
        let mut failed = [Some(TransformError::NonFinite), None];
        step.forward_batch(&mut coords, &mut failed);
        assert_eq!(
            (coords[0].x, coords[0].y),
            (0.5, 0.1),
            "the failed point is untouched"
        );
        assert_eq!(
            failed[0],
            Some(TransformError::NonFinite),
            "its error is kept"
        );
        assert_eq!((coords[1].x, coords[1].y), (7.0, 9.0));
    }

    #[test]
    fn the_inverse_of_a_classic_step_uses_the_vector_path_too() {
        let step = marked_step();
        // `to_meter` is 1: east 5 reaches the vector path, east -5 is refused (`NaN`) and falls
        // back to the scalar kernel, which answers 3°, 4°.
        let mut coords = [Coord::xy(5.0, 1.0), Coord::xy(-5.0, 1.0)];
        let mut failed = [None, None];
        step.inverse_batch(&mut coords, &mut failed);
        assert!((coords[0].x - 7.0_f64.to_radians()).abs() < 1e-15);
        assert!((coords[0].y - 9.0_f64.to_radians()).abs() < 1e-15);
        assert!((coords[1].x - 3.0_f64.to_radians()).abs() < 1e-15);
        assert!((coords[1].y - 4.0_f64.to_radians()).abs() < 1e-15);
        assert_eq!(failed, [None, None]);
    }

    #[test]
    fn a_pipeline_runs_each_step_over_the_whole_slice() {
        let op = Operation::create(
            "+proj=pipeline +step +proj=unitconvert +xy_in=deg +xy_out=rad \
             +step +proj=utm +zone=31 +ellps=WGS84",
        )
        .expect("pipeline");
        let inputs = [
            (2.0, 49.0),
            (3.0, 45.0),
            (91.0, 0.0),
            (4.0, 91.0),
            (5.0, 50.0),
        ];
        let mut coords: Vec<Coord> = inputs.iter().map(|&(x, y)| Coord::xy(x, y)).collect();
        let mut failed = vec![None; coords.len()];
        op.forward_batch(&mut coords, &mut failed);
        for (index, &(x, y)) in inputs.iter().enumerate() {
            match op.forward(Coord::xy(x, y)) {
                Ok(want) => {
                    assert_eq!(failed[index], None, "point {index}");
                    assert!((coords[index].x - want.x).abs() < 1e-7, "point {index}");
                    assert!((coords[index].y - want.y).abs() < 1e-7, "point {index}");
                }
                // A point that fails in the pipeline has the error of the first failing step.
                Err(error) => assert_eq!(failed[index], Some(error), "point {index}"),
            }
        }
        assert!(failed.iter().any(Option::is_some), "the bad points failed");
    }

    #[test]
    fn aea_grs80_matches_the_first_builtins_point() {
        let op = Operation::create("+proj=aea +ellps=GRS80 +lat_1=0 +lat_2=2").expect("aea");
        let got = op
            .forward(Coord::xy(2.0_f64.to_radians(), 1.0_f64.to_radians()))
            .expect("forward");
        assert!((got.x - 222_571.608_757_106).abs() < 1e-6, "{}", got.x);
        assert!((got.y - 110_653.326_743_030).abs() < 1e-6, "{}", got.y);
    }

    #[test]
    fn unknown_proj_is_an_error() {
        let error = Operation::create("+proj=not_a_projection").expect_err("unknown");
        assert!(matches!(error, CreateError::UnknownProj(_)));
    }

    #[test]
    fn dms_and_underscores() {
        assert!((parse_dms_degrees("17d40'W").expect("ferro") + 17.0 + 40.0 / 60.0).abs() < 1e-12);
        assert!((proj_number("10_018_754.1714").expect("num") - 10_018_754.171_4).abs() < 1e-6);
    }

    #[test]
    fn r_lat_matches_ellipsoid_gie_and_r_c_reads_lat_0() {
        let point = Coord::xy(12.0_f64.to_radians(), 55.0_f64.to_radians());
        let arithmetic = Operation::create("+proj=merc +ellps=GRS80 +R_lat_a=60").expect("R_lat_a");
        let got = arithmetic.forward(point).expect("forward");
        assert!((got.x - 1_338_073.743_626_891_9).abs() < 1e-8, "{}", got.x);
        assert!((got.y - 7_374_210.092_480_332_6).abs() < 1e-8, "{}", got.y);
        let geometric = Operation::create("+proj=merc +ellps=GRS80 +R_lat_g=60").expect("R_lat_g");
        let got = geometric.forward(point).expect("forward");
        assert!((got.x - 1_338_073.269_610_159_3).abs() < 1e-8, "{}", got.x);
        assert!((got.y - 7_374_207.480_143_763_1).abs() < 1e-8, "{}", got.y);
        let collapsed = Operation::create("+proj=merc +a=1E77 +R_lat_a=90 +b=1");
        assert!(
            matches!(collapsed, Err(CreateError::NoShape)),
            "{collapsed:?}"
        );
        let at_origin = Operation::create("+proj=merc +R_C +ellps=WGS84").expect("R_C");
        let at_45 = Operation::create("+proj=merc +R_C +ellps=WGS84 +lat_0=45").expect("R_C lat");
        let sample = Coord::xy(2.0_f64.to_radians(), 49.0_f64.to_radians());
        let origin = at_origin.forward(sample).expect("origin");
        let shifted = at_45.forward(sample).expect("lat_0");
        // The conformal sphere has the radius sqrt(M N): the semi-minor axis at the equator, more
        // at 45 degrees. PROJ computes it before it reads `lat_0`, and always takes the equator.
        let (a, rf) = (6_378_137.0_f64, 298.257_223_563_f64);
        let es = (2.0 - 1.0 / rf) / rf;
        let at_equator = a * (1.0 - es).sqrt();
        let growth = 1.0 / (1.0 - 0.5 * es);
        assert!((origin.x - 2.0_f64.to_radians() * at_equator).abs() < 1e-6);
        assert!((shifted.x - origin.x * growth).abs() < 1e-6);
        assert!((shifted.y - origin.y * growth).abs() < 1e-6);
    }

    #[test]
    fn pipeline_omit_skips_only_the_named_direction() {
        let merc = Operation::create("+proj=merc +ellps=WGS84").expect("merc");
        let input = Coord::xy(0.2, 0.3);
        let projected = merc.forward(input).expect("merc forward");
        let omit_fwd = Operation::create("+proj=pipeline +step +proj=merc +ellps=WGS84 +omit_fwd")
            .expect("omit_fwd");
        let skipped = omit_fwd.forward(input).expect("omit forward");
        assert!((skipped.x - input.x).abs() < 1e-15);
        assert!((skipped.y - input.y).abs() < 1e-15);
        let back = omit_fwd.inverse(projected).expect("omit_fwd inverse");
        assert!((back.x - input.x).abs() < 1e-9);
        assert!((back.y - input.y).abs() < 1e-9);
    }
}
