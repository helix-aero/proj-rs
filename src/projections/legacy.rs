//! cs2cs-style modifiers on a classic operation.
//!
//! PROJ `cs2cs_emulation_setup` in `src/create.cpp` attaches `hgridshift`,
//! `helmert`, `cart`, `vgridshift`, and `axisswap` around the projection.
//! Forward order is the one in `src/fwd.cpp`: horizontal datum, geoid, the
//! projection, then axis order. Inverse is `src/inv.cpp`.

use crate::engine::{
    geographic_to_geocentric, prepare_forward, Coord, CreateError, Frame, IoKind, Operation,
    Params, Prepare, Step, TransformError,
};
use crate::Ellipsoid;

type SharedStep = std::sync::Arc<dyn Step>;

struct DatumCart {
    wgs84: SharedStep,
    local: SharedStep,
    helmert: Option<SharedStep>,
}

pub(super) struct Legacy {
    inner: SharedStep,
    horizontal: Option<SharedStep>,
    datum: Option<DatumCart>,
    vertical: Option<SharedStep>,
    axis: Option<SharedStep>,
    prepare: Prepare,
    /// `fwd_prepare` up to the datum shift: the range of the angles, `over` and `geoc`.
    entry: Frame,
    in_kind: IoKind,
    out_kind: IoKind,
    a: f64,
    es: f64,
}

pub(super) fn applies(params: &Params, frame: &Frame) -> bool {
    if params.flag("break_cs2cs_recursion") {
        return false;
    }
    changes_datum(params, frame)
        || params.flag("nadgrids")
        || params.flag("geoidgrids")
        || swapped(params)
}

/// `cs2cs_emulation_setup` (`create.cpp`) ignores a zero `+towgs84` on the WGS84 ellipsoid.
fn changes_datum(params: &Params, frame: &Frame) -> bool {
    if !params.flag("towgs84") {
        return false;
    }
    let shift = super::datum_ops::towgs84_values(params.text("towgs84").unwrap_or(""));
    !(wgs84_earth(frame.earth) && shift.is_ok_and(|shift| shift.iter().all(|value| *value == 0.0)))
}

fn swapped(params: &Params) -> bool {
    params.text("axis").is_some_and(|text| text != "enu")
}

pub(super) fn wrap(
    name: &str,
    inner: SharedStep,
    params: &Params,
    frame: &Frame,
) -> Result<SharedStep, CreateError> {
    let horizontal = if params.flag("nadgrids") {
        let grids = params.text("nadgrids").unwrap_or("");
        if grids.is_empty() {
            return Err(CreateError::IllegalValue("nadgrids"));
        }
        Some(open(&format!("+proj=hgridshift +grids={}", quoted(grids)))?)
    } else {
        None
    };
    // PROJ makes no WGS84 cart for `geocent` (`create.cpp`) and hands angles to the Helmert step:
    // its `+towgs84` is left out here.
    let datum = if horizontal.is_none() && params.flag("towgs84") && name != "geocent" {
        datum_cart(params, frame)?
    } else {
        None
    };
    let vertical = if params.flag("geoidgrids") {
        let grids = params.text("geoidgrids").unwrap_or("");
        if grids.is_empty() {
            return Err(CreateError::IllegalValue("geoidgrids"));
        }
        Some(open(&format!("+proj=vgridshift +grids={}", quoted(grids)))?)
    } else {
        None
    };
    let axis = if let Some(text) = params.text("axis") {
        if text == "enu" {
            None
        } else {
            Some(open(&format!("+proj=axisswap +axis={text}"))?)
        }
    } else {
        None
    };
    if name == "axisswap" {
        // It skips the preparation and the finalization, but its grids must exist.
        return Ok(inner);
    }
    let in_kind = inner.input_kind();
    let out_kind = inner.output_kind();
    let (a, es) = inner.distance_ellipsoid();
    Ok(std::sync::Arc::from(Legacy {
        inner,
        horizontal,
        datum,
        vertical,
        axis,
        prepare: if name == "unitconvert" {
            Prepare::Skip
        } else {
            Prepare::Run
        },
        entry: Frame {
            lam0: 0.0,
            from_greenwich: 0.0,
            ..frame.clone()
        },
        in_kind,
        out_kind,
        a,
        es,
    }))
}

fn open(definition: &str) -> Result<SharedStep, CreateError> {
    Ok(Operation::create(&format!("{definition} +break_cs2cs_recursion"))?.step)
}

/// A name with white space is quoted, as `pj_mkparam_ws` reads it back.
fn quoted(grids: &str) -> String {
    if grids.contains(char::is_whitespace) {
        format!("\"{grids}\"")
    } else {
        grids.to_owned()
    }
}

fn datum_cart(params: &Params, frame: &Frame) -> Result<Option<DatumCart>, CreateError> {
    let packed = super::datum_ops::towgs84_values(params.text("towgs84").unwrap_or(""))?;
    let zero = packed.iter().all(|value| *value == 0.0);
    if zero && wgs84_earth(frame.earth) {
        return Ok(None);
    }
    let helmert = if zero {
        None
    } else {
        let text = params.text("towgs84").unwrap_or("");
        Some(open(&format!(
            "+proj=helmert +exact +towgs84={text} +convention=position_vector"
        ))?)
    };
    Ok(Some(DatumCart {
        wgs84: open("+proj=cart +ellps=WGS84")?,
        local: open(&format!(
            "+proj=cart +a={} +es={}",
            frame.earth.a(),
            frame.earth.es()
        ))?,
        helmert,
    }))
}

fn wgs84_earth(earth: Ellipsoid) -> bool {
    (earth.a() - 6_378_137.0).abs() < 1e-8 && (earth.es() - 0.006_694_379_990_141_3).abs() < 1e-15
}

impl Legacy {
    fn datum_forward(&self, mut coord: Coord) -> Result<Coord, TransformError> {
        if let Some(horizontal) = &self.horizontal {
            return horizontal.inverse(coord);
        }
        if let Some(datum) = &self.datum {
            coord = datum.wgs84.forward(coord)?;
            if let Some(helmert) = &datum.helmert {
                coord = helmert.inverse(coord)?;
            }
            coord = datum.local.inverse(coord)?;
        }
        Ok(coord)
    }

    fn datum_inverse(&self, mut coord: Coord) -> Result<Coord, TransformError> {
        if let Some(horizontal) = &self.horizontal {
            return horizontal.forward(coord);
        }
        if let Some(datum) = &self.datum {
            coord = datum.local.forward(coord)?;
            if let Some(helmert) = &datum.helmert {
                coord = helmert.forward(coord)?;
            }
            coord = datum.wgs84.inverse(coord)?;
        }
        Ok(coord)
    }

    /// The Helmert step of a Cartesian input (`fwd_prepare`): no grid, no change of ellipsoid.
    fn cartesian_helmert(&self) -> Option<&SharedStep> {
        self.datum
            .as_ref()
            .and_then(|datum| datum.helmert.as_ref())
            .filter(|_| self.prepare == Prepare::Run && self.in_kind == IoKind::Cartesian)
    }

    fn before_inner(&self, mut coord: Coord) -> Result<Coord, TransformError> {
        if let Some(helmert) = self.cartesian_helmert() {
            return helmert.inverse(coord);
        }
        if self.prepare == Prepare::Skip || self.in_kind != IoKind::Angular {
            return Ok(coord);
        }
        if coord.x.is_nan() || coord.y.is_nan() {
            return Ok(Coord {
                x: f64::NAN,
                y: f64::NAN,
                ..coord
            });
        }
        (coord.x, coord.y) = prepare_forward(&self.entry, coord.x, coord.y)?;
        coord = self.datum_forward(coord)?;
        if let Some(vertical) = &self.vertical {
            coord = vertical.forward(coord)?;
        }
        Ok(coord)
    }

    fn after_inner(&self, mut coord: Coord) -> Result<Coord, TransformError> {
        if self.in_kind != IoKind::Angular {
            return Ok(coord);
        }
        if let Some(vertical) = &self.vertical {
            coord = vertical.inverse(coord)?;
        }
        coord = self.datum_inverse(coord)?;
        if self.entry.geoc {
            coord.y = geographic_to_geocentric(coord.y, self.entry.factor_one_es);
        }
        Ok(coord)
    }

    /// The axis step of the inverse direction (`inv_prepare`).
    fn axis_back(&self) -> Option<&SharedStep> {
        self.axis.as_ref().filter(|_| self.prepare == Prepare::Run)
    }
}

/// The default of `Step::forward_batch`, for a step that holds the pipeline stack.
// verus-mirror:start legacy_one_by_one
fn one_by_one(
    coords: &mut [Coord],
    failed: &mut [Option<TransformError>],
    step: impl Fn(Coord) -> Result<Coord, TransformError>,
) {
    for (coord, failed) in coords.iter_mut().zip(failed) {
        if failed.is_none() {
            match step(*coord) {
                Ok(out) => *coord = out,
                Err(error) => *failed = Some(error),
            }
        }
    }
}
// verus-mirror:end legacy_one_by_one

impl Legacy {
    /// `datum_forward` and the vertical grid over a slice, step by step.
    fn before_inner_batch(&self, coords: &mut [Coord], failed: &mut [Option<TransformError>]) {
        if let Some(helmert) = self.cartesian_helmert() {
            return helmert.inverse_batch(coords, failed);
        }
        if self.prepare == Prepare::Skip || self.in_kind != IoKind::Angular {
            return;
        }
        for (coord, failed) in coords.iter_mut().zip(failed.iter_mut()) {
            if failed.is_some() || coord.x.is_nan() || coord.y.is_nan() {
                continue;
            }
            match prepare_forward(&self.entry, coord.x, coord.y) {
                Ok((x, y)) => (coord.x, coord.y) = (x, y),
                Err(error) => *failed = Some(error),
            }
        }
        if let Some(horizontal) = &self.horizontal {
            horizontal.inverse_batch(coords, failed);
        } else if let Some(datum) = &self.datum {
            datum.wgs84.forward_batch(coords, failed);
            if let Some(helmert) = &datum.helmert {
                helmert.inverse_batch(coords, failed);
            }
            datum.local.inverse_batch(coords, failed);
        }
        if let Some(vertical) = &self.vertical {
            vertical.forward_batch(coords, failed);
        }
    }

    /// The vertical grid and `datum_inverse` over a slice, step by step.
    fn after_inner_batch(&self, coords: &mut [Coord], failed: &mut [Option<TransformError>]) {
        if self.in_kind != IoKind::Angular {
            return;
        }
        if let Some(vertical) = &self.vertical {
            vertical.inverse_batch(coords, failed);
        }
        if let Some(horizontal) = &self.horizontal {
            horizontal.forward_batch(coords, failed);
        } else if let Some(datum) = &self.datum {
            datum.local.forward_batch(coords, failed);
            if let Some(helmert) = &datum.helmert {
                helmert.forward_batch(coords, failed);
            }
            datum.wgs84.inverse_batch(coords, failed);
        }
        if self.entry.geoc {
            for coord in coords.iter_mut() {
                coord.y = geographic_to_geocentric(coord.y, self.entry.factor_one_es);
            }
        }
    }
}

impl Step for Legacy {
    fn forward_batch(&self, coords: &mut [Coord], failed: &mut [Option<TransformError>]) {
        assert_eq!(coords.len(), failed.len(), "one slot per point");
        if self.inner.needs_pipeline_stack() {
            return one_by_one(coords, failed, |coord| self.forward(coord));
        }
        self.before_inner_batch(coords, failed);
        self.inner.forward_batch(coords, failed);
        if let Some(axis) = &self.axis {
            axis.forward_batch(coords, failed);
        }
    }

    fn inverse_batch(&self, coords: &mut [Coord], failed: &mut [Option<TransformError>]) {
        assert_eq!(coords.len(), failed.len(), "one slot per point");
        if self.inner.needs_pipeline_stack() {
            return one_by_one(coords, failed, |coord| self.inverse(coord));
        }
        if let Some(axis) = self.axis_back() {
            axis.inverse_batch(coords, failed);
        }
        self.inner.inverse_batch(coords, failed);
        self.after_inner_batch(coords, failed);
    }

    fn forward(&self, coord: Coord) -> Result<Coord, TransformError> {
        let coord = self.inner.forward(self.before_inner(coord)?)?;
        if let Some(axis) = &self.axis {
            axis.forward(coord)
        } else {
            Ok(coord)
        }
    }

    fn inverse(&self, coord: Coord) -> Result<Coord, TransformError> {
        let coord = if let Some(axis) = self.axis_back() {
            axis.inverse(coord)?
        } else {
            coord
        };
        self.after_inner(self.inner.inverse(coord)?)
    }

    fn input_kind(&self) -> IoKind {
        self.in_kind
    }

    fn output_kind(&self) -> IoKind {
        self.out_kind
    }

    fn distance_ellipsoid(&self) -> (f64, f64) {
        (self.a, self.es)
    }

    fn output_to_metre(&self) -> f64 {
        self.inner.output_to_metre()
    }

    /// `pj_deriv` differentiates `P->fwd`, which knows neither the datum nor the axis order.
    fn unit_projection(&self) -> Option<crate::engine::UnitProjection<'_>> {
        self.inner.unit_projection()
    }

    /// A geoid grid sets the height. A datum shift on its own is 2D and does not.
    fn computes_height(&self) -> bool {
        self.inner.computes_height() || self.vertical.is_some()
    }

    fn needs_pipeline_stack(&self) -> bool {
        self.inner.needs_pipeline_stack()
    }

    fn forward_in_pipeline(
        &self,
        coord: Coord,
        stack: &mut crate::engine::PipelineStack,
    ) -> Result<Coord, TransformError> {
        let coord = self
            .inner
            .forward_in_pipeline(self.before_inner(coord)?, stack)?;
        if let Some(axis) = &self.axis {
            axis.forward(coord)
        } else {
            Ok(coord)
        }
    }

    fn inverse_in_pipeline(
        &self,
        coord: Coord,
        stack: &mut crate::engine::PipelineStack,
    ) -> Result<Coord, TransformError> {
        let coord = if let Some(axis) = self.axis_back() {
            axis.inverse(coord)?
        } else {
            coord
        };
        self.after_inner(self.inner.inverse_in_pipeline(coord, stack)?)
    }
}
