//! `CoordinateOperation::normalizeForVisualization`: the operation with the axis order a map
//! program expects, as `proj_normalize_for_visualization` builds it for an operation.
//!
//! A source or target whose first two axes are north then east gets an axis order reversal
//! step, and the operation, its name and its CRS pair follow. libproj's
//! `proj_create_crs_to_crs` result goes through it, so the operation `proj_as_projjson` and
//! `proj_as_wkt` write for a pair is this one.

use super::model::{
    Axis, BoundCRS, CartesianCS, CompoundCRS, ConcatenatedOperation, ConcatenatedStep, Conversion,
    CoordinateOperation, CoordinateSystem, Crs, DerivedProjectedCRS, GeodeticCRS, GeographicCRS,
    Identified, Identifier, OperationMethod, ProjectedCRS, UnitOfMeasure,
};
use super::parammap;
use std::sync::Arc;

/// `NORMALIZED_AXIS_ORDER_SUFFIX_STR`.
pub(crate) const NORMALIZED_SUFFIX: &str = " (with axis order normalized for visualization)";

/// EPSG code of the method "Axis Order Reversal (2D)", and of the conversion that uses it.
const AXIS_ORDER_REVERSAL_2D: i32 = 9843;
const AXIS_ORDER_CHANGE_2D: &str = "15498";
const AXIS_ORDER_CHANGE_2D_NAME: &str = "axis order change (2D)";

impl CoordinateOperation {
    /// `normalizeForVisualization`: north/east axes become east/north.
    ///
    /// `None` when a side that needs the reversal cannot be reversed.
    #[must_use]
    pub fn normalize_for_visualization(&self) -> Option<Self> {
        normalize_for_visualization(self)
    }
}

/// The operation `normalizeForVisualization` returns, or `None` when it cannot be built: a
/// side that needs the reversal is a kind this crate cannot reverse (a compound CRS), or the
/// operation has no CRS pair.
pub(crate) fn normalize_for_visualization(
    operation: &CoordinateOperation,
) -> Option<CoordinateOperation> {
    let (source, target) = operation_crs_pair(operation)?;
    let (swap_source, swap_target) = ends_to_switch(source, target);
    if !swap_source && !swap_target {
        return Some(operation.clone());
    }
    let mut steps = Vec::new();
    let mut new_source = source.clone();
    let mut new_target = target.clone();
    if swap_source {
        new_source = normalized_crs(source)?;
        steps.push(reversal_step(new_source.clone(), source.clone())?);
    }
    match operation {
        // A PROJ-based operation is a single operation in PROJ, not a list of steps.
        CoordinateOperation::Concatenated(concatenated) if concatenated.proj_based.is_none() => {
            steps.extend(concatenated.steps().iter().cloned());
        }
        other => steps.push(ConcatenatedStep {
            operation: other.clone(),
            reverse: false,
        }),
    }
    if swap_target {
        new_target = normalized_crs(target)?;
        steps.push(reversal_step(target.clone(), new_target.clone())?);
    }
    Some(CoordinateOperation::Concatenated(concatenated_of(
        operation, steps, new_source, new_target,
    )))
}

/// Whether the source and the target need the reversal step (singleoperation.cpp:425-437). A CRS
/// without horizontal axes lets the horizontal coordinates through in the order of the other end,
/// so it follows that end.
pub(crate) fn ends_to_switch(source: &Crs, target: &Crs) -> (bool, bool) {
    let swap_source = must_axis_order_be_switched(source);
    let swap_target = must_axis_order_be_switched(target);
    match (
        has_no_horizontal_axes(source),
        has_no_horizontal_axes(target),
    ) {
        (false, true) => (swap_source, swap_source),
        (true, false) => (swap_target, swap_target),
        _ => (swap_source, swap_target),
    }
}

/// `CRS::hasNoHorizontalAxes`: a vertical CRS, or a compound CRS that starts with one.
fn has_no_horizontal_axes(crs: &Crs) -> bool {
    match crs {
        Crs::Vertical(_) => true,
        // PROJ's derived vertical CRS is a vertical CRS.
        Crs::Derived(derived) => has_no_horizontal_axes(derived.base_crs()),
        Crs::Compound(compound) => compound
            .components()
            .first()
            .is_some_and(has_no_horizontal_axes),
        _ => false,
    }
}

/// `CRS::normalizeForVisualization` (crs.cpp:1192-1255): the CRS itself when its axes need no
/// reversal. A bound CRS normalizes its base. `None` for a kind that cannot be reversed.
fn normalized_crs(crs: &Crs) -> Option<Crs> {
    if must_axis_order_be_switched(crs) {
        return reversed(crs);
    }
    Some(match crs {
        Crs::Bound(bound) => Crs::Bound(BoundCRS::create(
            normalized_crs(bound.source_crs())?,
            bound.target_crs().clone(),
            bound.transformation().clone(),
        )),
        other => other.clone(),
    })
}

impl Crs {
    /// `normalizeForVisualization`: easting before northing, longitude before latitude, for the
    /// CRS and for the base of a bound CRS. Others come back as they are.
    #[must_use]
    pub fn normalize_for_visualization(&self) -> Self {
        normalized_crs(self).unwrap_or_else(|| self.clone())
    }
}

impl GeographicCRS {
    /// `normalizeForVisualization`: longitude before latitude, with the matching name suffix
    /// and remark.
    #[must_use]
    pub fn normalize_for_visualization(&self) -> Self {
        if axes_are_switched(self.coordinate_system().axes()) {
            reversed_geographic(self)
        } else {
            self.clone()
        }
    }
}

impl ProjectedCRS {
    /// `normalizeForVisualization`: easting before northing.
    #[must_use]
    pub fn normalize_for_visualization(&self) -> Self {
        if axes_are_switched(self.coordinate_system().axes()) {
            reversed_projected(self)
        } else {
            self.clone()
        }
    }
}

impl DerivedProjectedCRS {
    /// `normalizeForVisualization`: easting before northing.
    #[must_use]
    pub fn normalize_for_visualization(&self) -> Self {
        match self.coordinate_system() {
            CoordinateSystem::Cartesian(cs) if axes_are_switched(cs.axes()) => {
                reversed_derived_projected(self)
            }
            _ => self.clone(),
        }
    }
}

fn concatenated_of(
    operation: &CoordinateOperation,
    steps: Vec<ConcatenatedStep>,
    source: Crs,
    target: Crs,
) -> ConcatenatedOperation {
    let mut identified = Identified::named(format!("{}{NORMALIZED_SUFFIX}", operation.name()));
    identified.domains = operation.domains().to_vec();
    identified.remarks = remarks_of(operation).to_owned();
    identified.identifiers = operation
        .identifiers()
        .iter()
        .map(|identifier| {
            Identifier::new(
                format!("DERIVED_FROM({})", identifier.code_space()),
                identifier.code(),
            )
        })
        .collect();
    let accuracy_text = match operation {
        CoordinateOperation::Concatenated(concatenated) => concatenated.accuracy_text(),
        other => other.accuracy_text().map(str::to_owned),
    };
    let interpolation = super::buildop::concatenation_interpolation(
        &steps
            .iter()
            .map(|step| step.operation.clone())
            .collect::<Vec<_>>(),
    )
    .map(Arc::new);
    let (source_epoch, target_epoch) = operation.epochs();
    ConcatenatedOperation {
        identified,
        steps,
        source: Some(Arc::new(source)),
        target: Some(Arc::new(target)),
        accuracy: operation.accuracy(),
        accuracy_text,
        version: None,
        computed_name: false,
        proj_based: None,
        source_epoch,
        target_epoch,
        interpolation,
    }
}

fn remarks_of(operation: &CoordinateOperation) -> &str {
    match operation {
        CoordinateOperation::Conversion(operation) => &operation.identified.remarks,
        CoordinateOperation::Transformation(operation) => &operation.identified.remarks,
        CoordinateOperation::Concatenated(operation) => &operation.identified.remarks,
    }
}

pub(crate) fn operation_crs_pair(operation: &CoordinateOperation) -> Option<(&Crs, &Crs)> {
    match operation {
        CoordinateOperation::Conversion(operation) => {
            Some((operation.source_crs()?, operation.target_crs()?))
        }
        CoordinateOperation::Transformation(operation) => {
            Some((operation.source_crs()?, operation.target_crs()?))
        }
        CoordinateOperation::Concatenated(operation) => operation.crs_pair(),
    }
}

/// `Conversion::createAxisOrderReversal(false)` between `source` and `target`.
fn reversal_step(source: Crs, target: Crs) -> Option<ConcatenatedStep> {
    let mapped = parammap::method_by_code(AXIS_ORDER_REVERSAL_2D)?;
    let conversion = Conversion {
        source_epoch: None,
        target_epoch: None,
        identified: Identified::named(AXIS_ORDER_CHANGE_2D_NAME)
            .with_id("EPSG", AXIS_ORDER_CHANGE_2D),
        method: OperationMethod {
            name: mapped.wkt2_name.to_owned(),
            code_space: "EPSG".to_owned(),
            code: AXIS_ORDER_REVERSAL_2D.to_string(),
            parameters: Vec::new(),
        },
        parameters: Vec::new(),
        source: Some(Arc::new(source)),
        target: Some(Arc::new(target)),
        version: None,
        inverted: false,
        interpolation: None,
    };
    Some(ConcatenatedStep {
        operation: CoordinateOperation::Conversion(conversion),
        reverse: false,
    })
}

/// `CRS::applyAxisOrderReversal` (crs.cpp:1015-1125). A geographic, projected or Cartesian
/// engineering CRS has its two horizontal axes swapped whatever their order. A compound CRS
/// reverses its first component and keeps the others, its name joining the component names with
/// ` + `. Its identifier is dropped, as for the other kinds. `None` for any other kind, or for a
/// compound CRS without components.
pub(crate) fn reversed(crs: &Crs) -> Option<Crs> {
    Some(match crs {
        Crs::Geographic(geographic) => Crs::Geographic(reversed_geographic(geographic)),
        Crs::Geodetic(GeodeticCRS::Geographic(geographic)) => {
            Crs::Geodetic(GeodeticCRS::Geographic(reversed_geographic(geographic)))
        }
        Crs::Projected(projected) => Crs::Projected(reversed_projected(projected)),
        Crs::Compound(compound) => {
            let (first, rest) = compound.components.split_first()?;
            let first = reversed(first)?;
            let mut name = first.name().to_owned();
            let mut components = vec![first];
            for component in rest {
                name.push_str(" + ");
                name.push_str(component.name());
                components.push(component.clone());
            }
            let mut identified = compound.identified.clone();
            reverse_identified(&mut identified, Some(name));
            Crs::Compound(CompoundCRS {
                identified,
                components,
            })
        }
        Crs::DerivedProjected(derived) => {
            Crs::DerivedProjected(reversed_derived_projected(derived))
        }
        Crs::Engineering(engineering) => {
            let mut engineering = engineering.clone();
            let CoordinateSystem::Cartesian(cs) = &mut engineering.coordinate_system else {
                return None;
            };
            if cs.axes.len() < 2 {
                return None;
            }
            reverse_cartesian(cs);
            reverse_identified(&mut engineering.identified, None);
            Crs::Engineering(engineering)
        }
        _ => return None,
    })
}

fn reversed_geographic(geographic: &GeographicCRS) -> GeographicCRS {
    let mut reversed = geographic.clone();
    reversed.coordinate_system.axes.swap(0, 1);
    reversed.coordinate_system.identified.identifiers.clear();
    reverse_identified(&mut reversed.identified, None);
    reversed
}

fn reversed_projected(projected: &ProjectedCRS) -> ProjectedCRS {
    let mut reversed = projected.clone();
    reverse_cartesian(&mut reversed.coordinate_system);
    reverse_identified(&mut reversed.identified, None);
    reversed
}

fn reversed_derived_projected(derived: &DerivedProjectedCRS) -> DerivedProjectedCRS {
    let mut reversed = derived.clone();
    if let CoordinateSystem::Cartesian(cs) = &mut reversed.coordinate_system {
        reverse_cartesian(cs);
    }
    reverse_identified(&mut reversed.identified, None);
    reversed
}

/// The coordinate system of the reversed CRS is a new one, without identifier.
fn reverse_cartesian(cs: &mut CartesianCS) {
    cs.axes.swap(0, 1);
    cs.identified.identifiers.clear();
}

/// The identified part of `createProperties` (crs.cpp:1017-1062): the name is `new_name` when
/// given, otherwise it toggles the normalized suffix (or the "axis order reversed" one). The
/// domains stay, the remarks say which identifier the axes come from, and no identifier is kept.
fn reverse_identified(identified: &mut Identified, new_name: Option<String>) {
    const REVERSED_SUFFIX: &str = " (with axis order reversed)";
    const REMARKS_PREFIX: &str = "Axis order reversed compared to ";
    let name = identified.name.clone();
    identified.name = match new_name {
        Some(new_name) => new_name,
        None => {
            if let Some(base) = name.strip_suffix(NORMALIZED_SUFFIX) {
                base.to_owned()
            } else if let Some(base) = name.strip_suffix(REVERSED_SUFFIX) {
                base.to_owned()
            } else {
                format!("{name}{NORMALIZED_SUFFIX}")
            }
        }
    };
    let remarks = std::mem::take(&mut identified.remarks);
    identified.remarks = match identified.identifiers.as_slice() {
        [_] if remarks.starts_with(REMARKS_PREFIX) => String::new(),
        [identifier] => {
            let mut text = format!(
                "{REMARKS_PREFIX}{}:{}",
                identifier.code_space(),
                identifier.code()
            );
            if !remarks.is_empty() {
                text.push_str(". ");
                text.push_str(&remarks);
            }
            text
        }
        _ => remarks,
    };
    identified.identifiers.clear();
}

/// `CRS::mustAxisOrderBeSwitchedForVisualization` (`crs.cpp:869-957`): a latitude or northing
/// first CRS is switched, and so is a polar CRS whose axes point north or south along the
/// meridians PROJ names. A polar CRS with the same directions along other meridians is not:
/// `EPSG:3413` writes easting first. A compound CRS follows its first component.
pub(crate) fn must_axis_order_be_switched(crs: &Crs) -> bool {
    match crs {
        Crs::Compound(compound) => compound
            .components()
            .first()
            .is_some_and(must_axis_order_be_switched),
        Crs::Geographic(crs) | Crs::Geodetic(GeodeticCRS::Geographic(crs)) => {
            axes_are_switched(crs.coordinate_system().axes())
        }
        Crs::Projected(crs) => axes_are_switched(crs.coordinate_system().axes()),
        Crs::Engineering(crs) => match crs.coordinate_system() {
            CoordinateSystem::Cartesian(cs) => axes_are_switched(cs.axes()),
            _ => false,
        },
        Crs::DerivedProjected(crs) => match crs.coordinate_system() {
            CoordinateSystem::Cartesian(cs) => axes_are_switched(cs.axes()),
            _ => false,
        },
        _ => false,
    }
}

fn axes_are_switched(axes: &[Axis]) -> bool {
    let [first, second, ..] = axes else {
        return false;
    };
    let along = |axis: &Axis, degrees: f64| {
        axis.meridian().is_some_and(|meridian| {
            let longitude = meridian.longitude().convert_to(&UnitOfMeasure::degree());
            (longitude - degrees).abs() < 1e-10
        })
    };
    match (first.direction(), second.direction()) {
        ("north", "east") => true,
        // EPSG:32661 "WGS 84 / UPS North (N,E)".
        ("south", "south") => along(first, 180.0) && along(second, 90.0),
        // EPSG:32761 "WGS 84 / UPS South (N,E)", and EPSG:5482 "RSRGD2000 / RSPS2000".
        ("north", "north") => {
            (along(first, 0.0) && along(second, 90.0))
                || (along(first, 180.0) && along(second, -90.0))
        }
        _ => false,
    }
}
