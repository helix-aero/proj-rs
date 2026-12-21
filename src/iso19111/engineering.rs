//! Operations of an engineering CRS through the CRS its registered operations start from
//! (`createOperationsEngineeringWithIntermediate`, coordinateoperationfactory.cpp:5160-5217).
//!
//! A site grid is registered against one projected CRS only: Heathrow Airport Grid (EPSG:11378)
//! against British National Grid (EPSG:27700). Any other CRS is reached through that one.

use super::compound::compute_metadata;
use super::factory::{
    find_ops_in_registry_direct_to, CoordinateOperationContext, CoordinateOperationFactory, Epochs,
    IntermediateCrsUse, SortExtents, GUARD_ENGINEERING_INTERMEDIATE,
};
use super::model::{CoordinateOperation, Crs};
use super::FactoryError;

/// The branch of `createOperationsFromDatabase` (coordinateoperationfactory.cpp:4428-4441) taken
/// when the registry has no direct operation. A derived target is left to the reversed search:
/// PROJ drops what this branch gives and inverts the operations from the target.
pub(super) fn engineering_operations(
    factory: &CoordinateOperationFactory,
    source: &Crs,
    target: &Crs,
    epochs: Epochs,
    context: &CoordinateOperationContext,
    extents: &SortExtents,
) -> Result<Vec<CoordinateOperation>, FactoryError> {
    let vertical = matches!(source, Crs::Vertical(_)) || matches!(target, Crs::Vertical(_));
    if vertical
        || context.intermediate_use == IntermediateCrsUse::Never
        || context.has_guard(GUARD_ENGINEERING_INTERMEDIATE)
    {
        return Ok(Vec::new());
    }
    if matches!(source, Crs::Engineering(_)) && !super::derived::is_derived(target) {
        let found = through_registered_crs(factory, source, target, epochs, context, extents)?;
        if !found.is_empty() {
            return Ok(found);
        }
    }
    if matches!(target, Crs::Engineering(_)) {
        let reversed = Epochs {
            source: epochs.target,
            target: epochs.source,
        };
        let found = through_registered_crs(factory, target, source, reversed, context, extents)?;
        return Ok(found.iter().map(CoordinateOperation::inverse).collect());
    }
    Ok(Vec::new())
}

fn through_registered_crs(
    factory: &CoordinateOperationFactory,
    engineering: &Crs,
    target: &Crs,
    epochs: Epochs,
    context: &CoordinateOperationContext,
    extents: &SortExtents,
) -> Result<Vec<CoordinateOperation>, FactoryError> {
    let mut inner = context.clone();
    inner.guards |= GUARD_ENGINEERING_INTERMEDIATE;
    let mut found = Vec::new();
    for registered in find_ops_in_registry_direct_to(&inner, engineering, extents)? {
        let first = registered.inverse();
        let Some(intermediate) = first.target_crs() else {
            continue;
        };
        if intermediate.is_equivalent_to(target) {
            continue;
        }
        for second in factory.create_candidates_at(intermediate, target, epochs, &inner)? {
            found.extend(compute_metadata(vec![first.clone(), second], &inner));
        }
    }
    Ok(found)
}
