//! Coordinate metadata objects: a CRS and an epoch, as libproj's
//! `proj_coordinate_metadata_create` builds them.
//!
//! The object is the CRS [`crate::Proj`] itself, with the epoch stored beside it.
//! [`crate::Proj::create_crs_to_crs_from_pj`] searches the operations at the epochs of its two
//! ends, a change of epoch through a point motion operation included.

use crate::iso19111::{
    create_from_user_input, has_point_motion as has_point_motion_in, DatabaseContext,
};
use crate::proj::Proj;

/// The object of `crs` at `epoch`: the same CRS, carrying the epoch.
pub(crate) fn with_epoch(crs: &Proj, epoch: f64) -> Proj {
    let mut object = crs.clone();
    object.epoch = Some(epoch);
    object
}

/// The epoch of a coordinate metadata object, or NaN for an object without one.
pub(crate) fn epoch_of(object: &Proj) -> f64 {
    object.epoch.unwrap_or(f64::NAN)
}

/// Whether a pair between one CRS at two epochs is a change of epoch: the epochs differ and the
/// CRS has a point motion operation. Without one, PROJ's `createOperations` adds no epoch change
/// (coordinateoperationfactory.cpp:3226-3257) and the pair is its null offset.
pub(crate) fn changes_epoch(from: &str, to: &str, epochs: (Option<f64>, Option<f64>)) -> bool {
    let (Some(source), Some(target)) = epochs else {
        return false;
    };
    source != target && (has_point_motion(from) || has_point_motion(to))
}

fn has_point_motion(definition: &str) -> bool {
    DatabaseContext::create()
        .and_then(|db| has_point_motion_in(&create_from_user_input(definition, &db)?, &db))
        .unwrap_or(false)
}
