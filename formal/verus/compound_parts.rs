use vstd::prelude::*;

verus! {

struct BoundCRS {
    code: u32,
}

enum Crs {
    Bound(BoundCRS),
    Projected(u32),
    Other(u32),
}

struct CoordinateOperation {
    code: u32,
}

struct FactoryError {
    code: u32,
}

#[verifier::external_body]
fn geographic_parts(left: &Crs, right: &Crs) -> Option<(Crs, Crs)> {
    unimplemented!()
}

#[verifier::external_body]
fn vertical_parts(left: &Crs, right: &Crs) -> Option<(Crs, Crs)> {
    unimplemented!()
}

#[verifier::external_body]
fn equivalent(left: &Crs, right: &Crs) -> bool {
    unimplemented!()
}

#[verifier::external_body]
fn ends_at(bound: &BoundCRS, crs: &Crs) -> bool {
    unimplemented!()
}

#[verifier::external_body]
fn between_geoids(left: &Crs, right: &Crs) -> bool {
    unimplemented!()
}

#[verifier::external_body]
fn candidates(source: &Crs, target: &Crs) -> Result<Vec<CoordinateOperation>, FactoryError> {
    unimplemented!()
}

#[verifier::external_body]
fn needs_an_intermediate(left: &Crs, right: &Crs, operations: &Vec<CoordinateOperation>) -> bool {
    unimplemented!()
}

#[verifier::external_body]
fn through_3d(crs: &Crs) -> Result<Option<Vec<CoordinateOperation>>, FactoryError> {
    unimplemented!()
}

#[verifier::external_body]
fn is_projected(crs: &Crs) -> bool {
    unimplemented!()
}

#[verifier::external_body]
fn is_bound(crs: &Crs) -> bool {
    unimplemented!()
}

#[verifier::external_body]
fn is_ballpark_between(operation: &CoordinateOperation, left: &Crs, right: &Crs) -> bool {
    unimplemented!()
}

fn first_parts(src_components: &[Crs], dst_components: &[Crs]) -> (answer: Result<Vec<CoordinateOperation>, FactoryError>)
{
    // verus-mirror:start compound_first_parts
    // prod: if src_components.is_empty() || src_components.len() != dst_components.len() {
    if src_components.len() == 0 || src_components.len() != dst_components.len() { // verus
        return Ok(Vec::new());
    }
    // prod: let (Some(src_geog), Some(dst_geog)) = (
    // prod: src_components[0].extract_geographic_crs(),
    // prod: dst_components[0].extract_geographic_crs(),
    // prod: ) else {
    let Some((src_geog, dst_geog)) = geographic_parts(&src_components[0], &dst_components[0]) else { // verus
        return Ok(Vec::new());
    };
    // verus-mirror:end compound_first_parts
    Ok(Vec::new())
}

fn vertical_steps(src_components: &[Crs], dst_components: &[Crs]) -> (answer: Result<(bool, bool, Vec<CoordinateOperation>), FactoryError>)
    requires
        src_components@.len() == dst_components@.len() > 0,
    ensures
        answer matches Ok((through, tried, operations)) ==> through || operations@.len() > 0 ==> src_components@.len() >= 2,
{
    let mut vertical_transforms: Vec<CoordinateOperation> = Vec::new();
    let mut tried_vertical = false;
    let mut through_intermediate = false;
    // verus-mirror:start compound_vertical_parts
    if src_components.len() >= 2 {
        // prod: if let (Some(vert_src), Some(vert_dst)) = (
        // prod: src_components[1].extract_vertical_crs(),
        // prod: dst_components[1].extract_vertical_crs(),
        // prod: ) {
        if let Some((vert_src, vert_dst)) = vertical_parts(&src_components[1], &dst_components[1]) { // verus
            // prod: if !src_components[1].is_equivalent_to_with(&dst_components[1], Equivalence::Equivalent)
            // prod: {
            if !equivalent(&src_components[1], &dst_components[1]) { // verus
                // prod: let has_geoid =
                // prod: !vert_src.geoid_models().is_empty() || !vert_dst.geoid_models().is_empty();
                // prod: if has_geoid
                // prod: && !cgvd_transition(&vert_src, &vert_dst)
                // prod: && !cgvd_transition(&vert_dst, &vert_src)
                // prod: {
                if between_geoids(&vert_src, &vert_dst) { // verus
                    through_intermediate = true;
                } else {
                    tried_vertical = true;
                    // prod: vertical_transforms = factory.create_candidates(
                    // prod: &src_components[1],
                    // prod: &dst_components[1],
                    // prod: context,
                    // prod: )?;
                    vertical_transforms = candidates(&src_components[1], &dst_components[1])?; // verus
                    // prod: through_intermediate = !vert_src.same_datum(&vert_dst, db)
                    // prod: && ((vertical_transforms.len() == 1
                    // prod: && vertical_transforms[0].has_ballpark_transformation())
                    // prod: || (!same_geog
                    // prod: && !inter_src.identifiers().is_empty()
                    // prod: && !inter_dst.identifiers().is_empty()
                    // prod: && !geog_ops.is_empty()
                    // prod: && !geog_ops[0].has_ballpark_transformation()));
                    through_intermediate = needs_an_intermediate(&vert_src, &vert_dst, &vertical_transforms); // verus
                }
            }
        }
    }
    // verus-mirror:end compound_vertical_parts
    Ok((through_intermediate, tried_vertical, vertical_transforms))
}

fn through_hub(src_components: &[Crs], dst_components: &[Crs]) -> Result<Vec<CoordinateOperation>, FactoryError>
    requires
        src_components@.len() == dst_components@.len() > 0,
{
        // verus-mirror:start compound_through_hub
        if let Crs::Bound(bound) = &src_components[0] {
            // prod: if !matches!(dst_components[0], Crs::Bound(_))
            // prod: && bound
            // prod: .target_crs()
            // prod: .is_equivalent_to_with(&dst_components[0], Equivalence::Equivalent)
            // prod: {
            if !is_bound(&dst_components[0]) && ends_at(bound, &dst_components[0]) { // verus
                // prod: let interm = dst_components[0].promote_to_3d(Some(db));
                // prod: through_crs(factory, source, target, &interm, context, &mut res)?;
                // prod: if !res.is_empty() {
                // prod: return Ok(res);
                // prod: }
                if let Some(res) = through_3d(&dst_components[0])? { return Ok(res); } // verus
            }
        } else if let Crs::Bound(bound) = &dst_components[0] {
            // prod: if bound
            // prod: .target_crs()
            // prod: .is_equivalent_to_with(&src_components[0], Equivalence::Equivalent)
            // prod: {
            if ends_at(bound, &src_components[0]) { // verus
                // prod: let interm = src_components[0].promote_to_3d(Some(db));
                // prod: through_crs(factory, source, target, &interm, context, &mut res)?;
                // prod: if !res.is_empty() {
                // prod: return Ok(res);
                // prod: }
                if let Some(res) = through_3d(&src_components[0])? { return Ok(res); } // verus
            }
        }
        // verus-mirror:end compound_through_hub
    Ok(Vec::new())
}

fn untried(src_components: &[Crs], dst_components: &[Crs], tried_vertical: bool) -> Result<Vec<CoordinateOperation>, FactoryError>
    requires
        src_components@.len() == dst_components@.len() >= 2,
{
    let mut vertical_transforms: Vec<CoordinateOperation> = Vec::new();
        // verus-mirror:start compound_vertical_not_tried
        if !tried_vertical {
            vertical_transforms =
                // prod: factory.create_candidates(&src_components[1], &dst_components[1], context)?;
                candidates(&src_components[1], &dst_components[1])?; // verus
        }
        // verus-mirror:end compound_vertical_not_tried
    Ok(vertical_transforms)
}

fn horizontal_parts(src_components: &[Crs], dst_components: &[Crs], interpolation: &Crs) -> Result<(Vec<CoordinateOperation>, Vec<CoordinateOperation>), FactoryError>
    requires
        src_components@.len() == dst_components@.len() > 0,
{
        // verus-mirror:start compound_horizontal_parts
        // prod: let ops_src = factory.create_candidates(&src_components[0], &interpolation, context)?;
        let ops_src = candidates(&src_components[0], interpolation)?; // verus
        // prod: let ops_dst = factory.create_candidates(&interpolation, &dst_components[0], context)?;
        let ops_dst = candidates(interpolation, &dst_components[0])?; // verus
        // verus-mirror:end compound_horizontal_parts
        Ok((ops_src, ops_dst))
}

fn ballpark_vertical(src_components: &[Crs], dst_components: &[Crs], vertical_transforms: &Vec<CoordinateOperation>, vertical_transform: &CoordinateOperation) -> Result<Vec<CoordinateOperation>, FactoryError>
    requires
        src_components@.len() == dst_components@.len() >= 2,
{
        // verus-mirror:start compound_ballpark_vertical
        // prod: if vertical_transforms.len() == 1
        // prod: && vertical_transform.has_ballpark_transformation()
        // prod: && matches!(src_components[0], Crs::Projected(_))
        // prod: && matches!(dst_components[0], Crs::Projected(_))
        // prod: && vertical_transform.name()
        // prod: == format!(
        // prod: "Transformation from {} to {} (ballpark vertical transformation)",
        // prod: src_components[1].name(),
        // prod: dst_components[1].name()
        // prod: )
        // prod: {
        if vertical_transforms.len() == 1 && is_projected(&src_components[0]) && is_projected(&dst_components[0]) && is_ballpark_between(vertical_transform, &src_components[1], &dst_components[1]) { // verus
            // prod: for horizontal in
            // prod: factory.registry_operations(&src_components[0], &dst_components[0], context)?
            // prod: {
            return candidates(&src_components[0], &dst_components[0]); // verus
        // verus-mirror:end compound_ballpark_vertical
        }
    Ok(Vec::new())
}

fn last_resort(src_components: &[Crs], dst_components: &[Crs], vertical_transforms: &Vec<CoordinateOperation>) -> Result<Vec<CoordinateOperation>, FactoryError>
    requires
        src_components@.len() == dst_components@.len() > 0,
{
    // verus-mirror:start compound_last_resort
    // prod: if vertical_transforms.is_empty() {
    if vertical_transforms.len() == 0 { // verus
        // prod: for operation in
        // prod: factory.create_candidates(&src_components[0], &dst_components[0], context)?
        // prod: {
        return candidates(&src_components[0], &dst_components[0]); // verus
    // verus-mirror:end compound_last_resort
    }
    Ok(Vec::new())
}

} // verus!

fn main() {}
