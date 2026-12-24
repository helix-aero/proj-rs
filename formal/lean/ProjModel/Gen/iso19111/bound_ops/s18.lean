-- Written by formal/extract from src/iso19111/bound_ops.rs, src/iso19111/compound.rs, src/iso19111/derived.rs, src/iso19111/factory.rs, src/iso19111/geodetic_ops.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.crs.s15
import ProjModel.Gen.iso19111.bound.s02
import ProjModel.Gen.iso19111.bound_ops.s02
import ProjModel.Gen.iso19111.bound_ops.s03
import ProjModel.Gen.iso19111.bound_ops.s04
import ProjModel.Gen.iso19111.bound_ops.s09
import ProjModel.Gen.iso19111.buildop.s00
import ProjModel.Gen.iso19111.compound.s02
import ProjModel.Gen.iso19111.compound.s03
import ProjModel.Gen.iso19111.compound.s04
import ProjModel.Gen.iso19111.compound.s05
import ProjModel.Gen.iso19111.compound.s06
import ProjModel.Gen.iso19111.compound.s11
import ProjModel.Gen.iso19111.compound.s12
import ProjModel.Gen.iso19111.compound.s16
import ProjModel.Gen.iso19111.compound.s17
import ProjModel.Gen.iso19111.crs_ops.s17
import ProjModel.Gen.iso19111.derived.s03
import ProjModel.Gen.iso19111.engineering.s06
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.equiv.s02
import ProjModel.Gen.iso19111.equiv.s04
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s01
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.factory.s04
import ProjModel.Gen.iso19111.factory.s05
import ProjModel.Gen.iso19111.factory.s06
import ProjModel.Gen.iso19111.factory.s07
import ProjModel.Gen.iso19111.factory.s10
import ProjModel.Gen.iso19111.factory.s11
import ProjModel.Gen.iso19111.factory.s13
import ProjModel.Gen.iso19111.factory.s14
import ProjModel.Gen.iso19111.factory.s16
import ProjModel.Gen.iso19111.geodetic_ops.s00
import ProjModel.Gen.iso19111.geodetic_ops.s02
import ProjModel.Gen.iso19111.geodetic_ops.s04
import ProjModel.Gen.iso19111.geodetic_ops.s13
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s02
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.model.s05
import ProjModel.Gen.iso19111.model.s08
import ProjModel.Gen.iso19111.model.s09
import ProjModel.Gen.iso19111.model.s10
import ProjModel.Gen.iso19111.niche.s00
import ProjModel.Gen.iso19111.niche.s02
import ProjModel.Gen.iso19111.projstring.s02
import ProjModel.Gen.iso19111.projstring.s06
import ProjModel.Gen.iso19111.shared.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

mutual

partial def Gen.iso19111.bound_ops.bound_candidates {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Array (Gen.iso19111.model.CoordinateOperation α)))) := do
  let t'1 := (source, target)
  match t'1 with
  | (Gen.iso19111.model.Crs.Bound bound, Gen.iso19111.model.Crs.Bound target_bound) =>
    Except.map some ((Gen.iso19111.bound_ops.bound_to_bound (α := α)) factory source bound target target_bound context)
  | (Gen.iso19111.model.Crs.Bound bound, Gen.iso19111.model.Crs.Compound compound) =>
    Except.map some ((Gen.iso19111.bound_ops.bound_to_compound (α := α)) factory source bound target compound context)
  | (Gen.iso19111.model.Crs.Bound bound, _) =>
    if (((Gen.iso19111.factory.geographic_of (α := α)) target).isSome = true) then
      Except.map some ((Gen.iso19111.bound_ops.bound_to_geog (α := α)) factory source bound target context)
    else
      match t'1 with
      | (Gen.iso19111.model.Crs.Bound _, Gen.iso19111.model.Crs.Geodetic geodetic) =>
        Except.map some ((Gen.iso19111.bound_ops.bound_to_geod (α := α)) factory source geodetic target context)
      | (Gen.iso19111.model.Crs.Bound bound, Gen.iso19111.model.Crs.Vertical _) =>
        Except.map some ((Gen.iso19111.bound_ops.bound_to_vertical (α := α)) factory bound target context)
      | (_, Gen.iso19111.model.Crs.Bound _) =>
        if ((((Gen.iso19111.factory.geographic_of (α := α)) source).isSome = true) ∨ ((match source with | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric _) | Gen.iso19111.model.Crs.Vertical _ => true | _ => false) = true)) then
          let t'2 ← Gen.iso19111.factory.CoordinateOperationFactory.create_candidates (α := α) factory target source context
          let forward := t'2
          return some (forward.map (Gen.iso19111.model.CoordinateOperation.inverse (α := α)))
        else
          match t'1 with
          | _ =>
            return none
      | _ =>
        match t'1 with
        | _ =>
          return none
  | _ =>
    match t'1 with
    | (Gen.iso19111.model.Crs.Bound _, Gen.iso19111.model.Crs.Geodetic geodetic) =>
      Except.map some ((Gen.iso19111.bound_ops.bound_to_geod (α := α)) factory source geodetic target context)
    | (Gen.iso19111.model.Crs.Bound bound, Gen.iso19111.model.Crs.Vertical _) =>
      Except.map some ((Gen.iso19111.bound_ops.bound_to_vertical (α := α)) factory bound target context)
    | (_, Gen.iso19111.model.Crs.Bound _) =>
      if ((((Gen.iso19111.factory.geographic_of (α := α)) source).isSome = true) ∨ ((match source with | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric _) | Gen.iso19111.model.Crs.Vertical _ => true | _ => false) = true)) then
        let t'3 ← Gen.iso19111.factory.CoordinateOperationFactory.create_candidates (α := α) factory target source context
        let forward := t'3
        return some (forward.map (Gen.iso19111.model.CoordinateOperation.inverse (α := α)))
      else
        match t'1 with
        | _ =>
          return none
    | _ =>
      match t'1 with
      | _ =>
        return none

partial def Gen.iso19111.bound_ops.bound_to_compound {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (bound_src : (Gen.iso19111.model.BoundCRS α)) (target : (Gen.iso19111.model.Crs α)) (compound_dst : (Gen.iso19111.model.CompoundCRS α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let components := Gen.iso19111.model.CompoundCRS.components' (α := α) compound_dst
  let mut res : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  let t'1 := components
  let part__2 := t'1
  if ((2 ≤ part__2.size) ∧ ((match Rs.idx part__2 0 with | Gen.iso19111.model.Crs.Bound comp0 => true | _ => false) = true) ∧ ((match Rs.idx part__2 1 with | Gen.iso19111.model.Crs.Bound comp1 => true | _ => false) = true)) then
    let (comp0) := (match Rs.idx part__2 0 with | Gen.iso19111.model.Crs.Bound comp0 => (comp0) | _ => default : (Gen.iso19111.model.BoundCRS α))
    let (comp1) := (match Rs.idx part__2 1 with | Gen.iso19111.model.Crs.Bound comp1 => (comp1) | _ => default : (Gen.iso19111.model.BoundCRS α))
    let hub1 := Gen.iso19111.model.BoundCRS.target_crs (α := α) comp1
    match ((Gen.iso19111.bound_ops.extract_geodetic (α := α)) (Gen.iso19111.model.BoundCRS.source_crs (α := α) bound_src), (Gen.iso19111.bound.extract_geographic (α := α)) (Rs.idx components (0 : Int)), match Gen.iso19111.model.BoundCRS.source_crs (α := α) comp1 with | Gen.iso19111.model.Crs.Vertical _ => true | _ => false, ((Gen.iso19111.factory.geographic_of (α := α)) hub1).isSome) with
    | (some src_geodetic, some comp0_geog, true, true) =>
      let comp0_geog'3 := Gen.iso19111.model.Crs.Geographic comp0_geog
      if (((Gen.iso19111.bound_ops.datums_equivalent (α := α)) src_geodetic hub1) = true) ∧ (((Gen.iso19111.bound_ops.datums_equivalent (α := α)) comp0_geog'3 hub1) = true) then
        let src_new := Gen.iso19111.model.BoundCRS.source_crs (α := α) bound_src
        let name := (Gen.iso19111.model.BoundCRS.name (α := α) comp0) ++ " + " ++ (Gen.iso19111.model.Crs.name (α := α) (Rs.idx components (1 : Int)))
        let t'4 ← (Gen.iso19111.model.CompoundCRS.create (α := α)) name #[Rs.idx components (0 : Int), Rs.idx components (1 : Int)]
        let dst_new := Gen.iso19111.model.Crs.Compound t'4
        let t'5 ← Gen.iso19111.factory.CoordinateOperationFactory.create_candidates (α := α) factory src_new dst_new context
        for operation in t'5 do
          let mut operation := operation
          let t'7 := Gen.iso19111.bound_ops.set_endpoints (α := α) operation source target
          operation := t'7
          res := res.push operation
        return res
    | _ =>
      pure ()
  else
    match t'1 with
    | _ =>
      pure ()
  match Rs.getO components 0 with
  | some first =>
    match first with
    | Gen.iso19111.model.Crs.Bound comp0 =>
      match ((Gen.iso19111.factory.geographic_of (α := α)) (Gen.iso19111.model.BoundCRS.target_crs (α := α) bound_src), (Gen.iso19111.factory.geographic_of (α := α)) (Gen.iso19111.model.BoundCRS.target_crs (α := α) comp0)) with
      | (some src_hub, some _) =>
        if ((Gen.iso19111.bound_ops.datums_equivalent (α := α)) (Gen.iso19111.model.BoundCRS.target_crs (α := α) bound_src) (Gen.iso19111.model.BoundCRS.target_crs (α := α) comp0)) = true then
          let t'11 ← (Gen.iso19111.model.GeographicCRS.create (α := α)) (Gen.iso19111.model.GeographicCRS.name (α := α) src_hub) (Gen.iso19111.model.GeographicCRS.datum' (α := α) src_hub) (Gen.iso19111.model.GeographicCRS.datum_ensemble (α := α) src_hub) ((Gen.iso19111.model.EllipsoidalCS.create_latitude_longitude_height (α := α)) (Gen.iso19111.model.UnitOfMeasure.degree (α := α)) (Gen.iso19111.model.UnitOfMeasure.metre (α := α)))
          let interm := Gen.iso19111.model.Crs.Geographic t'11
          let t'12 ← Gen.iso19111.factory.CoordinateOperationFactory.create_candidates (α := α) factory source interm context
          let source_to_interm := t'12
          let t'13 ← Gen.iso19111.factory.CoordinateOperationFactory.create_candidates (α := α) factory interm target context
          let interm_to_target := t'13
          for op_src in source_to_interm do
            for op_dst in interm_to_target do
              let mut t'14 : (Option (Array (Gen.iso19111.model.CoordinateOperation α))) := default
              let t'15 := (Gen.iso19111.model.CoordinateOperation.target_crs (α := α) op_src, Gen.iso19111.model.CoordinateOperation.source_crs (α := α) op_dst)
              match t'15 with
              | (some mid, some next) =>
                if (¬ (((Gen.iso19111.bound_ops.crs_equivalent (α := α)) mid next) = true)) then
                  let t'16 ← Gen.iso19111.factory.CoordinateOperationFactory.create_candidates (α := α) factory mid next context
                  t'14 := Option.map (fun (adapter : (Gen.iso19111.model.CoordinateOperation α)) => #[op_src, adapter, op_dst]) (Rs.getO t'16 0)
                else
                  match t'15 with
                  | _ =>
                    t'14 := some #[op_src, op_dst]
              | _ =>
                match t'15 with
                | _ =>
                  t'14 := some #[op_src, op_dst]
              let steps := t'14
              match steps.bind (fun (steps'17 : (Array (Gen.iso19111.model.CoordinateOperation α))) => (Gen.iso19111.compound.compute_metadata (α := α)) steps'17 context) with
              | some operation =>
                res := res.push operation
              | _ =>
                pure ()
          return res
      | _ =>
        pure ()
    | _ =>
      pure ()
    let src_geog := (Gen.iso19111.bound.extract_geographic (α := α)) (Gen.iso19111.model.BoundCRS.source_crs (α := α) bound_src)
    let hub_geog := (Gen.iso19111.factory.geographic_of (α := α)) (Gen.iso19111.model.BoundCRS.target_crs (α := α) bound_src)
    let comp0_geog := (Gen.iso19111.bound.extract_geographic (α := α)) first
    match (src_geog, hub_geog, comp0_geog) with
    | (some src_geog'19, some hub_geog'20, some comp0_geog'21) =>
      let src_geog'22 := Gen.iso19111.model.Crs.Geographic src_geog'19
      let comp0_geog'23 := Gen.iso19111.model.Crs.Geographic comp0_geog'21
      if (((((Gen.iso19111.bound_ops.single_axis_count (α := α)) (Gen.iso19111.model.BoundCRS.source_crs (α := α) bound_src)) = (some (3 : Int))) ∧ ((Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) hub_geog'20)).size) = (3 : Int))) ∧ (¬ (((Gen.iso19111.bound_ops.datums_equivalent (α := α)) src_geog'22 comp0_geog'23) = true))) ∧ (((Gen.iso19111.bound_ops.datums_equivalent (α := α)) (Gen.iso19111.model.Crs.Geographic hub_geog'20) comp0_geog'23) = true) then
        let t'24 ← Gen.iso19111.factory.CoordinateOperationFactory.create_candidates (α := α) factory source (Gen.iso19111.model.BoundCRS.target_crs (α := α) bound_src) context
        let ops1 := t'24
        let t'25 ← Gen.iso19111.factory.CoordinateOperationFactory.create_candidates (α := α) factory (Gen.iso19111.model.BoundCRS.target_crs (α := α) bound_src) target context
        let ops2 := t'25
        for op1 in ops1 do
          for op2 in ops2 do
            match (Gen.iso19111.compound.compute_metadata (α := α)) #[op1, op2] context with
            | some operation =>
              res := res.push operation
            | _ =>
              pure ()
        if ¬ (res.isEmpty = true) then
          return res
    | _ =>
      pure ()
  | _ =>
    pure ()
  Gen.iso19111.factory.CoordinateOperationFactory.create_candidates (α := α) factory (Gen.iso19111.model.BoundCRS.source_crs (α := α) bound_src) target context

partial def Gen.iso19111.bound_ops.bound_to_vertical {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (bound : (Gen.iso19111.model.BoundCRS α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let hub_is_target := ((match Gen.iso19111.model.BoundCRS.source_crs (α := α) bound with | Gen.iso19111.model.Crs.Vertical _ => true | _ => false) && (match Gen.iso19111.model.BoundCRS.target_crs (α := α) bound with | Gen.iso19111.model.Crs.Vertical _ => true | _ => false)) && (Gen.iso19111.model.Crs.is_equivalent_to_with (α := α) (Gen.iso19111.model.BoundCRS.target_crs (α := α) bound) target Gen.iso19111.equiv.Equivalence.Equivalent)
  if hub_is_target = true then
    return #[(Gen.iso19111.bound_ops.with_endpoints (α := α)) bound]
  Gen.iso19111.factory.CoordinateOperationFactory.create_candidates (α := α) factory (Gen.iso19111.model.BoundCRS.source_crs (α := α) bound) target context

partial def Gen.iso19111.compound.compound_horizontal_vertical {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (horizontal : (Gen.iso19111.model.Crs α)) (vertical : (Gen.iso19111.model.Crs α)) (geog_src : (Gen.iso19111.model.GeographicCRS α)) (geog_dst : (Gen.iso19111.model.GeographicCRS α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let db := Gen.iso19111.factory.CoordinateOperationContext.database (α := α) context
  let ignore_grids := decide (context.grid_availability = Gen.iso19111.factory.GridAvailabilityUse.IgnoreGridAvailability)
  let t'1 ← Gen.iso19111.factory.CoordinateOperationFactory.create_candidates (α := α) factory horizontal target context
  let horiz_transforms := t'1
  let has_all_grids := (fun (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) => (Id.run do
          let mut registered := false
          for operation in operations do
            if ¬ (((Gen.iso19111.compound.has_identifiers (α := α)) operation) = true) then
              continue
            registered := true
            if (ignore_grids = true) ∨ (((Option.map (fun (grids : (Array Gen.iso19111.factory.GridDescription)) => grids.all (fun (grid : Gen.iso19111.factory.GridDescription) => grid.info.available)) (Gen.iso19111.model.CoordinateOperation.grids_needed (α := α) operation db context.grid_availability).toOption).getD false) = true) then
              return (true, true)
          return (false, registered)))
  let mut res : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  let mut vertical_transforms : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  match Gen.iso19111.model.Crs.extract_vertical_crs (α := α) vertical with
  | some vertical_crs =>
    let skip_horizontal := (Gen.iso19111.compound.skip_horizontal_context (α := α)) context
    let t'3 ← (Gen.iso19111.compound.vertical_to_geog_candidates (α := α)) factory vertical vertical_crs target geog_src skip_horizontal
    vertical_transforms := t'3
    let (found_with_all_grids, _) := has_all_grids vertical_transforms
    let src_geographic := Gen.iso19111.model.Crs.Geographic geog_src
    let dst_geographic := Gen.iso19111.model.Crs.Geographic geog_dst
    if (¬ ((Gen.iso19111.model.Crs.is_equivalent_to_with (α := α) src_geographic dst_geographic Gen.iso19111.equiv.Equivalence.Equivalent) = true)) ∧ (¬ ((Gen.iso19111.model.GeographicCRS.is_2d_part_of_3d (α := α) geog_src geog_dst) = true)) then
      let geog_tmp := Gen.iso19111.model.Crs.Geographic (Gen.iso19111.model.GeographicCRS.promote_to_3d_with_axis (α := α) (Gen.iso19111.model.GeographicCRS.demote_to_2d (α := α) geog_src (some db)) (some db) (Rs.getO (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geog_dst)) (2 : Int)))
      let t'4 ← (Gen.iso19111.compound.vertical_to_geog_candidates (α := α)) factory vertical vertical_crs geog_tmp geog_src skip_horizontal
      let vertical_tmp := t'4
      let (found_with_all_grids_2, found_registered) := has_all_grids vertical_tmp
      if (found_with_all_grids_2 = true) ∧ (¬ (found_with_all_grids = true)) then
        vertical_transforms := vertical_tmp
      else
        if found_registered = true then
          vertical_transforms := vertical_transforms ++ vertical_tmp
    if (vertical_transforms.all (Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α))) = true then
      let mut candidates : (Array (String × (Gen.iso19111.model.Crs α))) := #[]
      for operation in horiz_transforms do
        if (Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) operation) = true then
          continue
        let Gen.iso19111.model.CoordinateOperation.Concatenated concatenated := operation
          | continue
        for step in Gen.iso19111.model.ConcatenatedOperation.steps' (α := α) concatenated do
          let some sub_target := (Gen.iso19111.bound_ops.operation_target (α := α)) (Gen.iso19111.model.ConcatenatedStep.operation' (α := α) step)
            | continue
          let tmp := Gen.iso19111.model.Crs.promote_to_3d (α := α) sub_target (some db)
          if (¬ ((Gen.iso19111.model.Crs.identifiers (α := α) tmp).isEmpty = true)) ∧ (¬ ((Gen.iso19111.model.Crs.is_equivalent_to_with (α := α) tmp target Gen.iso19111.equiv.Equivalence.Equivalent) = true)) then
            let t'7 := Gen.iso19111.model.Crs.name (α := α) tmp
            if ¬ Rs.mapHas candidates t'7 then
              candidates := Rs.mapPut (some Rs.cmpS) candidates t'7 tmp
      for geog_tmp in candidates.map fun e => e.2 do
        let t'8 ← (Gen.iso19111.compound.vertical_to_geog_candidates (α := α)) factory vertical vertical_crs geog_tmp geog_src context
        let vertical_tmp := t'8
        if (vertical_tmp.all (Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α))) = true then
          continue
        let t'9 ← Gen.iso19111.factory.CoordinateOperationFactory.create_candidates (α := α) factory source geog_tmp context
        let ops1 := t'9
        let t'10 ← Gen.iso19111.factory.CoordinateOperationFactory.create_candidates (α := α) factory geog_tmp target context
        let ops2 := t'10
        for op1 in ops1.filter (fun (op : (Gen.iso19111.model.CoordinateOperation α)) => !(Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) op)) do
          for op2 in ops2.filter (fun (op : (Gen.iso19111.model.CoordinateOperation α)) => !(Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) op)) do
            res := res ++ ((Gen.iso19111.compound.compute_metadata (α := α)) #[op1, op2] context).toArray
  | _ =>
    pure ()
  if (horiz_transforms.isEmpty = true) ∨ (vertical_transforms.isEmpty = true) then
    return horiz_transforms
  let target_2d := Gen.iso19111.model.Crs.demote_to_2d (α := α) target (some db)
  let same_geog := Gen.iso19111.model.Crs.is_equivalent_to_with (α := α) horizontal target_2d Gen.iso19111.equiv.Equivalence.Equivalent
  let mut cache : (Array (String × ((Array (Gen.iso19111.model.CoordinateOperation α)) × (Array (Gen.iso19111.model.CoordinateOperation α))))) := #[]
  let mut with_interpolation := false
  for vertical_transform in vertical_transforms do
    let some interpolation_geog := (Gen.iso19111.compound.interpolation_geographic (α := α)) vertical_transform (some db)
      | continue
    let key := Option.map (fun (identifier : Gen.iso19111.model.Identifier) => (Gen.iso19111.model.Identifier.code_space' (α := α) identifier) ++ ":" ++ (Gen.iso19111.model.Identifier.code' (α := α) identifier)) (Rs.getO (Gen.iso19111.model.GeographicCRS.identifiers (α := α) interpolation_geog) 0)
    let cached := key.bind (fun (key'12 : String) => Rs.mapGet cache key'12)
    let mut t'13 : ((Array (Gen.iso19111.model.CoordinateOperation α)) × (Array (Gen.iso19111.model.CoordinateOperation α))) := default
    match cached with
    | some pair =>
      t'13 := pair
    | none =>
      let t'16 ← (Gen.iso19111.compound.interpolation_legs (α := α)) factory horizontal target interpolation_geog geog_dst context
      let pair := t'16
      match key with
      | some key'17 =>
        let t'19 := Rs.mapGet cache key'17
        cache := Rs.mapPut (some Rs.cmpS) cache key'17 pair
      | _ =>
        pure ()
      t'13 := pair
    let (src_to_interp, interp_to_target) := t'13
    let interpolation := Gen.iso19111.model.Crs.Geographic interpolation_geog
    let has_only_one_op := (decide ((Int.ofNat src_to_interp.size) = (1 : Int))) && (decide ((Int.ofNat interp_to_target.size) = (1 : Int)))
    for first in src_to_interp do
      for last in interp_to_target do
        if (¬ (has_only_one_op = true)) ∧ (((same_geog = true) ∧ (((Gen.iso19111.compound.datum_names_used (α := α)) first) ≠ ((Gen.iso19111.compound.datum_names_used (α := α)) last))) ∨ (¬ (((Gen.iso19111.compound.compatible_transformations (α := α)) first last) = true))) then
          continue
        match (Gen.iso19111.compound.horiz_vertical_horiz_checked (α := α)) source target first vertical_transform last interpolation context with
        | some operation =>
          res := res.push operation
          with_interpolation := true
        | _ =>
          pure ()
  for vertical_transform in vertical_transforms do
    if (((Gen.iso19111.compound.interpolation_geographic (α := α)) vertical_transform (some db)).isNone = true) ∧ ((¬ (with_interpolation = true)) ∨ ((Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) vertical_transform) = true)) then
      for horizontal_transform in horiz_transforms do
        res := res ++ ((Gen.iso19111.compound.combine (α := α)) source target horizontal_transform vertical_transform context).toArray
  return res

partial def Gen.iso19111.compound.compound_to_geog3d {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let Gen.iso19111.model.Crs.Compound compound := source
    | return #[]
  let some geog_dst := (Gen.iso19111.factory.geographic_of (α := α)) target
    | return #[]
  let t'2 := Gen.iso19111.model.CompoundCRS.components' (α := α) compound
  if ¬ ((t'2.size = 2)) then
    return #[]
  let horizontal := Rs.idx t'2 0
  let vertical := Rs.idx t'2 1
  let inherited := Gen.iso19111.factory.CoordinateOperationContext.with_inherited_extents (α := α) context source target
  match (Gen.iso19111.derived.derived_base (α := α)) horizontal with
  | some base =>
    return (← (Gen.iso19111.compound.derived_horizontal_to_geog (α := α)) factory source target base vertical epochs inherited)
  | _ =>
    pure ()
  let t'3 ← (Gen.iso19111.compound.nad83_csrs_v7_epoch_hack (α := α)) factory source target horizontal vertical geog_dst epochs inherited
  match t'3 with
  | some found =>
    return found
  | _ =>
    pure ()
  match horizontal with
  | Gen.iso19111.model.Crs.Bound bound =>
    match (Gen.iso19111.derived.derived_base (α := α)) (Gen.iso19111.model.BoundCRS.source_crs (α := α) bound) with
    | some base =>
      let bound_base := Gen.iso19111.model.Crs.Bound ((Gen.iso19111.model.BoundCRS.create (α := α)) base (Gen.iso19111.model.BoundCRS.target_crs (α := α) bound) (Gen.iso19111.model.BoundCRS.transformation' (α := α) bound))
      return (← (Gen.iso19111.compound.derived_horizontal_to_geog (α := α)) factory source target bound_base vertical epochs inherited)
    | _ =>
      pure ()
  | _ =>
    pure ()
  if (Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geog_dst)).size) ≠ (3 : Int) then
    return (← (Gen.iso19111.compound.horizontal_only (α := α)) factory source target horizontal context)
  let t'6 := vertical
  match t'6 with
  | Gen.iso19111.model.Crs.Vertical _ =>
    pure ()
  | Gen.iso19111.model.Crs.Derived derived =>
    if ((Gen.iso19111.niche.DerivedCRS.kind (α := α) derived) = Gen.iso19111.niche.DerivedKind.Vertical) then
      pure ()
    else
      match t'6 with
      | Gen.iso19111.model.Crs.Bound bound =>
        if ((match Gen.iso19111.model.BoundCRS.source_crs (α := α) bound with | Gen.iso19111.model.Crs.Vertical _ => true | _ => false) = true) then
          pure ()
        else
          match t'6 with
          | _ =>
            return #[]
      | _ =>
        match t'6 with
        | _ =>
          return #[]
  | _ =>
    match t'6 with
    | Gen.iso19111.model.Crs.Bound bound =>
      if ((match Gen.iso19111.model.BoundCRS.source_crs (α := α) bound with | Gen.iso19111.model.Crs.Vertical _ => true | _ => false) = true) then
        pure ()
      else
        match t'6 with
        | _ =>
          return #[]
    | _ =>
      match t'6 with
      | _ =>
        return #[]
  if (match vertical with | Gen.iso19111.model.Crs.Bound _ => true | _ => false) = true then
    return (← (Gen.iso19111.compound.bound_compound_to_geog3d (α := α)) factory source target context)
  let some geog_src := (Gen.iso19111.bound.extract_geographic (α := α)) horizontal
    | return #[]
  (Gen.iso19111.compound.compound_horizontal_vertical (α := α)) factory source target horizontal vertical geog_src geog_dst inherited

partial def Gen.iso19111.compound.derived_horizontal_to_geog {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (base : (Gen.iso19111.model.Crs α)) (vertical : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let t'1 ← (Gen.iso19111.model.CompoundCRS.create (α := α)) ((Gen.iso19111.model.Crs.name (α := α) base) ++ " + " ++ (Gen.iso19111.model.Crs.name (α := α) vertical)) #[base, vertical]
  let interm := Gen.iso19111.model.Crs.Compound t'1
  let at_source := ({ source := epochs.source, target := epochs.source } : (Gen.iso19111.factory.Epochs α))
  let t'2 ← Gen.iso19111.factory.CoordinateOperationFactory.candidates_at_epochs (α := α) factory source at_source interm context
  let ops_first := t'2
  let some first := Rs.getO ops_first 0
    | return #[]
  let t'3 ← Gen.iso19111.factory.CoordinateOperationFactory.candidates_at_epochs (α := α) factory interm epochs target context
  let ops_last := t'3
  return ops_last.filterMap (fun (last : (Gen.iso19111.model.CoordinateOperation α)) => (Gen.iso19111.compound.compute_metadata (α := α)) #[first, last] context)

partial def Gen.iso19111.compound.geog_to_compound {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  if (¬ ((match target with | Gen.iso19111.model.Crs.Compound _ => true | _ => false) = true)) ∨ (((Gen.iso19111.factory.geographic_of (α := α)) source).isNone = true) then
    return #[]
  let reversed := ({ source := epochs.target, target := epochs.source } : (Gen.iso19111.factory.Epochs α))
  let t'1 ← (Gen.iso19111.compound.compound_to_geog3d (α := α)) factory target source reversed context
  return t'1.map (Gen.iso19111.model.CoordinateOperation.inverse (α := α))

partial def Gen.iso19111.compound.geog_to_vertical_alternative {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (geog : (Gen.iso19111.model.Crs α)) (vertical : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (extents : (Gen.iso19111.factory.SortExtents α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let some geographic := (Gen.iso19111.factory.geographic_of (α := α)) geog
    | return #[]
  let mut inner := context
  inner := ({ inner with guards := Rs.bitOr inner.guards (Gen.iso19111.factory.GUARD_ALTERNATIVE_GEOG (α := α) : Int) } : (Gen.iso19111.factory.CoordinateOperationContext α))
  let axes := Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)
  let mut res : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  let t'1 ← (Gen.iso19111.factory.find_ops_in_registry_direct_to (α := α)) context vertical extents
  for operation in t'1 do
    let some op_source := Gen.iso19111.model.CoordinateOperation.source_crs (α := α) operation
      | continue
    if ((Gen.iso19111.factory.geographic_of (α := α)) op_source).isNone = true then
      continue
    if ((Int.ofNat axes.size) = (3 : Int)) ∧ (¬ Num.eq (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) (Rs.idx axes (2 : Int)))) (1.0 : α)) then
      let with_z := Gen.iso19111.model.Crs.Geographic ((Gen.iso19111.compound.promote_with_axis (α := α)) (((Gen.iso19111.factory.geographic_of (α := α)) op_source).getD geographic) (some (Rs.idx axes (2 : Int))))
      let t'3 ← Gen.iso19111.factory.CoordinateOperationFactory.create_candidates (α := α) factory with_z op_source inner
      let unit_change := t'3
      let some unit_change'4 := Rs.getO unit_change 0
        | continue
      match (Gen.iso19111.compound.compute_metadata (α := α)) #[unit_change'4, operation] context with
      | some operation'5 =>
        res := res.push operation'5
      | _ =>
        pure ()
    else
      res := res.push operation
  return res

partial def Gen.iso19111.compound.geog_to_vertical_intermediate {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (geog : (Gen.iso19111.model.Crs α)) (vertical : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let Gen.iso19111.model.Crs.Vertical vertical_crs := vertical
    | return #[]
  let some datum := (Gen.iso19111.model.VerticalCRS.datum' (α := α) vertical_crs).bind (fun (datum : (Gen.iso19111.model.VerticalReferenceFrame α)) => Rs.getO (Gen.iso19111.model.VerticalReferenceFrame.identifiers (α := α) datum) 0)
    | return #[]
  let mut inner := context
  inner := ({ inner with guards := Rs.bitOr inner.guards (Gen.iso19111.factory.GUARD_VERTICAL_INTERMEDIATE (α := α) : Int) } : (Gen.iso19111.factory.CoordinateOperationContext α))
  let t'2 ← Gen.iso19111.factory.DatabaseContext.query (α := α) (Gen.iso19111.factory.CoordinateOperationContext.database (α := α) context) "SELECT auth_name, code FROM vertical_crs WHERE datum_auth_name = ? AND datum_code = ? AND deprecated = 0" #[Gen.iso19111.model.Identifier.code_space' (α := α) datum, Gen.iso19111.model.Identifier.code' (α := α) datum]
  let candidates := t'2
  let mut res : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  for row in candidates do
    let .ok candidate := Gen.iso19111.factory.AuthorityFactory.create_coordinate_reference_system (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) (Gen.iso19111.factory.CoordinateOperationContext.database (α := α) context) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int)))
      | continue
    let t'3 ← Gen.iso19111.factory.CoordinateOperationFactory.create_candidates (α := α) factory geog candidate inner
    let first := t'3
    if first.isEmpty = true then
      continue
    let t'4 ← Gen.iso19111.factory.CoordinateOperationFactory.create_candidates (α := α) factory candidate vertical inner
    let second := t'4
    let some second'5 := Rs.getO second 0
      | continue
    for op_first in first do
      if ¬ (((Gen.iso19111.compound.has_identifiers (α := α)) op_first) = true) then
        continue
      if (Gen.iso19111.model.Crs.is_equivalent_to_with (α := α) candidate vertical Gen.iso19111.equiv.Equivalence.Equivalent) = true then
        res := res.push op_first
      else
        match (Gen.iso19111.compound.compute_metadata (α := α)) #[op_first, second'5] context with
        | some operation =>
          res := res.push operation
        | _ =>
          pure ()
    if ¬ (res.isEmpty = true) then
      break
  return res

partial def Gen.iso19111.compound.horizontal_only {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (horizontal : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  if ((Gen.iso19111.factory.geographic_of (α := α)) horizontal).isNone = true then
    return #[]
  let t'1 ← Gen.iso19111.factory.CoordinateOperationFactory.create_candidates (α := α) factory horizontal target context
  let mut operations := t'1
  if operations.isEmpty = true then
    operations := operations ++ ((Gen.iso19111.compound.null_offset (α := α)) horizontal target).toArray
  return operations.map (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => (Gen.iso19111.compound.with_endpoints (α := α)) operation source target)

partial def Gen.iso19111.compound.interpolation_legs {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (horizontal : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (interpolation : (Gen.iso19111.model.GeographicCRS α)) (geog_dst : (Gen.iso19111.model.GeographicCRS α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError ((Array (Gen.iso19111.model.CoordinateOperation α)) × (Array (Gen.iso19111.model.CoordinateOperation α)))) := do
  let db := Gen.iso19111.factory.CoordinateOperationContext.database (α := α) context
  let t'1 ← Gen.iso19111.factory.CoordinateOperationFactory.create_candidates (α := α) factory horizontal (Gen.iso19111.model.Crs.Geographic interpolation) context
  let src_to_interp := t'1
  let interp_3d := Gen.iso19111.model.Crs.Geographic (Gen.iso19111.model.GeographicCRS.promote_to_3d_with_axis (α := α) (Gen.iso19111.model.GeographicCRS.demote_to_2d (α := α) interpolation (some db)) (some db) (Rs.getO (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geog_dst)) (2 : Int)))
  let t'2 ← Gen.iso19111.factory.CoordinateOperationFactory.create_candidates (α := α) factory interp_3d target context
  let interp_to_target := t'2.filter (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => !((Gen.iso19111.compound.is_gtiff_shift (α := α)) operation context))
  return (src_to_interp, interp_to_target)

partial def Gen.iso19111.compound.nad83_csrs_v7_epoch_hack {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (horizontal : (Gen.iso19111.model.Crs α)) (vertical : (Gen.iso19111.model.Crs α)) (geog_dst : (Gen.iso19111.model.GeographicCRS α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Array (Gen.iso19111.model.CoordinateOperation α)))) := do
  let some geog_src := (Gen.iso19111.factory.geographic_of (α := α)) horizontal
    | return none
  let (some source_epoch, some target_epoch) := (epochs.source, epochs.target)
    | return none
  if ((((Gen.iso19111.model.GeographicCRS.name (α := α) geog_src) ≠ "NAD83(CSRS)v7") ∨ ((Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geog_dst)).size) ≠ (3 : Int))) ∨ ((Gen.iso19111.model.GeographicCRS.name (α := α) geog_dst) ≠ (Gen.iso19111.model.GeographicCRS.name (α := α) geog_src))) ∨ (¬ Num.eq source_epoch target_epoch) then
    return none
  let is_1997 := decide ((Num.abs (source_epoch - (1997.0 : α))) < (1.0e-10 : α))
  let is_2002 := decide ((Num.abs (source_epoch - (2002.0 : α))) < (1.0e-10 : α))
  let epsg := (Gen.iso19111.factory.AuthorityFactory.create (α := α)) (Gen.iso19111.factory.CoordinateOperationContext.database (α := α) context) "EPSG"
  let (.ok v7_2d, .ok v7_3d) := (Gen.iso19111.factory.AuthorityFactory.create_coordinate_reference_system (α := α) epsg "8255", Gen.iso19111.factory.AuthorityFactory.create_coordinate_reference_system (α := α) epsg "8254")
    | return none
  if ((¬ ((Gen.iso19111.model.Crs.is_equivalent_to_with (α := α) horizontal v7_2d Gen.iso19111.equiv.Equivalence.Equivalent) = true)) ∨ (¬ ((Gen.iso19111.model.Crs.is_equivalent_to_with (α := α) (Gen.iso19111.model.Crs.Geographic geog_dst) v7_3d Gen.iso19111.equiv.Equivalence.Equivalent) = true))) ∨ (¬ (((is_1997 = true) ∧ ((Gen.iso19111.model.Crs.name (α := α) vertical) = "CGVD2013a(1997) height")) ∨ ((is_2002 = true) ∧ ((Gen.iso19111.model.Crs.name (α := α) vertical) = "CGVD2013a(2002) height")))) then
    return none
  let (.ok interm_2d, .ok interm_3d) := (Gen.iso19111.factory.AuthorityFactory.create_coordinate_reference_system (α := α) epsg (if is_1997 = true then "8240" else "8246"), Gen.iso19111.factory.AuthorityFactory.create_coordinate_reference_system (α := α) epsg (if is_1997 = true then "8239" else "8244"))
    | return none
  let t'1 ← (Gen.iso19111.model.CompoundCRS.create (α := α)) ((Gen.iso19111.model.Crs.name (α := α) interm_2d) ++ " + " ++ (Gen.iso19111.model.Crs.name (α := α) vertical)) #[interm_2d, vertical]
  let new_compound := Gen.iso19111.model.Crs.Compound t'1
  let at_source := ({ source := some source_epoch, target := some source_epoch } : (Gen.iso19111.factory.Epochs α))
  let t'2 ← Gen.iso19111.factory.CoordinateOperationFactory.candidates_at_epochs (α := α) factory new_compound at_source interm_3d context
  let ops := t'2
  return some (ops.map (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => (Gen.iso19111.compound.with_endpoints (α := α)) operation source target))

partial def Gen.iso19111.compound.vertical_geog_fallback {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let mut t'1 : ((Gen.iso19111.model.Crs α) × (Gen.iso19111.model.Crs α) × Bool) := default
  let t'2 := (source, target)
  match t'2 with
  | (Gen.iso19111.model.Crs.Vertical _, other) =>
    if (((Gen.iso19111.factory.geographic_of (α := α)) other).isSome = true) then
      t'1 := (other, source, true)
    else
      match t'2 with
      | (other, Gen.iso19111.model.Crs.Vertical _) =>
        if (((Gen.iso19111.factory.geographic_of (α := α)) other).isSome = true) then
          t'1 := (other, target, false)
        else
          match t'2 with
          | _ =>
            return #[]
      | _ =>
        match t'2 with
        | _ =>
          return #[]
  | _ =>
    match t'2 with
    | (other, Gen.iso19111.model.Crs.Vertical _) =>
      if (((Gen.iso19111.factory.geographic_of (α := α)) other).isSome = true) then
        t'1 := (other, target, false)
      else
        match t'2 with
        | _ =>
          return #[]
    | _ =>
      match t'2 with
      | _ =>
        return #[]
  let (geog, vertical, from_vertical) := t'1
  let mut res : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  if ¬ ((Gen.iso19111.factory.CoordinateOperationContext.has_guard (α := α) context (Gen.iso19111.factory.GUARD_VERTICAL_INTERMEDIATE (α := α) : Int)) = true) then
    let t'3 ← (Gen.iso19111.compound.geog_to_vertical_intermediate (α := α)) factory geog vertical context
    res := t'3
  if (res.isEmpty = true) ∧ (¬ ((Gen.iso19111.factory.CoordinateOperationContext.has_guard (α := α) context (Gen.iso19111.factory.GUARD_ALTERNATIVE_GEOG (α := α) : Int)) = true)) then
    let extents := (Gen.iso19111.factory.sort_extents (α := α)) context source target
    let t'4 ← (Gen.iso19111.compound.geog_to_vertical_alternative (α := α)) factory geog vertical context extents
    res := t'4
  if from_vertical = true then
    res := res.map (Gen.iso19111.model.CoordinateOperation.inverse (α := α))
  return res

partial def Gen.iso19111.compound.vertical_to_geog_candidates {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (vertical : (Gen.iso19111.model.Crs α)) (vertical_crs : (Gen.iso19111.model.VerticalCRS α)) (geographic : (Gen.iso19111.model.Crs α)) (horizontal : (Gen.iso19111.model.GeographicCRS α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let horizontal_datum := (Gen.iso19111.compound.geographic_datum_name (α := α)) horizontal
  let mut t'1 : (Array (Gen.iso19111.model.CoordinateOperation α)) := default
  match (Gen.iso19111.compound.same_datum_derived_vertical (α := α)) vertical geographic horizontal with
  | some first =>
    t'1 := #[first]
  | none =>
    let t'2 ← Gen.iso19111.factory.CoordinateOperationFactory.create_candidates (α := α) factory vertical geographic context
    t'1 := t'2
  let mut operations := t'1
  if (¬ ((operations.any (Gen.iso19111.compound.is_synthesized_ballpark (α := α))) = true)) ∧ (¬ (((Gen.iso19111.factory.ends_with_perfect_registry_result (α := α)) operations vertical geographic context) = true)) then
    match (Gen.iso19111.factory.geographic_of (α := α)) geographic with
    | some geog =>
      operations := operations ++ ((Gen.iso19111.compound.vertical_ballpark (α := α)) vertical vertical_crs horizontal_datum ((Gen.iso19111.compound.geographic_datum_name (α := α)) geog) geog geographic).toArray
    | _ =>
      pure ()
  return operations

partial def Gen.iso19111.derived.derived_candidates {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Array (Gen.iso19111.model.CoordinateOperation α)))) := do
  match (Gen.iso19111.derived.derived_parts (α := α)) source with
  | some (conversion, base) =>
    return (← Except.map some ((Gen.iso19111.derived.derived_to (α := α)) factory conversion base target epochs context))
  | _ =>
    pure ()
  if ((Gen.iso19111.derived.derived_parts (α := α)) target).isNone = true then
    return none
  let t'1 ← Gen.iso19111.factory.CoordinateOperationFactory.candidates_at_epochs (α := α) factory target (Gen.iso19111.factory.Epochs.swapped (α := α) epochs) source context
  let forward := t'1
  return some (forward.map (Gen.iso19111.model.CoordinateOperation.inverse (α := α)))

partial def Gen.iso19111.derived.derived_to {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (conversion : (Gen.iso19111.model.Conversion α)) (base : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let first := Gen.iso19111.model.CoordinateOperation.Conversion (Gen.iso19111.model.Conversion.inverse (α := α) conversion)
  if (Gen.iso19111.model.Crs.is_equivalent_to (α := α) base target) = true then
    return #[first]
  let mut found : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  let t'1 ← Gen.iso19111.factory.CoordinateOperationFactory.candidates_at_epochs (α := α) factory base epochs target context
  let mut seconds := t'1
  let t'3 := Gen.iso19111.factory.append_vertical_ballpark (α := α) seconds base target context
  seconds := t'3
  for second in seconds do
    match (Gen.iso19111.compound.compute_metadata (α := α)) #[first, second] context with
    | some operation =>
      found := found.push operation
    | _ =>
      pure ()
  return found

partial def Gen.iso19111.factory.CoordinateOperationFactory.candidates_at_epochs {α : Type} [Num α] (self : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  match Gen.iso19111.factory.Epochs.differing (α := α) epochs with
  | some (source_epoch, target_epoch) =>
    let t'2 ← Gen.iso19111.factory.CoordinateOperationFactory.point_motion_from_database (α := α) self source source_epoch target target_epoch context
    match t'2 with
    | some found =>
      return found
    | _ =>
      pure ()
  | _ =>
    pure ()
  Gen.iso19111.factory.CoordinateOperationFactory.create_candidates_at (α := α) self source target epochs context

partial def Gen.iso19111.factory.CoordinateOperationFactory.create_candidates {α : Type} [Num α] (self : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.factory.CoordinateOperationFactory.create_candidates_at (α := α) self source target (default : (Gen.iso19111.factory.Epochs α)) context

partial def Gen.iso19111.factory.CoordinateOperationFactory.create_candidates_at {α : Type} [Num α] (self : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let t'1 ← (Gen.iso19111.projstring.operation_from_proj_extensions (α := α)) source target
  match t'1 with
  | some operation =>
    return #[operation]
  | _ =>
    pure ()
  if ((Gen.iso19111.geodetic_ops.is_spherical_planetocentric (α := α)) source) = true then
    return (← (Gen.iso19111.geodetic_ops.spherical_planetocentric_operations (α := α)) self source target context)
  if ((Gen.iso19111.geodetic_ops.is_spherical_planetocentric (α := α)) target) = true then
    let t'2 ← Gen.iso19111.factory.CoordinateOperationFactory.create_candidates (α := α) self target source context
    return t'2.map (Gen.iso19111.model.CoordinateOperation.inverse (α := α))
  match source with
  | Gen.iso19111.model.Crs.Bound bound =>
    if ((Gen.iso19111.geodetic_ops.is_spherical_planetocentric (α := α)) (Gen.iso19111.model.BoundCRS.source_crs (α := α) bound)) = true then
      return (← (Gen.iso19111.bound_ops.bound_of_spherical_planetocentric (α := α)) self source bound target context)
  | _ =>
    match target with
    | Gen.iso19111.model.Crs.Bound bound =>
      if ((Gen.iso19111.geodetic_ops.is_spherical_planetocentric (α := α)) (Gen.iso19111.model.BoundCRS.source_crs (α := α) bound)) = true then
        let t'6 ← Gen.iso19111.factory.CoordinateOperationFactory.create_candidates (α := α) self target source context
        return t'6.map (Gen.iso19111.model.CoordinateOperation.inverse (α := α))
    | _ =>
      pure ()
  let t'8 ← (Gen.iso19111.bound_ops.bound_candidates (α := α)) self source target context
  match t'8 with
  | some bound =>
    return bound
  | _ =>
    pure ()
  if context.registry = Gen.iso19111.factory.RegistryUse.Database then
    let t'9 ← (Gen.iso19111.compound.geoid_vertical (α := α)) source target context
    let geoid := t'9
    if ¬ (geoid.isEmpty = true) then
      let mut operations := geoid
      operations := operations ++ ((Gen.iso19111.compound.vertical_geog_synthesized (α := α)) source target).toArray
      return operations
  let mut found : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  let mut direct_empty := true
  let mut direct_unfiltered_empty := true
  match target with
  | Gen.iso19111.model.Crs.Projected projected =>
    if ((Gen.iso19111.factory.projection_uses_source (α := α)) source projected context.registry) = true then
      found := found.push (Gen.iso19111.model.CoordinateOperation.Conversion (Gen.iso19111.model.Conversion.with_endpoints (α := α) (Gen.iso19111.model.ProjectedCRS.deriving_conversion (α := α) projected) source target))
  | _ =>
    pure ()
  let (source_extent, target_extent) := (Gen.iso19111.factory.crs_extents_of (α := α)) context source target
  let boxes := (source_extent.bind (Gen.iso19111.model.ObjectDomain.bounding_box (α := α)), target_extent.bind (Gen.iso19111.model.ObjectDomain.bounding_box (α := α)))
  let registry := decide (context.registry = Gen.iso19111.factory.RegistryUse.Database)
  let source_identity := if registry = true then ((Gen.iso19111.factory.registry_identity (α := α)) source context) else none
  let target_identity := if registry = true then ((Gen.iso19111.factory.registry_identity (α := α)) target context) else none
  match (registry, source_identity, target_identity) with
  | (true, some source_id, some target_id) =>
    let t'12 ← (Gen.iso19111.factory.direct_registry_operations (α := α)) context (source_id.1, source_id.2) (target_id.1, target_id.2) boxes
    let direct := t'12
    direct_unfiltered_empty := direct.isEmpty
    let direct'13 := ((Gen.iso19111.factory.filter_and_sort (α := α)) direct context ((Gen.iso19111.factory.sort_extents (α := α)) context source target)).operations
    direct_empty := direct'13.isEmpty
    let perfect := (!direct_empty) && ((Gen.iso19111.factory.has_perfect_accuracy_result (α := α)) direct'13 context source_extent target_extent)
    found := found ++ direct'13
    if perfect = true then
      return found
    let pivots_used := match context.intermediate_use with | Gen.iso19111.factory.IntermediateCrsUse.Never => false | Gen.iso19111.factory.IntermediateCrsUse.Allow => direct_empty | Gen.iso19111.factory.IntermediateCrsUse.Always => true
    if (pivots_used = true) ∧ (¬ (context.intermediates.isEmpty = true)) then
      let t'14 ← (Gen.iso19111.factory.crs_codes_intermediate_operations (α := α)) source target context Gen.iso19111.factory.PivotScope.Operations
      let codes := t'14
      found := found ++ ((Gen.iso19111.factory.filter_only (α := α)) codes source target context)
  | _ =>
    pure ()
  if (registry = true) ∧ (found.isEmpty = true) then
    let extents := (Gen.iso19111.factory.sort_extents (α := α)) context source target
    let t'15 ← (Gen.iso19111.engineering.engineering_operations (α := α)) self source target epochs context extents
    found := found ++ t'15
  if (((Gen.iso19111.derived.is_derived (α := α)) source) = true) ∧ (¬ (((Gen.iso19111.factory.has_perfect_accuracy_result (α := α)) found context source_extent target_extent) = true)) then
    let t'16 ← (Gen.iso19111.derived.derived_candidates (α := α)) self source target epochs context
    match t'16 with
    | some derived =>
      found := found ++ derived
      return found
    | _ =>
      pure ()
  if found.isEmpty = true then
    let t'17 ← (Gen.iso19111.derived.derived_candidates (α := α)) self source target epochs context
    match t'17 with
    | some derived =>
      return derived
    | _ =>
      pure ()
  let pivot_barred := ((decide (context.intermediate_use = Gen.iso19111.factory.IntermediateCrsUse.Never)) && (!(Gen.iso19111.model.Crs.identifiers (α := α) source).isEmpty)) && (!(Gen.iso19111.model.Crs.identifiers (α := α) target).isEmpty)
  let mut tried_through_intermediate := false
  if ((((registry = true) ∧ (¬ (pivot_barred = true))) ∧ (context.intermediates.isEmpty = true)) ∧ (((Gen.iso19111.factory.is_geodetic (α := α)) source) = true)) ∧ (((Gen.iso19111.factory.is_geodetic (α := α)) target) = true) then
    let same_datum := (Gen.iso19111.equiv.same_geodetic_datum_with_database (α := α)) source target context.db
    let mut pivot := if (direct_empty = true) ∧ (¬ ((Gen.iso19111.factory.CoordinateOperationContext.has_guard (α := α) context (Gen.iso19111.factory.GUARD_DATUM_PIVOT (α := α) : Int)) = true)) then ((Gen.iso19111.factory.datum_pivot_operations (α := α)) source target epochs context) else #[]
    let crs_codes_needed := ((((decide (context.intermediate_use ≠ Gen.iso19111.factory.IntermediateCrsUse.Never)) && ((decide (context.intermediate_use = Gen.iso19111.factory.IntermediateCrsUse.Always)) || (direct_unfiltered_empty && pivot.isEmpty))) && context.intermediates.isEmpty) && (!(Gen.iso19111.factory.CoordinateOperationContext.has_guard (α := α) context (Gen.iso19111.factory.GUARD_DATUM_INTERMEDIATE (α := α) : Int)))) && (!same_datum)
    if crs_codes_needed = true then
      let t'18 ← (Gen.iso19111.factory.crs_codes_intermediate_operations (α := α)) source target context Gen.iso19111.factory.PivotScope.Operations
      let codes := t'18
      pivot := pivot ++ ((Gen.iso19111.factory.filter_only (α := α)) codes source target context)
    let t'19 := found
    found := default
    let mut res := t'19
    res := res ++ pivot
    pivot := #[]
    let intermediate_tried := (((!(Gen.iso19111.factory.CoordinateOperationContext.has_guard (α := α) context (Gen.iso19111.factory.GUARD_DATUM_PIVOT (α := α) : Int))) && (!(Gen.iso19111.factory.CoordinateOperationContext.has_guard (α := α) context (Gen.iso19111.factory.GUARD_DATUM_INTERMEDIATE (α := α) : Int)))) && (decide (context.intermediate_use ≠ Gen.iso19111.factory.IntermediateCrsUse.Never))) && (!same_datum)
    let replaced := (!direct_unfiltered_empty) && ((Gen.iso19111.factory.use_only_replaced_operations (α := α)) res)
    if (intermediate_tried = true) ∧ ((direct_unfiltered_empty = true) ∨ (replaced = true)) then
      let too_small := (Gen.iso19111.factory.has_too_small_areas (α := α)) res source target context
      let all_time_dependent := res.all (Gen.iso19111.model.CoordinateOperation.requires_per_coordinate_input_time (α := α))
      if ((((res.isEmpty = true) ∨ (replaced = true)) ∨ (too_small = true)) ∨ (((all_time_dependent = true) ∧ (¬ ((Gen.iso19111.model.Crs.is_dynamic (α := α) source) = true))) ∧ (¬ ((Gen.iso19111.model.Crs.is_dynamic (α := α) target) = true)))) ∨ (((Gen.iso19111.factory.only_ensemble_null_operations (α := α)) res) = true) then
        tried_through_intermediate := true
        let t'20 ← (Gen.iso19111.factory.datum_based_intermediate_operations (α := α)) source target context
        let with_intermediate := t'20
        if (too_small = true) ∧ (¬ (res.isEmpty = true)) then
          let names := (res.map (Gen.iso19111.model.CoordinateOperation.name (α := α))).foldl (fun m x => Rs.setPut (some Rs.cmpS) m x) #[]
          let new_ones := with_intermediate.filter (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => !(names.contains (Gen.iso19111.model.CoordinateOperation.name (α := α) operation)))
          pivot := pivot ++ new_ones
        else
          pivot := pivot ++ with_intermediate
    found := res
    found := found ++ pivot
  if (match (source, target) with | (Gen.iso19111.model.Crs.Compound _, Gen.iso19111.model.Crs.Compound _) => true | _ => false) = true then
    let t'21 ← (Gen.iso19111.compound.compound_point_motion (α := α)) self source target epochs context
    let point_motion := t'21
    if ¬ (point_motion.isEmpty = true) then
      found := found ++ point_motion
      return found
  if ((((registry = true) ∧ (¬ (tried_through_intermediate = true))) ∧ (((Gen.iso19111.factory.is_geodetic (α := α)) source) = true)) ∧ (((Gen.iso19111.factory.is_geodetic (α := α)) target) = true)) ∧ (((Gen.iso19111.factory.ensemble_step_applies (α := α)) source target context) = true) then
    if (((Gen.iso19111.factory.ensemble_of (α := α)) source).isSome = true) ∧ (¬ ((Gen.iso19111.model.Crs.domains (α := α) target).isEmpty = true)) then
      let t'22 ← (Gen.iso19111.factory.ensemble_to_other_geodetic (α := α)) source target context
      found := found ++ t'22
    else
      if (((Gen.iso19111.factory.ensemble_of (α := α)) target).isSome = true) ∧ (¬ ((Gen.iso19111.model.Crs.domains (α := α) source).isEmpty = true)) then
        let t'23 ← (Gen.iso19111.factory.ensemble_to_other_geodetic (α := α)) target source context
        for operation in t'23 do
          found := found.push (Gen.iso19111.model.CoordinateOperation.inverse (α := α) operation)
  if (registry = true) ∧ (found.isEmpty = true) then
    let t'24 ← (Gen.iso19111.factory.promoted_registry_vertical (α := α)) source target boxes context
    found := found ++ t'24
  if (registry = true) ∧ (found.isEmpty = true) then
    let t'25 ← (Gen.iso19111.compound.vertical_geog_fallback (α := α)) self source target context
    found := found ++ t'25
  if (registry = true) ∧ (found.isEmpty = true) then
    let t'26 ← (Gen.iso19111.compound.vertical_pivot (α := α)) self source target context
    found := found ++ t'26
  let vertical_pair := match (source, target) with | (Gen.iso19111.model.Crs.Vertical _, Gen.iso19111.model.Crs.Vertical _) => true | _ => false
  let vertical_geographic := match (source, target) with | (Gen.iso19111.model.Crs.Vertical _, other) | (other, Gen.iso19111.model.Crs.Vertical _) => (if (((Gen.iso19111.factory.geographic_of (α := α)) other).isSome = true) then true else (match (source, target) with | _ => false)) | _ => (match (source, target) with | _ => false)
  if ((((((registry = true) ∧ ((vertical_pair = true) ∨ (vertical_geographic = true))) ∧ (found.isEmpty = true)) ∧ (direct_unfiltered_empty = true)) ∧ (context.intermediate_use ≠ Gen.iso19111.factory.IntermediateCrsUse.Never)) ∧ (context.intermediates.isEmpty = true)) ∧ (¬ ((Gen.iso19111.factory.CoordinateOperationContext.has_guard (α := α) context (Gen.iso19111.factory.GUARD_DATUM_INTERMEDIATE (α := α) : Int)) = true)) then
    let t'27 ← (Gen.iso19111.factory.crs_codes_intermediate_operations (α := α)) source target context Gen.iso19111.factory.PivotScope.Operations
    let codes := t'27
    found := found ++ ((Gen.iso19111.factory.select_candidates (α := α)) codes source target context)
  if (found.isEmpty = true) ∨ ((vertical_pair = true) ∧ (¬ (((Gen.iso19111.factory.has_perfect_accuracy_result (α := α)) found context source_extent target_extent) = true))) then
    found := found ++ ((Gen.iso19111.compound.vertical_to_vertical (α := α)) source target).toArray
  if found.isEmpty = true then
    found := found ++ ((Gen.iso19111.compound.geographic_height_change (α := α)) source target).toArray
  let t'28 ← (Gen.iso19111.compound.compound_to_geog3d (α := α)) self source target epochs context
  found := found ++ t'28
  match (source, target) with
  | (Gen.iso19111.model.Crs.Compound _, Gen.iso19111.model.Crs.Geodetic geodetic) =>
    if ((Gen.iso19111.factory.geographic_of (α := α)) target).isNone = true then
      let t'29 ← (Gen.iso19111.bound_ops.bound_to_geod (α := α)) self source geodetic target context
      found := found ++ t'29
  | _ =>
    pure ()
  match (source, target) with
  | (Gen.iso19111.model.Crs.Geodetic _, Gen.iso19111.model.Crs.Compound _) =>
    if ((Gen.iso19111.factory.geographic_of (α := α)) source).isNone = true then
      let t'30 ← Gen.iso19111.factory.CoordinateOperationFactory.create_candidates (α := α) self target source context
      found := found ++ (t'30.map (Gen.iso19111.model.CoordinateOperation.inverse (α := α)))
  | _ =>
    pure ()
  let t'31 ← (Gen.iso19111.compound.geog_to_compound (α := α)) self source target epochs context
  found := found ++ t'31
  let t'32 ← (Gen.iso19111.compound.compound_to_compound (α := α)) self source target epochs context
  found := found ++ t'32
  match (source, target) with
  | (Gen.iso19111.model.Crs.Compound _, Gen.iso19111.model.Crs.Bound _) =>
    let t'33 ← Gen.iso19111.factory.CoordinateOperationFactory.create_candidates (α := α) self target source context
    found := found ++ (t'33.map (Gen.iso19111.model.CoordinateOperation.inverse (α := α)))
  | _ =>
    pure ()
  if ((((Gen.iso19111.factory.is_geodetic (α := α)) source) = true) ∧ (((Gen.iso19111.factory.is_geodetic (α := α)) target) = true)) ∧ (¬ (((Gen.iso19111.factory.has_perfect_accuracy_result (α := α)) found context source_extent target_extent) = true)) then
    let rule := Gen.iso19111.geodetic_ops.BallparkRule.ByDatum ((Gen.iso19111.equiv.same_geodetic_datum_with_database (α := α)) source target context.db)
    if ((registry = true) ∧ (¬ (found.isEmpty = true))) ∧ (¬ ((Gen.iso19111.geodetic_ops.BallparkRule.same_datum (α := α) rule) = true)) then
      found := found ++ ((Gen.iso19111.factory.ballpark_operations (α := α)) source target rule)
      let t'34 ← Gen.iso19111.factory.CoordinateOperationFactory.geographic_geocentric_pivot (α := α) self source target rule context
      match t'34 with
      | some operations =>
        found := found ++ operations
      | _ =>
        pure ()
    else
      let t'35 ← Gen.iso19111.factory.CoordinateOperationFactory.geographic_geocentric_pivot (α := α) self source target rule context
      match t'35 with
      | some operations =>
        found := found ++ operations
      | _ =>
        let t'36 ← (Gen.iso19111.geodetic_ops.geodetic_operations (α := α)) source target rule
        found := found ++ t'36
  match source with
  | Gen.iso19111.model.Crs.Engineering _ =>
    if (Gen.iso19111.model.Crs.is_equivalent_to (α := α) source target) = true then
      let t'38 ← (Gen.iso19111.model.Transformation.create_from_code (α := α)) (Gen.iso19111.buildop.OpProps.name' (α := α) (Gen.iso19111.buildop.OpProps.new (α := α)) ("Identity transformation from " ++ (Gen.iso19111.model.Crs.name (α := α) source) ++ " to " ++ (Gen.iso19111.model.Crs.name (α := α) target))) source target (9656 : Int) (Array.replicate (Int.toNat (2 : Int)) ((Gen.iso19111.model.ParameterValue.length (α := α)) (0.0 : α))) (Gen.iso19111.factory.world_extent (α := α))
      let mut operation := t'38
      operation := ({ operation with accuracy := some (0.0 : α) } : (Gen.iso19111.model.Transformation α))
      found := found.push (Gen.iso19111.model.CoordinateOperation.Transformation operation)
  | _ =>
    pure ()
  return found

partial def Gen.iso19111.factory.CoordinateOperationFactory.create_operations {α : Type} [Num α] (self : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.factory.CoordinateOperationFactory.create_operations_between_epochs (α := α) self source target (default : (Gen.iso19111.factory.Epochs α)) context

partial def Gen.iso19111.factory.CoordinateOperationFactory.create_operations_between_epochs {α : Type} [Num α] (self : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let source'1 := (Gen.iso19111.factory.canonical_or_self (α := α)) source
  let target'2 := (Gen.iso19111.factory.canonical_or_self (α := α)) target
  if ¬ (((Gen.iso19111.projstring.has_proj_extension (α := α)) source'1 target'2) = true) then
    let t'3 ← (Gen.iso19111.factory.check_same_celestial_body (α := α)) source'1 target'2
  let u_search := (Gen.iso19111.factory.SearchScope.begin (α := α)) (Gen.iso19111.factory.CoordinateOperationContext.database (α := α) context)
  let (source'4, source_extent, _) := (Gen.iso19111.factory.resolve_crs (α := α)) source'1 context
  let (target'5, target_extent, _) := (Gen.iso19111.factory.resolve_crs (α := α)) target'2 context
  let u_shared := (Gen.iso19111.shared.enter (α := α)) #[source'4, target'5]
  let mut resolved_context := context
  if resolved_context.inherited_extents.isNone = true then
    resolved_context := ({ resolved_context with inherited_extents := some (source_extent, target_extent) } : (Gen.iso19111.factory.CoordinateOperationContext α))
  let context'6 := resolved_context
  if context'6.crs_extent_use = Gen.iso19111.factory.CrsExtentUse.Intersection then
    match ((Gen.iso19111.factory.crs_extent (α := α)) source'4, (Gen.iso19111.factory.crs_extent (α := α)) target'5) with
    | (some left, some right) =>
      if ¬ (((Gen.iso19111.factory.extent_intersects (α := α)) left right) = true) then
        return #[]
    | _ =>
      pure ()
  let t'7 ← Gen.iso19111.factory.CoordinateOperationFactory.candidates_at_epochs (α := α) self source'4 epochs target'5 context'6
  let mut found := t'7
  let t'9 := Gen.iso19111.factory.append_vertical_ballpark (α := α) found source'4 target'5 context'6
  found := t'9
  return (Gen.iso19111.factory.select_candidates (α := α)) found source'4 target'5 context'6

partial def Gen.iso19111.factory.CoordinateOperationFactory.forced_geodetic_operations {α : Type} [Num α] (self : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let source_geocentric := match source with | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric _) => true | _ => false
  let target_geocentric := match target with | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric _) => true | _ => false
  let (source_geographic, target_geographic) := (((Gen.iso19111.factory.geographic_of (α := α)) source).isSome, ((Gen.iso19111.factory.geographic_of (α := α)) target).isSome)
  if (source_geographic = true) ∧ (target_geographic = true) then
    return (Gen.iso19111.factory.forced_ballpark_operations (α := α)) source target
  if ¬ (((source_geocentric = true) ∧ (target_geographic = true)) ∨ ((source_geographic = true) ∧ (target_geocentric = true))) then
    return (Gen.iso19111.factory.forced_ballpark_operations (α := α)) source target
  if ((Gen.iso19111.equiv.same_geodetic_datum (α := α)) source target) = true then
    let t'1 ← (Gen.iso19111.geodetic_ops.forced_geographic_geocentric (α := α)) source target
    return #[t'1]
  if ¬ (source_geocentric = true) then
    let t'2 ← Gen.iso19111.factory.CoordinateOperationFactory.forced_geodetic_operations (α := α) self target source context
    return t'2.map (Gen.iso19111.model.CoordinateOperation.inverse (α := α))
  let t'3 ← (Gen.iso19111.geodetic_ops.geocentric_intermediate (α := α)) source
  let intermediate := t'3
  let t'4 ← (Gen.iso19111.geodetic_ops.geographic_geocentric_conversion (α := α)) source intermediate
  let first := Gen.iso19111.model.CoordinateOperation.Conversion t'4
  let mut found : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  let t'5 ← Gen.iso19111.factory.CoordinateOperationFactory.create_candidates (α := α) self intermediate target context
  for second in t'5 do
    match (Gen.iso19111.compound.compute_metadata (α := α)) #[first, second] context with
    | some operation =>
      found := found.push operation
    | _ =>
      pure ()
  return found

partial def Gen.iso19111.factory.CoordinateOperationFactory.geographic_geocentric_pivot {α : Type} [Num α] (self : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (rule : Gen.iso19111.geodetic_ops.BallparkRule) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Array (Gen.iso19111.model.CoordinateOperation α)))) := do
  if (Gen.iso19111.geodetic_ops.BallparkRule.same_datum (α := α) rule) = true then
    return none
  let source_geocentric := match source with | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric _) => true | _ => false
  let target_geocentric := match target with | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric _) => true | _ => false
  let source_geographic := ((Gen.iso19111.factory.geographic_of (α := α)) source).isSome
  let target_geographic := ((Gen.iso19111.factory.geographic_of (α := α)) target).isSome
  if ¬ (((source_geocentric = true) ∧ (target_geographic = true)) ∨ ((source_geographic = true) ∧ (target_geocentric = true))) then
    return none
  if ¬ (source_geocentric = true) then
    let t'1 ← Gen.iso19111.factory.CoordinateOperationFactory.geographic_geocentric_pivot (α := α) self target source rule context
    let reverse : (Array (Gen.iso19111.model.CoordinateOperation α)) := t'1.getD default
    return some (reverse.map (Gen.iso19111.model.CoordinateOperation.inverse (α := α)))
  let t'2 ← (Gen.iso19111.geodetic_ops.geocentric_intermediate (α := α)) source
  let intermediate := t'2
  let t'3 ← (Gen.iso19111.geodetic_ops.geographic_geocentric_conversion (α := α)) source intermediate
  let first := Gen.iso19111.model.CoordinateOperation.Conversion t'3
  let mut found : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  let t'4 ← Gen.iso19111.factory.CoordinateOperationFactory.create_candidates (α := α) self intermediate target context
  for second in t'4 do
    match (Gen.iso19111.compound.compute_metadata (α := α)) #[first, second] context with
    | some operation =>
      found := found.push operation
    | _ =>
      pure ()
  return some found

partial def Gen.iso19111.factory.CoordinateOperationFactory.point_motion_from_database {α : Type} [Num α] (self : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (source_epoch : α) (target : (Gen.iso19111.model.Crs α)) (target_epoch : α) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Array (Gen.iso19111.model.CoordinateOperation α)))) := do
  if Num.eq source_epoch target_epoch then
    return none
  let (some source_geodetic, some target_geodetic) := ((Gen.iso19111.factory.geodetic_of_crs (α := α)) source, (Gen.iso19111.factory.geodetic_of_crs (α := α)) target)
    | return none
  let factory := (Gen.iso19111.factory.AuthorityFactory.create (α := α)) context.db context.authority
  let t'1 ← Gen.iso19111.factory.AuthorityFactory.get_point_motion_operations_for (α := α) factory source_geodetic Gen.iso19111.factory.AlternativeGridNames.Proj
  let source_list := t'1
  if source_list.isEmpty = true then
    return none
  let t'2 ← Gen.iso19111.factory.AuthorityFactory.get_point_motion_operations_for (α := α) factory target_geodetic Gen.iso19111.factory.AlternativeGridNames.Proj
  let target_list := t'2
  if (Int.ofNat target_list.size) ≠ (Int.ofNat source_list.size) then
    return none
  let mut res : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  for (from', to) in source_list.zip target_list do
    if ¬ ((Gen.iso19111.model.Transformation.is_equivalent_to_with (α := α) from' to Gen.iso19111.equiv.Equivalence.Equivalent) = true) then
      return none
    let some point_motion_crs := Gen.iso19111.model.Transformation.source_crs (α := α) from'
      | return none
    let point_motion := (Gen.iso19111.factory.point_motion_with_epochs (α := α)) from' source_epoch target_epoch
    let mut ops : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
    if ¬ ((Gen.iso19111.model.Crs.is_equivalent_to_with (α := α) point_motion_crs source Gen.iso19111.equiv.Equivalence.Equivalent) = true) then
      let t'4 ← Gen.iso19111.factory.CoordinateOperationFactory.create_candidates (α := α) self source point_motion_crs context
      let first := t'4
      let some first'5 := Rs.getO first 0
        | return none
      ops := ops.push first'5
    ops := ops.push (Gen.iso19111.model.CoordinateOperation.Transformation point_motion)
    if ¬ ((Gen.iso19111.model.Crs.is_equivalent_to_with (α := α) point_motion_crs target Gen.iso19111.equiv.Equivalence.Equivalent) = true) then
      let t'6 ← Gen.iso19111.factory.CoordinateOperationFactory.create_candidates (α := α) self point_motion_crs target context
      let last := t'6
      let some last'7 := Rs.getO last 0
        | return none
      ops := ops.push last'7
    match (Gen.iso19111.compound.compute_metadata (α := α)) ops context with
    | some operation =>
      res := res.push operation
    | _ =>
      pure ()
  let t'8 ← Gen.iso19111.factory.CoordinateOperationFactory.forced_geodetic_operations (α := α) self source target context
  res := res ++ t'8
  return some res

partial def Gen.iso19111.factory.datum_pivot_operations {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Array (Gen.iso19111.model.CoordinateOperation α)) := Id.run do
  let (some source_datum, some target_datum) := ((Gen.iso19111.factory.datum_identity (α := α)) source context.db, (Gen.iso19111.factory.datum_identity (α := α)) target context.db)
    | return #[]
  if ((Gen.iso19111.equiv.same_geodetic_datum_with_database (α := α)) source target context.db) = true then
    return #[]
  let both_3d := (decide (((Gen.iso19111.factory.axis_count (α := α)) source) = (3 : Int))) && (decide (((Gen.iso19111.factory.axis_count (α := α)) target) = (3 : Int)))
  let candidates_source := (Gen.iso19111.factory.candidate_geodetic_crs (α := α)) context.db context.authority source_datum source
  let candidates_target := (Gen.iso19111.factory.candidate_geodetic_crs (α := α)) context.db context.authority target_datum target
  let factory := Gen.iso19111.factory.CoordinateOperationFactory.create (α := α)
  let single_pass := ((Gen.iso19111.factory.is_ignf (α := α)) source) && ((Gen.iso19111.factory.is_ignf (α := α)) target)
  let mut pairs := if single_pass = true then #[] else (candidates_source.flatMap (fun (left : (Gen.iso19111.model.Crs α)) => candidates_target.map (fun (right : (Gen.iso19111.model.Crs α)) => (left, right))))
  pairs := Rs.sortBy (fun x y => Rs.cmpI ((fun ((left, right) : ((Gen.iso19111.model.Crs α) × (Gen.iso19111.model.Crs α))) => if (!((decide ((Gen.iso19111.model.Crs.name (α := α) left) = (Gen.iso19111.model.Crs.name (α := α) source))) && (decide ((Gen.iso19111.model.Crs.name (α := α) right) = (Gen.iso19111.model.Crs.name (α := α) target))))) then (1 : Int) else 0) x) ((fun ((left, right) : ((Gen.iso19111.model.Crs α) × (Gen.iso19111.model.Crs α))) => if (!((decide ((Gen.iso19111.model.Crs.name (α := α) left) = (Gen.iso19111.model.Crs.name (α := α) source))) && (decide ((Gen.iso19111.model.Crs.name (α := α) right) = (Gen.iso19111.model.Crs.name (α := α) target))))) then (1 : Int) else 0) y)) pairs
  let mut res : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  for (left, right) in pairs do
    let (left_leg, right_leg) := if both_3d = true then ((Gen.iso19111.factory.promote_crs_to_3d (α := α)) left context.db, (Gen.iso19111.factory.promote_crs_to_3d (α := α)) right context.db) else (left, right)
    let (some first, some third) := ((Gen.iso19111.factory.pivot_leg (α := α)) source left_leg, (Gen.iso19111.factory.pivot_leg (α := α)) right_leg target)
      | continue
    let boxes := (((Gen.iso19111.factory.crs_extent (α := α)) left).bind (Gen.iso19111.model.ObjectDomain.bounding_box (α := α)), ((Gen.iso19111.factory.crs_extent (α := α)) right).bind (Gen.iso19111.model.ObjectDomain.bounding_box (α := α)))
    let .ok (changes_src, changes_dst) := (Gen.iso19111.factory.pivot_epoch_changes (α := α)) factory left right epochs context
      | continue
    let second : (Array (Gen.iso19111.model.CoordinateOperation α)) := (Except.map (fun (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) => ((Gen.iso19111.factory.filter_and_sort (α := α)) operations context ((Gen.iso19111.factory.sort_extents (α := α)) context source target)).operations) ((Gen.iso19111.factory.direct_registry_operations (α := α)) context ((Gen.iso19111.factory.identity_of (α := α)) left) ((Gen.iso19111.factory.identity_of (α := α)) right) boxes)).toOption.getD default
    let second'1 := second.filter (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => match operation with | Gen.iso19111.model.CoordinateOperation.Transformation _ | Gen.iso19111.model.CoordinateOperation.Concatenated _ => true | _ => false)
    let is_null_leg := first.isNone || third.isNone
    let linked := (Gen.iso19111.factory.pivot_chains (α := α)) second'1 first third (changes_src, changes_dst) (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => (let operation'2 := if is_null_leg = true then ((Gen.iso19111.factory.derived_from_identifier (α := α)) operation) else operation; if both_3d = true then ((Gen.iso19111.factory.promote_pivot_operation_to_3d (α := α)) operation'2 context.db) else operation'2)) source target context
    res := res ++ linked
    if (¬ (res.isEmpty = true)) ∧ (¬ (((Gen.iso19111.factory.only_results_with_proj_step (α := α)) res) = true)) then
      return res
  if (Gen.iso19111.factory.CoordinateOperationContext.has_guard (α := α) context (Gen.iso19111.factory.GUARD_DATUM_PIVOT (α := α) : Int)) = true then
    return res
  let kind : ((Gen.iso19111.model.Crs α) → Int) := fun (crs : (Gen.iso19111.model.Crs α)) => (let t'3 := (Gen.iso19111.factory.geographic_of (α := α)) crs; match t'3 with | some geographic => (if ((Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)).size) = (3 : Int)) then (1 : Int) else (match t'3 with | some _ => (0 : Int) | none => (2 : Int) | _ => default)) | _ => (match t'3 with | some _ => (0 : Int) | none => (2 : Int) | _ => default))
  let mut inner := context
  inner := ({ inner with guards := Rs.bitOr inner.guards (Gen.iso19111.factory.GUARD_DATUM_PIVOT (α := α) : Int) } : (Gen.iso19111.factory.CoordinateOperationContext α))
  let linked_pair := (fun (left : (Gen.iso19111.model.Crs α)) (right : (Gen.iso19111.model.Crs α)) => (Id.run do
          let (left_leg, right_leg) := if both_3d = true then ((Gen.iso19111.factory.promote_crs_to_3d (α := α)) left context.db, (Gen.iso19111.factory.promote_crs_to_3d (α := α)) right context.db) else (left, right)
          let (some first, some third) := ((Gen.iso19111.factory.pivot_leg (α := α)) source left_leg, (Gen.iso19111.factory.pivot_leg (α := α)) right_leg target)
            | return #[]
          let .ok (changes_src, changes_dst) := (Gen.iso19111.factory.pivot_epoch_changes (α := α)) factory left right epochs inner
            | return #[]
          let .ok second := Gen.iso19111.factory.CoordinateOperationFactory.create_candidates (α := α) factory left right inner
            | return #[]
          let second'4 := second.filter (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => !(Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) operation))
          return (Gen.iso19111.factory.pivot_chains (α := α)) second'4 first third (changes_src, changes_dst) (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => if both_3d = true then ((Gen.iso19111.factory.promote_pivot_operation_to_3d (α := α)) operation context.db) else operation) source target context))
  let iterations := if single_pass = true then (Rs.rangeI (0 : Int) ((0 : Int) + 1)) else (Rs.rangeI (1 : Int) ((2 : Int) + 1))
  for iteration in iterations do
    for left in candidates_source do
      if (Gen.iso19111.model.Crs.name (α := α) left) ≠ (Gen.iso19111.model.Crs.name (α := α) source) then
        continue
      for right in candidates_target do
        if (Gen.iso19111.model.Crs.name (α := α) right) ≠ (Gen.iso19111.model.Crs.name (α := α) target) then
          continue
        if (iteration ≠ (0 : Int)) ∧ ((decide (iteration = (1 : Int))) ≠ (decide ((kind left) = (kind right)))) then
          continue
        res := res ++ (linked_pair left right)
        if (¬ (res.isEmpty = true)) ∧ (¬ (((Gen.iso19111.factory.only_results_with_proj_step (α := α)) res) = true)) then
          return res
    for left in candidates_source do
      let same_source_name := decide ((Gen.iso19111.model.Crs.name (α := α) left) = (Gen.iso19111.model.Crs.name (α := α) source))
      for right in candidates_target do
        if (same_source_name = true) ∧ ((Gen.iso19111.model.Crs.name (α := α) right) = (Gen.iso19111.model.Crs.name (α := α) target)) then
          continue
        res := res ++ (linked_pair left right)
        if (¬ (res.isEmpty = true)) ∧ (¬ (((Gen.iso19111.factory.only_results_with_proj_step (α := α)) res) = true)) then
          return res
  return res

partial def Gen.iso19111.factory.ensemble_to_other_geodetic {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let some source_ensemble := (Gen.iso19111.factory.ensemble_of (α := α)) source
    | return #[]
  let some target_extent := (Rs.getO (Gen.iso19111.model.Crs.domains (α := α) target) 0).bind (Gen.iso19111.model.ObjectDomain.bounding_box (α := α))
    | return #[]
  let mut guarded := context
  guarded := ({ guarded with guards := Rs.bitOr guarded.guards (Rs.bitOr (Rs.bitOr (Gen.iso19111.factory.GUARD_GEOG_ALTERNATIVE (α := α) : Int) (Gen.iso19111.factory.GUARD_DATUM_INTERMEDIATE (α := α) : Int)) (Gen.iso19111.factory.GUARD_DATUM_PIVOT (α := α) : Int)) } : (Gen.iso19111.factory.CoordinateOperationContext α))
  let context'1 := guarded
  let authority := (Gen.iso19111.factory.AuthorityFactory.create (α := α)) context'1.db context'1.authority
  let factory := Gen.iso19111.factory.CoordinateOperationFactory.create (α := α)
  let is_3d := (decide (((Gen.iso19111.factory.axis_count (α := α)) source) = (3 : Int))) && (decide (((Gen.iso19111.factory.axis_count (α := α)) target) = (3 : Int)))
  let source_frame := (Gen.iso19111.equiv.geodetic_frame (α := α)) source
  let target_frame := (Gen.iso19111.equiv.geodetic_frame (α := α)) target
  let mut new_ops : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  for iteration in Rs.rangeI (0 : Int) (if is_3d = true then (2 : Int) else (1 : Int)) do
    let intermediate := if ¬ (is_3d = true) then Gen.iso19111.factory.GeodeticNature.Geographic2D else (if iteration = (0 : Int) then Gen.iso19111.factory.GeodeticNature.Geographic3D else Gen.iso19111.factory.GeodeticNature.Geocentric)
    for member in Gen.iso19111.model.DatumEnsemble.members' (α := α) source_ensemble do
      let Gen.iso19111.model.Datum.Geodetic member_frame := member
        | continue
      let some member_extent := (Rs.getO (Gen.iso19111.model.GeodeticReferenceFrame.domains (α := α) member_frame) 0).bind (Gen.iso19111.model.ObjectDomain.bounding_box (α := α))
        | continue
      if ¬ ((Gen.iso19111.model.BoundingBox.intersects (α := α) member_extent target_extent) = true) then
        continue
      match context'1.area_of_interest.bind (Gen.iso19111.model.ObjectDomain.bounding_box (α := α)) with
      | some area =>
        if ¬ ((Gen.iso19111.model.BoundingBox.intersects (α := α) member_extent area) = true) then
          continue
      | _ =>
        pure ()
      let some (member_auth, member_code) := (Gen.iso19111.factory.frame_identity (α := α)) member_frame
        | continue
      let t'3 ← Gen.iso19111.factory.AuthorityFactory.create_geodetic_crs_from_datum (α := α) authority member_auth member_code (Gen.iso19111.factory.GeodeticNature.sql_type (α := α) intermediate)
      let member_crs := t'3
      for member_geog in member_crs.map (Gen.iso19111.model.Crs.from_GeodeticCRS (α := α)) do
        let mut ops : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
        let mut ops_last_conversion : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
        if (((Gen.iso19111.factory.geodetic_nature (α := α)) member_geog) = Gen.iso19111.factory.GeodeticNature.Geocentric) ∧ (((Gen.iso19111.factory.geodetic_nature (α := α)) target) = Gen.iso19111.factory.GeodeticNature.Geographic3D) then
          match target_frame.bind (Gen.iso19111.factory.frame_identity (α := α)) with
          | some (target_auth, target_code) =>
            let t'4 ← Gen.iso19111.factory.AuthorityFactory.create_geodetic_crs_from_datum (α := α) authority target_auth target_code (Gen.iso19111.factory.GeodeticNature.sql_type (α := α) Gen.iso19111.factory.GeodeticNature.Geocentric)
            let geocentric := t'4
            match Rs.getO geocentric 0 with
            | some first =>
              let first'6 := Gen.iso19111.model.Crs.from_GeodeticCRS (α := α) first
              let t'7 ← Gen.iso19111.factory.CoordinateOperationFactory.create_operations (α := α) factory member_geog first'6 context'1
              ops := t'7
              let t'8 ← Gen.iso19111.factory.CoordinateOperationFactory.create_operations (α := α) factory first'6 target context'1
              ops_last_conversion := t'8
            | _ =>
              pure ()
          | _ =>
            pure ()
        if ops.isEmpty = true then
          ops_last_conversion := #[]
          let t'10 ← Gen.iso19111.factory.CoordinateOperationFactory.create_operations (α := α) factory member_geog target context'1
          ops := t'10
        if (((Gen.iso19111.factory.geodetic_nature (α := α)) member_geog) = ((Gen.iso19111.factory.geodetic_nature (α := α)) source)) ∧ (((Gen.iso19111.factory.same_coordinate_system (α := α)) member_geog source) = true) then
          for op in ops.filter (fun (op : (Gen.iso19111.model.CoordinateOperation α)) => !(Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) op)) do
            let mut new_op := op
            if ((Option.map (fun (interpolation : (Gen.iso19111.model.Crs α)) => Gen.iso19111.model.Crs.is_equivalent_to_with (α := α) interpolation member_geog Gen.iso19111.equiv.Equivalence.Equivalent) ((Gen.iso19111.factory.interpolation_of (α := α)) new_op)).getD false) = true then
              let t'12 := Gen.iso19111.factory.set_interpolation_of (α := α) new_op source
              new_op := t'12
            match Rs.getO ops_last_conversion 0 with
            | some last =>
              let some joined := (Gen.iso19111.compound.compute_metadata (α := α)) #[new_op, last] context'1
                | continue
              new_op := joined
            | _ =>
              pure ()
            new_ops := new_ops.push ((Gen.iso19111.factory.with_endpoints_of (α := α)) new_op source target)
        else
          let mut ops_first_conversion : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
          let mut ops_first : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
          if (((Gen.iso19111.factory.geodetic_nature (α := α)) member_geog) = Gen.iso19111.factory.GeodeticNature.Geocentric) ∧ (((Gen.iso19111.factory.geodetic_nature (α := α)) source) = Gen.iso19111.factory.GeodeticNature.Geographic3D) then
            match source_frame.bind (Gen.iso19111.factory.frame_identity (α := α)) with
            | some (source_auth, source_code) =>
              let t'15 ← Gen.iso19111.factory.AuthorityFactory.create_geodetic_crs_from_datum (α := α) authority source_auth source_code (Gen.iso19111.factory.GeodeticNature.sql_type (α := α) Gen.iso19111.factory.GeodeticNature.Geocentric)
              let geocentric := t'15
              match Rs.getO geocentric 0 with
              | some first =>
                let first'17 := Gen.iso19111.model.Crs.from_GeodeticCRS (α := α) first
                let t'18 ← Gen.iso19111.factory.CoordinateOperationFactory.create_operations (α := α) factory source first'17 context'1
                ops_first_conversion := t'18
                let mut without_pivot := context'1
                without_pivot := ({ without_pivot with guards := Rs.bitAnd without_pivot.guards (2 ^ 8 - 1 - (Gen.iso19111.factory.GUARD_DATUM_PIVOT (α := α) : Int)) } : (Gen.iso19111.factory.CoordinateOperationContext α))
                let t'19 ← Gen.iso19111.factory.CoordinateOperationFactory.create_operations (α := α) factory first'17 member_geog without_pivot
                ops_first := t'19
              | _ =>
                pure ()
            | _ =>
              pure ()
          if ops_first.isEmpty = true then
            ops_first_conversion := #[]
            let t'21 ← Gen.iso19111.factory.CoordinateOperationFactory.create_operations (α := α) factory source member_geog context'1
            ops_first := t'21
          match (Rs.getO ops_first 0).filter (fun (op : (Gen.iso19111.model.CoordinateOperation α)) => !(Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) op)) with
          | some op_first =>
            for op in ops.filter (fun (op : (Gen.iso19111.model.CoordinateOperation α)) => !(Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) op)) do
              let mut steps : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
              steps := steps ++ (Rs.getO ops_first_conversion 0).toArray
              steps := steps.push op_first
              steps := steps.push op
              steps := steps ++ (Rs.getO ops_last_conversion 0).toArray
              match (Gen.iso19111.compound.compute_metadata (α := α)) steps context'1 with
              | some joined =>
                new_ops := new_ops.push joined
              | _ =>
                pure ()
          | _ =>
            pure ()
  return new_ops

partial def Gen.iso19111.factory.pivot_epoch_changes {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (left : (Gen.iso19111.model.Crs α)) (right : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError ((Array (Gen.iso19111.model.CoordinateOperation α)) × (Array (Gen.iso19111.model.CoordinateOperation α)))) := do
  if (Gen.iso19111.factory.Epochs.differing (α := α) epochs).isNone = true then
    return (#[], #[])
  let t'1 ← (Gen.iso19111.factory.point_motion_candidates (α := α)) left context
  if ¬ (t'1.isEmpty = true) then
    let t'2 ← Gen.iso19111.factory.CoordinateOperationFactory.candidates_at_epochs (α := α) factory left epochs left context
    let changes := t'2
    return (changes, #[])
  let t'3 ← (Gen.iso19111.factory.point_motion_candidates (α := α)) right context
  if ¬ (t'3.isEmpty = true) then
    let t'4 ← Gen.iso19111.factory.CoordinateOperationFactory.candidates_at_epochs (α := α) factory right epochs right context
    let changes := t'4
    return (#[], changes)
  return (#[], #[])

partial def Gen.iso19111.geodetic_ops.spherical_planetocentric_operations {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Spherical spherical) := source
    | return #[]
  if (((Gen.iso19111.factory.geographic_of (α := α)) target).isSome = true) ∧ (((Gen.iso19111.equiv.same_geodetic_datum (α := α)) source target) = true) then
    let t'2 ← (Gen.iso19111.geodetic_ops.geographic_geocentric_conversion (α := α)) source target
    return #[Gen.iso19111.model.CoordinateOperation.Conversion t'2]
  let t'3 ← (Gen.iso19111.model.GeographicCRS.create (α := α)) (spherical.identified.name ++ " (geographic)") spherical.datum spherical.ensemble ((Gen.iso19111.model.EllipsoidalCS.create_latitude_longitude (α := α)) (Gen.iso19111.model.UnitOfMeasure.degree (α := α)))
  let intermediate := Gen.iso19111.model.Crs.Geographic t'3
  let t'4 ← (Gen.iso19111.geodetic_ops.geographic_geocentric_conversion (α := α)) source intermediate
  let first := Gen.iso19111.model.CoordinateOperation.Conversion t'4
  let mut t'5 : (Array (Gen.iso19111.model.CoordinateOperation α)) := default
  let t'6 := target
  match t'6 with
  | Gen.iso19111.model.Crs.Projected projected =>
    if ((Gen.iso19111.model.Crs.is_equivalent_to (α := α) source (Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) projected))) = true) then
      t'5 := #[Gen.iso19111.model.CoordinateOperation.Conversion (Gen.iso19111.model.Conversion.with_endpoints (α := α) (Gen.iso19111.model.ProjectedCRS.deriving_conversion (α := α) projected) intermediate target)]
    else
      match t'6 with
      | _ =>
        let t'9 ← Gen.iso19111.factory.CoordinateOperationFactory.create_candidates (α := α) factory intermediate target context
        t'5 := t'9
  | _ =>
    match t'6 with
    | _ =>
      let t'11 ← Gen.iso19111.factory.CoordinateOperationFactory.create_candidates (α := α) factory intermediate target context
      t'5 := t'11
  let seconds := t'5
  return seconds.map (fun (second : (Gen.iso19111.model.CoordinateOperation α)) => (Gen.iso19111.compound.compute_metadata_unchecked (α := α)) #[first, second])

end

def Gen.iso19111.bound_ops.intermediate_operation {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (base_geog : (Gen.iso19111.model.Crs α)) (transformation : (Gen.iso19111.model.CoordinateOperation α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.CoordinateOperation α))) := do
  let some transformation_source := (Gen.iso19111.bound_ops.operation_source (α := α)) transformation
    | return none
  if ((Gen.iso19111.bound_ops.crs_equivalent (α := α)) base_geog transformation_source) = true then
    return none
  let t'1 ← Gen.iso19111.factory.CoordinateOperationFactory.create_candidates (α := α) factory base_geog transformation_source context
  return Rs.getO t'1 0

end ProjModel
