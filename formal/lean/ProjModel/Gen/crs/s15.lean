-- Written by formal/extract from src/crs.rs, src/engine.rs, src/iso19111/coordinate_metadata.rs, src/iso19111/crs_ops.rs, src/iso19111/factory.rs, src/iso19111/json.rs, src/iso19111/model.rs, src/iso19111/projstring.rs, src/iso19111/wkt_import.rs, src/projections/interrupted.rs, src/projections/legacy.rs, src/projections/mod.rs, src/projections/nkg.rs, src/projections/ob_tran.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.context.s01
import ProjModel.Gen.crs.s00
import ProjModel.Gen.crs.s01
import ProjModel.Gen.crs.s06
import ProjModel.Gen.crs.s07
import ProjModel.Gen.crs_text
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.datum_ops.s01
import ProjModel.Gen.engine.datum_ops.s03
import ProjModel.Gen.engine.legacy.s00
import ProjModel.Gen.engine.legacy.s01
import ProjModel.Gen.engine.legacy.s02
import ProjModel.Gen.engine.nkg.s00
import ProjModel.Gen.engine.nkg.s01
import ProjModel.Gen.engine.nkg.s03
import ProjModel.Gen.engine.plan.s02
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.engine.s02
import ProjModel.Gen.engine.s03
import ProjModel.Gen.engine.s04
import ProjModel.Gen.errno
import ProjModel.Gen.error
import ProjModel.Gen.iso19111.bound.s02
import ProjModel.Gen.iso19111.bound_export.s05
import ProjModel.Gen.iso19111.bound_import.s02
import ProjModel.Gen.iso19111.bound_import.s03
import ProjModel.Gen.iso19111.bound_import.s04
import ProjModel.Gen.iso19111.buildop.s00
import ProjModel.Gen.iso19111.buildop.s11
import ProjModel.Gen.iso19111.compound.s12
import ProjModel.Gen.iso19111.coordinate_metadata.s02
import ProjModel.Gen.iso19111.coordinate_metadata.s05
import ProjModel.Gen.iso19111.crs_ops.s00
import ProjModel.Gen.iso19111.crs_ops.s04
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s01
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.factory.s04
import ProjModel.Gen.iso19111.factory.s05
import ProjModel.Gen.iso19111.factory.s09
import ProjModel.Gen.iso19111.identify.s02
import ProjModel.Gen.iso19111.json.s00
import ProjModel.Gen.iso19111.json.s01
import ProjModel.Gen.iso19111.json.s02
import ProjModel.Gen.iso19111.json.s03
import ProjModel.Gen.iso19111.json.s04
import ProjModel.Gen.iso19111.json_read.s02
import ProjModel.Gen.iso19111.json_read.s12
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.model.s04
import ProjModel.Gen.iso19111.model.s05
import ProjModel.Gen.iso19111.niche.s00
import ProjModel.Gen.iso19111.niche.s02
import ProjModel.Gen.iso19111.proj_crs.s05
import ProjModel.Gen.iso19111.projfam.s05
import ProjModel.Gen.iso19111.projstring.s00
import ProjModel.Gen.iso19111.projstring.s01
import ProjModel.Gen.iso19111.projstring.s02
import ProjModel.Gen.iso19111.projstring.s04
import ProjModel.Gen.iso19111.projstring.s06
import ProjModel.Gen.iso19111.search_cache.s02
import ProjModel.Gen.iso19111.wkt.s00
import ProjModel.Gen.iso19111.wkt_grammar
import ProjModel.Gen.iso19111.wkt_import.niche.s02
import ProjModel.Gen.iso19111.wkt_import.s00
import ProjModel.Gen.iso19111.wkt_import.s01
import ProjModel.Gen.iso19111.wkt_import.s02
import ProjModel.Gen.iso19111.wkt_import.s03
import ProjModel.Gen.iso19111.wkt_import.s04
import ProjModel.Gen.iso19111.wkt_import.s05
import ProjModel.Gen.iso19111.wkt_import.s11
import ProjModel.Gen.log_channel
import ProjModel.Gen.network.s00
import ProjModel.Gen.outside
import ProjModel.Gen.proj.s00
import ProjModel.Gen.proj_words
import ProjModel.Gen.projdb
import ProjModel.Gen.projections.adams.s02
import ProjModel.Gen.projections.aea.s02
import ProjModel.Gen.projections.aeqd.s02
import ProjModel.Gen.projections.affine.s02
import ProjModel.Gen.projections.airocean.s02
import ProjModel.Gen.projections.airy.s02
import ProjModel.Gen.projections.axisswap.s02
import ProjModel.Gen.projections.bipc.s02
import ProjModel.Gen.projections.bonne.s02
import ProjModel.Gen.projections.calcofi.s02
import ProjModel.Gen.projections.cass.s02
import ProjModel.Gen.projections.ccon.s02
import ProjModel.Gen.projections.cea.s02
import ProjModel.Gen.projections.chamb.s02
import ProjModel.Gen.projections.col_urban.s02
import ProjModel.Gen.projections.conversions.s02
import ProjModel.Gen.projections.ellip.s02
import ProjModel.Gen.projections.eqc.s02
import ProjModel.Gen.projections.eqdc.s02
import ProjModel.Gen.projections.geos.s02
import ProjModel.Gen.projections.gnom.s02
import ProjModel.Gen.projections.gridshift.s10
import ProjModel.Gen.projections.guyou.s02
import ProjModel.Gen.projections.healpix.s02
import ProjModel.Gen.projections.hourglass.s02
import ProjModel.Gen.projections.imw_p.s02
import ProjModel.Gen.projections.interrupt.s02
import ProjModel.Gen.projections.interrupted.s00
import ProjModel.Gen.projections.interrupted.s01
import ProjModel.Gen.projections.interrupted.s02
import ProjModel.Gen.projections.interrupted.s03
import ProjModel.Gen.projections.krovak.s02
import ProjModel.Gen.projections.labrd.s02
import ProjModel.Gen.projections.laea.s02
import ProjModel.Gen.projections.lagrng.s02
import ProjModel.Gen.projections.lcca.s02
import ProjModel.Gen.projections.misc.s02
import ProjModel.Gen.projections.mod_ster.s02
import ProjModel.Gen.projections.models.s14
import ProjModel.Gen.projections.more.s02
import ProjModel.Gen.projections.nsper.s02
import ProjModel.Gen.projections.nzmg.s02
import ProjModel.Gen.projections.ob_tran.s00
import ProjModel.Gen.projections.ob_tran.s01
import ProjModel.Gen.projections.ob_tran.s03
import ProjModel.Gen.projections.ocea.s02
import ProjModel.Gen.projections.oea.s02
import ProjModel.Gen.projections.omerc.s02
import ProjModel.Gen.projections.ortho.s02
import ProjModel.Gen.projections.patterson.s02
import ProjModel.Gen.projections.peirce.s02
import ProjModel.Gen.projections.polyhedral.s02
import ProjModel.Gen.projections.qsc.s02
import ProjModel.Gen.projections.robin.s02
import ProjModel.Gen.projections.rouss.s02
import ProjModel.Gen.projections.s2.s02
import ProjModel.Gen.projections.sch.s02
import ProjModel.Gen.projections.simple.s02
import ProjModel.Gen.projections.som.s02
import ProjModel.Gen.projections.sphere2.s02
import ProjModel.Gen.projections.sphere3.s02
import ProjModel.Gen.projections.sphere_ops.s02
import ProjModel.Gen.projections.spheroid.s02
import ProjModel.Gen.projections.spilhaus.s02
import ProjModel.Gen.projections.stere.s02
import ProjModel.Gen.projections.sterea.s02
import ProjModel.Gen.projections.tmerczoned.s02
import ProjModel.Gen.projections.topocentric.s02
import ProjModel.Gen.projections.tpeqd.s02
import ProjModel.Gen.tmerc.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

mutual

partial def Gen.crs.ignf_definition {α : Type} [Num α] (code : String) : (Except Gen.engine.CreateError String) := do
  let t'1 ← Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => Gen.engine.CreateError.Unsupported "proj.db") (Gen.iso19111.factory.DatabaseContext.create (α := α))
  let db := t'1
  let t'2 ← Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => Gen.engine.CreateError.IllegalValue "init") ((Gen.iso19111.json.create_from_user_input (α := α)) ("IGNF:" ++ code) db)
  let crs := t'2
  Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => Gen.engine.CreateError.IllegalValue "init") (Gen.iso19111.model.Crs.export_to_proj_string (α := α) (Gen.iso19111.model.Crs.create_bound_crs_to_wgs84_if_possible (α := α) crs db))

partial def Gen.crs.init_definition {α : Type} [Num α] (spec : String) : (Except Gen.engine.CreateError String) := do
  let spec'1 := Rs.trim spec
  match Rs.splitOnce spec'1 (Rs.pChar ':') with
  | some (file, section') =>
    if file = "IGNF" then
      return (← (Gen.crs.ignf_definition (α := α)) section')
    if ¬ ((Rs.eqIgnoreCase file "epsg") = true) then
      return (← (Gen.crs.init_file_section (α := α)) file section')
  | _ =>
    pure ()
  let t'2 ← Rs.okOr ((Rs.stripPrefix spec'1 (Rs.pStr "epsg:")).or (Rs.stripPrefix spec'1 (Rs.pStr "EPSG:"))) (Gen.engine.CreateError.IllegalValue "init")
  let code := t'2
  let t'3 ← Except.mapError (fun (_ : Unit) => Gen.engine.CreateError.IllegalValue "init") (Rs.parseInt 0 (2 ^ 32 - 1) code)
  let code'4 := t'3
  match Gen.iso19111.factory.DatabaseContext.create (α := α) with
  | .ok db =>
    let t'5 := (Gen.iso19111.json.create_from_user_input (α := α)) ("EPSG:" ++ (toString code'4)) db
    match t'5 with
    | .ok part__7 =>
      if ((match part__7 with | Gen.iso19111.model.Crs.Projected _ => true | _ => false) = true) then
        let crs := part__7
        let bound := Gen.iso19111.model.Crs.create_bound_crs_to_wgs84_if_possible (α := α) crs db
        match Gen.iso19111.model.Crs.export_to_proj_string (α := α) bound with
        | .ok definition =>
          return definition
        | _ =>
          pure ()
      else
        match t'5 with
        | _ =>
          pure ()
    | _ =>
      match t'5 with
      | _ =>
        pure ()
  | _ =>
    pure ()
  match ((Gen.projdb.with_db (α := α)) (fun (connection : (Gen.outside.Connection α)) => (Gen.crs.load_crs (α := α)) connection code'4) : (Except Gen.projdb.DbFail (Gen.crs.Loaded α))) with
  | .ok loaded =>
    return loaded.definition
  | .error (Gen.projdb.DbFail.Open _) =>
    throw (Gen.engine.CreateError.Unsupported "proj.db")
  | .error (Gen.projdb.DbFail.Sql _) =>
    throw (Gen.engine.CreateError.IllegalValue "init")

partial def Gen.engine.Operation.create {α : Type} [Num α] (definition : String) : (Except Gen.engine.CreateError (Gen.engine.Operation α)) :=
  (Gen.engine.Operation.create_with (α := α)) definition Gen.engine.DatumMode.Shift Gen.proj.ForceOver.No Gen.engine.UnknownKeys.Refuse

partial def Gen.engine.Operation.create_keeping_unknown {α : Type} [Num α] (definition : String) : (Except Gen.engine.CreateError (Gen.engine.Operation α)) :=
  (Gen.engine.Operation.create_with (α := α)) definition Gen.engine.DatumMode.Shift Gen.proj.ForceOver.No Gen.engine.UnknownKeys.Keep

partial def Gen.engine.Operation.create_with {α : Type} [Num α] (definition : String) (datum : Gen.engine.DatumMode) (over : Gen.proj.ForceOver) (unknown : Gen.engine.UnknownKeys) : (Except Gen.engine.CreateError (Gen.engine.Operation α)) := do
  let t'1 ← (Gen.crs.expand_dictionary_init (α := α)) definition
  let expanded := t'1
  let definition'2 := expanded.getD definition
  let t'3 ← (Gen.engine.nkg.from_definition (α := α)) definition'2
  match t'3 with
  | some step =>
    return ({ step := step, name := "pipeline", context := Gen.context.Context.new (α := α), parameters := #[] } : (Gen.engine.Operation α))
  | _ =>
    pure ()
  let t'4 ← (Gen.engine.Params.parse (α := α)) definition'2
  let mut params := t'4
  let t'6 ← Gen.engine.expand_init (α := α) params
  params := t'6
  let name := (Gen.engine.Params.text (α := α) params "proj").getD ""
  if name.isEmpty = true then
    throw (if (Rs.contains definition'2 (Rs.pStr "proj=")) = true then (Gen.engine.CreateError.MissingArgument "proj") else (Gen.engine.CreateError.IllegalValue "proj"))
  if name = "pipeline" then
    let t'7 ← (Gen.engine.build_pipeline (α := α)) definition'2 over unknown
    return ({ step := Gen.engine.Pipeline.toStep (α := α) t'7, name := "pipeline", context := Gen.context.Context.new (α := α), parameters := #[] } : (Gen.engine.Operation α))
  if over = Gen.proj.ForceOver.Yes then
    let (t'8, t'9) := Gen.engine.Params.append (α := α) params "over" true
    params := t'9
  let t'11 ← Gen.engine.prepare_params (α := α) params
  params := t'11
  let t'13 := Gen.engine.append_default_ellipsoid (α := α) params
  params := t'13
  if datum = Gen.engine.DatumMode.Projection then
    for key in #["towgs84", "nadgrids", "geoidgrids"] do
      let t'15 := Gen.engine.Params.hide (α := α) params key
      params := t'15
    let t'17 := Gen.engine.Params.hide (α := α) params "axis"
    params := t'17
  let name'18 := (Gen.engine.Params.text (α := α) params "proj").getD ""
  if name'18.isEmpty = true then
    throw (Gen.engine.CreateError.MissingArgument "proj")
  let t'19 ← (Gen.engine.Frame.from_params (α := α)) params
  let frame := t'19
  let t'20 ← (Gen.engine.finish_step (α := α)) name'18 params frame unknown
  let step := t'20
  return ({ step := step, name := name'18, context := Gen.context.Context.new (α := α), parameters := Gen.engine.Params.listing (α := α) params } : (Gen.engine.Operation α))

partial def Gen.engine.build_pipeline {α : Type} [Num α] (definition : String) (over : Gen.proj.ForceOver) (unknown : Gen.engine.UnknownKeys) : (Except Gen.engine.CreateError (Gen.engine.Pipeline α)) := do
  let parts := (Gen.engine.split_pipeline (α := α)) definition
  if (¬ ((Rs.contains (Rs.idx parts (0 : Int)) (Rs.pStr "proj=pipeline")) = true)) ∨ (((Gen.engine.step_precedes_pipeline (α := α)) definition) = true) then
    throw (Gen.engine.CreateError.Syntax "+step found outside pipeline")
  if (Int.ofNat parts.size) < (2 : Int) then
    throw ((Gen.engine.CreateError.rejected (α := α)) (Gen.errno.PROJ_ERR_INVALID_OP_WRONG_SYNTAX (α := α) : Int) "")
  let header := (Gen.proj_words.words (α := α)) (Rs.idx parts (0 : Int))
  let header_words := header.map (fun (word : String) => Rs.trimStartMatches word (Rs.pChar '+'))
  if (Int.ofNat (header_words.filter (fun (word : String) => Rs.startsWith word (Rs.pStr "proj="))).size) > (1 : Int) then
    throw ((Gen.engine.CreateError.rejected (α := α)) (Gen.errno.PROJ_ERR_INVALID_OP_WRONG_SYNTAX (α := α) : Int) "Pipeline: proj= operator before first step not allowed")
  if (header_words.any (fun (word : String) => Rs.startsWith word (Rs.pStr "o_proj="))) = true then
    throw ((Gen.engine.CreateError.rejected (α := α)) (Gen.errno.PROJ_ERR_INVALID_OP_WRONG_SYNTAX (α := α) : Int) "Pipeline: o_proj= operator before first step not allowed")
  let t'1 ← (Gen.engine.Params.parse (α := α)) (Rs.idx parts (0 : Int))
  let mut header_params := t'1
  if over = Gen.proj.ForceOver.Yes then
    let (t'2, t'3) := Gen.engine.Params.append (α := α) header_params "over" true
    header_params := t'3
  let frame : (Gen.engine.Frame α) := ((Gen.engine.Frame.from_params (α := α)) header_params).toOption.getD (((Gen.engine.Frame.from_params (α := α)) (((Gen.engine.Params.parse (α := α)) "+proj=pipeline +ellps=GRS80").toOption.getD default)).toOption.getD default)
  let mut steps : (Array (Gen.engine.PipeStep α)) := #[]
  for chunk in Rs.slice parts (1 : Int) (Int.ofNat parts.size) do
    let t'4 ← (Gen.engine.Params.parse (α := α)) chunk
    let mut step_params := t'4
    for (key, value) in Gen.engine.Params.pairs (α := α) header_params do
      if ((key = "proj") ∨ (key = "step")) ∨ (key = "inv") then
        continue
      if ¬ ((Gen.engine.Params.flag (α := α) step_params key) = true) then
        let text := match value with | some value'5 => key ++ "=" ++ value'5 | none => key
        let (t'6, t'7) := Gen.engine.Params.append (α := α) step_params text true
        step_params := t'7
    let t'9 ← Gen.engine.prepare_params (α := α) step_params
    step_params := t'9
    let inverted := Gen.engine.Params.flag (α := α) step_params "inv"
    let omit_fwd := Gen.engine.Params.flag (α := α) step_params "omit_fwd"
    let omit_inv := Gen.engine.Params.flag (α := α) step_params "omit_inv"
    let name := (Gen.engine.Params.text (α := α) step_params "proj").getD ""
    if name = "pipeline" then
      throw (Gen.engine.CreateError.Syntax "nested pipeline not supported")
    if name.isEmpty = true then
      throw (Gen.engine.CreateError.MissingArgument "proj")
    let t'10 ← (Gen.engine.Frame.from_params (α := α)) step_params
    let step_frame := t'10
    let t'11 ← (Gen.engine.finish_step (α := α)) name step_params step_frame unknown
    let step := t'11
    steps := steps.push ({ name := name, inverted := inverted, omit_fwd := omit_fwd, omit_inv := omit_inv, inner := step } : (Gen.engine.PipeStep α))
  if (Gen.engine.Params.flag (α := α) header_params "inv") = true then
    steps := steps.reverse
    for t'13 in Rs.rangeI 0 (Int.ofNat steps.size) do
      let t'16 := t'13
      steps := Rs.setIdx steps t'16 ({ (Rs.idx steps t'16) with inverted := !(Rs.idx steps t'16).inverted } : (Gen.engine.PipeStep α))
      let t'17 := (Rs.idx steps t'16).omit_fwd
      steps := Rs.setIdx steps t'16 ({ (Rs.idx steps t'16) with omit_fwd := (Rs.idx steps t'16).omit_inv } : (Gen.engine.PipeStep α))
      steps := Rs.setIdx steps t'16 ({ (Rs.idx steps t'16) with omit_inv := t'17 } : (Gen.engine.PipeStep α))
  if steps.isEmpty = true then
    throw ((Gen.engine.CreateError.rejected (α := α)) (Gen.errno.PROJ_ERR_INVALID_OP_WRONG_SYNTAX (α := α) : Int) "")
  for step in steps do
    if ((step.omit_fwd = true) ∨ (¬ (step.inverted = true))) ∨ (step.inner.needs_pipeline_stack = true) then
      continue
    let probe := ((Gen.network.with_inverse_probe (α := α)) (fun (_ : Unit) => step.inner.inverse ((Gen.engine.Coord.xy (α := α)) (0.0 : α) (0.0 : α))) : (Except Gen.engine.TransformError (Gen.engine.Coord α)))
    if (match probe with | .error Gen.engine.TransformError.NoInverse => true | _ => false) = true then
      throw (Gen.engine.CreateError.NoInverse step.name)
  let uses_stack := steps.any (fun (step : (Gen.engine.PipeStep α)) => step.inner.needs_pipeline_stack)
  for (index, pair) in (Rs.windowsA steps (2 : Int)).mapIdx fun k x => ((k : Int), x) do
    if ¬ (((Gen.engine.kinds_compatible (α := α)) ((Gen.engine.kind_out (α := α)) (Rs.idx pair (0 : Int)).inverted (Rs.idx pair (0 : Int)).inner) ((Gen.engine.kind_in (α := α)) (Rs.idx pair (1 : Int)).inverted (Rs.idx pair (1 : Int)).inner)) = true) then
      throw ((Gen.engine.CreateError.rejected (α := α)) (Gen.errno.PROJ_ERR_INVALID_OP_WRONG_SYNTAX (α := α) : Int) ("Pipeline: Mismatched units between step " ++ (toString (index + (1 : Int))) ++ " and " ++ (toString (index + (2 : Int)))))
  let forward_plan := (Gen.engine.plan.plan (α := α)) steps false
  let inverse_plan := (Gen.engine.plan.plan (α := α)) steps true
  return ({ batch_stack_forward := (Gen.engine.plan.stack_balanced (α := α)) forward_plan, batch_stack_inverse := (Gen.engine.plan.stack_balanced (α := α)) inverse_plan, forward_plan := forward_plan, inverse_plan := inverse_plan, steps := steps, stack := Gen.engine.PipelineStack.new (α := α), uses_stack := uses_stack, a := Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth, es := Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth } : (Gen.engine.Pipeline α))

partial def Gen.engine.build_step {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  match (Gen.engine.catalogue (α := α)).find? (fun (spec : (Gen.engine.Built α)) => decide (spec.name = name)) with
  | some spec =>
    let t'1 ← spec.build params frame
    return t'1
  | _ =>
    pure ()
  let t'2 ← (Gen.engine.datum_ops.build (α := α)) name params frame
  match t'2 with
  | some step =>
    return step
  | _ =>
    pure ()
  let t'3 ← (Gen.projections.build (α := α)) name params frame
  match t'3 with
  | some step =>
    return step
  | _ =>
    pure ()
  throw (Gen.engine.CreateError.UnknownProj name)

partial def Gen.engine.expand_init {α : Type} [Num α] (params : Gen.engine.Params) : (Except Gen.engine.CreateError Gen.engine.Params) := do
  let mut params := params
  let some spec := Option.map (fun (x__ : String) => x__) (Gen.engine.Params.text (α := α) params "init")
    | return params
  let t'1 ← (Gen.crs.init_definition (α := α)) spec
  let definition := t'1
  let t'2 ← (Gen.engine.Params.parse (α := α)) definition
  let extra := t'2
  for item in extra.items do
    let visible := !(Gen.engine.Params.contains (α := α) params item.key)
    params := ({ params with items := params.items.push ({ item with visible := visible, used := false } : Gen.engine.Item) } : Gen.engine.Params)
  let t'4 := Gen.engine.Params.remove (α := α) params "init"
  params := t'4
  return params

partial def Gen.engine.finish_step {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) (unknown : Gen.engine.UnknownKeys) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  let t'1 ← (Gen.engine.build_step (α := α)) name params frame
  let inner := t'1
  if unknown = Gen.engine.UnknownKeys.Refuse then
    let t'2 ← (Gen.engine.check_keys (α := α)) name params
  if ((Gen.engine.legacy.applies (α := α)) name params) = true then
    (Gen.engine.legacy.wrap (α := α)) inner params frame
  else
    return inner

partial def Gen.engine.prepare_params {α : Type} [Num α] (params : Gen.engine.Params) : (Except Gen.engine.CreateError Gen.engine.Params) := do
  let mut params := params
  let t'2 ← Gen.engine.expand_init (α := α) params
  params := t'2
  let t'4 ← Gen.engine.expand_datum (α := α) params
  params := t'4
  return params

partial def Gen.engine.legacy.datum_cart {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.legacy.DatumCart α))) := do
  let t'1 ← (Gen.engine.datum_ops.towgs84_values (α := α)) ((Gen.engine.Params.text (α := α) params "towgs84").getD "")
  let packed := t'1
  let zero := packed.all (fun (value : α) => decide (Num.eq value (0.0 : α)))
  if (zero = true) ∧ (((Gen.engine.legacy.wgs84_earth (α := α)) frame.earth) = true) then
    return none
  let mut t'2 : (Option (Gen.engine.Step α)) := default
  if zero = true then
    t'2 := none
  else
    let text := (Gen.engine.Params.text (α := α) params "towgs84").getD ""
    let t'3 ← (Gen.engine.legacy.open' (α := α)) ("+proj=helmert +exact +towgs84=" ++ text ++ " +convention=position_vector")
    t'2 := some t'3
  let helmert := t'2
  let t'4 ← (Gen.engine.legacy.open' (α := α)) "+proj=cart +ellps=WGS84"
  let t'5 ← (Gen.engine.legacy.open' (α := α)) ((Gen.engine.legacy.local_cart (α := α)) params frame)
  return some ({ wgs84 := t'4, local' := t'5, helmert := helmert } : (Gen.engine.legacy.DatumCart α))

partial def Gen.engine.legacy.open' {α : Type} [Num α] (definition : String) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  let t'1 ← (Gen.engine.Operation.create (α := α)) definition
  return t'1.step

partial def Gen.engine.legacy.wrap {α : Type} [Num α] (inner : (Gen.engine.Step α)) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  let mut t'1 : (Option (Gen.engine.Step α)) := default
  if (Gen.engine.Params.flag (α := α) params "nadgrids") = true then
    let grids := (Gen.engine.Params.text (α := α) params "nadgrids").getD ""
    if grids.isEmpty = true then
      throw (Gen.engine.CreateError.IllegalValue "nadgrids")
    let grids'2 := if (Rs.contains grids (Rs.pFn (fun (x__ : Char) => Rs.isWs x__))) = true then ("\"" ++ grids ++ "\"") else grids
    let t'3 ← (Gen.engine.legacy.open' (α := α)) ("+proj=hgridshift +grids=" ++ grids'2)
    t'1 := some t'3
  else
    t'1 := none
  let horizontal := t'1
  let mut t'4 : (Option (Gen.engine.legacy.DatumCart α)) := default
  if (horizontal.isNone = true) ∧ ((Gen.engine.Params.flag (α := α) params "towgs84") = true) then
    let t'5 ← (Gen.engine.legacy.datum_cart (α := α)) params frame
    t'4 := t'5
  else
    t'4 := none
  let datum := t'4
  let mut t'6 : (Option (Gen.engine.Step α)) := default
  if (Gen.engine.Params.flag (α := α) params "geoidgrids") = true then
    let grids := (Gen.engine.Params.text (α := α) params "geoidgrids").getD ""
    if grids.isEmpty = true then
      throw (Gen.engine.CreateError.IllegalValue "geoidgrids")
    let t'7 ← (Gen.engine.legacy.open' (α := α)) ("+proj=vgridshift +grids=" ++ grids)
    t'6 := some t'7
  else
    t'6 := none
  let vertical := t'6
  let mut t'8 : (Option (Gen.engine.Step α)) := default
  match Gen.engine.Params.text (α := α) params "axis" with
  | some text =>
    if text = "enu" then
      t'8 := none
    else
      let t'9 ← (Gen.engine.legacy.open' (α := α)) ("+proj=axisswap +axis=" ++ text)
      t'8 := some t'9
  | _ =>
    t'8 := none
  let axis := t'8
  let in_kind := inner.input_kind
  let out_kind := inner.output_kind
  let (a, es) := inner.distance_ellipsoid
  return Gen.engine.legacy.Legacy.toStep (α := α) ({ inner := inner, horizontal := horizontal, datum := datum, vertical := vertical, axis := axis, in_kind := in_kind, out_kind := out_kind, a := a, es := es } : (Gen.engine.legacy.Legacy α))

partial def Gen.engine.nkg.bake {α : Type} [Num α] (link : (Gen.engine.nkg.Link α)) : (Except Gen.engine.CreateError (Gen.engine.nkg.Baked α)) := do
  match link with
  | Gen.engine.nkg.Link.Helmert sense shift =>
    return Gen.engine.nkg.Baked.Helmert sense shift
  | Gen.engine.nkg.Link.Proj sense text =>
    if (((Gen.engine.nkg.urn_code (α := α)) text).isSome = true) ∨ (((Gen.engine.nkg.is_proj_nkg (α := α)) text) = true) then
      throw (Gen.engine.CreateError.Unsupported "authority string")
    let t'3 ← (Gen.engine.Operation.create (α := α)) text
    let operation := t'3
    return Gen.engine.nkg.Baked.Other sense operation

partial def Gen.engine.nkg.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (u_frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "nkg" then
    return none
  let allowed := ((Gen.engine.nkg.extra_keys (α := α)) name).getD #[]
  for (key, _) in Gen.engine.Params.entries (α := α) params do
    if (key ≠ "proj") ∧ (¬ ((allowed.contains key) = true)) then
      throw (Gen.engine.CreateError.UnknownParameter key)
  let t'1 := Gen.engine.Params.text (α := α) params "code"
  match t'1 with
  | some code =>
    if (¬ (code.isEmpty = true)) then
      Except.map some ((Gen.engine.nkg.from_code (α := α)) code)
    else
      match t'1 with
      | some _ =>
        throw (Gen.engine.CreateError.IllegalValue "code")
      | none =>
        throw (Gen.engine.CreateError.MissingArgument "code")
      | _ =>
        throw default
  | _ =>
    match t'1 with
    | some _ =>
      throw (Gen.engine.CreateError.IllegalValue "code")
    | none =>
      throw (Gen.engine.CreateError.MissingArgument "code")
    | _ =>
      throw default

partial def Gen.engine.nkg.chain_from {α : Type} [Num α] (links : (Array (Gen.engine.nkg.Link α))) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  if links.isEmpty = true then
    throw (Gen.engine.CreateError.IllegalValue "nkg")
  let mut built : (Array (Gen.engine.nkg.Baked α)) := #[]
  for link in links do
    let t'1 ← (Gen.engine.nkg.bake (α := α)) link
    built := built.push t'1
  let earth := Gen.ellipsoid.Ellipsoid.grs80 (α := α)
  return Gen.engine.nkg.Chain.toStep (α := α) ({ links := built, a := Gen.ellipsoid.Ellipsoid.a' (α := α) earth, es := Gen.ellipsoid.Ellipsoid.es' (α := α) earth } : (Gen.engine.nkg.Chain α))

partial def Gen.engine.nkg.from_code {α : Type} [Num α] (code : String) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  if code.isEmpty = true then
    throw (Gen.engine.CreateError.IllegalValue "code")
  let t'1 ← (Gen.engine.nkg.load (α := α)) code
  match t'1 with
  | Gen.engine.nkg.Found.Missing =>
    throw (Gen.engine.CreateError.Unsupported "authority string")
  | Gen.engine.nkg.Found.Grid =>
    throw (Gen.engine.CreateError.Unsupported "grid")
  | Gen.engine.nkg.Found.Unsupported reason =>
    throw (Gen.engine.CreateError.Unsupported reason)
  | Gen.engine.nkg.Found.Ready links =>
    (Gen.engine.nkg.chain_from (α := α)) links

partial def Gen.engine.nkg.from_definition {α : Type} [Num α] (definition : String) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  match (Gen.engine.nkg.urn_code (α := α)) definition with
  | some code =>
    return (← Except.map some ((Gen.engine.nkg.from_code (α := α)) code))
  | _ =>
    pure ()
  if ¬ (((Gen.engine.nkg.is_proj_nkg (α := α)) definition) = true) then
    return none
  let t'1 ← (Gen.engine.Params.parse (α := α)) definition
  let params := t'1
  if (Gen.engine.Params.text (α := α) params "proj") ≠ (some "nkg") then
    return none
  (Gen.engine.nkg.build (α := α)) "nkg" params (Gen.engine.nkg.unused_frame (α := α))

partial def Gen.iso19111.coordinate_metadata.CoordinateMetadata.checked {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (epoch : α) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.coordinate_metadata.CoordinateMetadata α)) := do
  if ¬ ((Gen.iso19111.model.Crs.is_dynamic_with (α := α) crs Gen.iso19111.crs_ops.Wgs84Dynamic.TreatAsDynamic) = true) then
    let mut t'1 : Bool := default
    match db with
    | some db'2 =>
      let t'4 ← (Gen.iso19111.coordinate_metadata.has_point_motion (α := α)) crs db'2
      t'1 := t'4
    | none =>
      t'1 := false
    let point_motion := t'1
    if ¬ (point_motion = true) then
      throw (Gen.iso19111.model.FactoryError.Invalid "Coordinate epoch should not be provided for a static CRS")
  return ({ crs := crs, epoch := some epoch } : (Gen.iso19111.coordinate_metadata.CoordinateMetadata α))

partial def Gen.iso19111.coordinate_metadata.CoordinateMetadata.create {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (epoch : α) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.coordinate_metadata.CoordinateMetadata α)) :=
  (Gen.iso19111.coordinate_metadata.CoordinateMetadata.checked (α := α)) crs epoch (some db)

partial def Gen.iso19111.coordinate_metadata.CoordinateMetadata.create_without_database {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (epoch : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.coordinate_metadata.CoordinateMetadata α)) :=
  (Gen.iso19111.coordinate_metadata.CoordinateMetadata.checked (α := α)) crs epoch none

partial def Gen.iso19111.coordinate_metadata.has_point_motion {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError Bool) := do
  let some geodetic := (Gen.iso19111.coordinate_metadata.extract_geodetic (α := α)) crs
    | return false
  let t'1 ← Gen.iso19111.factory.AuthorityFactory.get_point_motion_operations_for (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db "") geodetic Gen.iso19111.factory.AlternativeGridNames.Official
  let operations := t'1
  return !operations.isEmpty

partial def Gen.iso19111.crs_ops.promote_bound {α : Type} [Num α] (crs : (Gen.iso19111.model.BoundCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Gen.iso19111.model.Crs α) := Id.run do
  let source := Gen.iso19111.model.Crs.promote_to_3d (α := α) crs.source db
  if ((Gen.iso19111.crs_ops.operation_has_towgs84 (α := α)) crs.transformation) = true then
    return Gen.iso19111.model.Crs.Bound ((Gen.iso19111.model.BoundCRS.create (α := α)) source (Gen.iso19111.model.Crs.promote_to_3d (α := α) crs.target db) ((Gen.iso19111.crs_ops.promote_operation (α := α)) crs.transformation db))
  else
    let mut bound := crs
    bound := ({ bound with source := source } : (Gen.iso19111.model.BoundCRS α))
    return Gen.iso19111.model.Crs.Bound bound

partial def Gen.iso19111.crs_ops.promote_derived_geographic {α : Type} [Num α] (crs : (Gen.iso19111.niche.DerivedCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Gen.iso19111.model.Crs α) := Id.run do
  let Gen.iso19111.model.CoordinateSystem.Ellipsoidal cs := crs.coordinate_system
    | return Gen.iso19111.model.Crs.Derived crs
  if (Int.ofNat cs.axes.size) ≠ (2 : Int) then
    return Gen.iso19111.model.Crs.Derived crs
  let mut coordinate_system := cs
  coordinate_system := ({ coordinate_system with axes := coordinate_system.axes.push ((Gen.iso19111.model.Axis.new (α := α)) "Ellipsoidal height" "h" "up" (Gen.iso19111.model.UnitOfMeasure.metre (α := α))) } : (Gen.iso19111.model.EllipsoidalCS α))
  return Gen.iso19111.model.Crs.Derived ({ identified := (Gen.iso19111.model.Identified.named (α := α)) (Gen.iso19111.niche.DerivedCRS.name (α := α) crs), base := Gen.iso19111.model.Crs.promote_to_3d (α := α) (Gen.iso19111.niche.DerivedCRS.base_crs (α := α) crs) db, conversion := crs.conversion, coordinate_system := Gen.iso19111.model.CoordinateSystem.Ellipsoidal coordinate_system } : (Gen.iso19111.niche.DerivedCRS α))

partial def Gen.iso19111.crs_ops.promote_operation {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Gen.iso19111.model.CoordinateOperation α) := Id.run do
  let Gen.iso19111.model.CoordinateOperation.Transformation transformation := operation
    | return operation
  let mut transformation'2 := transformation
  let t'3 := transformation'2.source
  transformation'2 := ({ transformation'2 with source := none } : (Gen.iso19111.model.Transformation α))
  match t'3 with
  | some source =>
    transformation'2 := ({ transformation'2 with source := some (Gen.iso19111.model.Crs.promote_to_3d (α := α) source db) } : (Gen.iso19111.model.Transformation α))
  | _ =>
    pure ()
  let t'6 := transformation'2.target
  transformation'2 := ({ transformation'2 with target := none } : (Gen.iso19111.model.Transformation α))
  match t'6 with
  | some target =>
    transformation'2 := ({ transformation'2 with target := some (Gen.iso19111.model.Crs.promote_to_3d (α := α) target db) } : (Gen.iso19111.model.Transformation α))
  | _ =>
    pure ()
  return Gen.iso19111.model.CoordinateOperation.Transformation transformation'2

partial def Gen.iso19111.factory.AuthorityFactory.collect_geodetic_crs {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (sql : String) (params : (Array String)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.GeodeticCRS α))) := do
  let t'1 ← Gen.iso19111.factory.DatabaseContext.query (α := α) self.db sql params
  let rows := t'1
  let mut found : (Array (Gen.iso19111.model.GeodeticCRS α)) := #[]
  for row in rows do
    match Gen.iso19111.factory.AuthorityFactory.create_geodetic_crs (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int))) with
    | .ok crs =>
      found := found.push crs
    | _ =>
      pure ()
  return found

partial def Gen.iso19111.factory.AuthorityFactory.concatenated {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) (grids : Gen.iso19111.factory.AlternativeGridNames) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.ConcatenatedOperation α)) := do
  let t'1 ← Gen.iso19111.factory.AuthorityFactory.one (α := α) self "SELECT name, description, source_crs_auth_name, source_crs_code, target_crs_auth_name, target_crs_code, accuracy, operation_version, deprecated FROM concatenated_operation WHERE auth_name = ? AND code = ?" code
  let row := t'1
  let t'2 ← Gen.iso19111.factory.DatabaseContext.query (α := α) self.db "SELECT step_auth_name, step_code, step_direction FROM concatenated_operation_step WHERE operation_auth_name = ? AND operation_code = ? ORDER BY step_number" #[self.authority, code]
  let steps_rows := t'2
  let mut steps : (Array (Gen.iso19111.model.ConcatenatedStep α)) := #[]
  let mut explicit_direction := (0 : Int)
  for step in steps_rows do
    let direction := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx step (2 : Int))
    if (direction = "forward") ∨ (direction = "reverse") then
      explicit_direction := explicit_direction + (1 : Int)
    let t'3 ← Gen.iso19111.factory.AuthorityFactory.create_coordinate_operation (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx step (0 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx step (1 : Int))) grids
    let operation := t'3
    steps := steps.push ({ operation := operation, reverse := decide (direction = "reverse") } : (Gen.iso19111.model.ConcatenatedStep α))
  if (explicit_direction > (0 : Int)) ∧ (explicit_direction ≠ (Int.ofNat steps.size)) then
    throw (Gen.iso19111.model.FactoryError.Invalid ("not all steps have a defined direction for concatenated operation " ++ code))
  let t'4 ← Gen.iso19111.factory.AuthorityFactory.create_shared_crs (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (3 : Int)))
  let source := t'4
  let t'5 ← Gen.iso19111.factory.AuthorityFactory.create_shared_crs (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (4 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (5 : Int)))
  let target := t'5
  if explicit_direction = (0 : Int) then
    let t'7 := Gen.iso19111.factory.fix_unspecified_step_directions (α := α) steps source target
    steps := t'7
    for index in Rs.rangeI (0 : Int) (Int.ofNat steps.size) do
      let t'9 := Gen.iso19111.wkt_import.fix_transformation_direction (α := α) source steps index
      steps := t'9
  else
    let t'11 := Gen.iso19111.factory.assign_missing_conversion_crs (α := α) steps source target
    steps := t'11
  let t'13 := Gen.iso19111.factory.append_geographic_geocentric_tail (α := α) steps target
  steps := t'13
  let t'14 ← (Gen.iso19111.wkt_import.check_steps_chaining (α := α)) steps source target
  let interpolation := (Gen.iso19111.buildop.concatenation_interpolation_of_steps (α := α)) steps
  let accuracy_text := ((Gen.iso19111.factory.accuracy_of (α := α)) (Rs.idx row (6 : Int))).bind (fun (_ : α) => (Gen.iso19111.factory.accuracy_text (α := α)) (Rs.idx row (6 : Int)))
  let accuracy := if (Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (6 : Int))) = true then ((Gen.iso19111.factory.steps_accuracy (α := α)) steps) else ((Gen.iso19111.factory.accuracy_of (α := α)) (Rs.idx row (6 : Int)))
  let t'15 ← Gen.iso19111.factory.AuthorityFactory.properties (α := α) self code (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))) (Rs.idx row (8 : Int)) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int))) "concatenated_operation"
  return ({ identified := t'15, steps := steps, source := some source, target := some target, accuracy := accuracy, accuracy_text := accuracy_text, version := (Gen.iso19111.factory.optional_text (α := α)) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (7 : Int))), computed_name := false, source_epoch := none, target_epoch := none, proj_based := none, interpolation := interpolation } : (Gen.iso19111.model.ConcatenatedOperation α))

partial def Gen.iso19111.factory.AuthorityFactory.create_compound_crs {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CompoundCRS α)) := do
  let t'1 ← Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.missing (α := α)) "compound CRS" self.authority code) (Gen.iso19111.factory.AuthorityFactory.one (α := α) self "SELECT name, horiz_crs_auth_name, horiz_crs_code, vertical_crs_auth_name, vertical_crs_code, deprecated FROM compound_crs WHERE auth_name = ? AND code = ?" code)
  let row := t'1
  let t'2 ← Gen.iso19111.factory.AuthorityFactory.create_coordinate_reference_system (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int)))
  let horizontal := t'2
  let t'3 ← Gen.iso19111.factory.AuthorityFactory.create_vertical_crs (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (3 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (4 : Int)))
  let vertical := Gen.iso19111.model.Crs.Vertical t'3
  let t'4 ← (Gen.iso19111.model.CompoundCRS.create (α := α)) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))) #[horizontal, vertical]
  let mut crs := t'4
  let t'5 ← Gen.iso19111.factory.AuthorityFactory.properties (α := α) self code (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))) (Rs.idx row (5 : Int)) "" "compound_crs"
  crs := ({ crs with identified := t'5 } : (Gen.iso19111.model.CompoundCRS α))
  return crs

partial def Gen.iso19111.factory.AuthorityFactory.create_conversion {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) := do
  let t'1 ← Gen.iso19111.factory.DatabaseContext.query (α := α) self.db "SELECT name, description, method_auth_name, method_code, method_name, param1_auth_name, param1_code, param1_name, param1_value, param1_uom_auth_name, param1_uom_code, param2_auth_name, param2_code, param2_name, param2_value, param2_uom_auth_name, param2_uom_code, param3_auth_name, param3_code, param3_name, param3_value, param3_uom_auth_name, param3_uom_code, param4_auth_name, param4_code, param4_name, param4_value, param4_uom_auth_name, param4_uom_code, param5_auth_name, param5_code, param5_name, param5_value, param5_uom_auth_name, param5_uom_code, param6_auth_name, param6_code, param6_name, param6_value, param6_uom_auth_name, param6_uom_code, param7_auth_name, param7_code, param7_name, param7_value, param7_uom_auth_name, param7_uom_code, deprecated FROM conversion WHERE auth_name = ? AND code = ?" #[self.authority, code]
  let rows := t'1
  let some row := Rs.getO rows 0
    | match Gen.iso19111.factory.AuthorityFactory.create_coordinate_operation_typed (α := α) self code Gen.iso19111.factory.ConcatenatedSteps.Forbid Gen.iso19111.factory.AlternativeGridNames.Official "other_transformation" with
      | .ok (Gen.iso19111.model.CoordinateOperation.Conversion conversion) =>
        return conversion
      | _ =>
        pure ()
      throw ((Gen.iso19111.model.FactoryError.missing (α := α)) "conversion" self.authority code)
  let t'2 ← Gen.iso19111.factory.AuthorityFactory.parameter_block (α := α) self row (5 : Int) (7 : Int)
  let parameters := t'2
  let deprecated := Rs.idx row ((5 : Int) + ((7 : Int) * (6 : Int)))
  let t'3 ← Gen.iso19111.factory.AuthorityFactory.properties (α := α) self code (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))) deprecated (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int))) "conversion"
  let mut identified := t'3
  if identified.name.isEmpty = true then
    identified := ({ identified with name := "unnamed" } : (Gen.iso19111.model.Identified α))
  return ({ source_epoch := none, target_epoch := none, identified := identified, method := ({ name := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (4 : Int)), code_space := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int)), code := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (3 : Int)), parameters := #[] } : (Gen.iso19111.model.OperationMethod α)), parameters := parameters, source := none, target := none, version := none, inverted := false, interpolation := none } : (Gen.iso19111.model.Conversion α))

partial def Gen.iso19111.factory.AuthorityFactory.create_coordinate_metadata {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.coordinate_metadata.CoordinateMetadata α)) := do
  let t'1 ← Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.missing (α := α)) "CoordinateMetadata" self.authority code) (Gen.iso19111.factory.AuthorityFactory.one (α := α) self "SELECT crs_auth_name, crs_code, crs_text_definition, coordinate_epoch FROM coordinate_metadata WHERE auth_name = ? AND code = ?" code)
  let row := t'1
  let build : (Unit → (Except Gen.iso19111.model.FactoryError (Gen.iso19111.coordinate_metadata.CoordinateMetadata α))) := (fun (_ : Unit) => (do
          let mut t'2 : (Gen.iso19111.model.Crs α) := default
          if (Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (0 : Int))) = true then
            let t'3 ← (Gen.iso19111.json.create_from_user_input (α := α)) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int))) self.db
            t'2 := t'3
          else
            let t'4 ← Gen.iso19111.factory.AuthorityFactory.create_coordinate_reference_system (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) self.db (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int)))
            t'2 := t'4
          let crs := t'2
          if (Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (3 : Int))) = true then
            (Gen.iso19111.coordinate_metadata.CoordinateMetadata.create_without_epoch (α := α)) crs
          else
            let t'5 ← Gen.iso19111.factory.Cell.f64 (α := α) (Rs.idx row (3 : Int))
            (Gen.iso19111.coordinate_metadata.CoordinateMetadata.create (α := α)) crs t'5 self.db))
  Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.wrap (α := α)) "CoordinateMetadata" self.authority code ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "")) (build ())

partial def Gen.iso19111.factory.AuthorityFactory.create_coordinate_operation {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) (grids : Gen.iso19111.factory.AlternativeGridNames) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateOperation α)) :=
  (let u_lookups := (Gen.iso19111.factory.SearchScope.lookups (α := α)) self.db; Gen.iso19111.factory.AuthorityFactory.create_coordinate_operation_typed (α := α) self code Gen.iso19111.factory.ConcatenatedSteps.Allow grids "")

partial def Gen.iso19111.factory.AuthorityFactory.create_coordinate_operation_typed {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) (concatenated : Gen.iso19111.factory.ConcatenatedSteps) (grids : Gen.iso19111.factory.AlternativeGridNames) (type_hint : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateOperation α)) := do
  let mut kind := type_hint
  if kind.isEmpty = true then
    let t'1 ← Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.missing (α := α)) "coordinate operation" self.authority code) (Gen.iso19111.factory.AuthorityFactory.one (α := α) self "SELECT type FROM coordinate_operation_with_conversion_view WHERE auth_name = ? AND code = ?" code)
    let row := t'1
    kind := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))
  let t'2 := kind
  match t'2 with
  | "conversion" =>
    let t'4 ← Gen.iso19111.factory.AuthorityFactory.create_conversion (α := α) self code
    return Gen.iso19111.model.CoordinateOperation.Conversion t'4
  | "helmert_transformation" =>
    Except.map Gen.iso19111.model.CoordinateOperation.Transformation (Gen.iso19111.factory.AuthorityFactory.helmert (α := α) self code)
  | "grid_transformation" =>
    Gen.iso19111.factory.AuthorityFactory.with_proj_grid_names (α := α) self grids (fun (names : Gen.iso19111.factory.AlternativeGridNames) => Except.map Gen.iso19111.model.CoordinateOperation.Transformation (Gen.iso19111.factory.AuthorityFactory.grid_transformation (α := α) self code names))
  | "other_transformation" =>
    Gen.iso19111.factory.AuthorityFactory.with_proj_grid_names (α := α) self grids (fun (names : Gen.iso19111.factory.AlternativeGridNames) => Gen.iso19111.factory.AuthorityFactory.other_transformation (α := α) self code names)
  | "concatenated_operation" =>
    if (concatenated = Gen.iso19111.factory.ConcatenatedSteps.Allow) then
      Except.map Gen.iso19111.model.CoordinateOperation.Concatenated (Gen.iso19111.factory.AuthorityFactory.concatenated (α := α) self code grids)
    else
      match t'2 with
      | other =>
        throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "coordinate operation" self.authority code ("unhandled coordinate operation type " ++ other))
  | _ =>
    match t'2 with
    | other =>
      throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "coordinate operation" self.authority code ("unhandled coordinate operation type " ++ other))

partial def Gen.iso19111.factory.AuthorityFactory.create_coordinate_reference_system {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  if (self.authority = "OGC") ∧ (code = "84") then
    return (← Gen.iso19111.factory.AuthorityFactory.create_coordinate_reference_system (α := α) self "CRS84")
  if self.authority = "OGC" then
    match (Gen.iso19111.factory.ogc_temporal_crs (α := α)) code with
    | some temporal =>
      return Gen.iso19111.model.Crs.Temporal temporal
    | _ =>
      pure ()
  let t'1 ← Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.missing (α := α)) "CRS" self.authority code) (Gen.iso19111.factory.AuthorityFactory.one (α := α) self "SELECT type FROM crs_view WHERE auth_name = ? AND code = ?" code)
  let row := t'1
  match Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)) with
  | "geographic 2D" | "geographic 3D" | "geocentric" | "other" =>
    let t'3 ← Gen.iso19111.factory.AuthorityFactory.create_geodetic_crs (α := α) self code
    return Gen.iso19111.model.Crs.from_GeodeticCRS (α := α) t'3
  | "vertical" =>
    let t'5 ← Gen.iso19111.factory.AuthorityFactory.create_vertical_crs (α := α) self code
    return Gen.iso19111.model.Crs.Vertical t'5
  | "projected" =>
    let t'7 ← Gen.iso19111.factory.AuthorityFactory.create_projected_crs (α := α) self code
    return Gen.iso19111.model.Crs.Projected t'7
  | "derived projected" =>
    let t'9 ← Gen.iso19111.factory.AuthorityFactory.create_derived_projected_crs (α := α) self code
    return Gen.iso19111.model.Crs.DerivedProjected t'9
  | "engineering" =>
    let t'11 ← Gen.iso19111.factory.AuthorityFactory.create_engineering_crs (α := α) self code
    return Gen.iso19111.model.Crs.Engineering t'11
  | "compound" =>
    let t'13 ← Gen.iso19111.factory.AuthorityFactory.create_compound_crs (α := α) self code
    return Gen.iso19111.model.Crs.Compound t'13
  | other =>
    throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "CRS" self.authority code ("unhandled CRS type " ++ other))

partial def Gen.iso19111.factory.AuthorityFactory.create_derived_projected_crs {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.DerivedProjectedCRS α)) :=
  match Gen.iso19111.factory.AuthorityFactory.create_derived_projected_crs_from_columns (α := α) self code with | .ok crs => .ok crs | .error error => Rs.orE (Gen.iso19111.factory.AuthorityFactory.derived_projected_crs_from_definition (α := α) self code) (.error error)

partial def Gen.iso19111.factory.AuthorityFactory.create_derived_projected_crs_from_columns {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.DerivedProjectedCRS α)) := do
  let t'1 ← Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.missing (α := α)) "derived projected CRS" self.authority code) (Gen.iso19111.factory.AuthorityFactory.one (α := α) self "SELECT name, coordinate_system_auth_name, coordinate_system_code, base_crs_auth_name, base_crs_code, conversion_auth_name, conversion_code, text_definition, deprecated FROM derived_projected_crs WHERE auth_name = ? AND code = ?" code)
  let row := t'1
  if ¬ ((Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (7 : Int))) = true) then
    throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "derived projected CRS" self.authority code "text_definition is not expanded")
  let t'2 ← Gen.iso19111.factory.AuthorityFactory.create_coordinate_system (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int)))
  let coordinate_system := t'2
  let t'3 ← Gen.iso19111.factory.AuthorityFactory.create_projected_crs (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (3 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (4 : Int)))
  let base := t'3
  let t'4 ← Gen.iso19111.factory.AuthorityFactory.create_conversion (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (5 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (6 : Int)))
  let conversion := t'4
  let t'5 ← Gen.iso19111.factory.AuthorityFactory.properties (α := α) self code (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))) (Rs.idx row (8 : Int)) "" "derived_projected_crs"
  return ({ identified := t'5, base := base, conversion := conversion, coordinate_system := coordinate_system } : (Gen.iso19111.model.DerivedProjectedCRS α))

partial def Gen.iso19111.factory.AuthorityFactory.create_geodetic_crs {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.GeodeticCRS α)) :=
  Gen.iso19111.factory.AuthorityFactory.geodetic_crs (α := α) self code Gen.iso19111.factory.GeodeticFilter.Any

partial def Gen.iso19111.factory.AuthorityFactory.create_geodetic_crs_from_datum {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (datum_auth : String) (datum_code : String) (crs_type : String) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.GeodeticCRS α))) := do
  let mut sql := "SELECT auth_name, code FROM geodetic_crs WHERE datum_auth_name = ? AND datum_code = ? AND deprecated = 0"
  let mut params := #[datum_auth, datum_code]
  if ((Gen.iso19111.factory.authority_restricts (α := α)) self.authority) = true then
    sql := sql ++ " AND auth_name = ?"
    params := params.push self.authority
  if ¬ (crs_type.isEmpty = true) then
    sql := sql ++ " AND type = ?"
    params := params.push crs_type
  sql := sql ++ " ORDER BY auth_name, code"
  Gen.iso19111.factory.AuthorityFactory.collect_geodetic_crs (α := α) self sql params

partial def Gen.iso19111.factory.AuthorityFactory.create_geographic_2d_crs_from_name {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (name : String) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.GeographicCRS α))) :=
  Gen.iso19111.factory.AuthorityFactory.geographic_crs_from_name (α := α) self name "geographic 2D"

partial def Gen.iso19111.factory.AuthorityFactory.create_geographic_3d_crs_from_name {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (name : String) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.GeographicCRS α))) :=
  Gen.iso19111.factory.AuthorityFactory.geographic_crs_from_name (α := α) self name "geographic 3D"

partial def Gen.iso19111.factory.AuthorityFactory.create_geographic_crs {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.GeographicCRS α)) := do
  let t'1 ← Gen.iso19111.factory.AuthorityFactory.geodetic_crs (α := α) self code Gen.iso19111.factory.GeodeticFilter.GeographicOnly
  match t'1 with
  | Gen.iso19111.model.GeodeticCRS.Geographic crs =>
    return crs
  | _ =>
    throw ((Gen.iso19111.model.FactoryError.missing (α := α)) "geographic CRS" self.authority code)

partial def Gen.iso19111.factory.AuthorityFactory.create_projected_crs {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.ProjectedCRS α)) :=
  match Gen.iso19111.factory.AuthorityFactory.create_projected_crs_from_columns (α := α) self code with | .ok crs => .ok crs | .error error => Rs.orE (Gen.iso19111.factory.AuthorityFactory.projected_from_text (α := α) self code) (.error error)

partial def Gen.iso19111.factory.AuthorityFactory.create_projected_crs_from_columns {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.ProjectedCRS α)) := do
  let t'1 ← Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.missing (α := α)) "projected CRS" self.authority code) (Gen.iso19111.factory.AuthorityFactory.one (α := α) self "SELECT name, coordinate_system_auth_name, coordinate_system_code, geodetic_crs_auth_name, geodetic_crs_code, conversion_auth_name, conversion_code, text_definition, deprecated FROM projected_crs WHERE auth_name = ? AND code = ?" code)
  let row := t'1
  if ¬ ((Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (7 : Int))) = true) then
    throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "projected CRS" self.authority code "text_definition is not expanded")
  let t'2 ← Gen.iso19111.factory.AuthorityFactory.create_coordinate_system (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int)))
  let cs := t'2
  let Gen.iso19111.model.CoordinateSystem.Cartesian coordinate_system := cs
    | throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "projected CRS" self.authority code "the coordinate system is not cartesian")
  let t'3 ← Gen.iso19111.factory.AuthorityFactory.create_geodetic_crs (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (3 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (4 : Int)))
  let base := t'3
  let t'4 ← Gen.iso19111.factory.AuthorityFactory.create_conversion (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (5 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (6 : Int)))
  let mut conversion := t'4
  if (Gen.iso19111.model.Conversion.name (α := α) conversion) = "unnamed" then
    conversion := ({ conversion with identified := ({ conversion.identified with name := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)) } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.Conversion α))
  let t'5 ← Gen.iso19111.factory.AuthorityFactory.properties (α := α) self code (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))) (Rs.idx row (8 : Int)) "" "projected_crs"
  return ({ identified := t'5, base := base, conversion := conversion, coordinate_system := coordinate_system, implicit_cs := false } : (Gen.iso19111.model.ProjectedCRS α))

partial def Gen.iso19111.factory.AuthorityFactory.create_shared_crs {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  let key := (self.authority, code)
  let cache := self.db.conn.search
  match Gen.iso19111.search_cache.SearchCache.crs (α := α) cache key with
  | some crs =>
    return crs
  | _ =>
    pure ()
  let ticket := Gen.iso19111.search_cache.SearchCache.ticket (α := α) cache
  let t'1 ← Gen.iso19111.factory.AuthorityFactory.create_coordinate_reference_system (α := α) self code
  let crs := t'1
  return crs

partial def Gen.iso19111.factory.AuthorityFactory.derived_projected_crs_from_definition {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.DerivedProjectedCRS α)) := do
  let t'1 ← Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.missing (α := α)) "derived projected CRS" self.authority code) (Gen.iso19111.factory.AuthorityFactory.one (α := α) self "SELECT name, text_definition, deprecated FROM derived_projected_crs WHERE auth_name = ? AND code = ?" code)
  let row := t'1
  if (Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (1 : Int))) = true then
    throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "derived projected CRS" self.authority code "text_definition is not expanded")
  let text := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int))
  let t'2 ← Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.wrap (α := α)) "derived projected CRS" self.authority code ("text_definition cannot be read: " ++ ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD ""))) ((Gen.iso19111.json.create_from_user_input (α := α)) text self.db)
  let parsed := t'2
  let Gen.iso19111.model.Crs.DerivedProjected crs := parsed
    | throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "derived projected CRS" self.authority code "text_definition is not a derived projected CRS")
  let { identified := identified, base := base, conversion := conversion, coordinate_system := coordinate_system } := crs
  let mut identified := identified
  identified := ({ identified with name := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)) } : (Gen.iso19111.model.Identified α))
  identified := ({ identified with deprecated := Gen.iso19111.factory.Cell.flag (α := α) (Rs.idx row (2 : Int)) } : (Gen.iso19111.model.Identified α))
  let t'3 ← Gen.iso19111.factory.AuthorityFactory.usages (α := α) self "derived_projected_crs" code
  identified := ({ identified with domains := t'3 } : (Gen.iso19111.model.Identified α))
  let already := identified.identifiers.any (fun (identifier : Gen.iso19111.model.Identifier) => (decide ((Gen.iso19111.model.Identifier.code_space' (α := α) identifier) = self.authority)) && (decide ((Gen.iso19111.model.Identifier.code' (α := α) identifier) = code)))
  if ¬ (already = true) then
    identified := ({ identified with identifiers := identified.identifiers.push ((Gen.iso19111.model.Identifier.new (α := α)) self.authority code) } : (Gen.iso19111.model.Identified α))
  return ({ identified := identified, base := base, conversion := conversion, coordinate_system := coordinate_system } : (Gen.iso19111.model.DerivedProjectedCRS α))

partial def Gen.iso19111.factory.AuthorityFactory.expand_geodetic_text {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) (text : String) (name : String) (deprecated : (Gen.iso19111.factory.Cell α)) (remarks : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.GeodeticCRS α)) := do
  let t'1 ← Gen.iso19111.factory.AuthorityFactory.properties (α := α) self code name deprecated remarks "geodetic_crs"
  let identified := t'1
  let not_geodetic := fun (_ : Unit) => (Gen.iso19111.model.FactoryError.wrap (α := α)) "geodetic CRS" self.authority code "text definition does not express a geodetic CRS"
  let t'2 ← (Gen.iso19111.json.create_from_user_input (α := α)) ((Gen.iso19111.factory.add_type_crs_if_needed (α := α)) text) self.db
  let object := t'2
  match object with
  | Gen.iso19111.model.Crs.Bound bound =>
    let t'4 ← Rs.okOr ((Gen.iso19111.factory.as_geodetic (α := α)) (Gen.iso19111.model.BoundCRS.source_crs (α := α) bound)) (not_geodetic ())
    let base := t'4
    let base'5 := (Gen.iso19111.factory.with_identified (α := α)) base identified
    let bound'6 := (Gen.iso19111.model.BoundCRS.create (α := α)) (Gen.iso19111.model.Crs.Geodetic base'5) (Gen.iso19111.model.BoundCRS.target_crs (α := α) bound) (Gen.iso19111.model.BoundCRS.transformation' (α := α) bound)
    Rs.okOr ((Gen.iso19111.factory.as_geodetic (α := α)) (Gen.iso19111.model.BoundCRS.base_crs_with_canonical_bound_crs (α := α) bound'6)) (not_geodetic ())
  | other =>
    Rs.okOr (Option.map (fun (crs : (Gen.iso19111.model.GeodeticCRS α)) => (Gen.iso19111.factory.with_identified (α := α)) crs identified) ((Gen.iso19111.factory.as_geodetic (α := α)) other)) (not_geodetic ())

partial def Gen.iso19111.factory.AuthorityFactory.finish_transformation {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) (table : String) (name : String) (description : String) (method_auth : String) (method_code : String) (method_name : String) (source_auth : String) (source_code : String) (target_auth : String) (target_code : String) (accuracy : (Gen.iso19111.factory.Cell α)) (version : String) (deprecated : (Gen.iso19111.factory.Cell α)) (parameters : (Array (Gen.iso19111.model.Parameter α))) (interpolation : (Option (Gen.iso19111.model.Crs α))) (motion : Gen.iso19111.factory.PointMotion) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Transformation α)) := do
  let mut t'1 : (Option (Gen.iso19111.model.Crs α)) := default
  if source_auth.isEmpty = true then
    t'1 := none
  else
    let t'2 ← Gen.iso19111.factory.AuthorityFactory.create_shared_crs (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self source_auth) source_code
    t'1 := some t'2
  let source := t'1
  let mut t'3 : (Option (Gen.iso19111.model.Crs α)) := default
  if target_auth.isEmpty = true then
    t'3 := none
  else
    let t'4 ← Gen.iso19111.factory.AuthorityFactory.create_shared_crs (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self target_auth) target_code
    t'3 := some t'4
  let target := t'3
  let t'5 ← Gen.iso19111.factory.AuthorityFactory.properties (α := α) self code name deprecated description table
  let identified := t'5
  let method := if (method_auth = "PROJ") ∧ (method_code = "PROJString") then ((Gen.iso19111.model.OperationMethod.proj_based (α := α)) method_name) else ({ name := method_name, code_space := method_auth, code := method_code, parameters := #[] } : (Gen.iso19111.model.OperationMethod α))
  return ({ identified := identified, method := method, parameters := parameters, source := source, target := target, interpolation := interpolation, accuracy := (Gen.iso19111.factory.accuracy_of (α := α)) accuracy, accuracy_text := ((Gen.iso19111.factory.accuracy_of (α := α)) accuracy).bind (fun (_ : α) => (Gen.iso19111.factory.accuracy_text (α := α)) accuracy), version := (Gen.iso19111.factory.optional_text (α := α)) version, point_motion := decide (motion = Gen.iso19111.factory.PointMotion.Yes), forward := none, ballpark := false, source_epoch := none, target_epoch := none, inverted := false } : (Gen.iso19111.model.Transformation α))

partial def Gen.iso19111.factory.AuthorityFactory.geodetic_crs {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) (filter : Gen.iso19111.factory.GeodeticFilter) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.GeodeticCRS α)) := do
  let mut sql := "SELECT name, type, coordinate_system_auth_name, coordinate_system_code, datum_auth_name, datum_code, text_definition, deprecated, description FROM geodetic_crs WHERE auth_name = ? AND code = ?"
  if filter = Gen.iso19111.factory.GeodeticFilter.GeographicOnly then
    sql := sql ++ " AND type IN ('geographic 2D', 'geographic 3D')"
  let t'1 ← Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.missing (α := α)) "geodetic CRS" self.authority code) (Gen.iso19111.factory.AuthorityFactory.one (α := α) self sql code)
  let row := t'1
  if ¬ ((Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (6 : Int))) = true) then
    return (← Gen.iso19111.factory.AuthorityFactory.geodetic_crs_from_text (α := α) self code (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (6 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))) (Rs.idx row (7 : Int)) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (8 : Int))))
  let t'2 ← Gen.iso19111.factory.AuthorityFactory.create_coordinate_system (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (3 : Int)))
  let cs := t'2
  let mut t'3 : ((Option (Gen.iso19111.model.GeodeticReferenceFrame α)) × (Option (Gen.iso19111.model.DatumEnsemble α))) := default
  let t'4 ← Gen.iso19111.factory.AuthorityFactory.geodetic_datum (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (4 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (5 : Int))) Gen.iso19111.factory.EnsembleHandling.Keep
  match t'4 with
  | Gen.iso19111.factory.DatumOrEnsemble.Datum datum =>
    t'3 := (some datum, none)
  | Gen.iso19111.factory.DatumOrEnsemble.Ensemble ensemble =>
    t'3 := (none, some ensemble)
  let (datum, ensemble) := t'3
  let t'5 ← Gen.iso19111.factory.AuthorityFactory.properties (α := α) self code (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))) (Rs.idx row (7 : Int)) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (8 : Int))) "geodetic_crs"
  let identified := t'5
  let mut t'6 : (Gen.iso19111.model.GeodeticCRS α) := default
  match (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int)), cs) with
  | ("geographic 2D", Gen.iso19111.model.CoordinateSystem.Ellipsoidal coordinate_system) | ("geographic 3D", Gen.iso19111.model.CoordinateSystem.Ellipsoidal coordinate_system) =>
    t'6 := Gen.iso19111.model.GeodeticCRS.Geographic ({ identified := identified, datum := datum, ensemble := ensemble, coordinate_system := coordinate_system, implicit_cs := false } : (Gen.iso19111.model.GeographicCRS α))
  | ("geocentric", Gen.iso19111.model.CoordinateSystem.Cartesian coordinate_system) =>
    t'6 := Gen.iso19111.model.GeodeticCRS.Geocentric ({ identified := identified, datum := datum, ensemble := ensemble, coordinate_system := coordinate_system } : (Gen.iso19111.model.GeocentricCRS α))
  | ("other", Gen.iso19111.model.CoordinateSystem.Spherical coordinate_system) =>
    t'6 := Gen.iso19111.model.GeodeticCRS.Spherical ({ identified := identified, datum := datum, ensemble := ensemble, coordinate_system := coordinate_system } : (Gen.iso19111.model.SphericalGeodeticCRS α))
  | (kind, cs'7) =>
    throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "geodetic CRS" self.authority code ("unsupported type " ++ kind ++ " with " ++ (Gen.iso19111.model.CoordinateSystem.wkt2_type (α := α) cs'7)))
  let crs := t'6
  return crs

partial def Gen.iso19111.factory.AuthorityFactory.geodetic_crs_from_text {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) (text : String) (name : String) (deprecated : (Gen.iso19111.factory.Cell α)) (remarks : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.GeodeticCRS α)) := do
  let key := (self.authority, code)
  if ((fun (stack : (Array (String × String))) => stack.contains key) (Gen.iso19111.factory.EXPANDING (α := α) : (Array (String × String)))) = true then
    throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "geodetic CRS" self.authority code "recursive text definition")
  let expanded := Gen.iso19111.factory.AuthorityFactory.expand_geodetic_text (α := α) self code text name deprecated remarks
  expanded

partial def Gen.iso19111.factory.AuthorityFactory.geographic_crs_from_name {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (name : String) (crs_type : String) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.GeographicCRS α))) := do
  let sql := "SELECT code FROM (SELECT code, name, deprecated, 0 AS is_alias FROM geodetic_crs WHERE type = '" ++ crs_type ++ "' AND name = ? COLLATE NOCASE AND auth_name = ? UNION SELECT ov.code, a.alt_name AS name, ov.deprecated, 1 AS is_alias FROM geodetic_crs ov JOIN alias_name a ON ov.auth_name = a.auth_name AND ov.code = a.code WHERE a.source != 'EPSG_OLD' AND a.table_name = 'geodetic_crs' AND ov.type = '" ++ crs_type ++ "' AND a.alt_name = ? COLLATE NOCASE AND ov.auth_name = ?) ORDER BY deprecated, is_alias, length(name), name, code"
  let t'1 ← Gen.iso19111.factory.DatabaseContext.query (α := α) self.db sql #[name, self.authority, name, self.authority]
  let rows := t'1
  for row in rows do
    match Gen.iso19111.factory.AuthorityFactory.create_geographic_crs (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))) with
    | .ok crs =>
      return some crs
    | _ =>
      pure ()
  return none

partial def Gen.iso19111.factory.AuthorityFactory.get_point_motion_operations_for {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (crs : (Gen.iso19111.model.GeodeticCRS α)) (grids : Gen.iso19111.factory.AlternativeGridNames) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.Transformation α))) := do
  let datum_id := ((Gen.iso19111.model.GeodeticCRS.datum (α := α) crs).bind (fun (datum : (Gen.iso19111.model.GeodeticReferenceFrame α)) => Rs.getO (Gen.iso19111.model.GeodeticReferenceFrame.identifiers (α := α) datum) 0)).or ((Gen.iso19111.model.GeodeticCRS.datum_ensemble (α := α) crs).bind (fun (ensemble : (Gen.iso19111.model.DatumEnsemble α)) => Rs.getO (Gen.iso19111.model.DatumEnsemble.identifiers (α := α) ensemble) 0))
  let by_name := match (datum_id, Gen.iso19111.model.GeodeticCRS.datum (α := α) crs) with | (none, some frame) => (Gen.iso19111.factory.AuthorityFactory.datum_by_name (α := α)) self.db (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) frame) | _ => none
  let mut t'1 : (String × String) := default
  match (datum_id, by_name) with
  | (some id', _) =>
    t'1 := (Gen.iso19111.model.Identifier.code_space' (α := α) id', Gen.iso19111.model.Identifier.code' (α := α) id')
  | (none, some found) =>
    t'1 := found
  | (none, none) =>
    return #[]
  let datum_id'2 := t'1
  let t'3 ← Gen.iso19111.factory.AuthorityFactory.create_geodetic_crs_from_datum (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) self.db "") datum_id'2.1 datum_id'2.2 ""
  let candidates := t'3
  let mut clauses : (Array String) := #[]
  let mut params : (Array String) := #[]
  for candidate in candidates do
    let some id' := Rs.getO (Gen.iso19111.model.GeodeticCRS.identifiers (α := α) candidate) 0
      | continue
    clauses := clauses.push "(source_crs_auth_name = ? AND source_crs_code = ?)"
    params := params.push (Gen.iso19111.model.Identifier.code_space' (α := α) id')
    params := params.push (Gen.iso19111.model.Identifier.code' (α := α) id')
  if clauses.isEmpty = true then
    return #[]
  let mut sql := "SELECT auth_name, code FROM coordinate_operation_view WHERE source_crs_auth_name = target_crs_auth_name AND source_crs_code = target_crs_code AND deprecated = 0 AND (" ++ (Rs.join clauses " OR ") ++ ")"
  if ((Gen.iso19111.factory.authority_restricts (α := α)) self.authority) = true then
    sql := sql ++ " AND auth_name = ?"
    params := params.push self.authority
  let mut operations : (Array (Gen.iso19111.model.Transformation α)) := #[]
  let t'5 ← Gen.iso19111.factory.DatabaseContext.query (α := α) self.db sql params
  for row in t'5 do
    let factory := (Gen.iso19111.factory.AuthorityFactory.create (α := α)) self.db (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)))
    let t'6 ← Gen.iso19111.factory.AuthorityFactory.create_coordinate_operation (α := α) factory (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int))) grids
    match t'6 with
    | Gen.iso19111.model.CoordinateOperation.Transformation transformation =>
      if (Gen.iso19111.model.Transformation.is_point_motion (α := α) transformation) = true then
        operations := operations.push transformation
    | _ =>
      pure ()
  return operations

partial def Gen.iso19111.factory.AuthorityFactory.grid_transformation {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) (grids : Gen.iso19111.factory.AlternativeGridNames) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Transformation α)) := do
  let t'1 ← Gen.iso19111.factory.AuthorityFactory.one (α := α) self "SELECT name, description, method_auth_name, method_code, method_name, source_crs_auth_name, source_crs_code, target_crs_auth_name, target_crs_code, accuracy, grid_param_auth_name, grid_param_code, grid_param_name, grid_name, grid2_param_auth_name, grid2_param_code, grid2_param_name, grid2_name, interpolation_crs_auth_name, interpolation_crs_code, operation_version, deprecated, param1_auth_name, param1_code, param1_name, param1_value, param1_uom_auth_name, param1_uom_code, param2_auth_name, param2_code, param2_name, param2_value, param2_uom_auth_name, param2_uom_code FROM grid_transformation WHERE auth_name = ? AND code = ?" code
  let row := t'1
  let t'2 ← Gen.iso19111.factory.AuthorityFactory.grid_parameter (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (10 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (11 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (12 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (13 : Int))) grids
  let mut parameters := #[t'2]
  if ¬ ((Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (17 : Int))) = true) then
    let t'3 ← Gen.iso19111.factory.AuthorityFactory.grid_parameter (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (14 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (15 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (16 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (17 : Int))) grids
    parameters := parameters.push t'3
  let t'4 ← Gen.iso19111.factory.AuthorityFactory.parameter_block (α := α) self row (22 : Int) (2 : Int)
  parameters := parameters ++ t'4
  let mut t'5 : (Option (Gen.iso19111.model.Crs α)) := default
  if (Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (18 : Int))) = true then
    t'5 := none
  else
    let t'6 ← Gen.iso19111.factory.AuthorityFactory.create_shared_crs (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (18 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (19 : Int)))
    t'5 := some t'6
  let interpolation := t'5
  Gen.iso19111.factory.AuthorityFactory.finish_transformation (α := α) self code "grid_transformation" (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (3 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (4 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (5 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (6 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (7 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (8 : Int))) (Rs.idx row (9 : Int)) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (20 : Int))) (Rs.idx row (21 : Int)) parameters interpolation (if (Rs.startsWith (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (4 : Int))) (Rs.pStr "Point motion")) = true then Gen.iso19111.factory.PointMotion.Yes else Gen.iso19111.factory.PointMotion.No)

partial def Gen.iso19111.factory.AuthorityFactory.helmert {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Transformation α)) := do
  let t'1 ← Gen.iso19111.factory.AuthorityFactory.one (α := α) self "SELECT name, description, method_auth_name, method_code, method_name, source_crs_auth_name, source_crs_code, target_crs_auth_name, target_crs_code, accuracy, tx, ty, tz, translation_uom_auth_name, translation_uom_code, rx, ry, rz, rotation_uom_auth_name, rotation_uom_code, scale_difference, scale_difference_uom_auth_name, scale_difference_uom_code, rate_tx, rate_ty, rate_tz, rate_translation_uom_auth_name, rate_translation_uom_code, rate_rx, rate_ry, rate_rz, rate_rotation_uom_auth_name, rate_rotation_uom_code, rate_scale_difference, rate_scale_difference_uom_auth_name, rate_scale_difference_uom_code, epoch, epoch_uom_auth_name, epoch_uom_code, px, py, pz, pivot_uom_auth_name, pivot_uom_code, operation_version, deprecated FROM helmert_transformation WHERE auth_name = ? AND code = ?" code
  let row := t'1
  let t'2 ← Gen.iso19111.factory.AuthorityFactory.create_unit_of_measure (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (13 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (14 : Int)))
  let translation := t'2
  let t'3 ← (Gen.iso19111.factory.helmert_parameter (α := α)) "X-axis translation" "8605" (Rs.idx row (10 : Int)) translation
  let t'4 ← (Gen.iso19111.factory.helmert_parameter (α := α)) "Y-axis translation" "8606" (Rs.idx row (11 : Int)) translation
  let t'5 ← (Gen.iso19111.factory.helmert_parameter (α := α)) "Z-axis translation" "8607" (Rs.idx row (12 : Int)) translation
  let mut parameters := #[t'3, t'4, t'5]
  if ¬ ((Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (15 : Int))) = true) then
    let t'6 ← Gen.iso19111.factory.AuthorityFactory.create_unit_of_measure (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (18 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (19 : Int)))
    let rotation := t'6
    let t'7 ← (Gen.iso19111.factory.helmert_parameter (α := α)) "X-axis rotation" "8608" (Rs.idx row (15 : Int)) rotation
    parameters := parameters.push t'7
    let t'8 ← (Gen.iso19111.factory.helmert_parameter (α := α)) "Y-axis rotation" "8609" (Rs.idx row (16 : Int)) rotation
    parameters := parameters.push t'8
    let t'9 ← (Gen.iso19111.factory.helmert_parameter (α := α)) "Z-axis rotation" "8610" (Rs.idx row (17 : Int)) rotation
    parameters := parameters.push t'9
    let mut t'10 : (Gen.iso19111.model.UnitOfMeasure α) := default
    if (Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (21 : Int))) = true then
      t'10 := ({ name := "", factor := (0.0 : α), kind := Gen.iso19111.model.UnitKind.None, code_space := "", code := "" } : (Gen.iso19111.model.UnitOfMeasure α))
    else
      let t'11 ← Gen.iso19111.factory.AuthorityFactory.create_unit_of_measure (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (21 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (22 : Int)))
      t'10 := t'11
    let scale_unit := t'10
    let t'12 ← (Gen.iso19111.factory.helmert_parameter (α := α)) "Scale difference" "8611" (Rs.idx row (20 : Int)) scale_unit
    parameters := parameters.push t'12
  let mut t'13 : (Option (Gen.iso19111.model.UnitOfMeasure α)) := default
  if (Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (37 : Int))) = true then
    t'13 := none
  else
    let t'14 ← Gen.iso19111.factory.AuthorityFactory.create_unit_of_measure (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (37 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (38 : Int)))
    t'13 := some t'14
  let epoch_unit := t'13
  let has_rates := ((((((!(Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (23 : Int)))) || (!(Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (24 : Int))))) || (!(Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (25 : Int))))) || (!(Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (28 : Int))))) || (!(Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (29 : Int))))) || (!(Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (30 : Int))))) || (!(Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (33 : Int))))
  if has_rates = true then
    let t'15 ← Gen.iso19111.factory.AuthorityFactory.create_unit_of_measure (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (26 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (27 : Int)))
    let rate_translation := t'15
    let t'16 ← Gen.iso19111.factory.AuthorityFactory.create_unit_of_measure (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (31 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (32 : Int)))
    let rate_rotation := t'16
    let t'17 ← Gen.iso19111.factory.AuthorityFactory.create_unit_of_measure (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (34 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (35 : Int)))
    let rate_scale := t'17
    let t'18 ← (Gen.iso19111.factory.helmert_parameter (α := α)) "Rate of change of X-axis translation" "1040" (Rs.idx row (23 : Int)) rate_translation
    parameters := parameters.push t'18
    let t'19 ← (Gen.iso19111.factory.helmert_parameter (α := α)) "Rate of change of Y-axis translation" "1041" (Rs.idx row (24 : Int)) rate_translation
    parameters := parameters.push t'19
    let t'20 ← (Gen.iso19111.factory.helmert_parameter (α := α)) "Rate of change of Z-axis translation" "1042" (Rs.idx row (25 : Int)) rate_translation
    parameters := parameters.push t'20
    let t'21 ← (Gen.iso19111.factory.helmert_parameter (α := α)) "Rate of change of X-axis rotation" "1043" (Rs.idx row (28 : Int)) rate_rotation
    parameters := parameters.push t'21
    let t'22 ← (Gen.iso19111.factory.helmert_parameter (α := α)) "Rate of change of Y-axis rotation" "1044" (Rs.idx row (29 : Int)) rate_rotation
    parameters := parameters.push t'22
    let t'23 ← (Gen.iso19111.factory.helmert_parameter (α := α)) "Rate of change of Z-axis rotation" "1045" (Rs.idx row (30 : Int)) rate_rotation
    parameters := parameters.push t'23
    let t'24 ← (Gen.iso19111.factory.helmert_parameter (α := α)) "Rate of change of Scale difference" "1046" (Rs.idx row (33 : Int)) rate_scale
    parameters := parameters.push t'24
    match epoch_unit with
    | some unit =>
      let t'26 ← (Gen.iso19111.factory.helmert_parameter (α := α)) "Parameter reference epoch" "1047" (Rs.idx row (36 : Int)) unit
      parameters := parameters.push t'26
    | _ =>
      pure ()
  else
    match epoch_unit with
    | some unit =>
      let t'29 ← (Gen.iso19111.factory.helmert_parameter (α := α)) "Transformation reference epoch" "1049" (Rs.idx row (36 : Int)) unit
      parameters := parameters.push t'29
    | _ =>
      if ¬ ((Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (39 : Int))) = true) then
        let t'31 ← Gen.iso19111.factory.AuthorityFactory.create_unit_of_measure (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (42 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (43 : Int)))
        let pivot := t'31
        let t'32 ← (Gen.iso19111.factory.helmert_parameter (α := α)) "Ordinate 1 of evaluation point" "8617" (Rs.idx row (39 : Int)) pivot
        parameters := parameters.push t'32
        let t'33 ← (Gen.iso19111.factory.helmert_parameter (α := α)) "Ordinate 2 of evaluation point" "8618" (Rs.idx row (40 : Int)) pivot
        parameters := parameters.push t'33
        let t'34 ← (Gen.iso19111.factory.helmert_parameter (α := α)) "Ordinate 3 of evaluation point" "8667" (Rs.idx row (41 : Int)) pivot
        parameters := parameters.push t'34
  Gen.iso19111.factory.AuthorityFactory.finish_transformation (α := α) self code "helmert_transformation" (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (3 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (4 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (5 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (6 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (7 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (8 : Int))) (Rs.idx row (9 : Int)) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (44 : Int))) (Rs.idx row (45 : Int)) parameters none Gen.iso19111.factory.PointMotion.No

partial def Gen.iso19111.factory.AuthorityFactory.other_transformation {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) (grids : Gen.iso19111.factory.AlternativeGridNames) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateOperation α)) := do
  let sql := "SELECT name, description, method_auth_name, method_code, method_name, source_crs_auth_name, source_crs_code, target_crs_auth_name, target_crs_code, grid_param_auth_name, grid_param_code, grid_param_name, grid_name, interpolation_crs_auth_name, interpolation_crs_code, operation_version, accuracy, deprecated, param1_auth_name, param1_code, param1_name, param1_value, param1_uom_auth_name, param1_uom_code, param2_auth_name, param2_code, param2_name, param2_value, param2_uom_auth_name, param2_uom_code, param3_auth_name, param3_code, param3_name, param3_value, param3_uom_auth_name, param3_uom_code, param4_auth_name, param4_code, param4_name, param4_value, param4_uom_auth_name, param4_uom_code, param5_auth_name, param5_code, param5_name, param5_value, param5_uom_auth_name, param5_uom_code, param6_auth_name, param6_code, param6_name, param6_value, param6_uom_auth_name, param6_uom_code, param7_auth_name, param7_code, param7_name, param7_value, param7_uom_auth_name, param7_uom_code, param8_auth_name, param8_code, param8_name, param8_value, param8_uom_auth_name, param8_uom_code, param9_auth_name, param9_code, param9_name, param9_value, param9_uom_auth_name, param9_uom_code FROM other_transformation WHERE auth_name = ? AND code = ?"
  let t'1 ← Gen.iso19111.factory.AuthorityFactory.one (α := α) self sql code
  let row := t'1
  if ((Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int))) = "PROJ") ∧ ((Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (3 : Int))) = "WKT") then
    return (← Gen.iso19111.factory.AuthorityFactory.proj_method_operation (α := α) self row)
  let t'2 ← Gen.iso19111.factory.AuthorityFactory.parameter_block (α := α) self row (18 : Int) (9 : Int)
  let mut parameters := t'2
  if ¬ ((Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (12 : Int))) = true) then
    let t'3 ← Gen.iso19111.factory.AuthorityFactory.grid_parameter (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (9 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (10 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (11 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (12 : Int))) grids
    parameters := parameters.push t'3
  let mut t'4 : (Option (Gen.iso19111.model.Crs α)) := default
  if (Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (13 : Int))) = true then
    t'4 := none
  else
    let t'5 ← Gen.iso19111.factory.AuthorityFactory.create_shared_crs (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (13 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (14 : Int)))
    t'4 := some t'5
  let interpolation := t'4
  let t'6 ← Gen.iso19111.factory.AuthorityFactory.finish_transformation (α := α) self code "other_transformation" (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (3 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (4 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (5 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (6 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (7 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (8 : Int))) (Rs.idx row (16 : Int)) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (15 : Int))) (Rs.idx row (17 : Int)) parameters interpolation Gen.iso19111.factory.PointMotion.No
  let transformation := t'6
  if (transformation.method.code_space = "EPSG") ∧ ((match transformation.method.code with | "9843" | "9844" | "1068" | "1069" | "1104" => true | _ => false) = true) then
    return Gen.iso19111.model.CoordinateOperation.Conversion ({ source_epoch := none, target_epoch := none, identified := transformation.identified, method := transformation.method, parameters := transformation.parameters, source := transformation.source, target := transformation.target, version := transformation.version, inverted := false, interpolation := none } : (Gen.iso19111.model.Conversion α))
  return Gen.iso19111.model.CoordinateOperation.Transformation transformation

partial def Gen.iso19111.factory.AuthorityFactory.proj_method_operation {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (row : (Array (Gen.iso19111.factory.Cell α))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateOperation α)) := do
  let t'1 ← Gen.iso19111.factory.AuthorityFactory.create_coordinate_reference_system (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (5 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (6 : Int)))
  let source := t'1
  let t'2 ← Gen.iso19111.factory.AuthorityFactory.create_coordinate_reference_system (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (7 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (8 : Int)))
  let target := t'2
  let mut parser := Gen.iso19111.wkt_import.WktParser.new (α := α)
  let mut t'3 : (Gen.iso19111.model.CoordinateOperation α) := default
  let (t'4, t'5) ← Gen.iso19111.wkt_import.WktParser.create_from_wkt (α := α) parser (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (4 : Int)))
  parser := t'5
  match t'4 with
  | Gen.iso19111.wkt_import.WktObject.Transformation transformation =>
    t'3 := Gen.iso19111.model.CoordinateOperation.Transformation transformation
  | Gen.iso19111.wkt_import.WktObject.Conversion conversion =>
    t'3 := Gen.iso19111.model.CoordinateOperation.Conversion conversion
  | Gen.iso19111.wkt_import.WktObject.Concatenated concatenated =>
    t'3 := Gen.iso19111.model.CoordinateOperation.Concatenated concatenated
  | _ =>
    throw (Gen.iso19111.model.FactoryError.Invalid "WKT string does not express a coordinate operation")
  let operation := t'3
  return (Gen.iso19111.factory.with_endpoints_of (α := α)) operation source target

partial def Gen.iso19111.factory.AuthorityFactory.projected_crs_from_definition {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.ProjectedCRS α)) := do
  let t'1 ← Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.missing (α := α)) "projected CRS" self.authority code) (Gen.iso19111.factory.AuthorityFactory.one (α := α) self "SELECT name, text_definition, deprecated FROM projected_crs WHERE auth_name = ? AND code = ?" code)
  let row := t'1
  if (Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (1 : Int))) = true then
    throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "projected CRS" self.authority code "text_definition is not expanded")
  let mut text := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int))
  if ((Rs.startsWith (Rs.trimStart text) (Rs.pChar '+')) = true) ∧ (¬ ((Rs.contains text (Rs.pStr "+type=")) = true)) then
    text := text ++ " +type=crs"
  let t'2 ← Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.wrap (α := α)) "projected CRS" self.authority code ("text_definition cannot be read: " ++ ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD ""))) ((Gen.iso19111.json.create_from_user_input (α := α)) text self.db)
  let parsed := t'2
  let mut t'3 : ((Gen.iso19111.model.ProjectedCRS α) × (Option (Gen.iso19111.model.BoundCRS α))) := default
  match parsed with
  | Gen.iso19111.model.Crs.Projected crs =>
    t'3 := (crs, none)
  | Gen.iso19111.model.Crs.Bound bound =>
    match bound.source with
    | Gen.iso19111.model.Crs.Projected crs =>
      t'3 := (crs, some bound)
    | _ =>
      throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "projected CRS" self.authority code "text_definition is not a projected CRS")
  | _ =>
    throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "projected CRS" self.authority code "text_definition is not a projected CRS")
  let (crs, canonical) := t'3
  let { identified := identified, base := base, conversion := conversion, coordinate_system := coordinate_system, implicit_cs := implicit_cs } := crs
  let mut identified := identified
  identified := ({ identified with name := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)) } : (Gen.iso19111.model.Identified α))
  identified := ({ identified with deprecated := Gen.iso19111.factory.Cell.flag (α := α) (Rs.idx row (2 : Int)) } : (Gen.iso19111.model.Identified α))
  let t'9 ← Gen.iso19111.factory.AuthorityFactory.usages (α := α) self "projected_crs" code
  identified := ({ identified with domains := t'9 } : (Gen.iso19111.model.Identified α))
  let already := identified.identifiers.any (fun (identifier : Gen.iso19111.model.Identifier) => (decide ((Gen.iso19111.model.Identifier.code_space' (α := α) identifier) = self.authority)) && (decide ((Gen.iso19111.model.Identifier.code' (α := α) identifier) = code)))
  if ¬ (already = true) then
    identified := ({ identified with identifiers := identified.identifiers.push ((Gen.iso19111.model.Identifier.new (α := α)) self.authority code) } : (Gen.iso19111.model.Identified α))
  match canonical with
  | some bound =>
    identified := ({ identified with canonical_bound := some bound } : (Gen.iso19111.model.Identified α))
  | _ =>
    pure ()
  return ({ identified := identified, base := base, conversion := conversion, coordinate_system := coordinate_system, implicit_cs := implicit_cs } : (Gen.iso19111.model.ProjectedCRS α))

partial def Gen.iso19111.factory.AuthorityFactory.projected_from_text {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.ProjectedCRS α)) :=
  Gen.iso19111.factory.AuthorityFactory.projected_crs_from_definition (α := α) self code

partial def Gen.iso19111.json.authority_crs {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) (authority : String) (version : String) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  match Gen.iso19111.factory.AuthorityFactory.create_coordinate_reference_system (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db authority) code with
  | .ok crs =>
    return crs
  | .error error =>
    if (version.isEmpty = true) ∨ (version = "0") then
      for versioned in Gen.iso19111.factory.DatabaseContext.versioned_authorities_from_name (α := α) db authority do
        match Gen.iso19111.factory.AuthorityFactory.create_coordinate_reference_system (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db versioned) code with
        | .ok crs =>
          return crs
        | _ =>
          pure ()
      throw error
    let some versioned := Gen.iso19111.factory.DatabaseContext.versioned_authority (α := α) db authority version
      | throw error
    Gen.iso19111.factory.AuthorityFactory.create_coordinate_reference_system (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db versioned) code

partial def Gen.iso19111.json.concatenated_operation_from_urn {α : Type} [Num α] (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateOperation α)) := do
  let items : (Array String) := Rs.split ((Rs.stripPrefix text (Rs.pStr "urn:ogc:def:coordinateOperation,")).getD default) (Rs.pChar ',')
  let mut operations : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  for item in items do
    let parts := Rs.split item (Rs.pChar ':')
    let t'1 := parts
    if ¬ ((t'1.size = 4)) then
      throw (Gen.iso19111.model.FactoryError.Format (item ++ ": not a coordinateOperation URN item"))
    let kind := Rs.idx t'1 0
    let authority := Rs.idx t'1 1
    let version := Rs.idx t'1 2
    let code := Rs.idx t'1 3
    if (kind ≠ "coordinateOperation") ∨ (¬ (version.isEmpty = true)) then
      throw (Gen.iso19111.model.FactoryError.Format (item ++ ": not a coordinateOperation URN item"))
    let t'2 ← ((Gen.iso19111.json.read_urn_object (α := α)) db authority "" (fun (factory : (Gen.iso19111.factory.AuthorityFactory α)) => Gen.iso19111.factory.AuthorityFactory.create_coordinate_operation (α := α) factory code Gen.iso19111.factory.AlternativeGridNames.Proj) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateOperation α)))
    operations := operations.push t'2
  let context := (Gen.iso19111.factory.CoordinateOperationContext.create (α := α)) db ""
  Rs.okOr ((Gen.iso19111.compound.compute_metadata (α := α)) operations context) (Gen.iso19111.model.FactoryError.Format "the operations of the URN do not meet")

partial def Gen.iso19111.json.create_from_user_input {α : Type} [Num α] (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) :=
  (Gen.iso19111.json.create_from_user_input_with_init_rules (α := α)) text db Gen.iso19111.json.InitRules.Iso19111

partial def Gen.iso19111.json.create_from_user_input_with_init_rules {α : Type} [Num α] (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)) (rules : Gen.iso19111.json.InitRules) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) :=
  (Gen.iso19111.json.create_from_user_input_with_optional_database (α := α)) text (some db) rules

partial def Gen.iso19111.json.create_from_user_input_with_optional_database {α : Type} [Num α] (text : String) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) (rules : Gen.iso19111.json.InitRules) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  let t'1 ← (Gen.iso19111.json.read_user_object (α := α)) text db rules
  match t'1 with
  | Gen.iso19111.json.UserObject.Crs crs =>
    return crs
  | _ =>
    throw (Gen.iso19111.model.FactoryError.Invalid (text ++ ": not a coordinate reference system"))

partial def Gen.iso19111.json.crs_from_authority_code {α : Type} [Num α] (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Crs α))) := do
  if (Rs.contains text (Rs.pAny #[' ', '\t'])) = true then
    return none
  let tokens := Rs.split text (Rs.pChar ':')
  if (Int.ofNat tokens.size) = (2 : Int) then
    let factory := (Gen.iso19111.factory.AuthorityFactory.create (α := α)) db (Rs.idx tokens (0 : Int))
    match Gen.iso19111.factory.AuthorityFactory.create_coordinate_reference_system (α := α) factory (Rs.idx tokens (1 : Int)) with
    | .ok crs =>
      return some crs
    | _ =>
      pure ()
    if ((Rs.eqIgnoreCase (Rs.idx tokens (0 : Int)) "EPSG") = true) ∧ ((Rs.idx tokens (1 : Int)) = "102100") then
      match Gen.iso19111.factory.AuthorityFactory.create_coordinate_reference_system (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db "ESRI") "102100" with
      | .ok crs =>
        return some crs
      | _ =>
        pure ()
    for versioned in Gen.iso19111.factory.DatabaseContext.versioned_authorities_from_name (α := α) db (Rs.idx tokens (0 : Int)) do
      let versioned_factory := (Gen.iso19111.factory.AuthorityFactory.create (α := α)) db versioned
      match Gen.iso19111.factory.AuthorityFactory.create_coordinate_reference_system (α := α) versioned_factory (Rs.idx tokens (1 : Int)) with
      | .ok crs =>
        return some crs
      | _ =>
        pure ()
    let t'1 ← Gen.iso19111.factory.DatabaseContext.authorities (α := α) db
    for candidate in t'1 do
      if ¬ ((Rs.eqIgnoreCase candidate (Rs.idx tokens (0 : Int))) = true) then
        continue
      let candidate_factory := (Gen.iso19111.factory.AuthorityFactory.create (α := α)) db candidate
      match Gen.iso19111.factory.AuthorityFactory.create_coordinate_reference_system (α := α) candidate_factory (Rs.idx tokens (1 : Int)) with
      | .ok crs =>
        return some crs
      | .error error =>
        let parts := Rs.split (Rs.idx tokens (1 : Int)) (Rs.pChar '+')
        let t'2 := parts
        let part__3 := t'2
        if ((part__3.size = 2)) then
          let first := Rs.idx part__3 0
          let second := Rs.idx part__3 1
          let t'4 ← (Gen.iso19111.json.implicit_compound (α := α)) db candidate_factory first candidate_factory second
          return some t'4
        else
          match t'2 with
          | _ =>
            throw error
    let parts := Rs.split (Rs.idx tokens (1 : Int)) (Rs.pChar '+')
    if (Int.ofNat parts.size) = (2 : Int) then
      let t'6 ← (Gen.iso19111.json.implicit_compound (α := α)) db factory (Rs.idx parts (0 : Int)) factory (Rs.idx parts (1 : Int))
      return some t'6
    throw ((Gen.iso19111.model.FactoryError.missing (α := α)) "CRS" (Rs.idx tokens (0 : Int)) (Rs.idx tokens (1 : Int)))
  if (Int.ofNat tokens.size) = (3 : Int) then
    let center := Rs.split (Rs.idx tokens (1 : Int)) (Rs.pChar '+')
    if (Int.ofNat center.size) = (2 : Int) then
      let first := (Gen.iso19111.factory.AuthorityFactory.create (α := α)) db (Rs.idx tokens (0 : Int))
      let second := (Gen.iso19111.factory.AuthorityFactory.create (α := α)) db (Rs.idx center (1 : Int))
      let t'7 ← (Gen.iso19111.json.implicit_compound (α := α)) db first (Rs.idx center (0 : Int)) second (Rs.idx tokens (2 : Int))
      return some t'7
  return none

partial def Gen.iso19111.json.crs_from_init_text {α : Type} [Num α] (text : String) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) (rules : Gen.iso19111.json.InitRules) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  let (title, rest) := (Gen.iso19111.json.split_title (α := α)) text
  let text'1 := rest
  let mut init' : (Option String) := none
  let mut over := false
  let mut significant := false
  for word in Rs.words text'1 do
    let word'2 := (Rs.stripPrefix word (Rs.pChar '+')).getD word
    match Rs.stripPrefix word'2 (Rs.pStr "init=") with
    | some name =>
      init' := some name
    | _ =>
      if word'2 = "over" then
        over := true
      else
        if ¬ ((match word'2 with | "no_defs" | "wktext" | "type=crs" => true | _ => false) = true) then
          significant := true
  let t'3 ← Rs.okOr init' (Gen.iso19111.model.FactoryError.Format (text'1 ++ ": no init= step"))
  let name := t'3
  let t'4 ← Rs.okOr (Rs.splitOnce name (Rs.pChar ':')) (Gen.iso19111.model.FactoryError.Format ("init=" ++ name ++ ": no authority"))
  let (authority, code) := t'4
  let authority'5 := Rs.upper authority
  if ¬ ((match authority'5 with | "EPSG" | "IGNF" => true | _ => false) = true) then
    throw (Gen.iso19111.model.FactoryError.Unsupported ("init=" ++ name ++ ": only the EPSG and IGNF codes are read (no init file)"))
  if rules = Gen.iso19111.json.InitRules.Iso19111 then
    throw (Gen.iso19111.model.FactoryError.Format "init=epsg:/init=IGNF: syntax not supported in non-PROJ4 emulation mode")
  let t'6 ← (Gen.iso19111.json.require_database (α := α)) db
  let t'7 ← (Gen.iso19111.json.create_from_user_input (α := α)) (authority'5 ++ ":" ++ code) t'6
  let crs := t'7
  if significant = true then
    let t'8 ← (Gen.iso19111.json.require_database (α := α)) db
    return (← (Gen.iso19111.json.crs_from_init_with_parameters (α := α)) text'1 title crs t'8)
  match crs with
  | Gen.iso19111.model.Crs.Geographic geographic =>
    let cs := (let t'10 := Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic); (let part__11 := t'10; if ((part__11.size = 3)) then (let height := Rs.idx part__11 2; (Gen.iso19111.model.EllipsoidalCS.create_longitude_latitude_height (α := α)) (Gen.iso19111.model.UnitOfMeasure.degree (α := α)) (Gen.iso19111.model.Axis.unit' (α := α) height)) else (match t'10 with | _ => (Gen.iso19111.model.EllipsoidalCS.create_longitude_latitude (α := α)) (Gen.iso19111.model.UnitOfMeasure.degree (α := α)))))
    let name'12 := title.getD geographic.identified.name
    let t'13 ← (Gen.iso19111.model.GeographicCRS.create (α := α)) name'12 (Gen.iso19111.model.GeographicCRS.datum' (α := α) geographic) (Gen.iso19111.model.GeographicCRS.datum_ensemble (α := α) geographic) cs
    let mut rebuilt := t'13
    rebuilt := ({ rebuilt with identified := ({ rebuilt.identified with domains := geographic.identified.domains } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.GeographicCRS α))
    rebuilt := ({ rebuilt with identified := ({ rebuilt.identified with over := over } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.GeographicCRS α))
    return Gen.iso19111.model.Crs.Geographic rebuilt
  | Gen.iso19111.model.Crs.Projected projected =>
    let south_oriented := decide ((Gen.iso19111.model.OperationMethod.name' (α := α) (Gen.iso19111.model.Conversion.method' (α := α) (Gen.iso19111.model.ProjectedCRS.deriving_conversion (α := α) projected))) = "Transverse Mercator (South Orientated)")
    let some first := Rs.getO (Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.ProjectedCRS.coordinate_system' (α := α) projected)) 0
      | return Gen.iso19111.model.Crs.Projected projected
    if south_oriented = true then
      return Gen.iso19111.model.Crs.Projected projected
    let name'16 := title.getD projected.identified.name
    let mut rebuilt := (Gen.iso19111.model.ProjectedCRS.create (α := α)) name'16 (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) projected) (Gen.iso19111.model.ProjectedCRS.deriving_conversion (α := α) projected) ((Gen.iso19111.model.CartesianCS.create_easting_northing (α := α)) (Gen.iso19111.model.Axis.unit' (α := α) first))
    rebuilt := ({ rebuilt with identified := ({ rebuilt.identified with domains := projected.identified.domains } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.ProjectedCRS α))
    rebuilt := ({ rebuilt with identified := ({ rebuilt.identified with over := over } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.ProjectedCRS α))
    return Gen.iso19111.model.Crs.Projected rebuilt
  | other =>
    return other

partial def Gen.iso19111.json.crs_from_urn {α : Type} [Num α] (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Crs α))) := do
  if (Rs.startsWith text (Rs.pStr "urn:ogc:def:crs,")) = true then
    return (← Except.map some ((Gen.iso19111.json.crs_from_urn_combination (α := α)) text db))
  if (Rs.contains text (Rs.pChar ' ')) = true then
    return none
  let tokens := Rs.split text (Rs.pChar ':')
  if ((Int.ofNat tokens.size) = (7 : Int)) ∧ ((Rs.eqIgnoreCase (Rs.idx tokens (0 : Int)) "urn") = true) then
    let kind := if (Rs.idx tokens (3 : Int)) = "CRS" then "crs" else (Rs.idx tokens (3 : Int))
    return (← Except.map some ((Gen.iso19111.json.crs_from_urn_part (α := α)) db kind (Rs.idx tokens (4 : Int)) (Rs.idx tokens (5 : Int)) (Rs.idx tokens (6 : Int))))
  if (((Int.ofNat tokens.size) = (6 : Int)) ∧ ((Rs.idx tokens (0 : Int)) = "urn")) ∧ ((Rs.idx tokens (2 : Int)) ≠ "def") then
    return (← Except.map some ((Gen.iso19111.json.crs_from_urn_part (α := α)) db (Rs.idx tokens (2 : Int)) (Rs.idx tokens (3 : Int)) (Rs.idx tokens (4 : Int)) (Rs.idx tokens (5 : Int))))
  if ((Int.ofNat tokens.size) = (6 : Int)) ∧ ((Rs.idx tokens (0 : Int)) = "urn") then
    return (← Except.map some ((Gen.iso19111.json.crs_from_urn_part (α := α)) db (Rs.idx tokens (3 : Int)) (Rs.idx tokens (4 : Int)) "" (Rs.idx tokens (5 : Int))))
  return none

partial def Gen.iso19111.json.crs_from_urn_combination {α : Type} [Num α] (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  let parts := Rs.split text (Rs.pChar ',')
  if ((((Int.ofNat parts.size) = (4 : Int)) ∧ ((Rs.startsWith (Rs.idx parts (1 : Int)) (Rs.pStr "crs:")) = true)) ∧ ((Rs.startsWith (Rs.idx parts (2 : Int)) (Rs.pStr "cs:")) = true)) ∧ ((Rs.startsWith (Rs.idx parts (3 : Int)) (Rs.pStr "coordinateOperation:")) = true) then
    return (← (Gen.iso19111.json.crs_from_urn_derived (α := α)) parts db)
  let mut components : (Array (Gen.iso19111.model.Crs α)) := #[]
  let mut name : String := ""
  for part in Rs.slice parts (1 : Int) (Int.ofNat parts.size) do
    let tokens := Rs.split part (Rs.pChar ':')
    if (Int.ofNat tokens.size) ≠ (4 : Int) then
      throw (Gen.iso19111.model.FactoryError.Format ("invalid crs component: " ++ part))
    if (Rs.idx tokens (0 : Int)) ≠ "crs" then
      throw (Gen.iso19111.model.FactoryError.Format ("unexpected object type: " ++ (Rs.idx tokens (0 : Int))))
    let t'1 ← Gen.iso19111.factory.AuthorityFactory.create_coordinate_reference_system (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db (Rs.idx tokens (1 : Int))) (Rs.idx tokens (3 : Int))
    let crs := t'1
    if ¬ (name.isEmpty = true) then
      name := name ++ " + "
    name := name ++ (Gen.iso19111.model.Crs.name (α := α) crs)
    components := components.push crs
  let t'2 ← (Gen.iso19111.model.CompoundCRS.create (α := α)) name components
  return Gen.iso19111.model.Crs.Compound t'2

partial def Gen.iso19111.json.crs_from_urn_derived {α : Type} [Num α] (parts : (Array String)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  let crs_tokens := Rs.split (Rs.idx parts (1 : Int)) (Rs.pChar ':')
  let cs_tokens := Rs.split (Rs.idx parts (2 : Int)) (Rs.pChar ':')
  let op_tokens := Rs.split (Rs.idx parts (3 : Int)) (Rs.pChar ':')
  if (Int.ofNat crs_tokens.size) ≠ (4 : Int) then
    throw (Gen.iso19111.model.FactoryError.Format ("invalid crs component: " ++ (Rs.idx parts (1 : Int))))
  if (Int.ofNat cs_tokens.size) ≠ (4 : Int) then
    throw (Gen.iso19111.model.FactoryError.Format ("invalid cs component: " ++ (Rs.idx parts (2 : Int))))
  if (Int.ofNat op_tokens.size) ≠ (4 : Int) then
    throw (Gen.iso19111.model.FactoryError.Format ("invalid coordinateOperation component: " ++ (Rs.idx parts (3 : Int))))
  let t'1 ← Gen.iso19111.factory.AuthorityFactory.create_coordinate_reference_system (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db (Rs.idx crs_tokens (1 : Int))) (Rs.idx crs_tokens (3 : Int))
  let base := t'1
  let t'2 ← Gen.iso19111.factory.AuthorityFactory.create_coordinate_system (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db (Rs.idx cs_tokens (1 : Int))) (Rs.idx cs_tokens (3 : Int))
  let cs := t'2
  let t'3 ← Gen.iso19111.factory.AuthorityFactory.create_coordinate_operation (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db (Rs.idx op_tokens (1 : Int))) (Rs.idx op_tokens (3 : Int)) Gen.iso19111.factory.AlternativeGridNames.Proj
  let operation := t'3
  let unsupported := fun (_ : Unit) => Gen.iso19111.model.FactoryError.Format "unsupported combination of baseCRS, CS and coordinateOperation for a DerivedCRS"
  let Gen.iso19111.model.CoordinateOperation.Conversion conversion := operation
    | throw (unsupported ())
  let base_name := Gen.iso19111.model.Crs.name (α := α) base
  let geographic := match base with | Gen.iso19111.model.Crs.Geographic geographic | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic geographic) => some geographic | _ => none
  let mut name := base_name
  match geographic with
  | some geographic'4 =>
    if ((Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic'4)).size) = (3 : Int)) ∧ (¬ ((Rs.contains base_name (Rs.pStr "3D")) = true)) then
      name := name ++ " (3D)"
  | _ =>
    pure ()
  name := name ++ " / "
  name := name ++ (Gen.iso19111.model.Conversion.name (α := α) conversion)
  match geographic with
  | some geographic'7 =>
    match cs with
    | Gen.iso19111.model.CoordinateSystem.Cartesian cartesian =>
      return Gen.iso19111.model.Crs.Projected ((Gen.iso19111.model.ProjectedCRS.create (α := α)) name (Gen.iso19111.model.GeodeticCRS.Geographic geographic'7) conversion cartesian)
    | Gen.iso19111.model.CoordinateSystem.Ellipsoidal _ =>
      let t'11 ← (Gen.iso19111.niche.DerivedCRS.create (α := α)) name base conversion cs
      return Gen.iso19111.model.Crs.Derived t'11
    | _ =>
      throw (unsupported ())
  | _ =>
    pure ()
  if ((match base with | Gen.iso19111.model.Crs.Geodetic _ => true | _ => false) = true) ∧ ((match cs with | Gen.iso19111.model.CoordinateSystem.Cartesian _ => true | _ => false) = true) then
    let t'14 ← (Gen.iso19111.niche.DerivedCRS.create (α := α)) name base conversion cs
    return Gen.iso19111.model.Crs.Derived t'14
  match base with
  | Gen.iso19111.model.Crs.Projected projected =>
    return Gen.iso19111.model.Crs.DerivedProjected ((Gen.iso19111.model.DerivedProjectedCRS.create (α := α)) name projected conversion cs)
  | _ =>
    pure ()
  if ((match base with | Gen.iso19111.model.Crs.Vertical _ => true | _ => false) = true) ∧ ((match cs with | Gen.iso19111.model.CoordinateSystem.Vertical _ => true | _ => false) = true) then
    let unit_name : String := (Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => Gen.iso19111.model.UnitOfMeasure.name' (α := α) (Gen.iso19111.model.Axis.unit' (α := α) axis)) (Rs.getO (Gen.iso19111.model.CoordinateSystem.axes (α := α) cs) 0)).getD default
    let name'17 := ((Gen.iso19111.json.vertical_renamed (α := α)) base_name (Gen.iso19111.model.Conversion.method' (α := α) conversion) unit_name).getD name
    let t'18 ← (Gen.iso19111.niche.DerivedCRS.create (α := α)) name'17 base conversion cs
    return Gen.iso19111.model.Crs.Derived t'18
  throw (unsupported ())

partial def Gen.iso19111.json.crs_from_urn_part {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) (kind : String) (authority : String) (version : String) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  if kind ≠ "crs" then
    throw (Gen.iso19111.model.FactoryError.Format ("unhandled object type: " ++ kind))
  let mut t'1 : Gen.iso19111.model.FactoryError := default
  match Gen.iso19111.factory.AuthorityFactory.create_coordinate_reference_system (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db authority) code with
  | .ok crs =>
    return crs
  | .error error =>
    t'1 := error
  let error := t'1
  if version.isEmpty = true then
    for versioned in Gen.iso19111.factory.DatabaseContext.versioned_authorities_from_name (α := α) db authority do
      match (Gen.iso19111.json.crs_from_urn_part (α := α)) db kind versioned "" code with
      | .ok crs =>
        return crs
      | _ =>
        pure ()
    throw error
  match Gen.iso19111.factory.DatabaseContext.versioned_authority (α := α) db authority version with
  | some versioned =>
    (Gen.iso19111.json.crs_from_urn_part (α := α)) db kind versioned "" code
  | none =>
    throw error

partial def Gen.iso19111.json.import_json_object {α : Type} [Num α] (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.json.UserObject α)) := do
  let mut t'1 : (Gen.iso19111.json.UserObject α) := default
  match (Gen.iso19111.json_read.create_object_from_json (α := α)) text (some db) with
  | .ok (Gen.iso19111.json_read.JsonObject.Ellipsoid ellipsoid) =>
    t'1 := Gen.iso19111.json.UserObject.Ellipsoid ellipsoid
  | .ok (Gen.iso19111.json_read.JsonObject.PrimeMeridian meridian) =>
    t'1 := Gen.iso19111.json.UserObject.PrimeMeridian meridian
  | .ok (Gen.iso19111.json_read.JsonObject.GeodeticReferenceFrame datum) =>
    t'1 := Gen.iso19111.json.UserObject.GeodeticDatum datum
  | .ok (Gen.iso19111.json_read.JsonObject.VerticalReferenceFrame datum) =>
    t'1 := Gen.iso19111.json.UserObject.VerticalDatum datum
  | .ok (Gen.iso19111.json_read.JsonObject.DatumEnsemble ensemble) =>
    t'1 := Gen.iso19111.json.UserObject.Ensemble ensemble
  | .ok (Gen.iso19111.json_read.JsonObject.Conversion conversion) =>
    t'1 := Gen.iso19111.json.UserObject.Operation (Gen.iso19111.model.CoordinateOperation.Conversion conversion)
  | .ok (Gen.iso19111.json_read.JsonObject.Transformation transformation) =>
    t'1 := Gen.iso19111.json.UserObject.Operation (Gen.iso19111.model.CoordinateOperation.Transformation transformation)
  | .ok (Gen.iso19111.json_read.JsonObject.Concatenated concatenated) =>
    t'1 := Gen.iso19111.json.UserObject.Operation (Gen.iso19111.model.CoordinateOperation.Concatenated concatenated)
  | .ok (Gen.iso19111.json_read.JsonObject.Crs crs) =>
    t'1 := Gen.iso19111.json.UserObject.Crs crs
  | .ok (Gen.iso19111.json_read.JsonObject.Axis _) | .error _ =>
    match (Gen.iso19111.json.import_user_object (α := α)) text db with
    | .ok object =>
      t'1 := object
    | .error error =>
      let t'2 ← Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => error) ((Gen.iso19111.json.lenient_projected_json (α := α)) text db)
      t'1 := Gen.iso19111.json.UserObject.Crs t'2
  let object := t'1
  return object

partial def Gen.iso19111.json.import_ogc_crs_url {α : Type} [Num α] (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  let some prefix' := (Gen.iso19111.json.OGC_CRS_URL_PREFIXES (α := α) : (Array String)).find? (fun (prefix' : String) => Rs.startsWith text (Rs.pStr prefix'))
    | throw (Gen.iso19111.model.FactoryError.Invalid "invalid OGC CRS URL")
  let rest := Rs.sliceStr text (Rs.slen prefix') (Rs.slen text)
  let parts := Rs.split rest (Rs.pChar '/')
  if ((Option.map (fun (part : String) => Rs.startsWith part (Rs.pStr "-compound?")) (Rs.getO parts 0)).getD false) = true then
    let query := (Option.map (fun ((_, query) : (String × String)) => query) (Rs.splitOnce text (Rs.pChar '?'))).getD ""
    let mut keyed : (Array (Int × String)) := #[]
    for part in Rs.split query (Rs.pChar '&') do
      let some (index, url) := Rs.splitOnce part (Rs.pChar '=')
        | throw (Gen.iso19111.model.FactoryError.Invalid "invalid OGC CRS URL")
      let t'1 ← Except.mapError (fun (_ : Unit) => Gen.iso19111.model.FactoryError.Invalid "invalid OGC CRS URL") (Rs.parseInt 0 (2 ^ 64 - 1) index)
      let index'2 := t'1
      let t'3 := Rs.mapGet keyed index'2
      keyed := Rs.mapPut (some Rs.cmpI) keyed index'2 url
    let mut components : (Array (Gen.iso19111.model.Crs α)) := #[]
    let mut name : String := ""
    for index in Rs.rangeI (1 : Int) ((Int.ofNat keyed.size) + 1) do
      let some url := Rs.mapGet keyed index
        | throw (Gen.iso19111.model.FactoryError.Invalid "invalid OGC CRS URL")
      let t'4 ← (Gen.iso19111.json.import_ogc_crs_url (α := α)) url db
      let component := t'4
      if ¬ (name.isEmpty = true) then
        name := name ++ " + "
      name := name ++ (Gen.iso19111.model.Crs.name (α := α) component)
      components := components.push component
    let t'5 ← (Gen.iso19111.model.CompoundCRS.create (α := α)) name components
    return Gen.iso19111.model.Crs.Compound t'5
  if (Int.ofNat parts.size) < (4 : Int) then
    throw (Gen.iso19111.model.FactoryError.Invalid "invalid OGC CRS URL")
  (Gen.iso19111.json.authority_crs (α := α)) db (Rs.idx parts (1 : Int)) (Rs.idx parts (2 : Int)) (Rs.idx parts (3 : Int))

partial def Gen.iso19111.json.import_user_object {α : Type} [Num α] (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.json.UserObject α)) := do
  let t'1 ← Except.mapError Gen.iso19111.model.FactoryError.Invalid ((Gen.crs_text.parse_json (α := α)) text)
  let value := t'1
  let some object := Gen.crs_text.Value.as_object (α := α) value
    | throw ((Gen.iso19111.json.invalid (α := α)) "PROJJSON value is not an object")
  let t'2 ← (Gen.iso19111.json.required_str (α := α)) object "type"
  let type_name := t'2
  let t'3 ← (Gen.iso19111.json.read_crs_of_type (α := α)) type_name object db
  match t'3 with
  | some crs =>
    return Gen.iso19111.json.UserObject.Crs crs
  | _ =>
    pure ()
  match type_name with
  | "GeodeticReferenceFrame" | "DynamicGeodeticReferenceFrame" =>
    let t'5 ← (Gen.iso19111.json.read_datum (α := α)) object db
    return Gen.iso19111.json.UserObject.GeodeticDatum t'5
  | "ParametricDatum" =>
    let t'7 ← (Gen.iso19111.json.read_parametric_datum (α := α)) object db
    return Gen.iso19111.json.UserObject.ParametricDatum t'7
  | "EngineeringDatum" =>
    let t'9 ← (Gen.iso19111.json.read_engineering_datum (α := α)) object db
    return Gen.iso19111.json.UserObject.EngineeringDatum t'9
  | "TemporalDatum" =>
    let t'11 ← (Gen.iso19111.json.read_temporal_datum (α := α)) object db
    return Gen.iso19111.json.UserObject.TemporalDatum t'11
  | "CoordinateMetadata" =>
    let t'13 ← (Gen.iso19111.json.read_coordinate_metadata (α := α)) object db
    return Gen.iso19111.json.UserObject.CoordinateMetadata t'13
  | _ =>
    throw ((Gen.iso19111.json.invalid (α := α)) "Unsupported value of \"type\"")

partial def Gen.iso19111.json.object_from_urn {α : Type} [Num α] (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.json.UserObject α))) := do
  if (Rs.startsWith text (Rs.pStr "urn:ogc:def:coordinateOperation,")) = true then
    return (← Except.map (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => some (Gen.iso19111.json.UserObject.Operation operation)) ((Gen.iso19111.json.concatenated_operation_from_urn (α := α)) text db))
  if (Rs.contains text (Rs.pChar ' ')) = true then
    return none
  let tokens := Rs.split text (Rs.pChar ':')
  if (((Int.ofNat tokens.size) ≠ (7 : Int)) ∨ (¬ ((Rs.eqIgnoreCase (Rs.idx tokens (0 : Int)) "urn") = true))) ∨ ((Rs.idx tokens (1 : Int)) ≠ "ogc") then
    return none
  let kind := Rs.idx tokens (3 : Int)
  if ¬ ((match kind with | "datum" | "ensemble" | "meridian" | "ellipsoid" | "coordinateOperation" | "coordinateMetadata" => true | _ => false) = true) then
    return none
  Except.map some ((Gen.iso19111.json.read_urn_object (α := α)) db (Rs.idx tokens (4 : Int)) (Rs.idx tokens (5 : Int)) (fun (factory : (Gen.iso19111.factory.AuthorityFactory α)) => (Gen.iso19111.json.typed_object (α := α)) factory kind (Rs.idx tokens (6 : Int))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.json.UserObject α)))

partial def Gen.iso19111.json.read_coordinate_metadata {α : Type} [Num α] (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.coordinate_metadata.CoordinateMetadata α)) := do
  let t'1 ← Rs.okOr (Gen.crs_text.Object.get (α := α) object "crs") ((Gen.iso19111.json.invalid (α := α)) "PROJJSON CoordinateMetadata is missing its crs")
  let crs_value := t'1
  let mut t'2 : (Gen.iso19111.model.Crs α) := default
  match (Gen.iso19111.json_read.read_crs_value (α := α)) crs_value db with
  | some crs =>
    t'2 := crs
  | none =>
    let t'3 ← Rs.okOr (Gen.crs_text.Value.as_object (α := α) crs_value) ((Gen.iso19111.json.invalid (α := α)) "PROJJSON CoordinateMetadata crs is not an object")
    let crs := t'3
    let t'4 ← (Gen.iso19111.json.read_crs_object (α := α)) crs db
    t'2 := t'4
  let crs := t'2
  match Gen.crs_text.Object.get (α := α) object "coordinateEpoch" with
  | none =>
    (Gen.iso19111.coordinate_metadata.CoordinateMetadata.create_without_epoch (α := α)) crs
  | some value =>
    let t'5 ← Rs.okOr (Gen.crs_text.Value.as_f64 (α := α) value) ((Gen.iso19111.json.invalid (α := α)) "PROJJSON coordinateEpoch is not a number")
    let epoch := t'5
    (Gen.iso19111.coordinate_metadata.CoordinateMetadata.create (α := α)) crs epoch db

partial def Gen.iso19111.json.read_crs_object {α : Type} [Num α] (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  let t'1 ← (Gen.iso19111.json.required_str (α := α)) object "type"
  let type_name := t'1
  let t'2 ← (Gen.iso19111.json.read_crs_of_type (α := α)) type_name object db
  Rs.okOr t'2 ((Gen.iso19111.json.invalid (α := α)) ("PROJJSON type " ++ type_name ++ " is not a CRS"))

partial def Gen.iso19111.json.read_crs_of_type {α : Type} [Num α] (type_name : String) (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Crs α))) := do
  let mut t'1 : (Gen.iso19111.model.Crs α) := default
  match type_name with
  | "GeographicCRS" =>
    let t'3 ← (Gen.iso19111.json.read_geographic (α := α)) object db
    t'1 := Gen.iso19111.model.Crs.Geographic t'3
  | "ProjectedCRS" =>
    let t'5 ← (Gen.iso19111.json.read_projected_crs (α := α)) object db
    t'1 := Gen.iso19111.model.Crs.Projected t'5
  | "VerticalCRS" =>
    let t'7 ← (Gen.iso19111.json.read_vertical_crs (α := α)) object db
    t'1 := Gen.iso19111.model.Crs.Vertical t'7
  | "EngineeringCRS" =>
    let t'9 ← (Gen.iso19111.json.read_engineering_crs (α := α)) object db
    t'1 := Gen.iso19111.model.Crs.Engineering t'9
  | "ParametricCRS" =>
    let t'11 ← (Gen.iso19111.json.read_parametric_crs (α := α)) object db
    t'1 := Gen.iso19111.model.Crs.Parametric t'11
  | "TemporalCRS" =>
    let t'13 ← (Gen.iso19111.json.read_temporal_crs (α := α)) object db
    t'1 := Gen.iso19111.model.Crs.Temporal t'13
  | "DerivedProjectedCRS" =>
    let t'15 ← (Gen.iso19111.json.read_derived_projected (α := α)) object db
    t'1 := Gen.iso19111.model.Crs.DerivedProjected t'15
  | "DerivedGeodeticCRS" | "DerivedGeographicCRS" | "DerivedVerticalCRS" | "DerivedEngineeringCRS" | "DerivedParametricCRS" | "DerivedTemporalCRS" =>
    let t'17 ← (Gen.iso19111.json.read_derived (α := α)) object db
    t'1 := Gen.iso19111.model.Crs.Derived t'17
  | _ =>
    return none
  let crs := t'1
  return some crs

partial def Gen.iso19111.json.read_derived {α : Type} [Num α] (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.niche.DerivedCRS α)) := do
  let t'1 ← (Gen.iso19111.json.read_name_id (α := α)) object db
  let t'2 ← (Gen.iso19111.json.child_object (α := α)) object "base_crs"
  let t'3 ← (Gen.iso19111.json.read_crs_object (α := α)) t'2 db
  let t'4 ← (Gen.iso19111.json.child_object (α := α)) object "conversion"
  let t'5 ← (Gen.iso19111.json.read_user_conversion (α := α)) t'4 db
  let t'6 ← (Gen.iso19111.json.read_cs_object (α := α)) object
  return ({ identified := t'1, base := t'3, conversion := t'5, coordinate_system := t'6 } : (Gen.iso19111.niche.DerivedCRS α))

partial def Gen.iso19111.json.read_derived_projected {α : Type} [Num α] (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.DerivedProjectedCRS α)) := do
  let mut t'1 : (Gen.iso19111.model.ProjectedCRS α) := default
  let t'2 ← (Gen.iso19111.json.child_object (α := α)) object "base_crs"
  let t'3 ← (Gen.iso19111.json.read_crs_object (α := α)) t'2 db
  match t'3 with
  | Gen.iso19111.model.Crs.Projected crs =>
    t'1 := crs
  | _ =>
    throw ((Gen.iso19111.json.invalid (α := α)) "PROJJSON derived projected CRS base is not projected")
  let base := t'1
  let t'4 ← (Gen.iso19111.json.read_name_id (α := α)) object db
  let t'5 ← (Gen.iso19111.json.child_object (α := α)) object "conversion"
  let t'6 ← (Gen.iso19111.json.read_user_conversion (α := α)) t'5 db
  let t'7 ← (Gen.iso19111.json.read_cs_object (α := α)) object
  return ({ identified := t'4, base := base, conversion := t'6, coordinate_system := t'7 } : (Gen.iso19111.model.DerivedProjectedCRS α))

partial def Gen.iso19111.json.read_projected_crs {α : Type} [Num α] (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.ProjectedCRS α)) := do
  let mut t'1 : (Gen.iso19111.model.GeodeticCRS α) := default
  let t'2 ← (Gen.iso19111.json.child_object (α := α)) object "base_crs"
  let t'3 ← (Gen.iso19111.json.read_crs_object (α := α)) t'2 db
  match t'3 with
  | Gen.iso19111.model.Crs.Geographic crs =>
    t'1 := Gen.iso19111.model.GeodeticCRS.Geographic crs
  | Gen.iso19111.model.Crs.Geodetic crs =>
    t'1 := crs
  | _ =>
    throw ((Gen.iso19111.json.invalid (α := α)) "PROJJSON projected CRS base is not geodetic")
  let base := t'1
  let mut t'4 : (Gen.iso19111.model.CartesianCS α) := default
  let t'5 ← (Gen.iso19111.json.read_cs_object (α := α)) object
  match t'5 with
  | Gen.iso19111.model.CoordinateSystem.Cartesian system =>
    t'4 := system
  | _ =>
    throw ((Gen.iso19111.json.invalid (α := α)) "PROJJSON projected CRS coordinate system is not cartesian")
  let coordinate_system := t'4
  let t'6 ← (Gen.iso19111.json.read_name_id (α := α)) object db
  let t'7 ← (Gen.iso19111.json.child_object (α := α)) object "conversion"
  let t'8 ← (Gen.iso19111.json.read_user_conversion (α := α)) t'7 db
  return ({ identified := t'6, base := base, conversion := t'8, coordinate_system := coordinate_system, implicit_cs := false } : (Gen.iso19111.model.ProjectedCRS α))

partial def Gen.iso19111.json.read_user_conversion {α : Type} [Num α] (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) := do
  let t'1 ← (Gen.iso19111.json.child_object (α := α)) object "method"
  let method := t'1
  let t'2 ← (Gen.iso19111.json.id_parts (α := α)) method db
  let (code_space, code) := t'2
  let mut parameters : (Array (Gen.iso19111.model.Parameter α)) := #[]
  match (Gen.crs_text.Object.get (α := α) object "parameters").bind (Gen.crs_text.Value.as_array (α := α)) with
  | some items =>
    for item in items do
      let some item'3 := Gen.crs_text.Value.as_object (α := α) item
        | throw ((Gen.iso19111.json.invalid (α := α)) "PROJJSON parameter is not an object")
      let t'5 ← (Gen.iso19111.json.read_parameter (α := α)) item'3 db
      parameters := parameters.push t'5
  | _ =>
    pure ()
  let (t'6, t'7) := Gen.iso19111.json.take_json_interpolation (α := α) parameters db
  parameters := t'7
  let interpolation := t'6
  let t'8 ← (Gen.iso19111.json.read_name_id (α := α)) object db
  let t'9 ← (Gen.iso19111.json.required_str (α := α)) method "name"
  return ({ source_epoch := none, target_epoch := none, identified := t'8, method := (Gen.iso19111.model.OperationMethod.named_code (α := α)) t'9 code_space code, parameters := parameters, source := none, target := none, version := none, inverted := false, interpolation := interpolation } : (Gen.iso19111.model.Conversion α))

partial def Gen.iso19111.json.read_user_object {α : Type} [Num α] (text : String) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) (rules : Gen.iso19111.json.InitRules) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.json.UserObject α)) := do
  let text'1 := Rs.trim text
  if (Rs.startsWith text'1 (Rs.pChar '{')) = true then
    let t'2 ← (Gen.iso19111.json.require_database (α := α)) db
    return (← (Gen.iso19111.json.import_json_object (α := α)) text'1 t'2)
  let t'3 ← (Gen.iso19111.json.crs_from_ogc_auto (α := α)) text'1
  match t'3 with
  | some crs =>
    return Gen.iso19111.json.UserObject.Crs crs
  | _ =>
    pure ()
  if ((Gen.iso19111.json.opens_as_wkt (α := α)) text'1) = true then
    return (← (Gen.iso19111.json.wkt_user_object (α := α)) text'1 db)
  if ((((Gen.iso19111.json.is_proj_string_text (α := α)) text'1) = true) ∧ ((Rs.contains text'1 (Rs.pStr "init=")) = true)) ∧ (¬ (((Gen.iso19111.json.has_proj_step (α := α)) text'1) = true)) then
    return (← Except.map Gen.iso19111.json.UserObject.Crs ((Gen.iso19111.json.crs_from_init_text (α := α)) text'1 db rules))
  let bare := (Rs.stripPrefix text'1 (Rs.pChar '+')).getD text'1
  if (((Rs.startsWith bare (Rs.pStr "proj=")) = true) ∨ ((Rs.contains text'1 (Rs.pStr " +proj=")) = true)) ∨ ((Rs.contains text'1 (Rs.pStr " proj=")) = true) then
    return (← Except.map Gen.iso19111.json.UserObject.Crs (match db with | some db'4 => (Gen.iso19111.projstring.create_crs_from_proj_string_with_database (α := α)) text'1 db'4 | none => (Gen.iso19111.projstring.create_crs_from_proj_string (α := α)) text'1))
  match db with
  | some db'5 =>
    if ((Gen.iso19111.json.is_ogc_crs_url (α := α)) text'1) = true then
      return (← Except.map Gen.iso19111.json.UserObject.Crs ((Gen.iso19111.json.import_ogc_crs_url (α := α)) text'1 db'5))
    let t'7 ← (Gen.iso19111.json.crs_from_authority_code (α := α)) text'1 db'5
    match t'7 with
    | some crs =>
      return Gen.iso19111.json.UserObject.Crs crs
    | _ =>
      pure ()
    let t'8 ← (Gen.iso19111.json.object_from_urn (α := α)) text'1 db'5
    match t'8 with
    | some object =>
      return object
    | _ =>
      pure ()
    let t'9 ← (Gen.iso19111.json.crs_from_urn (α := α)) text'1 db'5
    match t'9 with
    | some crs =>
      return Gen.iso19111.json.UserObject.Crs crs
    | _ =>
      pure ()
    if ¬ ((Rs.contains text'1 (Rs.pChar '[')) = true) then
      let t'10 ← (Gen.iso19111.json.object_from_name (α := α)) text'1 db'5
      match t'10 with
      | some object =>
        return object
      | _ =>
        pure ()
      throw (Gen.iso19111.model.FactoryError.Format (Gen.iso19111.json.UNRECOGNIZED_USER_INPUT (α := α) : String))
  | _ =>
    pure ()
  (Gen.iso19111.json.wkt_user_object (α := α)) text'1 db

partial def Gen.iso19111.json.take_json_interpolation {α : Type} [Num α] (parameters : (Array (Gen.iso19111.model.Parameter α))) (db : (Gen.iso19111.factory.DatabaseContext α)) : ((Option (Gen.iso19111.model.Crs α)) × (Array (Gen.iso19111.model.Parameter α))) := Id.run do
  let mut parameters := parameters
  let some t'1 := (parameters.findIdx? (fun (parameter : (Gen.iso19111.model.Parameter α)) => (let named := match Gen.iso19111.model.Parameter.name' (α := α) parameter with | "EPSG code for Interpolation CRS" | "EPSG code for Horizontal CRS" => true | _ => false; let coded := (decide ((Gen.iso19111.model.Parameter.code_space' (α := α) parameter) = "EPSG")) && (match Gen.iso19111.model.Parameter.code' (α := α) parameter with | "1048" | "1037" => true | _ => false); named || coded))).map Int.ofNat
    | return (none, parameters)
  let index := t'1
  let Gen.iso19111.model.ParameterValue.Integer code := Gen.iso19111.model.Parameter.value' (α := α) (Rs.idx parameters index)
    | return (none, parameters)
  let some t'3 := (Gen.iso19111.factory.AuthorityFactory.create_geographic_crs (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db "EPSG") (toString code)).toOption
    | return (none, parameters)
  let crs := t'3
  let t'4 := index
  let t'5 := Rs.idx parameters t'4
  parameters := parameters.eraseIdxIfInBounds t'4.toNat
  return (some (Gen.iso19111.model.Crs.Geographic crs), parameters)

partial def Gen.iso19111.json.typed_object {α : Type} [Num α] (factory : (Gen.iso19111.factory.AuthorityFactory α)) (kind : String) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.json.UserObject α)) := do
  let mut t'1 : (Gen.iso19111.json.UserObject α) := default
  match kind with
  | "datum" =>
    let t'3 ← Gen.iso19111.factory.AuthorityFactory.create_datum (α := α) factory code
    match t'3 with
    | Gen.iso19111.model.Datum.Geodetic frame =>
      t'1 := Gen.iso19111.json.UserObject.GeodeticDatum frame
    | Gen.iso19111.model.Datum.Vertical frame =>
      t'1 := Gen.iso19111.json.UserObject.VerticalDatum frame
    | Gen.iso19111.model.Datum.Engineering datum =>
      t'1 := Gen.iso19111.json.UserObject.EngineeringDatum datum
  | "ensemble" =>
    let t'5 ← Gen.iso19111.factory.AuthorityFactory.create_datum_ensemble (α := α) factory code
    t'1 := Gen.iso19111.json.UserObject.Ensemble t'5
  | "meridian" =>
    let t'7 ← Gen.iso19111.factory.AuthorityFactory.create_prime_meridian (α := α) factory code
    t'1 := Gen.iso19111.json.UserObject.PrimeMeridian t'7
  | "ellipsoid" =>
    let t'9 ← Gen.iso19111.factory.AuthorityFactory.create_ellipsoid (α := α) factory code
    t'1 := Gen.iso19111.json.UserObject.Ellipsoid t'9
  | "coordinateMetadata" =>
    let t'11 ← Gen.iso19111.factory.AuthorityFactory.create_coordinate_metadata (α := α) factory code
    t'1 := Gen.iso19111.json.UserObject.CoordinateMetadata t'11
  | _ =>
    let t'13 ← Gen.iso19111.factory.AuthorityFactory.create_coordinate_operation (α := α) factory code Gen.iso19111.factory.AlternativeGridNames.Proj
    t'1 := Gen.iso19111.json.UserObject.Operation t'13
  return t'1

partial def Gen.iso19111.json.wkt_user_object {α : Type} [Num α] (text : String) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.json.UserObject α)) := do
  let mut parser := Gen.iso19111.wkt_import.WktParser.new (α := α)
  let (t'1, t'2) := Gen.iso19111.wkt_import.WktParser.set_strictness (α := α) parser Gen.iso19111.wkt.WktStrictness.Lenient
  parser := t'2
  match db with
  | some db'3 =>
    let (t'5, t'6) := Gen.iso19111.wkt_import.WktParser.attach_database (α := α) parser db'3
    parser := t'6
  | _ =>
    pure ()
  let (t'8, t'9) ← Gen.iso19111.wkt_import.WktParser.create_from_wkt (α := α) parser text
  parser := t'9
  (Gen.iso19111.json.wkt_object (α := α)) t'8

partial def Gen.iso19111.model.Crs.promote_to_3d {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Gen.iso19111.model.Crs α) :=
  (let t'1 := self; match t'1 with | Gen.iso19111.model.Crs.Geographic crs => Gen.iso19111.model.Crs.Geographic (Gen.iso19111.model.GeographicCRS.promote_to_3d_with_db (α := α) crs db) | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic crs) => Gen.iso19111.model.Crs.Geographic (Gen.iso19111.model.GeographicCRS.promote_to_3d_with_db (α := α) crs db) | Gen.iso19111.model.Crs.Projected crs => Gen.iso19111.model.Crs.Projected (Gen.iso19111.model.ProjectedCRS.promote_to_3d (α := α) crs db) | Gen.iso19111.model.Crs.DerivedProjected crs => Gen.iso19111.model.Crs.DerivedProjected (Gen.iso19111.model.DerivedProjectedCRS.promote_to_3d (α := α) crs db) | Gen.iso19111.model.Crs.Derived crs => (if ((Gen.iso19111.niche.DerivedCRS.kind (α := α) crs) = Gen.iso19111.niche.DerivedKind.Geographic) then ((Gen.iso19111.crs_ops.promote_derived_geographic (α := α)) crs db) else (match t'1 with | Gen.iso19111.model.Crs.Bound crs => (Gen.iso19111.crs_ops.promote_bound (α := α)) crs db | Gen.iso19111.model.Crs.Engineering crs => Gen.iso19111.model.Crs.Engineering (Gen.iso19111.model.EngineeringCRS.promote_to_3d (α := α) crs) | _ => self)) | _ => (match t'1 with | Gen.iso19111.model.Crs.Bound crs => (Gen.iso19111.crs_ops.promote_bound (α := α)) crs db | Gen.iso19111.model.Crs.Engineering crs => Gen.iso19111.model.Crs.Engineering (Gen.iso19111.model.EngineeringCRS.promote_to_3d (α := α) crs) | _ => self))

partial def Gen.iso19111.model.Crs.promote_to_3d_as {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) (name : String) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) (axis : (Gen.iso19111.model.Axis α)) : (Gen.iso19111.model.Crs α) := Id.run do
  let mut t'1 : (Gen.iso19111.model.Crs α) := default
  let t'2 := self
  match t'2 with
  | Gen.iso19111.model.Crs.Geographic crs | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic crs) =>
    t'1 := Gen.iso19111.model.Crs.Geographic (Gen.iso19111.model.GeographicCRS.promote_to_3d_with_axis (α := α) crs db (some axis))
  | Gen.iso19111.model.Crs.Projected crs =>
    if ((Int.ofNat (Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.ProjectedCRS.coordinate_system' (α := α) crs)).size) = (2 : Int)) then
      let mut projected := Gen.iso19111.model.ProjectedCRS.promote_to_3d (α := α) crs db
      projected := ({ projected with coordinate_system := ({ projected.coordinate_system with axes := Rs.setIdx projected.coordinate_system.axes (2 : Int) axis } : (Gen.iso19111.model.CartesianCS α)) } : (Gen.iso19111.model.ProjectedCRS α))
      t'1 := Gen.iso19111.model.Crs.Projected projected
    else
      match t'2 with
      | Gen.iso19111.model.Crs.Engineering crs =>
        if ((Int.ofNat (Gen.iso19111.model.CoordinateSystem.axes (α := α) (Gen.iso19111.model.EngineeringCRS.coordinate_system' (α := α) crs)).size) = (2 : Int)) then
          t'1 := Gen.iso19111.model.Crs.Engineering (Gen.iso19111.model.EngineeringCRS.promote_to_3d_with_axis (α := α) crs axis)
        else
          match t'2 with
          | Gen.iso19111.model.Crs.Bound crs =>
            let source := Gen.iso19111.model.Crs.promote_to_3d_as (α := α) crs.source name db axis
            if ((Gen.iso19111.crs_ops.operation_has_towgs84 (α := α)) crs.transformation) = true then
              return Gen.iso19111.model.Crs.Bound ((Gen.iso19111.model.BoundCRS.create (α := α)) source (Gen.iso19111.model.Crs.promote_to_3d (α := α) crs.target db) ((Gen.iso19111.crs_ops.promote_operation (α := α)) crs.transformation db))
            else
              return Gen.iso19111.model.Crs.Bound ((Gen.iso19111.model.BoundCRS.create (α := α)) source crs.target crs.transformation)
          | _ =>
            return self
      | _ =>
        match t'2 with
        | Gen.iso19111.model.Crs.Bound crs =>
          let source := Gen.iso19111.model.Crs.promote_to_3d_as (α := α) crs.source name db axis
          if ((Gen.iso19111.crs_ops.operation_has_towgs84 (α := α)) crs.transformation) = true then
            return Gen.iso19111.model.Crs.Bound ((Gen.iso19111.model.BoundCRS.create (α := α)) source (Gen.iso19111.model.Crs.promote_to_3d (α := α) crs.target db) ((Gen.iso19111.crs_ops.promote_operation (α := α)) crs.transformation db))
          else
            return Gen.iso19111.model.Crs.Bound ((Gen.iso19111.model.BoundCRS.create (α := α)) source crs.target crs.transformation)
        | _ =>
          return self
  | _ =>
    match t'2 with
    | Gen.iso19111.model.Crs.Engineering crs =>
      if ((Int.ofNat (Gen.iso19111.model.CoordinateSystem.axes (α := α) (Gen.iso19111.model.EngineeringCRS.coordinate_system' (α := α) crs)).size) = (2 : Int)) then
        t'1 := Gen.iso19111.model.Crs.Engineering (Gen.iso19111.model.EngineeringCRS.promote_to_3d_with_axis (α := α) crs axis)
      else
        match t'2 with
        | Gen.iso19111.model.Crs.Bound crs =>
          let source := Gen.iso19111.model.Crs.promote_to_3d_as (α := α) crs.source name db axis
          if ((Gen.iso19111.crs_ops.operation_has_towgs84 (α := α)) crs.transformation) = true then
            return Gen.iso19111.model.Crs.Bound ((Gen.iso19111.model.BoundCRS.create (α := α)) source (Gen.iso19111.model.Crs.promote_to_3d (α := α) crs.target db) ((Gen.iso19111.crs_ops.promote_operation (α := α)) crs.transformation db))
          else
            return Gen.iso19111.model.Crs.Bound ((Gen.iso19111.model.BoundCRS.create (α := α)) source crs.target crs.transformation)
        | _ =>
          return self
    | _ =>
      match t'2 with
      | Gen.iso19111.model.Crs.Bound crs =>
        let source := Gen.iso19111.model.Crs.promote_to_3d_as (α := α) crs.source name db axis
        if ((Gen.iso19111.crs_ops.operation_has_towgs84 (α := α)) crs.transformation) = true then
          return Gen.iso19111.model.Crs.Bound ((Gen.iso19111.model.BoundCRS.create (α := α)) source (Gen.iso19111.model.Crs.promote_to_3d (α := α) crs.target db) ((Gen.iso19111.crs_ops.promote_operation (α := α)) crs.transformation db))
        else
          return Gen.iso19111.model.Crs.Bound ((Gen.iso19111.model.BoundCRS.create (α := α)) source crs.target crs.transformation)
      | _ =>
        return self
  let mut promoted := t'1
  if (¬ (name.isEmpty = true)) ∧ ((Gen.iso19111.model.Crs.identifiers (α := α) promoted).isEmpty = true) then
    let t'15 := ({ (Gen.iso19111.model.Crs.identified_mut (α := α) promoted) with name := name } : (Gen.iso19111.model.Identified α))
    let t'17 := t'15
    match promoted with
    | Gen.iso19111.model.Crs.Geographic crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'17 } : (Gen.iso19111.model.GeographicCRS α))
      promoted := Gen.iso19111.model.Crs.Geographic crs
    | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic crs) =>
      let mut crs := crs
      crs := ({ crs with identified := t'17 } : (Gen.iso19111.model.GeographicCRS α))
      promoted := Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic crs)
    | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric crs) =>
      let mut crs := crs
      crs := ({ crs with identified := t'17 } : (Gen.iso19111.model.GeocentricCRS α))
      promoted := Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric crs)
    | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Spherical crs) =>
      let mut crs := crs
      crs := ({ crs with identified := t'17 } : (Gen.iso19111.model.SphericalGeodeticCRS α))
      promoted := Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Spherical crs)
    | Gen.iso19111.model.Crs.Projected crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'17 } : (Gen.iso19111.model.ProjectedCRS α))
      promoted := Gen.iso19111.model.Crs.Projected crs
    | Gen.iso19111.model.Crs.Vertical crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'17 } : (Gen.iso19111.model.VerticalCRS α))
      promoted := Gen.iso19111.model.Crs.Vertical crs
    | Gen.iso19111.model.Crs.Compound crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'17 } : (Gen.iso19111.model.CompoundCRS α))
      promoted := Gen.iso19111.model.Crs.Compound crs
    | Gen.iso19111.model.Crs.Bound crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'17 } : (Gen.iso19111.model.BoundCRS α))
      promoted := Gen.iso19111.model.Crs.Bound crs
    | Gen.iso19111.model.Crs.Engineering crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'17 } : (Gen.iso19111.model.EngineeringCRS α))
      promoted := Gen.iso19111.model.Crs.Engineering crs
    | Gen.iso19111.model.Crs.DerivedProjected crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'17 } : (Gen.iso19111.model.DerivedProjectedCRS α))
      promoted := Gen.iso19111.model.Crs.DerivedProjected crs
    | Gen.iso19111.model.Crs.Temporal crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'17 } : (Gen.iso19111.niche.TemporalCRS α))
      promoted := Gen.iso19111.model.Crs.Temporal crs
    | Gen.iso19111.model.Crs.Parametric crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'17 } : (Gen.iso19111.niche.ParametricCRS α))
      promoted := Gen.iso19111.model.Crs.Parametric crs
    | Gen.iso19111.model.Crs.Derived crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'17 } : (Gen.iso19111.niche.DerivedCRS α))
      promoted := Gen.iso19111.model.Crs.Derived crs
  return promoted

partial def Gen.iso19111.model.DerivedProjectedCRS.promote_to_3d {α : Type} [Num α] (self : (Gen.iso19111.model.DerivedProjectedCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Gen.iso19111.model.DerivedProjectedCRS α) := Id.run do
  let Gen.iso19111.model.CoordinateSystem.Cartesian cs := self.coordinate_system
    | return self
  if (Int.ofNat cs.axes.size) ≠ (2 : Int) then
    return self
  let unit := Gen.iso19111.model.Axis.unit' (α := α) (Rs.idx cs.axes (0 : Int))
  let mut coordinate_system := cs
  coordinate_system := ({ coordinate_system with axes := coordinate_system.axes.push ((Gen.iso19111.model.Axis.new (α := α)) "Ellipsoidal height" "h" "up" unit) } : (Gen.iso19111.model.CartesianCS α))
  return ({ identified := (Gen.iso19111.identify.promoted_properties (α := α)) self.identified, base := Gen.iso19111.model.ProjectedCRS.promote_to_3d (α := α) self.base db, conversion := self.conversion, coordinate_system := Gen.iso19111.model.CoordinateSystem.Cartesian coordinate_system } : (Gen.iso19111.model.DerivedProjectedCRS α))

partial def Gen.iso19111.model.GeographicCRS.demote_to_2d {α : Type} [Num α] (self : (Gen.iso19111.model.GeographicCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Gen.iso19111.model.GeographicCRS α) := Id.run do
  if (Int.ofNat self.coordinate_system.axes.size) ≠ (3 : Int) then
    return self
  match db with
  | some db'1 =>
    if (Int.ofNat (Gen.iso19111.model.GeographicCRS.identifiers (α := α) self).size) = (1 : Int) then
      let identifier := Rs.idx (Gen.iso19111.model.GeographicCRS.identifiers (α := α) self) (0 : Int)
      match Gen.iso19111.factory.AuthorityFactory.create_geographic_2d_crs_from_name (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db'1 (Gen.iso19111.model.Identifier.code_space' (α := α) identifier)) (Gen.iso19111.model.GeographicCRS.name (α := α) self) with
      | .ok (some found) =>
        if (Gen.iso19111.model.GeographicCRS.is_2d_part_of_3d (α := α) found self) = true then
          return found
      | _ =>
        pure ()
  | _ =>
    pure ()
  let mut crs := self
  crs := ({ crs with coordinate_system := ({ crs.coordinate_system with axes := Rs.slice crs.coordinate_system.axes 0 (2 : Int) } : (Gen.iso19111.model.EllipsoidalCS α)) } : (Gen.iso19111.model.GeographicCRS α))
  crs := ({ crs with identified := ({ crs.identified with identifiers := #[] } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.GeographicCRS α))
  return crs

partial def Gen.iso19111.model.GeographicCRS.promote_to_3d_with_axis {α : Type} [Num α] (self : (Gen.iso19111.model.GeographicCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) (axis : (Option (Gen.iso19111.model.Axis α))) : (Gen.iso19111.model.GeographicCRS α) := Id.run do
  let some axis'1 := axis
    | return Gen.iso19111.model.GeographicCRS.promote_to_3d_with_db (α := α) self db
  if (Int.ofNat self.coordinate_system.axes.size) ≠ (2 : Int) then
    return self
  match db with
  | some db'3 =>
    if (Int.ofNat (Gen.iso19111.model.GeographicCRS.identifiers (α := α) self).size) = (1 : Int) then
      let identifier := Rs.idx (Gen.iso19111.model.GeographicCRS.identifiers (α := α) self) (0 : Int)
      match Gen.iso19111.factory.AuthorityFactory.create_geographic_3d_crs_from_name (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db'3 (Gen.iso19111.model.Identifier.code_space' (α := α) identifier)) (Gen.iso19111.model.GeographicCRS.name (α := α) self) with
      | .ok (some found) =>
        let height_matches := (Option.map (fun (height : (Gen.iso19111.model.Axis α)) => ((Rs.eqIgnoreCase (Gen.iso19111.model.Axis.direction' (α := α) height) (Gen.iso19111.model.Axis.direction' (α := α) axis'1)) && (decide ((Gen.iso19111.model.UnitOfMeasure.kind' (α := α) (Gen.iso19111.model.Axis.unit' (α := α) height)) = (Gen.iso19111.model.UnitOfMeasure.kind' (α := α) (Gen.iso19111.model.Axis.unit' (α := α) axis'1))))) && (decide ((Num.abs ((Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) height)) - (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) axis'1)))) ≤ (1.0e-10 : α)))) (Rs.getO (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) found)) (2 : Int))).getD false
        if (height_matches = true) ∧ ((Gen.iso19111.model.GeographicCRS.is_2d_part_of_3d (α := α) self found) = true) then
          return found
      | _ =>
        pure ()
  | _ =>
    pure ()
  let mut crs := Gen.iso19111.model.GeographicCRS.promote_to_3d (α := α) self
  let t'7 := (2 : Int)
  if 0 ≤ t'7 ∧ t'7 < Int.ofNat crs.coordinate_system.axes.size then
    let t'10 := t'7
    crs := ({ crs with coordinate_system := ({ crs.coordinate_system with axes := Rs.setIdx crs.coordinate_system.axes t'10 axis'1 } : (Gen.iso19111.model.EllipsoidalCS α)) } : (Gen.iso19111.model.GeographicCRS α))
  crs := ({ crs with identified := (Gen.iso19111.identify.promoted_properties (α := α)) self.identified } : (Gen.iso19111.model.GeographicCRS α))
  return crs

partial def Gen.iso19111.model.GeographicCRS.promote_to_3d_with_db {α : Type} [Num α] (self : (Gen.iso19111.model.GeographicCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Gen.iso19111.model.GeographicCRS α) := Id.run do
  if (Int.ofNat self.coordinate_system.axes.size) ≠ (2 : Int) then
    return self
  match db with
  | some db'1 =>
    if (Int.ofNat (Gen.iso19111.model.GeographicCRS.identifiers (α := α) self).size) = (1 : Int) then
      let identifier := Rs.idx (Gen.iso19111.model.GeographicCRS.identifiers (α := α) self) (0 : Int)
      match Gen.iso19111.factory.AuthorityFactory.create_geographic_3d_crs_from_name (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db'1 (Gen.iso19111.model.Identifier.code_space' (α := α) identifier)) (Gen.iso19111.model.GeographicCRS.name (α := α) self) with
      | .ok (some found) =>
        let height_matches := (Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => ((decide ((Gen.iso19111.model.Axis.direction' (α := α) axis) = "up")) && (decide ((Gen.iso19111.model.UnitOfMeasure.kind' (α := α) (Gen.iso19111.model.Axis.unit' (α := α) axis)) = Gen.iso19111.model.UnitKind.Linear))) && (decide ((Num.abs ((Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) axis)) - (1.0 : α))) ≤ (1.0e-10 : α)))) (Rs.getO (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) found)) (2 : Int))).getD false
        if (height_matches = true) ∧ ((Gen.iso19111.model.GeographicCRS.is_2d_part_of_3d (α := α) self found) = true) then
          return found
      | _ =>
        pure ()
  | _ =>
    pure ()
  let mut crs := Gen.iso19111.model.GeographicCRS.promote_to_3d (α := α) self
  crs := ({ crs with identified := (Gen.iso19111.identify.promoted_properties (α := α)) self.identified } : (Gen.iso19111.model.GeographicCRS α))
  return crs

partial def Gen.iso19111.model.ProjectedCRS.promote_to_3d {α : Type} [Num α] (self : (Gen.iso19111.model.ProjectedCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Gen.iso19111.model.ProjectedCRS α) :=
  (let base := match self.base with | Gen.iso19111.model.GeodeticCRS.Geographic crs => Gen.iso19111.model.GeodeticCRS.Geographic (Gen.iso19111.model.GeographicCRS.promote_to_3d_with_db (α := α) crs db) | other => other; Gen.iso19111.model.ProjectedCRS.promote_with_base (α := α) self base)

partial def Gen.iso19111.projstring.create_crs_from_proj_string {α : Type} [Num α] (definition : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) :=
  (Gen.iso19111.projstring.crs_from_proj_string (α := α)) definition none

partial def Gen.iso19111.projstring.create_crs_from_proj_string_with_database {α : Type} [Num α] (definition : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) :=
  (Gen.iso19111.projstring.crs_from_proj_string (α := α)) definition (some db)

partial def Gen.iso19111.projstring.crs_from_proj_string {α : Type} [Num α] (definition : String) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  let tokens := (Gen.iso19111.projstring.proj_tokens (α := α)) definition
  let t'1 ← (Gen.iso19111.bound_import.vertical_from_units (α := α)) tokens
  match t'1 with
  | some vertical =>
    return vertical
  | _ =>
    pure ()
  match (Gen.iso19111.projstring.proj_string_refusal (α := α)) definition with
  | some (_, refusal) =>
    throw (Gen.iso19111.model.FactoryError.Invalid refusal)
  | _ =>
    pure ()
  let tokens'2 := (Gen.iso19111.projstring.keys_read_by_proj (α := α)) definition tokens
  if ((Rs.words definition).any (fun (word : String) => (let word'3 := (Rs.stripPrefix word (Rs.pChar '+')).getD word; decide (word'3 = "proj=pipeline")))) = true then
    let t'4 ← (Gen.iso19111.projstring.krovak_from_pipeline (α := α)) tokens'2
    match t'4 with
    | some crs =>
      return (← (Gen.iso19111.bound_import.bind_if_needed (α := α)) tokens'2 crs db)
    | none =>
      return (← (Gen.iso19111.projstring.pipeline_crs (α := α)) definition)
  let proj := (Gen.iso19111.projstring.token (α := α)) tokens'2 "proj"
  let mut t'5 : (Gen.iso19111.model.Crs α) := default
  if (match proj with | "longlat" | "lonlat" | "latlong" | "latlon" => true | _ => false) = true then
    let t'6 ← (Gen.iso19111.projstring.geographic_from_proj_string (α := α)) tokens'2
    t'5 := t'6
  else
    if (match proj with | "geocent" | "cart" => true | _ => false) = true then
      let t'7 ← (Gen.iso19111.proj_crs.geocentric_from_proj_string (α := α)) tokens'2
      t'5 := t'7
    else
      if proj = "pipeline" then
        let t'8 ← (Gen.iso19111.projstring.krovak_from_pipeline (α := α)) tokens'2
        match t'8 with
        | some crs =>
          t'5 := crs
        | none =>
          let t'9 ← (Gen.iso19111.projstring.projected_from_proj_string (α := α)) tokens'2
          t'5 := t'9
      else
        let t'10 ← (Gen.iso19111.projstring.projected_from_proj_string (α := α)) tokens'2
        t'5 := t'10
  let mut crs := t'5
  if ((Gen.iso19111.projstring.keeps_proj_string (α := α)) crs proj tokens'2) = true then
    let t'12 := Gen.iso19111.projstring.attach_proj_extension (α := α) crs proj tokens'2
    crs := t'12
  (Gen.iso19111.bound_import.bind_if_needed (α := α)) tokens'2 crs db

partial def Gen.iso19111.projstring.proj_string_refusal {α : Type} [Num α] (definition : String) : (Option (Int × String)) := do
  let tokens := (Gen.iso19111.projstring.proj_tokens (α := α)) definition
  let is_crs := tokens.any (fun ((key, value) : (String × String)) => (decide (key = "type")) && (decide (value = "crs")))
  let t'1 ← Rs.errOf ((Gen.log_channel.muted (α := α)) (fun (_ : Unit) => (Gen.engine.Operation.create_keeping_unknown (α := α)) definition) : (Except Gen.engine.CreateError (Gen.engine.Operation α)))
  let error := t'1
  if (is_crs = true) ∧ ((Gen.engine.CreateError.is_missing_file (α := α) error) = true) then
    return (← none)
  let name := if (tokens.any (fun ((key, _) : (String × String)) => decide (key = "step"))) = true then "pipeline" else ((Gen.iso19111.projstring.token (α := α)) tokens "proj")
  let t'2 := error
  match t'2 with
  | Gen.engine.CreateError.Syntax text =>
    return (← some ((Gen.errno.PROJ_ERR_INVALID_OP_WRONG_SYNTAX (α := α) : Int), text))
  | Gen.engine.CreateError.UnknownProj _ =>
    if (name ≠ "pipeline") then
      let code := (Gen.errno.PROJ_ERR_INVALID_OP_ILLEGAL_ARG_VALUE (α := α) : Int)
      let label : String := ((Gen.errno.error_string (α := α)) code).getD default
      return (← some (code, "Error " ++ (toString code) ++ " (" ++ label ++ "): Unknown projection"))
    else
      match t'2 with
      | Gen.engine.CreateError.NoShape =>
        let code := (Gen.errno.PROJ_ERR_INVALID_OP_ILLEGAL_ARG_VALUE (α := α) : Int)
        return (← some (code, (Gen.iso19111.projstring.with_code (α := α)) code "pj_init_ctx" ((Gen.engine.CreateError.fmt (α := α) error "").toOption.getD "")))
      | _ =>
        pure ()
  | _ =>
    match t'2 with
    | Gen.engine.CreateError.NoShape =>
      let code := (Gen.errno.PROJ_ERR_INVALID_OP_ILLEGAL_ARG_VALUE (α := α) : Int)
      return (← some (code, (Gen.iso19111.projstring.with_code (α := α)) code "pj_init_ctx" ((Gen.engine.CreateError.fmt (α := α) error "").toOption.getD "")))
    | _ =>
      pure ()
  let (code, detail) := match ((Gen.iso19111.projstring.frame_reason (α := α)) error tokens, error) with | (some reason, _) => ((Gen.errno.PROJ_ERR_INVALID_OP_ILLEGAL_ARG_VALUE (α := α) : Int), reason) | (none, Gen.engine.CreateError.Rejected code text) => (code, text) | (none, Gen.engine.CreateError.MissingArgument _) => ((Gen.errno.PROJ_ERR_INVALID_OP_MISSING_ARG (α := α) : Int), (Gen.engine.CreateError.fmt (α := α) error "").toOption.getD "") | (none, Gen.engine.CreateError.NoInverse _) => ((Gen.errno.PROJ_ERR_OTHER_NO_INVERSE_OP (α := α) : Int), (Gen.engine.CreateError.fmt (α := α) error "").toOption.getD "") | (none, Gen.engine.CreateError.Unsupported "grid") => ((Gen.errno.PROJ_ERR_INVALID_OP_FILE_NOT_FOUND_OR_INVALID (α := α) : Int), (Gen.engine.CreateError.fmt (α := α) error "").toOption.getD "") | (none, _) => ((Gen.errno.PROJ_ERR_INVALID_OP_ILLEGAL_ARG_VALUE (α := α) : Int), (Gen.engine.CreateError.fmt (α := α) error "").toOption.getD "")
  some (code, (Gen.iso19111.projstring.with_code (α := α)) code name detail)

partial def Gen.iso19111.wkt_import.WktParser.base_projected_cs {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Option (Gen.iso19111.model.CoordinateSystem α)) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let some conversion_node := Gen.iso19111.wkt_import.WktNode.child (α := α) node #["CONVERSION"]
    | return (none, self)
  if (¬ (((Gen.iso19111.wkt_import.ci_eq (α := α)) node.value "BASEPROJCRS") = true)) ∨ ((Gen.iso19111.wkt_import.WktNode.child (α := α) node #["CS"]).isSome = true) then
    return (none, self)
  match self.db with
  | some db =>
    match Gen.iso19111.wkt_import.WktNode.child (α := α) node #["ID"] with
    | some id' =>
      let t'4 := Gen.iso19111.wkt_import.WktParser.build_id (α := α) self id' node
      match t'4 with
      | .ok (t'2, t'3) =>
        self := t'3
      | .error _ => pure ()
      match Except.map (fun x => x.1) t'4 with
      | .ok identifier =>
        let factory := (Gen.iso19111.factory.AuthorityFactory.create (α := α)) db (Gen.iso19111.model.Identifier.code_space' (α := α) identifier)
        match Gen.iso19111.factory.AuthorityFactory.create_projected_crs (α := α) factory (Gen.iso19111.model.Identifier.code' (α := α) identifier) with
        | .ok projected =>
          return (some (Gen.iso19111.model.CoordinateSystem.Cartesian projected.coordinate_system), self)
        | _ =>
          pure ()
      | _ =>
        pure ()
    | _ =>
      pure ()
    let name : String := (Option.map (Gen.iso19111.wkt_import.strip_quotes (α := α)) (Rs.getO node.children 0)).getD default
    let t'5 ← Gen.iso19111.factory.AuthorityFactory.create_objects_from_name (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db "") name #[Gen.iso19111.factory.ObjectType.ProjectedCrs] Gen.iso19111.factory.NameMatch.Exact (2 : Int)
    let found := t'5
    let t'6 := found
    let part__7 := t'6
    if ((part__7.size = 1) ∧ ((match Rs.idx part__7 0 with | Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.Projected projected) => true | _ => false) = true)) then
      let (projected) := (match Rs.idx part__7 0 with | Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.Projected projected) => (projected) | _ => default : (Gen.iso19111.model.ProjectedCRS α))
      return (some (Gen.iso19111.model.CoordinateSystem.Cartesian projected.coordinate_system), self)
    else
      match t'6 with
      | _ =>
        pure ()
  | _ =>
    pure ()
  let (t'10, t'11) ← Gen.iso19111.wkt_import.WktParser.build_conversion (α := α) self conversion_node (Gen.iso19111.model.UnitOfMeasure.metre (α := α)) (Gen.iso19111.model.UnitOfMeasure.degree (α := α))
  self := t'11
  let conversion := t'10
  let mut linear : (Option (Gen.iso19111.model.UnitOfMeasure α)) := none
  for parameter in conversion.parameters do
    let Gen.iso19111.model.ParameterValue.Measure measure := parameter.value
      | continue
    if measure.unit.kind ≠ Gen.iso19111.model.UnitKind.Linear then
      continue
    let t'13 := linear
    match t'13 with
    | none =>
      linear := some measure.unit
    | some unit =>
      if (¬ ((Gen.iso19111.model.UnitOfMeasure.same_name (α := α) unit measure.unit) = true)) then
        return (none, self)
      else
        match t'13 with
        | some _ =>
          pure ()
        | _ =>
          throw default
    | _ =>
      match t'13 with
      | some _ =>
        pure ()
      | _ =>
        throw default
  return (Option.map (fun (unit : (Gen.iso19111.model.UnitOfMeasure α)) => Gen.iso19111.model.CoordinateSystem.Cartesian ((Gen.iso19111.wkt_import.easting_northing (α := α)) unit)) linear, self)

partial def Gen.iso19111.wkt_import.WktParser.build_bound {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let (t'1, t'2) ← Gen.iso19111.wkt_import.WktParser.wrapped_crs (α := α) self node "SOURCECRS"
  self := t'2
  let source := t'1
  let (t'3, t'4) ← Gen.iso19111.wkt_import.WktParser.wrapped_crs (α := α) self node "TARGETCRS"
  self := t'4
  let target := t'3
  let t'5 ← Rs.okOr (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["ABRIDGEDTRANSFORMATION", "COORDINATEOPERATION"]) ((Gen.iso19111.wkt_import.invalid (α := α)) "missing ABRIDGEDTRANSFORMATION")
  let operation := t'5
  let (t'6, t'7) ← Gen.iso19111.wkt_import.WktParser.build_transformation (α := α) self operation
  self := t'7
  let mut transformation := t'6
  if transformation.source.isNone = true then
    transformation := ({ transformation with source := some ((Gen.iso19111.bound_import.transformation_source_of (α := α)) source) } : (Gen.iso19111.model.Transformation α))
  if transformation.target.isNone = true then
    transformation := ({ transformation with target := some target } : (Gen.iso19111.model.Transformation α))
  if (((match source with | Gen.iso19111.model.Crs.Vertical _ => true | _ => false) = true) ∧ (((Gen.iso19111.factory.geographic_of (α := α)) target).isSome = true)) ∧ (((Gen.iso19111.bound.is_gravity_related_height (α := α)) transformation) = true) then
    match (Gen.iso19111.bound.geoid_file_parameter (α := α)) transformation with
    | some file =>
      let name := Gen.iso19111.model.Transformation.name (α := α) transformation
      transformation := (Gen.iso19111.model.Transformation.create_gravity_related_height_to_geographic_3d (α := α)) (Gen.iso19111.buildop.OpProps.name' (α := α) (Gen.iso19111.buildop.OpProps.new (α := α)) name) source target file none
    | _ =>
      pure ()
  let mut bound := (Gen.iso19111.model.BoundCRS.create (α := α)) source target (Gen.iso19111.model.CoordinateOperation.Transformation transformation)
  let t'10 := Gen.iso19111.wkt_import.WktParser.build_properties_without_name (α := α) self node
  match t'10 with
  | .ok (t'8, t'9) =>
    self := t'9
  | .error _ => pure ()
  match Except.map (fun x => x.1) t'10 with
  | .ok props =>
    let identified := Gen.iso19111.wkt_import.Props.identified (α := α) props
    let t'12 := ({ (Gen.iso19111.model.BoundCRS.identified_mut (α := α) bound) with identifiers := identified.identifiers } : (Gen.iso19111.model.Identified α))
    let t'14 := t'12
    bound := ({ bound with identified := t'14 } : (Gen.iso19111.model.BoundCRS α))
    let t'16 := ({ (Gen.iso19111.model.BoundCRS.identified_mut (α := α) bound) with domains := identified.domains } : (Gen.iso19111.model.Identified α))
    let t'18 := t'16
    bound := ({ bound with identified := t'18 } : (Gen.iso19111.model.BoundCRS α))
    let t'20 := ({ (Gen.iso19111.model.BoundCRS.identified_mut (α := α) bound) with remarks := identified.remarks } : (Gen.iso19111.model.Identified α))
    let t'22 := t'20
    bound := ({ bound with identified := t'22 } : (Gen.iso19111.model.BoundCRS α))
  | _ =>
    pure ()
  return (Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Bound bound), self)

partial def Gen.iso19111.wkt_import.WktParser.build_compound {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let (t'1, t'2) ← Gen.iso19111.wkt_import.WktParser.build_properties (α := α) self node
  self := t'2
  let props := t'1
  let t'3 := self.compound_geographic_name
  self := ({ self with compound_geographic_name := none } : (Gen.iso19111.wkt_import.WktParser α))
  let saved_name := t'3
  let t'4 := self.compound_geographic
  self := ({ self with compound_geographic := none } : (Gen.iso19111.wkt_import.WktParser α))
  let saved_geographic := t'4
  let mut components : (Array (Gen.iso19111.model.Crs α)) := #[]
  for child in node.children do
    if ((Gen.iso19111.wkt_import.is_crs_keyword (α := α)) child.value) = true then
      let (t'5, t'6) ← Gen.iso19111.wkt_import.WktParser.build_object (α := α) self child
      self := t'6
      let object := t'5
      let some crs := Gen.iso19111.wkt_import.WktObject.crs (α := α) object
        | self := ({ self with compound_geographic_name := saved_name } : (Gen.iso19111.wkt_import.WktParser α))
          self := ({ self with compound_geographic := saved_geographic } : (Gen.iso19111.wkt_import.WktParser α))
          throw ((Gen.iso19111.wkt_import.invalid (α := α)) "compound component is not a CRS")
      if components.isEmpty = true then
        match (Gen.iso19111.wkt_import.horizontal_geographic (α := α)) crs with
        | some geographic =>
          self := ({ self with compound_geographic_name := some (Gen.iso19111.model.GeographicCRS.name (α := α) geographic) } : (Gen.iso19111.wkt_import.WktParser α))
          self := ({ self with compound_geographic := some geographic } : (Gen.iso19111.wkt_import.WktParser α))
        | _ =>
          pure ()
      components := components.push crs
  self := ({ self with compound_geographic_name := saved_name } : (Gen.iso19111.wkt_import.WktParser α))
  self := ({ self with compound_geographic := saved_geographic } : (Gen.iso19111.wkt_import.WktParser α))
  if (Int.ofNat components.size) < (2 : Int) then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) "compound CRS should have at least 2 components")
  if ((Gen.iso19111.wkt_import.ci_eq (α := α)) node.value "COMPD_CS") = true then
    let t'7 ← (Gen.iso19111.wkt_import.lax_compd_cs (α := α)) props.name components self.db
    match t'7 with
    | some promoted =>
      return (Gen.iso19111.wkt_import.WktObject.Crs promoted, self)
    | _ =>
      pure ()
  let horizontal := Int.ofNat (components.filter (fun (crs : (Gen.iso19111.model.Crs α)) => Gen.iso19111.model.Crs.is_horizontal (α := α) crs)).size
  let mut t'8 : (Gen.iso19111.model.CompoundCRS α) := default
  if horizontal > (1 : Int) then
    t'8 := ({ identified := Gen.iso19111.wkt_import.Props.identified (α := α) props, components := components } : (Gen.iso19111.model.CompoundCRS α))
  else
    let t'9 ← (Gen.iso19111.model.CompoundCRS.create (α := α)) props.name components
    let mut compound := t'9
    compound := ({ compound with identified := Gen.iso19111.wkt_import.Props.identified (α := α) props } : (Gen.iso19111.model.CompoundCRS α))
    t'8 := compound
  let compound := t'8
  return (Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Compound compound), self)

partial def Gen.iso19111.wkt_import.WktParser.build_concatenated {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.ConcatenatedOperation α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let (t'1, t'2) ← Gen.iso19111.wkt_import.WktParser.build_properties (α := α) self node
  self := t'2
  let props := t'1
  let mut steps : (Array (Gen.iso19111.model.ConcatenatedStep α)) := #[]
  for child in node.children do
    if ((Gen.iso19111.wkt_import.ci_eq (α := α)) child.value "STEP") = true then
      let t'5 ← Rs.okOr (child.children.find? (fun (node'4 : Gen.iso19111.wkt_import.WktNode) => (((Gen.iso19111.wkt_import.ci_eq (α := α)) node'4.value "COORDINATEOPERATION") || ((Gen.iso19111.wkt_import.ci_eq (α := α)) node'4.value "CONVERSION")) || ((Gen.iso19111.wkt_import.ci_eq (α := α)) node'4.value "CONCATENATEDOPERATION"))) ((Gen.iso19111.wkt_import.invalid (α := α)) "STEP has no operation")
      let inner := t'5
      let mut t'6 : (Gen.iso19111.model.CoordinateOperation α) := default
      let (t'7, t'8) ← Gen.iso19111.wkt_import.WktParser.build_object (α := α) self inner
      self := t'8
      match t'7 with
      | Gen.iso19111.wkt_import.WktObject.Conversion conversion =>
        t'6 := Gen.iso19111.model.CoordinateOperation.Conversion conversion
      | Gen.iso19111.wkt_import.WktObject.Transformation transformation =>
        t'6 := Gen.iso19111.model.CoordinateOperation.Transformation transformation
      | Gen.iso19111.wkt_import.WktObject.Concatenated operation =>
        t'6 := Gen.iso19111.model.CoordinateOperation.Concatenated operation
      | _ =>
        throw ((Gen.iso19111.wkt_import.invalid (α := α)) "STEP has no operation")
      let operation := t'6
      steps := steps.push ({ operation := operation, reverse := false } : (Gen.iso19111.model.ConcatenatedStep α))
  if (Int.ofNat steps.size) < (2 : Int) then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) "a concatenated operation needs at least two steps")
  let mut t'9 : (Option (Gen.iso19111.model.Crs α)) := default
  if (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["SOURCECRS"]).isSome = true then
    let (t'10, t'11) ← Gen.iso19111.wkt_import.WktParser.wrapped_crs (α := α) self node "SOURCECRS"
    self := t'11
    t'9 := some t'10
  else
    t'9 := none
  let source := t'9
  let mut t'12 : (Option (Gen.iso19111.model.Crs α)) := default
  if (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["TARGETCRS"]).isSome = true then
    let (t'13, t'14) ← Gen.iso19111.wkt_import.WktParser.wrapped_crs (α := α) self node "TARGETCRS"
    self := t'14
    t'12 := some t'13
  else
    t'12 := none
  let target := t'12
  match (source, target) with
  | (some source'15, some target'16) =>
    let t'18 := Gen.iso19111.wkt_import.fix_steps (α := α) source'15 target'16 steps
    steps := t'18
  | _ =>
    pure ()
  let interpolation := (Gen.iso19111.buildop.concatenation_interpolation_of_steps (α := α)) steps
  return (({ identified := Gen.iso19111.wkt_import.Props.identified (α := α) props, steps := steps, source := source, target := target, accuracy := none, accuracy_text := none, version := props.version, computed_name := false, source_epoch := none, target_epoch := none, proj_based := none, interpolation := interpolation } : (Gen.iso19111.model.ConcatenatedOperation α)), self)

partial def Gen.iso19111.wkt_import.WktParser.build_conversion {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) (linear : (Gen.iso19111.model.UnitOfMeasure α)) (angular : (Gen.iso19111.model.UnitOfMeasure α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.Conversion α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let some method_node := Gen.iso19111.wkt_import.WktNode.child (α := α) node #["METHOD", "PROJECTION"]
    | throw ((Gen.iso19111.wkt_import.invalid (α := α)) "missing METHOD node")
  if method_node.children.isEmpty = true then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) "not enough children in METHOD node")
  let (t'1, t'2) ← Gen.iso19111.wkt_import.WktParser.build_properties (α := α) self node
  self := t'2
  let mut props := t'1
  let (t'3, t'4) ← Gen.iso19111.wkt_import.WktParser.build_properties (α := α) self method_node
  self := t'4
  let mut method_props := t'3
  let inverse := (Rs.startsWith props.name (Rs.pStr "Inverse of ")) && (Rs.startsWith method_props.name (Rs.pStr "Inverse of "))
  if inverse = true then
    let t'6 := Gen.iso19111.wkt_import.remove_inverse_of (α := α) props
    props := t'6
    let t'8 := Gen.iso19111.wkt_import.remove_inverse_of (α := α) method_props
    method_props := t'8
  let (t'9, t'10) ← Gen.iso19111.wkt_import.WktParser.parameters_of (α := α) self node linear angular Gen.iso19111.wkt_import.ParameterSyntax.Wkt
  self := t'10
  let mut parameters := t'9
  let (t'11, t'12) := Gen.iso19111.wkt_import.WktParser.take_interpolation_crs (α := α) self parameters
  parameters := t'12
  let interpolation := t'11
  let conversion : (Gen.iso19111.model.Conversion α) := ({ source_epoch := none, target_epoch := none, identified := Gen.iso19111.wkt_import.Props.identified (α := α) props, method := ({ name := method_props.name, code_space := (Option.map (fun (id' : Gen.iso19111.model.Identifier) => id'.code_space) (Rs.getO method_props.identifiers 0)).getD default, code := (Option.map (fun (id' : Gen.iso19111.model.Identifier) => id'.code) (Rs.getO method_props.identifiers 0)).getD default, parameters := #[] } : (Gen.iso19111.model.OperationMethod α)), parameters := parameters, source := none, target := none, version := props.version, inverted := false, interpolation := Option.map (fun x => x) interpolation } : (Gen.iso19111.model.Conversion α))
  return (if inverse = true then (Gen.iso19111.model.Conversion.inverse (α := α) conversion) else conversion, self)

partial def Gen.iso19111.wkt_import.WktParser.build_coordinate_metadata {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let some crs_node := node.children.find? (fun (child : Gen.iso19111.wkt_import.WktNode) => !((Gen.iso19111.wkt_import.ci_eq (α := α)) child.value "EPOCH"))
    | throw ((Gen.iso19111.wkt_import.invalid (α := α)) "COORDINATEMETADATA has no CRS")
  let (t'1, t'2) ← Gen.iso19111.wkt_import.WktParser.build_object (α := α) self crs_node
  self := t'2
  let Gen.iso19111.wkt_import.WktObject.Crs crs := t'1
    | throw ((Gen.iso19111.wkt_import.invalid (α := α)) "COORDINATEMETADATA does not hold a CRS")
  let mut t'3 : (Option α) := default
  match Gen.iso19111.wkt_import.WktNode.child (α := α) node #["EPOCH"] with
  | some epoch =>
    if (Int.ofNat epoch.children.size) ≠ (1 : Int) then
      throw ((Gen.iso19111.wkt_import.invalid (α := α)) "Invalid EPOCH node")
    let t'4 ← (Gen.iso19111.wkt_import.as_f64 (α := α)) (Rs.idx epoch.children (0 : Int))
    t'3 := some t'4
  | none =>
    t'3 := none
  let epoch := t'3
  let mut t'5 : (Gen.iso19111.coordinate_metadata.CoordinateMetadata α) := default
  match (epoch, self.db) with
  | (some epoch'6, some db) =>
    let t'7 ← (Gen.iso19111.coordinate_metadata.CoordinateMetadata.create (α := α)) crs epoch'6 db
    t'5 := t'7
  | (some epoch'8, none) =>
    let t'9 ← (Gen.iso19111.coordinate_metadata.CoordinateMetadata.create_without_database (α := α)) crs epoch'8
    t'5 := t'9
  | (none, _) =>
    let t'10 ← (Gen.iso19111.coordinate_metadata.CoordinateMetadata.create_without_epoch (α := α)) crs
    t'5 := t'10
  let metadata := t'5
  return (Gen.iso19111.wkt_import.WktObject.CoordinateMetadata metadata, self)

partial def Gen.iso19111.wkt_import.WktParser.build_derived_geodetic {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let t'1 ← Rs.okOr (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["BASEGEODCRS", "BASEGEOGCRS"]) ((Gen.iso19111.wkt_import.niche.missing (α := α)) "BASEGEODCRS")
  let base_node := t'1
  let (t'2, t'3) ← Gen.iso19111.wkt_import.WktParser.deriving_conversion (α := α) self node
  self := t'3
  let conversion := t'2
  let t'4 ← Rs.okOr (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["CS"]) ((Gen.iso19111.wkt_import.niche.missing (α := α)) "CS")
  let cs_node := t'4
  let (t'5, t'6) ← Gen.iso19111.wkt_import.WktParser.build_cs (α := α) self (some cs_node) node ((Gen.iso19111.model.UnitOfMeasure.new (α := α)) "" (1.0 : α) Gen.iso19111.model.UnitKind.None)
  self := t'6
  let cs := t'5
  let geocentric_method := match conversion.method.code with | "1031" | "1032" | "1033" | "1053" | "1056" | "1132" => true | _ => false
  let force_geocentric := ((match cs with | Gen.iso19111.model.CoordinateSystem.Cartesian _ => true | _ => false) && geocentric_method) && ((Gen.iso19111.wkt_import.ci_eq (α := α)) base_node.value "BASEGEODCRS")
  let mut t'7 : (Gen.iso19111.model.Crs α) := default
  let (t'8, t'9) ← Gen.iso19111.wkt_import.WktParser.build_geodetic_crs (α := α) self base_node
  self := t'9
  match t'8 with
  | Gen.iso19111.wkt_import.WktObject.Crs crs =>
    t'7 := crs
  | _ =>
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) "base CRS is not geodetic")
  let mut base := t'7
  if (force_geocentric = true) ∧ ((Gen.iso19111.wkt_import.WktNode.child (α := α) base_node #["CS"]).isNone = true) then
    match base with
    | Gen.iso19111.model.Crs.Geographic geographic =>
      base := Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric ({ identified := geographic.identified, datum := geographic.datum, ensemble := geographic.ensemble, coordinate_system := (Gen.iso19111.wkt_import.geocentric_cs (α := α)) (Gen.iso19111.model.UnitOfMeasure.metre (α := α)) } : (Gen.iso19111.model.GeocentricCRS α)))
    | _ =>
      pure ()
  let t'12 := cs
  match t'12 with
  | Gen.iso19111.model.CoordinateSystem.Ellipsoidal _ =>
    pure ()
  | _ =>
    if (((Gen.iso19111.wkt_import.ci_eq (α := α)) node.value "GEOGCRS") = true) then
      throw ((Gen.iso19111.wkt_import.invalid (α := α)) ("ellipsoidal CS expected, but found " ++ (Gen.iso19111.model.CoordinateSystem.wkt2_type (α := α) cs)))
    else
      match t'12 with
      | Gen.iso19111.model.CoordinateSystem.Cartesian cartesian =>
        if (Int.ofNat cartesian.axes.size) ≠ (3 : Int) then
          throw ((Gen.iso19111.wkt_import.invalid (α := α)) "Cartesian CS for a GeodeticCRS should have 3 axis")
      | Gen.iso19111.model.CoordinateSystem.Spherical _ =>
        pure ()
      | other =>
        throw ((Gen.iso19111.wkt_import.invalid (α := α)) ("unhandled CS type: " ++ (Gen.iso19111.model.CoordinateSystem.wkt2_type (α := α) other)))
  match cs with
  | Gen.iso19111.model.CoordinateSystem.Ellipsoidal system =>
    if (Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) system).size) = (3 : Int) then
      base := (Gen.iso19111.wkt_import.niche.promote_base_to_3d (α := α)) base
  | _ =>
    pure ()
  let t'21 := Gen.iso19111.wkt_import.WktParser.derived (α := α) self node base conversion cs
  match t'21 with
  | .ok (t'19, t'20) =>
    self := t'20
  | .error _ => pure ()
  let t'22 ← Except.map (fun x => x.1) t'21
  return (t'22, self)

partial def Gen.iso19111.wkt_import.WktParser.build_derived_projected {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let t'1 ← Rs.okOr (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["BASEPROJCRS"]) ((Gen.iso19111.wkt_import.invalid (α := α)) "not enough children in BASEPROJCRS node")
  let base_node := t'1
  let (t'2, t'3) ← Gen.iso19111.wkt_import.WktParser.build_projected (α := α) self base_node
  self := t'3
  let Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Projected base) := t'2
    | throw ((Gen.iso19111.wkt_import.invalid (α := α)) "base CRS is not projected")
  let t'4 ← Rs.okOr (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["DERIVINGCONVERSION"]) ((Gen.iso19111.wkt_import.invalid (α := α)) "not enough children in DERIVINGCONVERSION node")
  let conversion_node := t'4
  let (t'5, t'6) ← Gen.iso19111.wkt_import.WktParser.unit_in (α := α) self node Gen.iso19111.model.UnitKind.Unknown
  self := t'6
  let linear := t'5.getD ((Gen.iso19111.model.UnitOfMeasure.new (α := α)) "" (1.0 : α) Gen.iso19111.model.UnitKind.None)
  let angular := (Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => Gen.iso19111.model.Axis.unit' (α := α) axis) (Rs.getO (Gen.iso19111.model.CoordinateSystem.axes (α := α) (Gen.iso19111.model.GeodeticCRS.coordinate_system (α := α) base.base)) 0)).getD (Gen.iso19111.model.UnitOfMeasure.degree (α := α))
  let (t'7, t'8) ← Gen.iso19111.wkt_import.WktParser.build_conversion (α := α) self conversion_node linear angular
  self := t'8
  let conversion := t'7
  let t'9 ← Rs.okOr (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["CS"]) ((Gen.iso19111.wkt_import.niche.missing (α := α)) "CS")
  let cs_node := t'9
  let (t'10, t'11) ← Gen.iso19111.wkt_import.WktParser.build_cs (α := α) self (some cs_node) node ((Gen.iso19111.model.UnitOfMeasure.new (α := α)) "" (1.0 : α) Gen.iso19111.model.UnitKind.None)
  self := t'11
  let cs := t'10
  let base'12 := if ((Int.ofNat (Gen.iso19111.model.CoordinateSystem.axes (α := α) cs).size) = (3 : Int)) ∧ ((Int.ofNat base.coordinate_system.axes.size) = (2 : Int)) then (Gen.iso19111.model.ProjectedCRS.promote_to_3d (α := α) base self.db) else base
  let (t'13, t'14) ← Gen.iso19111.wkt_import.WktParser.build_properties (α := α) self node
  self := t'14
  let props := t'13
  return (Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.DerivedProjected ({ identified := Gen.iso19111.wkt_import.Props.identified (α := α) props, base := base'12, conversion := conversion, coordinate_system := cs } : (Gen.iso19111.model.DerivedProjectedCRS α))), self)

partial def Gen.iso19111.wkt_import.WktParser.build_derived_vertical {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let t'1 ← Rs.okOr (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["BASEVERTCRS"]) ((Gen.iso19111.wkt_import.niche.missing (α := α)) "BASEVERTCRS")
  let base_node := t'1
  let (t'2, t'3) ← Gen.iso19111.wkt_import.WktParser.build_vertical (α := α) self base_node
  self := t'3
  let base := t'2
  let (t'4, t'5) ← Gen.iso19111.wkt_import.WktParser.deriving_conversion (α := α) self node
  self := t'5
  let conversion := t'4
  let t'6 ← Rs.okOr (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["CS"]) ((Gen.iso19111.wkt_import.niche.missing (α := α)) "CS")
  let cs_node := t'6
  let (t'7, t'8) ← Gen.iso19111.wkt_import.WktParser.build_cs (α := α) self (some cs_node) node ((Gen.iso19111.model.UnitOfMeasure.new (α := α)) "" (1.0 : α) Gen.iso19111.model.UnitKind.None)
  self := t'8
  let cs := t'7
  if ¬ ((match cs with | Gen.iso19111.model.CoordinateSystem.Vertical _ => true | _ => false) = true) then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) ("vertical CS expected, but found " ++ (Gen.iso19111.model.CoordinateSystem.wkt2_type (α := α) cs)))
  let t'11 := Gen.iso19111.wkt_import.WktParser.derived (α := α) self node (Gen.iso19111.model.Crs.Vertical base) conversion cs
  match t'11 with
  | .ok (t'9, t'10) =>
    self := t'10
  | .error _ => pure ()
  let t'12 ← Except.map (fun x => x.1) t'11
  return (t'12, self)

partial def Gen.iso19111.wkt_import.WktParser.build_engineering_object {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let some base := Gen.iso19111.wkt_import.WktNode.child (α := α) node #["BASEENGCRS"]
    | let t'3 := Gen.iso19111.wkt_import.WktParser.build_engineering (α := α) self node
      match t'3 with
      | .ok (t'1, t'2) =>
        self := t'2
      | .error _ => pure ()
      let t'4 ← Except.map (fun x => x.1) t'3
      return (t'4, self)
  let (t'5, t'6) ← Gen.iso19111.wkt_import.WktParser.build_engineering (α := α) self base
  self := t'6
  let Gen.iso19111.wkt_import.WktObject.Crs base'7 := t'5
    | throw ((Gen.iso19111.wkt_import.invalid (α := α)) "base CRS is not engineering")
  let (t'8, t'9) ← Gen.iso19111.wkt_import.WktParser.deriving_conversion (α := α) self node
  self := t'9
  let conversion := t'8
  let t'10 ← Rs.okOr (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["CS"]) ((Gen.iso19111.wkt_import.niche.missing (α := α)) "CS")
  let cs_node := t'10
  let (t'11, t'12) ← Gen.iso19111.wkt_import.WktParser.build_cs (α := α) self (some cs_node) node ((Gen.iso19111.model.UnitOfMeasure.new (α := α)) "" (1.0 : α) Gen.iso19111.model.UnitKind.None)
  self := t'12
  let cs := t'11
  let t'15 := Gen.iso19111.wkt_import.WktParser.derived (α := α) self node base'7 conversion cs
  match t'15 with
  | .ok (t'13, t'14) =>
    self := t'14
  | .error _ => pure ()
  let t'16 ← Except.map (fun x => x.1) t'15
  return (t'16, self)

partial def Gen.iso19111.wkt_import.WktParser.build_from_wkt {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (wkt : String) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let t'1 ← (Gen.iso19111.wkt_import.parse_node (α := α)) wkt (0 : Int) (0 : Int)
  let (root, index) := t'1
  let mut index := index
  if ((Gen.iso19111.wkt_import.ci_eq (α := α)) root.value "ID") = true then
    let (t'2, t'3) ← Gen.iso19111.wkt_import.WktParser.build_standalone_id (α := α) self root
    self := t'3
    return (Gen.iso19111.wkt_import.WktObject.Identifier t'2, self)
  if ((Gen.iso19111.wkt_import.ci_eq (α := α)) root.value "COORDINATEMETADATA") = true then
    let t'6 := Gen.iso19111.wkt_import.WktParser.build_coordinate_metadata (α := α) self root
    match t'6 with
    | .ok (t'4, t'5) =>
      self := t'5
    | .error _ => pure ()
    let t'7 ← Except.map (fun x => x.1) t'6
    return (t'7, self)
  if ((((Gen.iso19111.wkt_import.ci_eq (α := α)) root.value "DATUM") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) root.value "GEODETICDATUM") = true)) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) root.value "TRF") = true) then
    let mut meridian := Gen.iso19111.wkt_import.greenwich (α := α)
    index := (Gen.iso19111.wkt_import.skip_space (α := α)) wkt index
    if (Rs.startsWith (Rs.sliceStr wkt index (Rs.slen wkt)) (Rs.pChar ',')) = true then
      index := (Gen.iso19111.wkt_import.skip_space (α := α)) wkt (index + (1 : Int))
      if ((Gen.iso19111.wkt_import.ci_starts (α := α)) (Rs.sliceStr wkt index (Rs.slen wkt)) "PRIMEM") = true then
        let t'8 ← (Gen.iso19111.wkt_import.parse_node (α := α)) wkt index (0 : Int)
        let (node, _) := t'8
        let (t'9, t'10) ← Gen.iso19111.wkt_import.WktParser.build_prime_meridian (α := α) self node (Gen.iso19111.model.UnitOfMeasure.degree (α := α))
        self := t'10
        meridian := t'9
    let t'13 := Gen.iso19111.wkt_import.WktParser.build_geodetic_datum (α := α) self root meridian none
    match t'13 with
    | .ok (t'11, t'12) =>
      self := t'12
    | .error _ => pure ()
    let t'14 ← Except.map (fun x => x.1) t'13
    return (t'14, self)
  if ((((Gen.iso19111.wkt_import.ci_eq (α := α)) root.value "GEOGCS") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) root.value "PROJCS") = true)) ∧ ((Gen.iso19111.wkt_import.WktParser.vertcs_follows (α := α) self wkt index) = true) then
    let (t'15, t'16) ← Gen.iso19111.wkt_import.WktParser.build_object (α := α) self root
    self := t'16
    let horizontal := t'15
    let some horizontal'17 := Gen.iso19111.wkt_import.WktObject.crs (α := α) horizontal
      | throw ((Gen.iso19111.wkt_import.invalid (α := α)) "horizontal component is not a CRS")
    index := (Gen.iso19111.wkt_import.skip_space (α := α)) wkt index
    index := (Gen.iso19111.wkt_import.skip_space (α := α)) wkt (index + (1 : Int))
    let t'18 ← (Gen.iso19111.wkt_import.parse_node (α := α)) wkt index (0 : Int)
    let (vertical_node, _) := t'18
    match (Gen.iso19111.wkt_import.horizontal_geographic (α := α)) horizontal'17 with
    | some geographic =>
      self := ({ self with compound_geographic_name := some (Gen.iso19111.model.GeographicCRS.name (α := α) geographic) } : (Gen.iso19111.wkt_import.WktParser α))
      self := ({ self with compound_geographic := some geographic } : (Gen.iso19111.wkt_import.WktParser α))
    | _ =>
      pure ()
    let (t'19, t'20) ← Gen.iso19111.wkt_import.WktParser.build_vertical (α := α) self vertical_node
    self := t'20
    let vertical := t'19
    if ((Option.map (fun (datum : (Gen.iso19111.model.VerticalReferenceFrame α)) => decide (datum.wkt1_type = "2002")) vertical.datum).getD false) = true then
      self := ({ self with compound_geographic_name := none } : (Gen.iso19111.wkt_import.WktParser α))
      self := ({ self with compound_geographic := none } : (Gen.iso19111.wkt_import.WktParser α))
      match horizontal'17 with
      | Gen.iso19111.model.Crs.Geographic geographic =>
        if (Int.ofNat geographic.coordinate_system.axes.size) = (2 : Int) then
          return (Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Geographic ((Gen.iso19111.wkt_import.promote_ellipsoidal_height (α := α)) geographic vertical)), self)
      | _ =>
        pure ()
      match horizontal'17 with
      | Gen.iso19111.model.Crs.Projected projected =>
        if (Int.ofNat projected.coordinate_system.axes.size) = (2 : Int) then
          return (Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Projected ((Gen.iso19111.wkt_import.promote_projected_height (α := α)) projected vertical)), self)
      | _ =>
        pure ()
    let (t'25, t'26) := Gen.iso19111.wkt_import.WktParser.finish_vertical (α := α) self vertical
    self := t'26
    let vertical'27 := t'25
    self := ({ self with compound_geographic_name := none } : (Gen.iso19111.wkt_import.WktParser α))
    self := ({ self with compound_geographic := none } : (Gen.iso19111.wkt_import.WktParser α))
    let name := (Gen.iso19111.model.Crs.name (α := α) horizontal'17) ++ " + " ++ (Gen.iso19111.model.Crs.name (α := α) vertical'27)
    let compound := ({ identified := (Gen.iso19111.model.Identified.named (α := α)) name, components := #[horizontal'17, vertical'27] } : (Gen.iso19111.model.CompoundCRS α))
    return (Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Compound compound), self)
  let t'30 := Gen.iso19111.wkt_import.WktParser.build_object (α := α) self root
  match t'30 with
  | .ok (t'28, t'29) =>
    self := t'29
  | .error _ => pure ()
  let t'31 ← Except.map (fun x => x.1) t'30
  return (t'31, self)

partial def Gen.iso19111.wkt_import.WktParser.build_geodetic_crs {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let datum_node := Gen.iso19111.wkt_import.WktNode.child (α := α) node #["DATUM", "GEODETICDATUM", "TRF"]
  let ensemble_node := Gen.iso19111.wkt_import.WktNode.child (α := α) node #["ENSEMBLE"]
  if (datum_node.isNone = true) ∧ (ensemble_node.isNone = true) then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) "Missing DATUM or ENSEMBLE node")
  let (t'1, t'2) ← Gen.iso19111.wkt_import.WktParser.build_properties (α := α) self node
  self := t'2
  let mut props := t'1
  let dynamic := Gen.iso19111.wkt_import.WktNode.child (α := α) node #["DYNAMIC"]
  let cs_node := Gen.iso19111.wkt_import.WktNode.child (α := α) node #["CS"]
  let keyword := node.value
  if ((((cs_node.isNone = true) ∧ (¬ (((Gen.iso19111.wkt_import.ci_eq (α := α)) keyword "GEOGCS") = true))) ∧ (¬ (((Gen.iso19111.wkt_import.ci_eq (α := α)) keyword "GEOCCS") = true))) ∧ (¬ (((Gen.iso19111.wkt_import.ci_eq (α := α)) keyword "BASEGEODCRS") = true))) ∧ (¬ (((Gen.iso19111.wkt_import.ci_eq (α := α)) keyword "BASEGEOGCRS") = true)) then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) "missing CS node")
  if ((Gen.iso19111.wkt_import.WktNode.child (α := α) node #["PRIMEM", "PRIMEMERIDIAN"]).isNone = true) ∧ ((((Gen.iso19111.wkt_import.ci_eq (α := α)) keyword "GEOGCS") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) keyword "GEOCCS") = true)) then
    let t'4 ← Gen.iso19111.wkt_import.WktParser.recover (α := α) self (keyword ++ " should have a PRIMEM node")
    self := t'4
  let (t'5, t'6) ← Gen.iso19111.wkt_import.WktParser.unit_in (α := α) self node (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) keyword "GEOGCS") = true then Gen.iso19111.model.UnitKind.Angular else Gen.iso19111.model.UnitKind.Unknown)
  self := t'6
  let mut angular := t'5
  if ((Option.map (fun (unit : (Gen.iso19111.model.UnitOfMeasure α)) => decide (unit.kind ≠ Gen.iso19111.model.UnitKind.Angular)) angular).getD false) = true then
    angular := none
  let mut t'7 : (Gen.iso19111.model.PrimeMeridian α) := default
  match Gen.iso19111.wkt_import.WktNode.child (α := α) node #["PRIMEM", "PRIMEMERIDIAN"] with
  | some prime =>
    let (t'8, t'9) ← Gen.iso19111.wkt_import.WktParser.build_prime_meridian (α := α) self prime (angular.getD (Gen.iso19111.model.UnitOfMeasure.degree (α := α)))
    self := t'9
    t'7 := t'8
  | _ =>
    t'7 := Gen.iso19111.wkt_import.greenwich (α := α)
  let meridian := t'7
  let angular'10 := angular.getD (Gen.iso19111.model.Measure.unit' (α := α) meridian.longitude)
  if self.esri = true then
    match Gen.iso19111.wkt_import.WktParser.alias (α := α) self ((Gen.iso19111.wkt_import.strip_quotes (α := α)) (Rs.idx node.children (0 : Int))) "geodetic_crs" with
    | some (official, _, _) =>
      props := ({ props with name := official } : (Gen.iso19111.wkt_import.Props α))
    | _ =>
      pure ()
  let mut t'11 : (Option (Gen.iso19111.model.GeodeticReferenceFrame α)) := default
  match datum_node with
  | some datum_node'12 =>
    let (t'14, t'15) ← Gen.iso19111.wkt_import.WktParser.build_geodetic_datum (α := α) self datum_node'12 meridian dynamic
    self := t'15
    match t'14 with
    | Gen.iso19111.wkt_import.WktObject.GeodeticDatum datum =>
      t'11 := some datum
    | _ =>
      t'11 := none
  | _ =>
    t'11 := none
  let datum := t'11
  let mut t'17 : (Option (Gen.iso19111.model.DatumEnsemble α)) := default
  match ensemble_node with
  | some ensemble_node'18 =>
    let (t'20, t'21) ← Gen.iso19111.wkt_import.WktParser.build_ensemble (α := α) self ensemble_node'18 (some meridian) Gen.iso19111.wkt_import.EnsembleBody.Ellipsoid
    self := t'21
    t'17 := some t'20
  | _ =>
    t'17 := none
  let ensemble := t'17
  let (t'23, t'24) ← Gen.iso19111.wkt_import.WktParser.build_cs (α := α) self cs_node node angular'10
  self := t'24
  let cs := t'23
  let (t'25, t'26) := Gen.iso19111.wkt_import.WktParser.geocentric_cs_of_base_id (α := α) self node
  self := t'26
  let cs'27 := (t'25.filter (fun (_ : (Gen.iso19111.model.CoordinateSystem α)) => cs_node.isNone && ((Gen.iso19111.wkt_import.ci_eq (α := α)) keyword "BASEGEODCRS"))).getD cs
  let identified := Gen.iso19111.wkt_import.Props.identified (α := α) props
  match cs'27 with
  | Gen.iso19111.model.CoordinateSystem.Ellipsoidal coordinate_system =>
    if ((Gen.iso19111.wkt_import.ci_eq (α := α)) keyword "GEOCCS") = true then
      throw ((Gen.iso19111.wkt_import.invalid (α := α)) "ellipsoidal CS not expected in GEOCCS")
    if ((((Gen.iso19111.wkt_import.ci_eq (α := α)) keyword "GEOGCRS") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) keyword "GEOGRAPHICCRS") = true)) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) keyword "BASEGEOGCRS") = true) then
      pure ()
    let mut crs := ({ identified := identified, datum := datum, ensemble := ensemble, coordinate_system := coordinate_system, implicit_cs := (((Gen.iso19111.wkt_import.ci_eq (α := α)) keyword "GEOGCS") && (decide ((Gen.iso19111.wkt_import.WktNode.count_named (α := α) node "AXIS") = (0 : Int)))) && (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["CS"]).isNone } : (Gen.iso19111.model.GeographicCRS α))
    let (t'30, t'31) := Gen.iso19111.wkt_import.WktParser.reconcile_geographic_id (α := α) self crs node
    self := t'30
    crs := t'31
    let mut t'32 : (Gen.iso19111.wkt_import.WktObject α) := default
    if ¬ (self.towgs84.isEmpty = true) then
      let (t'33, t'34) ← Gen.iso19111.wkt_import.WktParser.bind_towgs84 (α := α) self (Gen.iso19111.model.Crs.Geographic crs)
      self := t'34
      t'32 := t'33
    else
      if ¬ (self.grids.isEmpty = true) then
        let t'35 := self.grids
        self := ({ self with grids := default } : (Gen.iso19111.wkt_import.WktParser α))
        let grids := t'35
        t'32 := Gen.iso19111.wkt_import.WktObject.Crs ((Gen.iso19111.bound_import.bind_nadgrids (α := α)) (Gen.iso19111.model.Crs.Geographic crs) grids)
      else
        t'32 := Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Geographic crs)
    let object := t'32
    return (object, self)
  | Gen.iso19111.model.CoordinateSystem.Cartesian coordinate_system =>
    if (Int.ofNat coordinate_system.axes.size) ≠ (3 : Int) then
      throw ((Gen.iso19111.wkt_import.invalid (α := α)) "Cartesian CS for a GeodeticCRS should have 3 axis")
    return (Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric ({ identified := identified, datum := datum, ensemble := ensemble, coordinate_system := coordinate_system } : (Gen.iso19111.model.GeocentricCRS α)))), self)
  | Gen.iso19111.model.CoordinateSystem.Spherical coordinate_system =>
    return (Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Spherical ({ identified := identified, datum := datum, ensemble := ensemble, coordinate_system := coordinate_system } : (Gen.iso19111.model.SphericalGeodeticCRS α)))), self)
  | other =>
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) ("unhandled CS type: " ++ (Gen.iso19111.model.CoordinateSystem.wkt2_type (α := α) other)))

partial def Gen.iso19111.wkt_import.WktParser.build_object {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let name := node.value
  if ((Gen.iso19111.wkt_import.is_geodetic_keyword (α := α)) name) = true then
    if (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["BASEGEOGCRS", "BASEGEODCRS"]).isSome = true then
      let t'3 := Gen.iso19111.wkt_import.WktParser.build_derived_geodetic (α := α) self node
      match t'3 with
      | .ok (t'1, t'2) =>
        self := t'2
      | .error _ => pure ()
      let t'4 ← Except.map (fun x => x.1) t'3
      return (t'4, self)
    let t'7 := Gen.iso19111.wkt_import.WktParser.build_geodetic_crs (α := α) self node
    match t'7 with
    | .ok (t'5, t'6) =>
      self := t'6
    | .error _ => pure ()
    let t'8 ← Except.map (fun x => x.1) t'7
    return (t'8, self)
  if ((((Gen.iso19111.wkt_import.ci_eq (α := α)) name "PROJCS") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "PROJCRS") = true)) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "PROJECTEDCRS") = true) then
    let t'11 := Gen.iso19111.wkt_import.WktParser.build_projected (α := α) self node
    match t'11 with
    | .ok (t'9, t'10) =>
      self := t'10
    | .error _ => pure ()
    let t'12 ← Except.map (fun x => x.1) t'11
    return (t'12, self)
  if (((((Gen.iso19111.wkt_import.ci_eq (α := α)) name "VERTCRS") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "VERTICALCRS") = true)) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "VERT_CS") = true)) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "VERTCS") = true) then
    if (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["BASEVERTCRS"]).isSome = true then
      let t'15 := Gen.iso19111.wkt_import.WktParser.build_derived_vertical (α := α) self node
      match t'15 with
      | .ok (t'13, t'14) =>
        self := t'14
      | .error _ => pure ()
      let t'16 ← Except.map (fun x => x.1) t'15
      return (t'16, self)
    let (t'17, t'18) ← Gen.iso19111.wkt_import.WktParser.build_vertical (α := α) self node
    self := t'18
    let vertical := t'17
    let (t'19, t'20) := Gen.iso19111.wkt_import.WktParser.finish_vertical (α := α) self vertical
    self := t'20
    return (Gen.iso19111.wkt_import.WktObject.Crs t'19, self)
  if (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "COMPOUNDCRS") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "COMPD_CS") = true) then
    let t'23 := Gen.iso19111.wkt_import.WktParser.build_compound (α := α) self node
    match t'23 with
    | .ok (t'21, t'22) =>
      self := t'22
    | .error _ => pure ()
    let t'24 ← Except.map (fun x => x.1) t'23
    return (t'24, self)
  if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "BOUNDCRS") = true then
    let t'27 := Gen.iso19111.wkt_import.WktParser.build_bound (α := α) self node
    match t'27 with
    | .ok (t'25, t'26) =>
      self := t'26
    | .error _ => pure ()
    let t'28 ← Except.map (fun x => x.1) t'27
    return (t'28, self)
  if (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "ENGCRS") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "ENGINEERINGCRS") = true) then
    let t'31 := Gen.iso19111.wkt_import.WktParser.build_engineering_object (α := α) self node
    match t'31 with
    | .ok (t'29, t'30) =>
      self := t'30
    | .error _ => pure ()
    let t'32 ← Except.map (fun x => x.1) t'31
    return (t'32, self)
  if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "LOCAL_CS") = true then
    let t'35 := Gen.iso19111.wkt_import.WktParser.build_engineering (α := α) self node
    match t'35 with
    | .ok (t'33, t'34) =>
      self := t'34
    | .error _ => pure ()
    let t'36 ← Except.map (fun x => x.1) t'35
    return (t'36, self)
  if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "TIMECRS") = true then
    let t'39 := Gen.iso19111.wkt_import.WktParser.build_temporal_object (α := α) self node
    match t'39 with
    | .ok (t'37, t'38) =>
      self := t'38
    | .error _ => pure ()
    let t'40 ← Except.map (fun x => x.1) t'39
    return (t'40, self)
  if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "PARAMETRICCRS") = true then
    let t'43 := Gen.iso19111.wkt_import.WktParser.build_parametric_object (α := α) self node
    match t'43 with
    | .ok (t'41, t'42) =>
      self := t'42
    | .error _ => pure ()
    let t'44 ← Except.map (fun x => x.1) t'43
    return (t'44, self)
  if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "DERIVEDPROJCRS") = true then
    let t'47 := Gen.iso19111.wkt_import.WktParser.build_derived_projected (α := α) self node
    match t'47 with
    | .ok (t'45, t'46) =>
      self := t'46
    | .error _ => pure ()
    let t'48 ← Except.map (fun x => x.1) t'47
    return (t'48, self)
  if (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "TDATUM") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "TIMEDATUM") = true) then
    let (t'49, t'50) ← Gen.iso19111.wkt_import.WktParser.build_temporal_datum (α := α) self node
    self := t'50
    return (Gen.iso19111.wkt_import.WktObject.TemporalDatum t'49, self)
  if (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "PDATUM") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "PARAMETRICDATUM") = true) then
    let (t'51, t'52) ← Gen.iso19111.wkt_import.WktParser.build_parametric_datum (α := α) self node
    self := t'52
    return (Gen.iso19111.wkt_import.WktObject.ParametricDatum t'51, self)
  if (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "AUTHORITY") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "ID") = true) then
    return (Gen.iso19111.wkt_import.WktObject.Unknown, self)
  if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "ENSEMBLE") = true then
    let kind := if (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["ELLIPSOID", "SPHEROID"]).isSome = true then Gen.iso19111.wkt_import.EnsembleBody.Ellipsoid else Gen.iso19111.wkt_import.EnsembleBody.Vertical
    let (t'53, t'54) ← Gen.iso19111.wkt_import.WktParser.build_ensemble (α := α) self node (some (Gen.iso19111.wkt_import.greenwich (α := α))) kind
    self := t'54
    let ensemble := t'53
    return (Gen.iso19111.wkt_import.WktObject.Ensemble ensemble, self)
  if (((((Gen.iso19111.wkt_import.ci_eq (α := α)) name "VDATUM") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "VERT_DATUM") = true)) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "VERTICALDATUM") = true)) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "VRF") = true) then
    let (t'55, t'56) ← Gen.iso19111.wkt_import.WktParser.build_vertical_datum (α := α) self node none
    self := t'56
    return (Gen.iso19111.wkt_import.WktObject.VerticalDatum t'55, self)
  if (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "EDATUM") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "ENGINEERINGDATUM") = true) then
    let (t'57, t'58) ← Gen.iso19111.wkt_import.WktParser.build_properties (α := α) self node
    self := t'58
    let props := t'57
    let mut identified := Gen.iso19111.wkt_import.Props.identified (α := α) props
    let (t'59, t'60) ← Gen.iso19111.wkt_import.WktParser.anchor_of (α := α) self node
    self := t'60
    identified := ({ identified with anchor := t'59 } : (Gen.iso19111.model.Identified α))
    return (Gen.iso19111.wkt_import.WktObject.EngineeringDatum ({ identified := identified } : (Gen.iso19111.model.EngineeringDatum α)), self)
  if (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "ELLIPSOID") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "SPHEROID") = true) then
    let (t'61, t'62) ← Gen.iso19111.wkt_import.WktParser.build_ellipsoid (α := α) self node
    self := t'62
    return (Gen.iso19111.wkt_import.WktObject.Ellipsoid t'61, self)
  if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "CONVERSION") = true then
    let (t'63, t'64) ← Gen.iso19111.wkt_import.WktParser.build_conversion (α := α) self node (Gen.iso19111.model.UnitOfMeasure.metre (α := α)) (Gen.iso19111.model.UnitOfMeasure.degree (α := α))
    self := t'64
    return (Gen.iso19111.wkt_import.WktObject.Conversion t'63, self)
  if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "COORDINATEOPERATION") = true then
    for keyword in #["SOURCECRS", "TARGETCRS"] do
      if (Gen.iso19111.wkt_import.WktNode.child (α := α) node #[keyword]).isNone = true then
        throw ((Gen.iso19111.wkt_import.invalid (α := α)) ("missing " ++ keyword ++ " node"))
    let (t'65, t'66) ← Gen.iso19111.wkt_import.WktParser.build_transformation (α := α) self node
    self := t'66
    return (Gen.iso19111.wkt_import.WktObject.Transformation t'65, self)
  if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "POINTMOTIONOPERATION") = true then
    if (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["SOURCECRS"]).isNone = true then
      throw ((Gen.iso19111.wkt_import.invalid (α := α)) "missing SOURCECRS")
    let (t'67, t'68) ← Gen.iso19111.wkt_import.WktParser.build_transformation (α := α) self node
    self := t'68
    let mut transformation := t'67
    transformation := ({ transformation with point_motion := true } : (Gen.iso19111.model.Transformation α))
    if transformation.target.isNone = true then
      transformation := ({ transformation with target := transformation.source } : (Gen.iso19111.model.Transformation α))
    match (Gen.iso19111.wkt_import.point_motion_epochs (α := α)) (Gen.iso19111.model.Transformation.name (α := α) transformation) with
    | some (source, target) =>
      transformation := ({ transformation with source_epoch := some source } : (Gen.iso19111.model.Transformation α))
      transformation := ({ transformation with target_epoch := some target } : (Gen.iso19111.model.Transformation α))
    | _ =>
      pure ()
    return (Gen.iso19111.wkt_import.WktObject.Transformation transformation, self)
  if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "CONCATENATEDOPERATION") = true then
    let (t'69, t'70) ← Gen.iso19111.wkt_import.WktParser.build_concatenated (α := α) self node
    self := t'70
    return (Gen.iso19111.wkt_import.WktObject.Concatenated t'69, self)
  throw ((Gen.iso19111.wkt_import.invalid (α := α)) ("unhandled keyword: " ++ name))

partial def Gen.iso19111.wkt_import.WktParser.build_parametric_object {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let some base := Gen.iso19111.wkt_import.WktNode.child (α := α) node #["BASEPARAMCRS"]
    | let (t'1, t'2) ← Gen.iso19111.wkt_import.WktParser.build_parametric_crs (α := α) self node
      self := t'2
      return (Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Parametric t'1), self)
  let (t'3, t'4) ← Gen.iso19111.wkt_import.WktParser.build_parametric_crs (α := α) self base
  self := t'4
  let base'5 := t'3
  let (t'6, t'7) ← Gen.iso19111.wkt_import.WktParser.deriving_conversion (α := α) self node
  self := t'7
  let conversion := t'6
  let (t'8, t'9) ← Gen.iso19111.wkt_import.WktParser.build_parametric_cs (α := α) self node
  self := t'9
  let cs := t'8
  let t'12 := Gen.iso19111.wkt_import.WktParser.derived (α := α) self node (Gen.iso19111.model.Crs.Parametric base'5) conversion (Gen.iso19111.model.CoordinateSystem.Parametric cs)
  match t'12 with
  | .ok (t'10, t'11) =>
    self := t'11
  | .error _ => pure ()
  let t'13 ← Except.map (fun x => x.1) t'12
  return (t'13, self)

partial def Gen.iso19111.wkt_import.WktParser.build_projected {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  if (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["CONVERSION", "PROJECTION"]).isNone = true then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) "missing CONVERSION node")
  let t'1 ← Rs.okOr (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["BASEGEOGCRS", "BASEGEODCRS", "GEOGCS"]) ((Gen.iso19111.wkt_import.invalid (α := α)) "Missing BASEGEODCRS / BASEGEOGCRS / GEOGCS node")
  let base_node := t'1
  let (t'2, t'3) ← Gen.iso19111.wkt_import.WktParser.build_properties (α := α) self node
  self := t'3
  let mut props := t'2
  if (((Gen.iso19111.wkt_import.WktNode.child (α := α) node #["CS"]).isNone = true) ∧ (¬ (((Gen.iso19111.wkt_import.ci_eq (α := α)) node.value "PROJCS") = true))) ∧ (¬ (((Gen.iso19111.wkt_import.ci_eq (α := α)) node.value "BASEPROJCRS") = true)) then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) "missing CS node")
  match (Gen.iso19111.wkt_import.derived_geographic_from_extension (α := α)) props.extension_proj4 with
  | some crs =>
    return (Gen.iso19111.wkt_import.WktObject.Crs crs, self)
  | _ =>
    pure ()
  let original_name := props.name
  if (self.esri = true) ∨ (self.maybe_esri = true) then
    match Gen.iso19111.wkt_import.WktParser.alias (α := α) self props.name "projected_crs" with
    | some (official, _, _) =>
      props := ({ props with name := official } : (Gen.iso19111.wkt_import.Props α))
    | _ =>
      pure ()
  let mut t'4 : (Gen.iso19111.wkt_import.WktObject α) := default
  if ((Gen.iso19111.wkt_import.ci_eq (α := α)) base_node.value "GEOGCS") = true then
    let (t'5, t'6) ← Gen.iso19111.wkt_import.WktParser.build_geodetic_crs (α := α) self base_node
    self := t'6
    t'4 := t'5
  else
    let (t'7, t'8) ← Gen.iso19111.wkt_import.WktParser.build_geodetic_crs (α := α) self base_node
    self := t'8
    t'4 := t'7
  let base_object := t'4
  let mut t'9 : (Gen.iso19111.model.GeodeticCRS α) := default
  match base_object with
  | Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Geographic crs) =>
    t'9 := Gen.iso19111.model.GeodeticCRS.Geographic crs
  | Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Geodetic crs) =>
    t'9 := crs
  | Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Bound bound) =>
    if ((Gen.iso19111.wkt_import.is_web_mercator_node (α := α)) node props) = true then
      let t'15 := Gen.iso19111.wkt_import.WktParser.pseudo_mercator_projected (α := α) self node props
      match t'15 with
      | .ok (t'13, t'14) =>
        self := t'14
      | .error _ => pure ()
      let t'16 ← Except.map (fun x => x.1) t'15
      return (t'16, self)
    let t'19 := Gen.iso19111.wkt_import.WktParser.projected_bound (α := α) self node props bound
    match t'19 with
    | .ok (t'17, t'18) =>
      self := t'18
    | .error _ => pure ()
    let t'20 ← Except.map (fun x => x.1) t'19
    return (t'20, self)
  | _ =>
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) "base CRS is not geodetic")
  let base := t'9
  let mut base'22 := base
  if ((¬ (self.esri = true)) ∧ (props.name = "ETRF2000-PL / CS92")) ∧ ((Gen.iso19111.model.GeodeticCRS.name (α := α) base'22) = "ETRF2000-PL") then
    match self.db with
    | some db =>
      match Gen.iso19111.factory.AuthorityFactory.create_projected_crs (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db "EPSG") "2180" with
      | .ok current =>
        props := ({ props with name := Gen.iso19111.model.ProjectedCRS.name (α := α) current } : (Gen.iso19111.wkt_import.Props α))
        base'22 := Gen.iso19111.model.ProjectedCRS.base_crs (α := α) current
      | _ =>
        pure ()
    | _ =>
      pure ()
  else
    match self.db with
    | some db =>
      let etrs_name := (Rs.startsWith original_name (Rs.pStr "ETRS89 / ")) || (self.esri && (Rs.startsWith original_name (Rs.pStr "ETRS_1989_")))
      let geographic_2d := match base'22 with | Gen.iso19111.model.GeodeticCRS.Geographic geographic => (if ((Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) geographic.coordinate_system).size) = (2 : Int)) then true else (match base'22 with | _ => false)) | _ => (match base'22 with | _ => false)
      if (((etrs_name = true) ∧ ((Gen.iso19111.model.GeodeticCRS.name (α := α) base'22) = "ETRS89")) ∨ ((Rs.startsWith original_name (Rs.pStr "ETRF2000-PL /")) = true)) ∧ (geographic_2d = true) then
        let candidates : (Array ((Gen.iso19111.model.ProjectedCRS α) × String)) := (Gen.iso19111.factory.AuthorityFactory.create_projected_crs_by_name_matched (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db "EPSG") original_name Gen.iso19111.factory.NameMatch.Exact).toOption.getD default
        for (candidate, matched) in candidates do
          if (matched ≠ original_name) ∨ ((Gen.iso19111.model.GeodeticCRS.name (α := α) (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) candidate)) = (Gen.iso19111.model.GeodeticCRS.name (α := α) base'22)) then
            continue
          let equivalent := match (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) candidate, base'22) with | (Gen.iso19111.model.GeodeticCRS.Geographic left, Gen.iso19111.model.GeodeticCRS.Geographic right) => Gen.iso19111.model.GeographicCRS.is_equivalent_to_with_database (α := α) left right Gen.iso19111.equiv.Equivalence.ExceptAxisOrder db | _ => false
          if equivalent = true then
            props := ({ props with name := Gen.iso19111.model.ProjectedCRS.name (α := α) candidate } : (Gen.iso19111.wkt_import.Props α))
            base'22 := Gen.iso19111.model.ProjectedCRS.base_crs (α := α) candidate
            break
    | _ =>
      pure ()
  let angular := (Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => Gen.iso19111.model.Axis.unit' (α := α) axis) (Rs.getO (Gen.iso19111.model.CoordinateSystem.axes (α := α) (Gen.iso19111.model.GeodeticCRS.coordinate_system (α := α) base'22)) 0)).getD (Gen.iso19111.model.UnitOfMeasure.degree (α := α))
  let (t'27, t'28) ← Gen.iso19111.wkt_import.WktParser.base_projected_cs (α := α) self node
  self := t'28
  let inferred := t'27
  let mut t'29 : (Gen.iso19111.model.CoordinateSystem α) := default
  match inferred with
  | some cs =>
    t'29 := cs
  | none =>
    let (t'32, t'33) ← Gen.iso19111.wkt_import.WktParser.build_cs (α := α) self (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["CS"]) node angular
    self := t'33
    t'29 := t'32
  let cs := t'29
  let Gen.iso19111.model.CoordinateSystem.Cartesian coordinate_system := cs
    | throw ((Gen.iso19111.wkt_import.invalid (α := α)) "projected CRS requires a Cartesian CS")
  let mut coordinate_system := coordinate_system
  let linear := (Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => axis.unit) (Rs.getO coordinate_system.axes 0)).getD (Gen.iso19111.model.UnitOfMeasure.metre (α := α))
  if ((Gen.iso19111.wkt_import.is_web_mercator_node (α := α)) node props) = true then
    let t'36 := Gen.iso19111.wkt_import.WktParser.pseudo_mercator_projected (α := α) self node props
    match t'36 with
    | .ok (t'34, t'35) =>
      self := t'35
    | .error _ => pure ()
    let t'37 ← Except.map (fun x => x.1) t'36
    return (t'37, self)
  let mut t'38 : (Gen.iso19111.model.Conversion α) := default
  match Gen.iso19111.wkt_import.WktNode.child (α := α) node #["CONVERSION"] with
  | some conversion =>
    let (t'39, t'40) ← Gen.iso19111.wkt_import.WktParser.build_conversion (α := α) self conversion linear angular
    self := t'40
    t'38 := t'39
  | _ =>
    match Gen.iso19111.wkt_import.WktNode.child (α := α) node #["PROJECTION"] with
    | some projection =>
      let (t'41, t'42) ← Gen.iso19111.wkt_import.WktParser.build_wkt1_projection (α := α) self node projection linear angular ((Gen.iso19111.wkt_import.reference_surface (α := α)) (Gen.iso19111.model.GeodeticCRS.ellipsoid (α := α) base'22))
      self := t'42
      t'38 := (Gen.iso19111.wkt_import.wkt1_utm_named (α := α)) t'41
    | _ =>
      throw ((Gen.iso19111.wkt_import.invalid (α := α)) "missing CONVERSION node")
  let conversion := t'38
  if ((Gen.iso19111.wkt_import.WktNode.child (α := α) node #["CS"]).isNone = true) ∧ ((Gen.iso19111.wkt_import.WktNode.children_named (α := α) node "AXIS").isEmpty = true) then
    let unit := (Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => axis.unit) (Rs.getO coordinate_system.axes 0)).getD (Gen.iso19111.model.UnitOfMeasure.metre (α := α))
    if conversion.method.code = "9819" then
      coordinate_system := ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := #[(Gen.iso19111.model.Axis.new (α := α)) "Southing" "" "south" unit, (Gen.iso19111.model.Axis.new (α := α)) "Westing" "" "west" unit] } : (Gen.iso19111.model.CartesianCS α))
    else
      if conversion.method.code = "9808" then
        coordinate_system := ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := #[(Gen.iso19111.model.Axis.new (α := α)) "Westing" "" "west" unit, (Gen.iso19111.model.Axis.new (α := α)) "Southing" "" "south" unit] } : (Gen.iso19111.model.CartesianCS α))
      else
        match (Gen.iso19111.wkt_import.polar_pole_cs (α := α)) conversion coordinate_system with
        | some pole =>
          coordinate_system := pole
        | _ =>
          pure ()
  if ((Int.ofNat coordinate_system.axes.size) = (3 : Int)) ∧ ((Int.ofNat (Gen.iso19111.model.CoordinateSystem.axes (α := α) (Gen.iso19111.model.GeodeticCRS.coordinate_system (α := α) base'22)).size) = (2 : Int)) then
    match base'22 with
    | Gen.iso19111.model.GeodeticCRS.Geographic geographic =>
      base'22 := Gen.iso19111.model.GeodeticCRS.Geographic (Gen.iso19111.model.GeographicCRS.promote_to_3d_with_db (α := α) geographic self.db)
    | _ =>
      pure ()
  if (self.esri = true) ∧ ((Gen.iso19111.wkt_import.WktParser.alias (α := α) self original_name "projected_crs").isSome = true) then
    let US_FOOT_CONV_FACTOR : α := (12.0 : α) / (39.37 : α)
    let factor := (Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) axis)) (Rs.getO (Gen.iso19111.model.CartesianCS.axes' (α := α) coordinate_system) 0)).getD (0.0 : α)
    if (((Rs.contains original_name (Rs.pStr "_FIPS_")) = true) ∧ (¬ ((Rs.contains original_name (Rs.pStr "_Feet")) = true))) ∧ ((Num.abs (factor - US_FOOT_CONV_FACTOR)) < ((1.0e-10 : α) * US_FOOT_CONV_FACTOR)) then
      match Gen.iso19111.wkt_import.WktParser.alias (α := α) self (original_name ++ "_Feet") "projected_crs" with
      | some (official_from_feet, _, _) =>
        props := ({ props with name := official_from_feet } : (Gen.iso19111.wkt_import.Props α))
      | _ =>
        pure ()
  let crs := ({ identified := Gen.iso19111.wkt_import.Props.identified (α := α) props, base := base'22, conversion := conversion, coordinate_system := coordinate_system, implicit_cs := ((Gen.iso19111.wkt_import.ci_eq (α := α)) (Gen.iso19111.wkt_import.WktNode.value' (α := α) node) "PROJCS") && (decide ((Gen.iso19111.wkt_import.WktNode.count_named (α := α) node "AXIS") = (0 : Int))) } : (Gen.iso19111.model.ProjectedCRS α))
  if ¬ (self.towgs84.isEmpty = true) then
    let t'47 := Gen.iso19111.wkt_import.WktParser.bind_towgs84 (α := α) self (Gen.iso19111.model.Crs.Projected crs)
    match t'47 with
    | .ok (t'45, t'46) =>
      self := t'46
    | .error _ => pure ()
    let t'48 ← Except.map (fun x => x.1) t'47
    return (t'48, self)
  return (Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Projected crs), self)

partial def Gen.iso19111.wkt_import.WktParser.build_temporal_object {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let some base := Gen.iso19111.wkt_import.WktNode.child (α := α) node #["BASETIMECRS"]
    | let (t'1, t'2) ← Gen.iso19111.wkt_import.WktParser.build_temporal_crs (α := α) self node
      self := t'2
      return (Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Temporal t'1), self)
  let (t'3, t'4) ← Gen.iso19111.wkt_import.WktParser.build_temporal_crs (α := α) self base
  self := t'4
  let base'5 := t'3
  let (t'6, t'7) ← Gen.iso19111.wkt_import.WktParser.deriving_conversion (α := α) self node
  self := t'7
  let conversion := t'6
  let (t'8, t'9) ← Gen.iso19111.wkt_import.WktParser.build_temporal_cs (α := α) self node
  self := t'9
  let cs := t'8
  let t'12 := Gen.iso19111.wkt_import.WktParser.derived (α := α) self node (Gen.iso19111.model.Crs.Temporal base'5) conversion (Gen.iso19111.model.CoordinateSystem.Temporal cs)
  match t'12 with
  | .ok (t'10, t'11) =>
    self := t'11
  | .error _ => pure ()
  let t'13 ← Except.map (fun x => x.1) t'12
  return (t'13, self)

partial def Gen.iso19111.wkt_import.WktParser.build_transformation {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.Transformation α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let (t'1, t'2) ← Gen.iso19111.wkt_import.WktParser.build_properties (α := α) self node
  self := t'2
  let props := t'1
  let some method := Gen.iso19111.wkt_import.WktNode.child (α := α) node #["METHOD"]
    | throw ((Gen.iso19111.wkt_import.invalid (α := α)) "missing METHOD node")
  let (t'3, t'4) ← Gen.iso19111.wkt_import.WktParser.build_properties (α := α) self method
  self := t'4
  let method_props := t'3
  let angular := if ((Gen.iso19111.wkt_import.ci_eq (α := α)) node.value "ABRIDGEDTRANSFORMATION") = true then ((Gen.iso19111.model.UnitOfMeasure.new (α := α)) "arc-second" ((Gen.iso19111.wkt_import.DEGREE_SI (α := α) : α) / (3600.0 : α)) Gen.iso19111.model.UnitKind.Angular) else (Gen.iso19111.model.UnitOfMeasure.degree (α := α))
  let syntax' := if ((Gen.iso19111.wkt_import.ci_eq (α := α)) node.value "ABRIDGEDTRANSFORMATION") = true then Gen.iso19111.wkt_import.ParameterSyntax.Abridged else Gen.iso19111.wkt_import.ParameterSyntax.Wkt
  let (t'5, t'6) ← Gen.iso19111.wkt_import.WktParser.parameters_of (α := α) self node (Gen.iso19111.model.UnitOfMeasure.metre (α := α)) angular syntax'
  self := t'6
  let mut parameters := t'5
  let method_code : String := (Option.map (fun (id' : Gen.iso19111.model.Identifier) => id'.code) (Rs.getO method_props.identifiers 0)).getD default
  let t'8 := Gen.iso19111.wkt_import.assign_parameter_codes (α := α) method_code parameters
  parameters := t'8
  let mut t'9 : (Option (Gen.iso19111.model.Crs α)) := default
  if (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["SOURCECRS"]).isSome = true then
    let (t'10, t'11) ← Gen.iso19111.wkt_import.WktParser.wrapped_crs (α := α) self node "SOURCECRS"
    self := t'11
    t'9 := some t'10
  else
    t'9 := none
  let source := t'9
  let mut t'12 : (Option (Gen.iso19111.model.Crs α)) := default
  if (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["TARGETCRS"]).isSome = true then
    let (t'13, t'14) ← Gen.iso19111.wkt_import.WktParser.wrapped_crs (α := α) self node "TARGETCRS"
    self := t'14
    t'12 := some t'13
  else
    t'12 := none
  let target := t'12
  let mut t'15 : (Option (Gen.iso19111.model.Crs α)) := default
  if (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["INTERPOLATIONCRS"]).isSome = true then
    let (t'16, t'17) ← Gen.iso19111.wkt_import.WktParser.wrapped_crs (α := α) self node "INTERPOLATIONCRS"
    self := t'17
    t'15 := some t'16
  else
    t'15 := none
  let mut interpolation := t'15
  if interpolation.isNone = true then
    let (t'18, t'19) := Gen.iso19111.wkt_import.WktParser.take_interpolation_crs (α := α) self parameters
    parameters := t'19
    match t'18 with
    | some crs =>
      interpolation := some crs
    | _ =>
      pure ()
  let t'20 ← Rs.transposeO (Option.map (Gen.iso19111.wkt_import.as_f64 (α := α)) ((Gen.iso19111.wkt_import.WktNode.child (α := α) node #["OPERATIONACCURACY"]).bind (fun (accuracy : Gen.iso19111.wkt_import.WktNode) => Rs.getO accuracy.children 0)))
  let accuracy := t'20
  return (({ identified := Gen.iso19111.wkt_import.Props.identified (α := α) props, method := ({ name := method_props.name, code_space := (Option.map (fun (id' : Gen.iso19111.model.Identifier) => id'.code_space) (Rs.getO method_props.identifiers 0)).getD default, code := (Option.map (fun (id' : Gen.iso19111.model.Identifier) => id'.code) (Rs.getO method_props.identifiers 0)).getD default, parameters := #[] } : (Gen.iso19111.model.OperationMethod α)), parameters := parameters, source := source, target := target, interpolation := interpolation, accuracy := accuracy, accuracy_text := none, version := props.version, point_motion := false, forward := none, ballpark := false, source_epoch := none, target_epoch := none, inverted := false } : (Gen.iso19111.model.Transformation α)), self)

partial def Gen.iso19111.wkt_import.WktParser.create_from_wkt {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (wkt : String) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  self := ({ self with warnings := #[] } : (Gen.iso19111.wkt_import.WktParser α))
  self := ({ self with grammar_errors := #[] } : (Gen.iso19111.wkt_import.WktParser α))
  self := ({ self with grammar_error_bytes := #[] } : (Gen.iso19111.wkt_import.WktParser α))
  self := ({ self with failure_bytes := none } : (Gen.iso19111.wkt_import.WktParser α))
  self := ({ self with towgs84 := #[] } : (Gen.iso19111.wkt_import.WktParser α))
  self := ({ self with grids := "" } : (Gen.iso19111.wkt_import.WktParser α))
  self := ({ self with vertical_grids := "" } : (Gen.iso19111.wkt_import.WktParser α))
  self := ({ self with compound_geographic_name := none } : (Gen.iso19111.wkt_import.WktParser α))
  self := ({ self with compound_geographic := none } : (Gen.iso19111.wkt_import.WktParser α))
  self := ({ self with esri := false } : (Gen.iso19111.wkt_import.WktParser α))
  let dialect := (Gen.iso19111.wkt_import.guess_dialect (α := α)) wkt
  self := ({ self with maybe_esri := decide (dialect = Gen.iso19111.wkt_import.WktDialect.Wkt1Esri) } : (Gen.iso19111.wkt_import.WktParser α))
  if (self.maybe_esri = true) ∧ ((Rs.contains wkt (Rs.pStr "PARAMETER[\"X_Scale\",")) = true) then
    self := ({ self with esri := true } : (Gen.iso19111.wkt_import.WktParser α))
    self := ({ self with maybe_esri := false } : (Gen.iso19111.wkt_import.WktParser α))
  let (t'1, t'2) ← Gen.iso19111.wkt_import.WktParser.build_from_wkt (α := α) self wkt
  self := t'2
  let object := t'1
  let grammar_error := match dialect with | Gen.iso19111.wkt_import.WktDialect.Wkt1Gdal | Gen.iso19111.wkt_import.WktDialect.Wkt1Esri => (Gen.iso19111.wkt_grammar.wkt1_parse (α := α)) wkt | Gen.iso19111.wkt_import.WktDialect.Wkt2_2015 | Gen.iso19111.wkt_import.WktDialect.Wkt2_2019 => (Gen.iso19111.wkt_grammar.wkt2_parse (α := α)) wkt | Gen.iso19111.wkt_import.WktDialect.NotWkt => none
  match grammar_error with
  | some message =>
    let t'5 ← Gen.iso19111.wkt_import.WktParser.grammar_bytes (α := α) self message
    self := t'5
  | _ =>
    pure ()
  return (object, self)

partial def Gen.iso19111.wkt_import.WktParser.deriving_conversion {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.Conversion α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let t'1 ← Rs.okOr (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["DERIVINGCONVERSION"]) ((Gen.iso19111.wkt_import.invalid (α := α)) "not enough children in DERIVINGCONVERSION node")
  let conversion := t'1
  let none' := (Gen.iso19111.model.UnitOfMeasure.new (α := α)) "" (1.0 : α) Gen.iso19111.model.UnitKind.None
  let t'4 := Gen.iso19111.wkt_import.WktParser.build_conversion (α := α) self conversion none' none'
  match t'4 with
  | .ok (t'2, t'3) =>
    self := t'3
  | .error _ => pure ()
  let t'5 ← Except.map (fun x => x.1) t'4
  return (t'5, self)

partial def Gen.iso19111.wkt_import.WktParser.finish_vertical {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (vertical : (Gen.iso19111.model.VerticalCRS α)) : ((Gen.iso19111.model.Crs α) × (Gen.iso19111.wkt_import.WktParser α)) := Id.run do
  let mut self := self
  let t'1 := self.vertical_grids
  self := ({ self with vertical_grids := default } : (Gen.iso19111.wkt_import.WktParser α))
  let grids := t'1
  if (grids.isEmpty = true) ∨ (((Gen.iso19111.wkt_import.gdal_hardcoded_geoid (α := α)) grids) = true) then
    return (Gen.iso19111.model.Crs.Vertical vertical, self)
  let hub := Gen.iso19111.wkt_import.WktParser.vertical_grid_hub (α := α) self
  let source := (Gen.iso19111.wkt_import.vertical_grid_source (α := α)) vertical
  let target := Gen.iso19111.model.Crs.Geographic hub
  let transformation := ({ identified := (Gen.iso19111.model.Identified.named (α := α)) ((Gen.iso19111.model.Crs.name (α := α) source) ++ " to " ++ (Gen.iso19111.model.Crs.name (α := α) target) ++ " ellipsoidal height"), method := (Gen.iso19111.model.OperationMethod.create (α := α)) "GravityRelatedHeight to Geographic3D" #[], parameters := #[({ name := "Geoid (height correction) model file", code_space := "EPSG", code := "8666", value := (Gen.iso19111.model.ParameterValue.filename (α := α)) grids } : (Gen.iso19111.model.Parameter α))], source := some source, target := some target, interpolation := none, accuracy := none, accuracy_text := none, version := none, point_motion := false, forward := none, ballpark := false, source_epoch := none, target_epoch := none, inverted := false } : (Gen.iso19111.model.Transformation α))
  return (Gen.iso19111.model.Crs.Bound ((Gen.iso19111.model.BoundCRS.create (α := α)) (Gen.iso19111.model.Crs.Vertical vertical) target (Gen.iso19111.model.CoordinateOperation.Transformation transformation)), self)

partial def Gen.iso19111.wkt_import.WktParser.geocentric_cs_of_base_id {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : ((Option (Gen.iso19111.model.CoordinateSystem α)) × (Gen.iso19111.wkt_import.WktParser α)) := Id.run do
  let mut self := self
  let some t'1 := self.db
    | return (none, self)
  let db := t'1
  for child in node.children do
    if ¬ ((((Gen.iso19111.wkt_import.ci_eq (α := α)) child.value "ID") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) child.value "AUTHORITY") = true)) then
      continue
    let t'4 := Gen.iso19111.wkt_import.WktParser.build_id (α := α) self child node
    match t'4 with
    | .ok (t'2, t'3) =>
      self := t'3
    | .error _ => pure ()
    let .ok id' := Except.map (fun x => x.1) t'4
      | continue
    match Gen.iso19111.factory.AuthorityFactory.create_geodetic_crs (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db (Gen.iso19111.model.Identifier.code_space' (α := α) id')) (Gen.iso19111.model.Identifier.code' (α := α) id') with
    | .ok (Gen.iso19111.model.GeodeticCRS.Geocentric found) =>
      return (some (Gen.iso19111.model.CoordinateSystem.Cartesian found.coordinate_system), self)
    | .ok (Gen.iso19111.model.GeodeticCRS.Spherical found) =>
      return (some (Gen.iso19111.model.CoordinateSystem.Spherical found.coordinate_system), self)
    | _ =>
      pure ()
  return (none, self)

partial def Gen.iso19111.wkt_import.WktParser.take_interpolation_crs {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (parameters : (Array (Gen.iso19111.model.Parameter α))) : ((Option (Gen.iso19111.model.Crs α)) × (Array (Gen.iso19111.model.Parameter α))) := Id.run do
  let mut parameters := parameters
  let some t'1 := self.db
    | return (none, parameters)
  let db := t'1
  let some t'2 := (parameters.findIdx? (Gen.iso19111.wkt_import.is_interpolation_parameter (α := α))).map Int.ofNat
    | return (none, parameters)
  let index := t'2
  let mut t'3 : Int := default
  match (Rs.idx parameters index).value with
  | Gen.iso19111.model.ParameterValue.Integer value =>
    let t'6 := index
    t'3 := value
  | Gen.iso19111.model.ParameterValue.Measure measure =>
    let t'9 := index
    let rounded := Num.round (Gen.iso19111.model.Measure.value' (α := α) measure)
    if (Num.abs ((Gen.iso19111.model.Measure.value' (α := α) measure) - rounded)) > (1.0e-8 : α) then
      return (none, parameters)
    let code := Rs.satInt (-(2 ^ 63)) (2 ^ 63 - 1) rounded
    t'3 := code
  | _ =>
    let t'12 := index
    return (none, parameters)
  let value := t'3
  if value ≤ (0 : Int) then
    return (none, parameters)
  let some t'13 := (Gen.iso19111.factory.AuthorityFactory.create_geographic_crs (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db "EPSG") (toString value)).toOption
    | return (none, parameters)
  let crs := t'13
  let t'14 := index
  let t'15 := Rs.idx parameters t'14
  parameters := parameters.eraseIdxIfInBounds t'14.toNat
  return (some (Gen.iso19111.model.Crs.Geographic crs), parameters)

partial def Gen.iso19111.wkt_import.WktParser.vertical_grid_hub {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) : (Gen.iso19111.model.GeographicCRS α) := Id.run do
  let some geographic := self.compound_geographic
    | return Gen.iso19111.model.GeographicCRS.epsg_4979 (α := α)
  if ((Gen.iso19111.wkt_import.greenwich_degree_geographic (α := α)) geographic) = true then
    return Gen.iso19111.model.GeographicCRS.promote_to_3d_with_db (α := α) geographic self.db
  else
    return Gen.iso19111.model.GeographicCRS.epsg_4979 (α := α)

partial def Gen.iso19111.wkt_import.WktParser.wrapped_crs {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) (keyword : String) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.Crs α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let t'1 ← Rs.okOr (Gen.iso19111.wkt_import.WktNode.child (α := α) node #[keyword]) ((Gen.iso19111.wkt_import.invalid (α := α)) ("missing " ++ keyword ++ " node"))
  let wrapper := t'1
  let t'2 ← Rs.okOr (wrapper.children.find? (fun (child : Gen.iso19111.wkt_import.WktNode) => (Gen.iso19111.wkt_import.is_crs_keyword (α := α)) child.value)) ((Gen.iso19111.wkt_import.invalid (α := α)) (keyword ++ " has no CRS"))
  let inner := t'2
  let (t'3, t'4) ← Gen.iso19111.wkt_import.WktParser.build_object (α := α) self inner
  self := t'4
  let object := t'3
  let t'5 ← Rs.okOr (Gen.iso19111.wkt_import.WktObject.crs (α := α) object) ((Gen.iso19111.wkt_import.invalid (α := α)) (keyword ++ " has no CRS"))
  return (t'5, self)

partial def Gen.iso19111.wkt_import.derived_geographic_from_extension {α : Type} [Num α] (proj4 : String) : (Option (Gen.iso19111.model.Crs α)) := Id.run do
  let PREFIXES : (Array String) := #["+proj=ob_tran +o_proj=longlat", "+proj=ob_tran +o_proj=lonlat", "+proj=ob_tran +o_proj=latlong", "+proj=ob_tran +o_proj=latlon"]
  if ¬ ((PREFIXES.any (fun (prefix' : String) => Rs.startsWith proj4 (Rs.pStr prefix'))) = true) then
    return none
  let definition := if (Rs.contains proj4 (Rs.pStr " +type=crs")) = true then proj4 else (proj4 ++ " +type=crs")
  return ((Gen.iso19111.projstring.create_crs_from_proj_string (α := α)) definition).toOption

partial def Gen.iso19111.wkt_import.lax_compd_cs {α : Type} [Num α] (name : String) (components : (Array (Gen.iso19111.model.Crs α))) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Crs α))) := do
  let mut components := components
  if (Int.ofNat components.size) ≠ (2 : Int) then
    return none
  let t'1 := components.back?
  components := components.pop
  let some second := t'1
    | return none
  let t'3 := components.back?
  components := components.pop
  let some first := t'3
    | return none
  match second with
  | Gen.iso19111.model.Crs.Geographic vertical_geog =>
    match (Gen.iso19111.wkt_import.horizontal_geographic (α := α)) first with
    | some horizontal =>
      let demoted := if (Int.ofNat vertical_geog.coordinate_system.axes.size) = (3 : Int) then (Gen.iso19111.model.GeographicCRS.demote_to_2d (α := α) vertical_geog none) else vertical_geog
      if ¬ ((Gen.iso19111.model.GeographicCRS.is_equivalent_to_with (α := α) horizontal demoted Gen.iso19111.equiv.Equivalence.Equivalent) = true) then
        throw ((Gen.iso19111.wkt_import.invalid (α := α)) "The 'vertical' geographic CRS is not equivalent to the geographic CRS of the horizontal part")
      let mut promoted := first
      let axis : (Gen.iso19111.model.Axis α) := (Gen.iso19111.wkt_import.default_up_axis (α := α)) promoted
      let t'7 := Gen.iso19111.wkt_import.add_height_axis (α := α) promoted axis ""
      promoted := t'7
      let t'9 := Gen.iso19111.wkt_import.set_nonconformant (α := α) promoted
      promoted := t'9
      return some promoted
    | _ =>
      pure ()
  | _ =>
    pure ()
  match second with
  | Gen.iso19111.model.Crs.Vertical vertical =>
    if ((Option.map (fun (datum : (Gen.iso19111.model.VerticalReferenceFrame α)) => decide (datum.wkt1_type = "2002")) vertical.datum).getD false) = true then
      let axis := Gen.iso19111.model.VerticalCS.axis' (α := α) vertical.coordinate_system
      let metre_up := ((decide ((Gen.iso19111.model.Axis.direction' (α := α) axis) = "up")) && (decide ((Gen.iso19111.model.UnitOfMeasure.kind' (α := α) (Gen.iso19111.model.Axis.unit' (α := α) axis)) = Gen.iso19111.model.UnitKind.Linear))) && (decide ((Num.abs ((Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) axis)) - (1.0 : α))) < (1.0e-12 : α)))
      let mut new_name := Gen.iso19111.model.Crs.name (α := α) first
      if ¬ (metre_up = true) then
        new_name := new_name ++ " (" ++ (Gen.iso19111.model.VerticalCRS.name (α := α) vertical) ++ ")"
      let height := (Gen.iso19111.model.Axis.new (α := α)) "Ellipsoidal height" "h" (Gen.iso19111.model.Axis.direction' (α := α) axis) (Gen.iso19111.model.Axis.unit' (α := α) axis)
      if ((Option.map (fun (projected : (Gen.iso19111.model.ProjectedCRS α)) => (decide ((Int.ofNat (Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.ProjectedCRS.coordinate_system' (α := α) projected)).size) = (2 : Int))) && ((Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.ProjectedCRS.coordinate_system' (α := α) projected)).any (fun (horizontal : (Gen.iso19111.model.Axis α)) => decide ((Gen.iso19111.model.UnitOfMeasure.name' (α := α) (Gen.iso19111.model.Axis.unit' (α := α) horizontal)) ≠ (Gen.iso19111.model.UnitOfMeasure.name' (α := α) (Gen.iso19111.model.Axis.unit' (α := α) axis)))))) ((Gen.iso19111.wkt_import.projected_of (α := α)) first)).getD false) = true then
        throw ((Gen.iso19111.wkt_import.invalid (α := α)) "All axis of a CartesianCS must have the same unit")
      let original_first := match first with | Gen.iso19111.model.Crs.Bound bound => Gen.iso19111.model.BoundCRS.source_crs (α := α) bound | _ => first
      let compound := ({ identified := (Gen.iso19111.model.Identified.named (α := α)) name, components := #[original_first, second] } : (Gen.iso19111.model.CompoundCRS α))
      let mut promoted := Gen.iso19111.model.Crs.promote_to_3d_as (α := α) first new_name db height
      let t'13 := Gen.iso19111.wkt_import.attach_compound (α := α) promoted compound
      promoted := t'13
      return some promoted
  | _ =>
    pure ()
  return none

partial def Gen.projections.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  let t'1 ← (Gen.projections.simple.build (α := α)) name params frame
  let t'2 ← (Gen.projections.adams.build (α := α)) name params frame
  let t'3 ← (Gen.projections.aeqd.build (α := α)) name params frame
  let t'4 ← (Gen.projections.affine.build (α := α)) name params frame
  let t'5 ← (Gen.projections.airocean.build (α := α)) name params frame
  let t'6 ← (Gen.projections.axisswap.build (α := α)) name params frame
  let t'7 ← (Gen.projections.airy.build (α := α)) name params frame
  let t'8 ← (Gen.projections.bipc.build (α := α)) name params frame
  let t'9 ← (Gen.projections.calcofi.build (α := α)) name params frame
  let t'10 ← (Gen.projections.cass.build (α := α)) name params frame
  let t'11 ← (Gen.projections.ccon.build (α := α)) name params frame
  let t'12 ← (Gen.projections.cea.build (α := α)) name params frame
  let t'13 ← (Gen.projections.chamb.build (α := α)) name params frame
  let t'14 ← (Gen.projections.col_urban.build (α := α)) name params frame
  let t'15 ← (Gen.projections.conversions.build (α := α)) name params frame
  let t'16 ← (Gen.projections.ellip.build (α := α)) name params frame
  let t'17 ← (Gen.projections.geos.build (α := α)) name params frame
  let t'18 ← (Gen.projections.gnom.build (α := α)) name params frame
  let t'19 ← (Gen.projections.gridshift.build (α := α)) name params frame
  let t'20 ← (Gen.projections.guyou.build (α := α)) name params frame
  let t'21 ← (Gen.projections.imw_p.build (α := α)) name params frame
  let t'22 ← (Gen.projections.healpix.build (α := α)) name params frame
  let t'23 ← (Gen.projections.hourglass.build (α := α)) name params frame
  let t'24 ← (Gen.projections.interrupt.build (α := α)) name params frame
  let t'25 ← (Gen.projections.interrupted.build (α := α)) name params frame
  let t'26 ← (Gen.projections.krovak.build (α := α)) name params frame
  let t'27 ← (Gen.projections.labrd.build (α := α)) name params frame
  let t'28 ← (Gen.projections.laea.build (α := α)) name params frame
  let t'29 ← (Gen.projections.lcca.build (α := α)) name params frame
  let t'30 ← (Gen.projections.lagrng.build (α := α)) name params frame
  let t'31 ← (Gen.projections.misc.build (α := α)) name params frame
  let t'32 ← (Gen.projections.more.build (α := α)) name params frame
  let t'33 ← (Gen.projections.mod_ster.build (α := α)) name params frame
  let t'34 ← (Gen.projections.models.build (α := α)) name params frame
  let t'35 ← (Gen.projections.nsper.build (α := α)) name params frame
  let t'36 ← (Gen.projections.nzmg.build (α := α)) name params frame
  let t'37 ← (Gen.projections.ob_tran.build (α := α)) name params frame
  let t'38 ← (Gen.projections.ocea.build (α := α)) name params frame
  let t'39 ← (Gen.projections.oea.build (α := α)) name params frame
  let t'40 ← (Gen.projections.omerc.build (α := α)) name params frame
  let t'41 ← (Gen.projections.patterson.build (α := α)) name params frame
  let t'42 ← (Gen.projections.peirce.build (α := α)) name params frame
  let t'43 ← (Gen.projections.polyhedral.build (α := α)) name params frame
  let t'44 ← (Gen.projections.qsc.build (α := α)) name params frame
  let t'45 ← (Gen.projections.robin.build (α := α)) name params frame
  let t'46 ← (Gen.projections.rouss.build (α := α)) name params frame
  let t'47 ← (Gen.projections.s2.build (α := α)) name params frame
  let t'48 ← (Gen.projections.sch.build (α := α)) name params frame
  let t'49 ← (Gen.projections.som.build (α := α)) name params frame
  let t'50 ← (Gen.projections.sphere2.build (α := α)) name params frame
  let t'51 ← (Gen.projections.sphere3.build (α := α)) name params frame
  let t'52 ← (Gen.projections.sphere_ops.build (α := α)) name params frame
  let t'53 ← (Gen.projections.spheroid.build (α := α)) name params frame
  let t'54 ← (Gen.projections.spilhaus.build (α := α)) name params frame
  let t'55 ← (Gen.projections.stere.build (α := α)) name params frame
  let t'56 ← (Gen.projections.sterea.build (α := α)) name params frame
  let t'57 ← (Gen.projections.tpeqd.build (α := α)) name params frame
  let t'58 ← (Gen.projections.tmerczoned.build (α := α)) name params frame
  let t'59 ← (Gen.projections.topocentric.build (α := α)) name params frame
  match (((((((((((((((((((((((((((((((((((((((((((((((((((((((((t'1.or t'2).or t'3).or t'4).or t'5).or t'6).or t'7).or t'8).or t'9).or t'10).or t'11).or t'12).or t'13).or t'14).or t'15).or t'16).or t'17).or t'18).or t'19).or t'20).or t'21).or t'22).or t'23).or t'24).or t'25).or t'26).or t'27).or t'28).or t'29).or t'30).or t'31).or t'32).or t'33).or t'34).or t'35).or t'36).or t'37).or t'38).or t'39).or t'40).or t'41).or t'42).or t'43).or t'44).or t'45).or t'46).or t'47).or t'48).or t'49).or t'50).or t'51).or t'52).or t'53).or t'54).or t'55).or t'56).or t'57).or t'58).or t'59 with
  | some step =>
    return some step
  | _ =>
    pure ()
  match name with
  | "aea" =>
    let t'61 ← (Gen.projections.aea.build (α := α)) params frame false
    return some t'61
  | "leac" =>
    let t'63 ← (Gen.projections.aea.build (α := α)) params frame true
    return some t'63
  | "bonne" =>
    let t'65 ← (Gen.projections.bonne.build (α := α)) params frame
    return some t'65
  | "eqc" =>
    let t'67 ← (Gen.projections.eqc.build (α := α)) params frame
    return some t'67
  | "eqdc" =>
    let t'69 ← (Gen.projections.eqdc.build (α := α)) params frame
    return some t'69
  | "ortho" =>
    let t'71 ← (Gen.projections.ortho.build (α := α)) params frame
    return some t'71
  | _ =>
    return none

partial def Gen.projections.interrupted.base_step {α : Type} [Num α] (name : String) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  let t'1 ← (Gen.engine.Params.parse (α := α)) ""
  let bare := t'1
  let mut t'2 : (Option (Gen.engine.Step α)) := default
  match name with
  | "sinu" =>
    let t'4 ← (Gen.projections.sphere2.build (α := α)) name bare frame
    t'2 := t'4
  | "cass" =>
    let t'6 ← (Gen.projections.cass.build (α := α)) name bare frame
    t'2 := t'6
  | "poly" =>
    let t'8 ← (Gen.projections.more.build (α := α)) name bare frame
    t'2 := t'8
  | "tmerc" =>
    return (← (Gen.projections.interrupted.tmerc_step (α := α)) frame)
  | _ =>
    throw (Gen.engine.CreateError.IllegalValue "base")
  let built := t'2
  Rs.okOr built (Gen.engine.CreateError.IllegalValue "base")

partial def Gen.projections.interrupted.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "interrupted" then
    return none
  let base_name := (Gen.engine.Params.text (α := α) params "base").getD ""
  if ¬ ((match base_name with | "cass" | "poly" | "sinu" | "tmerc" => true | _ => false) = true) then
    throw (Gen.engine.CreateError.IllegalValue "base")
  let t'1 ← (Gen.projections.interrupted.gore_sizes (α := α)) params
  let sizes := t'1
  let child := (Gen.projections.interrupted.child_frame (α := α)) frame
  let t'2 ← (Gen.projections.interrupted.base_step (α := α)) base_name child
  let base := t'2
  let t'3 ← (Gen.projections.interrupted.layout (α := α)) base sizes (Gen.ellipsoid.Ellipsoid.ra' (α := α) frame.earth)
  let layout := t'3
  return some ((Gen.engine.classic_step (α := α)) frame (Gen.projections.interrupted.Interrupted.toKernel (α := α) ({ base := base, a := Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth, ra := Gen.ellipsoid.Ellipsoid.ra' (α := α) frame.earth, lam_borders := layout.lam_borders, lam_centers := layout.lam_centers, x_borders := layout.x_borders, x_centers := layout.x_centers } : (Gen.projections.interrupted.Interrupted α))))

partial def Gen.projections.interrupted.tmerc_step {α : Type} [Num α] (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  if Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) (0.0 : α) then
    let definition := "+proj=tmerc +R=" ++ ((Gen.projections.interrupted.format_f64 (α := α)) (Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth)) ++ " +k_0=" ++ ((Gen.projections.interrupted.format_f64 (α := α)) frame.k0) ++ " +over"
    let t'1 ← (Gen.engine.Operation.create (α := α)) definition
    let operation := t'1
    return Gen.projections.interrupted.SphereTmerc.toStep (α := α) ({ operation := operation, a := Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth, es := (0.0 : α) } : (Gen.projections.interrupted.SphereTmerc α))
  let t'2 ← Except.mapError (fun (_ : Gen.error.ProjectionError) => Gen.engine.CreateError.IllegalValue "base") ((Gen.tmerc.Tmerc.try_new (α := α)) frame.earth (0.0 : α) (0.0 : α) frame.k0 (0.0 : α) (0.0 : α))
  let tmerc := t'2
  return Gen.projections.interrupted.ExactTmerc.toStep (α := α) ({ tmerc := tmerc, a := Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth, es := Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth } : (Gen.projections.interrupted.ExactTmerc α))

partial def Gen.projections.ob_tran.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "ob_tran" then
    return none
  let some target := Gen.engine.Params.text (α := α) params "o_proj"
    | if (Gen.engine.Params.flag (α := α) params "o_proj") = true then
        throw ((Gen.engine.CreateError.missing (α := α)) "Failed to find projection to be rotated")
      throw ((Gen.engine.CreateError.missing (α := α)) "Missing parameter: o_proj")
  if (target.isEmpty = true) ∨ (target = "ob_tran") then
    throw ((Gen.engine.CreateError.missing (α := α)) "Failed to find projection to be rotated")
  let t'1 ← (Gen.projections.ob_tran.pole (α := α)) params
  let (lamp, pole) := t'1
  let transverse := decide ((Num.abs pole) ≤ (Gen.projections.ob_tran.TOL (α := α) : α))
  let identity := match target with | "latlon" | "latlong" => true | _ => false
  let mut t'2 : ((Option (Gen.engine.Operation α)) × Bool) := default
  if identity = true then
    t'2 := (none, true)
  else
    if (match target with | "longlat" | "lonlat" => true | _ => false) = true then
      let t'3 ← (Gen.engine.Operation.create (α := α)) "proj=unitconvert xy_in=rad xy_out=deg"
      let child := t'3
      t'2 := (some child, true)
    else
      let t'4 ← (Gen.engine.Operation.create (α := α)) ((Gen.projections.ob_tran.child_definition (α := α)) target params)
      let child := t'4
      let cartesian := (Gen.projections.ob_tran.child_is_cartesian (α := α)) target
      t'2 := (some child, !cartesian)
  let (child, has_inverse) := t'2
  return some (Gen.projections.ob_tran.ObTran.toStep (α := α) ({ frame := frame, lamp := lamp, sin_pole := Num.sin pole, cos_pole := Num.cos pole, transverse := transverse, child := child, has_inverse := has_inverse } : (Gen.projections.ob_tran.ObTran α)))

end

def Gen.crs.has_horizontal_component {α : Type} [Num α] (code : Int) : Bool := Id.run do
  let .ok db := Gen.iso19111.factory.DatabaseContext.create (α := α)
    | return false
  return match (Gen.iso19111.json.create_from_user_input (α := α)) ("EPSG:" ++ (toString code)) db with | .ok (Gen.iso19111.model.Crs.Compound compound) => (if ((match Rs.getO (Gen.iso19111.model.CompoundCRS.components' (α := α) compound) 0 with | some (Gen.iso19111.model.Crs.Projected _) | some (Gen.iso19111.model.Crs.Geographic _) => true | _ => false) = true) then true else (match (Gen.iso19111.json.create_from_user_input (α := α)) ("EPSG:" ++ (toString code)) db with | _ => false)) | _ => (match (Gen.iso19111.json.create_from_user_input (α := α)) ("EPSG:" ++ (toString code)) db with | _ => false)

def Gen.crs.check_epsg {α : Type} [Num α] (code : Int) : (Except Gen.proj.ProjCreateError Unit) := do
  let mut t'1 : (Gen.crs.Loaded α) := default
  match ((Gen.projdb.with_db (α := α)) (fun (connection : (Gen.outside.Connection α)) => (Gen.crs.load_crs (α := α)) connection code) : (Except Gen.projdb.DbFail (Gen.crs.Loaded α))) with
  | .ok loaded =>
    t'1 := loaded
  | .error error =>
    if ((Gen.crs.has_horizontal_component (α := α)) code) = true then
      return ()
    else
      throw ((Gen.crs.db_fail (α := α)) error)
  let loaded := t'1
  let t'2 ← Except.mapError (Gen.crs.create_error (α := α)) ((Gen.engine.Operation.create (α := α)) loaded.definition)
  let op := t'2
  let t'3 := loaded.kind
  match t'3 with
  | Gen.crs.LoadedKind.Geographic | Gen.crs.LoadedKind.Geocentric =>
    return ()
  | Gen.crs.LoadedKind.Projected =>
    if (((Gen.engine.Operation.angular_input (α := α) op false) = true) ∧ (¬ ((Gen.engine.Operation.angular_output (α := α) op false) = true))) then
      return ()
    else
      match t'3 with
      | Gen.crs.LoadedKind.Projected =>
        throw (Gen.proj.ProjCreateError.ProjError ("EPSG:" ++ (toString code) ++ " is not a projected CRS"))
      | _ =>
        throw default
  | _ =>
    match t'3 with
    | Gen.crs.LoadedKind.Projected =>
      throw (Gen.proj.ProjCreateError.ProjError ("EPSG:" ++ (toString code) ++ " is not a projected CRS"))
    | _ =>
      throw default

def Gen.crs.check_proj {α : Type} [Num α] (definition : String) : (Except Gen.proj.ProjCreateError Unit) := do
  if (Rs.contains definition (Rs.pStr "proj=pipeline")) = true then
    throw (Gen.proj.ProjCreateError.ProjError "a pipeline is not a CRS")
  if ((Gen.crs.is_topocentric_crs (α := α)) definition) = true then
    return (← (Gen.crs.check_topocentric (α := α)) definition)
  let t'1 ← Except.mapError (Gen.crs.create_error (α := α)) ((Gen.engine.Operation.create (α := α)) definition)
  let op := t'1
  let is_crs := ((((((Rs.contains definition (Rs.pStr "proj=cart")) || (Rs.contains definition (Rs.pStr "proj=geocent"))) || (Rs.contains definition (Rs.pStr "proj=longlat"))) || (Rs.contains definition (Rs.pStr "proj=latlong"))) || (Rs.contains definition (Rs.pStr "proj=latlon"))) || (Rs.contains definition (Rs.pStr "proj=lonlat"))) || ((Gen.engine.Operation.angular_input (α := α) op false) && (!(Gen.engine.Operation.angular_output (α := α) op false)))
  if is_crs = true then
    return ()
  else
    throw (Gen.proj.ProjCreateError.ProjError ("`" ++ definition ++ "` is not a geographic, projected, or geocentric CRS"))

def Gen.crs.check_crs {α : Type} [Num α] (text : String) : (Except Gen.proj.ProjCreateError Unit) := do
  let text'1 := Rs.trim text
  match (Gen.crs.authority_code (α := α)) text'1 with
  | some code =>
    return (← (Gen.crs.check_epsg (α := α)) code)
  | _ =>
    pure ()
  if (Rs.contains text'1 (Rs.pStr "proj=")) = true then
    return (← (Gen.crs.check_proj (α := α)) text'1)
  throw (Gen.proj.ProjCreateError.ProjError ("unknown CRS `" ++ text'1 ++ "`"))

def Gen.crs.user_crs {α : Type} [Num α] (text : String) : (Except Gen.proj.ProjCreateError (Gen.iso19111.model.Crs α)) := do
  let t'1 ← Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => Gen.proj.ProjCreateError.ProjError ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "")) (Gen.iso19111.factory.DatabaseContext.create (α := α))
  let db := t'1
  Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => Gen.proj.ProjCreateError.ProjError ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "")) ((Gen.iso19111.json.create_from_user_input (α := α)) text db)

def Gen.crs.check_readable {α : Type} [Num α] (text : String) : (Except Gen.proj.ProjCreateError Unit) :=
  Except.map (fun (_ : (Gen.iso19111.model.Crs α)) => ()) ((Gen.crs.user_crs (α := α)) text)

end ProjModel
