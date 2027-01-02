-- Written by formal/extract from src/bin/support/proj_cli.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.bin.dms
import ProjModel.Gen.bin.proj_cli.monitor.s04
import ProjModel.Gen.bin.proj_cli.s00
import ProjModel.Gen.bin.proj_cli.s01
import ProjModel.Gen.bin.proj_cli.s03
import ProjModel.Gen.bin.proj_cli.s04
import ProjModel.Gen.crs.s15
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s02
import ProjModel.Gen.engine.s16
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.factory.s16
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.outside.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.bin.proj_cli.projected_definition {α : Type} [Num α] (text : String) : (Except String (String × (Gen.bin.proj_cli.CrsAxes α))) := do
  let t'1 ← Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "") (Gen.iso19111.factory.DatabaseContext.create (α := α))
  let db := t'1
  let t'2 ← Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => "CRS is not parseable") ((Gen.iso19111.json.create_from_user_input (α := α)) text db)
  let crs := t'2
  let resolved := Gen.iso19111.factory.CoordinateOperationContext.resolved_crs (α := α) ((Gen.iso19111.factory.CoordinateOperationContext.create (α := α)) db "") crs
  let mut t'3 : (Gen.iso19111.model.ProjectedCRS α) := default
  match resolved with
  | Gen.iso19111.model.Crs.Projected projected =>
    t'3 := projected
  | Gen.iso19111.model.Crs.Compound compound =>
    match Rs.getO (Gen.iso19111.model.CompoundCRS.components' (α := α) compound) 0 with
    | some (Gen.iso19111.model.Crs.Projected projected) =>
      t'3 := projected
    | _ =>
      throw "CRS must be projected"
  | _ =>
    throw "CRS must be projected"
  let projected := t'3
  let t'9 ← Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "") (Gen.iso19111.model.ProjectedCRS.export_to_proj_string (α := α) projected)
  let definition := t'9
  return (definition, (Gen.bin.proj_cli.CrsAxes.of (α := α)) projected)

@[nospecialize] def Gen.bin.proj_cli.Job.open' {α : Type} [Num α] (options : (Gen.bin.proj_cli.Options α)) : (Except String (Gen.bin.proj_cli.Job α)) := do
  let mut t'1 : (String × (Gen.bin.proj_cli.CrsAxes α)) := default
  let t'2 := options.crs
  match t'2 with
  | some crs =>
    let t'4 ← (Gen.bin.proj_cli.projected_definition (α := α)) crs
    t'1 := t'4
  | none =>
    if (options.definition.isEmpty = true) then
      throw "missing projection"
    else
      match t'2 with
      | none =>
        t'1 := (options.definition, (Gen.bin.proj_cli.CrsAxes.EAST_NORTH (α := α) : (Gen.bin.proj_cli.CrsAxes α)))
      | _ =>
        throw default
  | _ =>
    match t'2 with
    | none =>
      t'1 := (options.definition, (Gen.bin.proj_cli.CrsAxes.EAST_NORTH (α := α) : (Gen.bin.proj_cli.CrsAxes α)))
    | _ =>
      throw default
  let (definition, axes) := t'1
  let listed := definition ++ " +break_cs2cs_recursion"
  let t'8 ← Except.mapError (fun (error : Gen.engine.CreateError) => (Gen.engine.CreateError.fmt (α := α) error "").toOption.getD "") ((Gen.engine.Operation.create_projection_keeping_unknown (α := α)) listed)
  let operation := t'8
  let degrees_forward := ((Gen.engine.Operation.angular_output (α := α) operation false) || (Rs.contains definition (Rs.pStr "o_proj=lat"))) || (Rs.contains definition (Rs.pStr "o_proj=long"))
  let degrees_inverse := Gen.engine.Operation.angular_input (α := α) operation false
  return ({ operation := operation, degrees_forward := degrees_forward, degrees_inverse := degrees_inverse, axes := axes } : (Gen.bin.proj_cli.Job α))

@[nospecialize] def Gen.bin.proj_cli.run {α : Type} [Num α] (argv : (Array String)) (out_stream : Gen.outside.Sink) (err_stream : Gen.outside.Sink) (in_stream : Gen.outside.File) : (Int × Gen.outside.Sink × Gen.outside.Sink × Gen.outside.File) := Id.run do
  let mut out_stream := out_stream
  let mut err_stream := err_stream
  let mut in_stream := in_stream
  let program := (Gen.bin.dms.program_name (α := α)) argv
  let direction := (Gen.bin.dms.direction_of (α := α)) program
  let args := Rs.slice argv (1 : Int) (Int.ofNat argv.size)
  if (args.isEmpty = true) ∨ ((args.any (fun (arg : String) => (decide (arg = "-h")) || (decide (arg = "--help")))) = true) then
    let t'3 := Gen.outside.Sink.write_all (α := α) err_stream (Rs.bytes ("usage: " ++ program ++ " [-EfIStTwW [args]] [+opt[=arg] ...] [EPSG:code]\n"))
    match t'3 with
    | .ok t'2 =>
      err_stream := t'2
    | .error _ => pure ()
    return ((0 : Int), out_stream, err_stream, in_stream)
  let mut t'4 : (Gen.bin.proj_cli.Options α) := default
  match (Gen.bin.proj_cli.Options.parse (α := α)) args direction with
  | .ok options =>
    t'4 := options
  | .error message =>
    let t'7 := Gen.outside.Sink.write_all (α := α) err_stream (Rs.bytes (program ++ ": " ++ message ++ "\n"))
    match t'7 with
    | .ok t'6 =>
      err_stream := t'6
    | .error _ => pure ()
    return ((1 : Int), out_stream, err_stream, in_stream)
  let options := t'4
  match options.list with
  | some list =>
    let (t'9, t'10, t'11) := Gen.bin.proj_cli.list_switch (α := α) program list out_stream err_stream
    out_stream := t'10
    err_stream := t'11
    return (t'9, out_stream, err_stream, in_stream)
  | _ =>
    pure ()
  let mut t'13 : (Gen.bin.proj_cli.Job α) := default
  match (Gen.bin.proj_cli.Job.open' (α := α)) options with
  | .ok job =>
    t'13 := job
  | .error message =>
    let t'16 := Gen.outside.Sink.write_all (α := α) err_stream (Rs.bytes (program ++ ": " ++ message ++ "\n"))
    match t'16 with
    | .ok t'15 =>
      err_stream := t'15
    | .error _ => pure ()
    return ((3 : Int), out_stream, err_stream, in_stream)
  let job := t'13
  let mut input := #[]
  let t'20 := Gen.outside.File.read_to_end (α := α) in_stream input
  match t'20 with
  | .ok (t'17, t'18, t'19) =>
    in_stream := t'18
    input := t'19
  | .error _ => pure ()
  if (Except.map (fun x => x.1) t'20).toOption.isNone = true then
    let t'23 := Gen.outside.Sink.write_all (α := α) err_stream (Rs.bytes (program ++ ": could not read input\n"))
    match t'23 with
    | .ok t'22 =>
      err_stream := t'22
    | .error _ => pure ()
    return ((1 : Int), out_stream, err_stream, in_stream)
  let mut output : (Array Int) := #[]
  if options.monitor ≠ Gen.bin.proj_cli.Monitor.Off then
    output := output ++ (Rs.bytes ((Gen.bin.proj_cli.monitor.parameter_list (α := α)) job))
  if options.monitor = Gen.bin.proj_cli.Monitor.Figure then
    output := output ++ (Rs.bytes ((Gen.bin.proj_cli.monitor.figure (α := α)) job options))
    if (options.binary.input = true) ∨ (options.binary.output = true) then
      let t'26 := Gen.outside.Sink.write_all (α := α) out_stream output
      match t'26 with
      | .ok t'25 =>
        out_stream := t'25
      | .error _ => pure ()
      let t'29 := Gen.outside.Sink.write_all (α := α) err_stream (Rs.bytes (program ++ ": while processing file: <stdin>\nbinary I/O not available in -V option\n"))
      match t'29 with
      | .ok t'28 =>
        err_stream := t'28
      | .error _ => pure ()
      return ((1 : Int), out_stream, err_stream, in_stream)
    let mut errors : (Array String) := #[]
    let (t'31, t'32) := Gen.bin.proj_cli.monitor.verbose_lines (α := α) input options job output errors
    output := t'31
    errors := t'32
    for error in errors do
      let t'35 := Gen.outside.Sink.write_all (α := α) err_stream (Rs.bytes (program ++ ": " ++ error ++ "\n"))
      match t'35 with
      | .ok t'34 =>
        err_stream := t'34
      | .error _ => pure ()
    let t'38 := Gen.outside.Sink.write_all (α := α) out_stream output
    match t'38 with
    | .ok t'37 =>
      out_stream := t'37
    | .error _ => pure ()
    return ((0 : Int), out_stream, err_stream, in_stream)
  let mut error_seen := false
  if options.binary.input = true then
    for record in Rs.rangeI (0 : Int) (Int.tdiv (Int.ofNat input.size) (16 : Int)) do
      let record_bytes := Rs.slice input ((16 : Int) * record) (((16 : Int) * record) + (16 : Int))
      let u := (Num.ofBits (Rs.leInt ((Gen.bin.proj_cli.to_array (α := α)) (Rs.slice record_bytes (0 : Int) (8 : Int)))) : α)
      let v := (Num.ofBits (Rs.leInt ((Gen.bin.proj_cli.to_array (α := α)) (Rs.slice record_bytes (8 : Int) (Int.ofNat record_bytes.size)))) : α)
      let (t'39, t'40) := Gen.bin.proj_cli.measure (α := α) u v options job error_seen
      error_seen := t'40
      let measure := t'39
      if options.binary.output = true then
        output := output ++ ((Gen.bin.proj_cli.binary_out (α := α)) measure)
      else
        output := output ++ (Rs.bytes ((Gen.bin.proj_cli.text_out (α := α)) measure options job))
        output := output.push (10 : Int)
  else
    let mut pos := (0 : Int)
    for _ in [0:Rs.loopFuel] do
      let (t'41, t'42) := Gen.bin.proj_cli.next_line (α := α) input pos
      pos := t'42
      let some line := t'41
        | break
      if (Rs.getO line 0) = (some (Gen.bin.proj_cli.Options.tag' (α := α) options)) then
        if ¬ (options.binary.output = true) then
          output := output ++ line
        continue
      let (t'43, t'44) := Gen.bin.proj_cli.record (α := α) line options job error_seen
      error_seen := t'44
      output := output ++ t'43
  let t'47 := Gen.outside.Sink.write_all (α := α) out_stream output
  match t'47 with
  | .ok t'46 =>
    out_stream := t'46
  | .error _ => pure ()
  return ((0 : Int), out_stream, err_stream, in_stream)

end ProjModel
