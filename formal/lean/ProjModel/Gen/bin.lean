-- Written by formal/extract from src/bin/proj-rs.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.bin.cct
import ProjModel.Gen.bin.cs2cs
import ProjModel.Gen.bin.geod_cli
import ProjModel.Gen.bin.gie
import ProjModel.Gen.bin.proj_cli.s17
import ProjModel.Gen.bin.projinfo
import ProjModel.Gen.bin.projsync
import ProjModel.Gen.bin.serve
import ProjModel.Gen.outside.s00

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.bin.RELEASE {α : Type} [Num α] : String :=
  "Rel. 9.9.1, December 15th, 2026"

@[nospecialize] def Gen.bin.TOOLS {α : Type} [Num α] : (Array String) :=
  #["cct", "cs2cs", "geod", "gie", "invgeod", "invproj",
    "proj", "projinfo", "projsync"]

@[nospecialize] def Gen.bin.invoked_name {α : Type} [Num α] (argv0 : String) : String :=
  (let base := (Option.map (fun (name : String) => name) (Rs.fileName argv0)).getD ((fun (_ : Unit) => argv0) ()); let base'1 := if false = true then (Rs.lower base) else base; match Rs.stripSuffix base'1 (Rs.pStr ".exe") with | some stem => stem | none => base'1)

@[nospecialize] def Gen.bin.run_tool {α : Type} [Num α] (tool : String) (argv : (Option (Array String))) (out_stream : Gen.outside.Sink) (err_stream : Gen.outside.Sink) (in_stream : Gen.outside.File) : (Int × Gen.outside.Sink × Gen.outside.Sink × Gen.outside.File) := Id.run do
  let mut out_stream := out_stream
  let mut err_stream := err_stream
  let mut in_stream := in_stream
  match tool with
  | "cct" =>
    match argv with
    | some argv'2 =>
      let (t'4, t'5, t'6, t'7) := Gen.bin.cct.run_with (α := α) argv'2 out_stream err_stream in_stream
      out_stream := t'5
      err_stream := t'6
      in_stream := t'7
      return (t'4, out_stream, err_stream, in_stream)
    | none =>
      let (t'9, t'10, t'11, t'12) := Gen.bin.cct.main (α := α) out_stream err_stream in_stream
      out_stream := t'10
      err_stream := t'11
      in_stream := t'12
      return (t'9, out_stream, err_stream, in_stream)
  | "cs2cs" =>
    match argv with
    | some argv'14 =>
      let (t'16, t'17, t'18, t'19) := Gen.bin.cs2cs.run_with (α := α) argv'14 out_stream err_stream in_stream
      out_stream := t'17
      err_stream := t'18
      in_stream := t'19
      return (t'16, out_stream, err_stream, in_stream)
    | none =>
      let (t'21, t'22, t'23, t'24) := Gen.bin.cs2cs.main (α := α) out_stream err_stream in_stream
      out_stream := t'22
      err_stream := t'23
      in_stream := t'24
      return (t'21, out_stream, err_stream, in_stream)
  | "gie" =>
    match argv with
    | some argv'26 =>
      let (t'28, t'29, t'30) := Gen.bin.gie.run_with (α := α) argv'26 out_stream err_stream
      out_stream := t'29
      err_stream := t'30
      return (t'28, out_stream, err_stream, in_stream)
    | none =>
      let (t'32, t'33, t'34) := Gen.bin.gie.main (α := α) out_stream err_stream
      out_stream := t'33
      err_stream := t'34
      return (t'32, out_stream, err_stream, in_stream)
  | "projinfo" =>
    match argv with
    | some argv'36 =>
      let (t'38, t'39, t'40) := Gen.bin.projinfo.run_with (α := α) argv'36 out_stream err_stream
      out_stream := t'39
      err_stream := t'40
      return (t'38, out_stream, err_stream, in_stream)
    | none =>
      let (t'42, t'43, t'44) := Gen.bin.projinfo.main (α := α) out_stream err_stream
      out_stream := t'43
      err_stream := t'44
      return (t'42, out_stream, err_stream, in_stream)
  | "projsync" =>
    match argv with
    | some argv'46 =>
      let (t'48, t'49, t'50) := Gen.bin.projsync.run_with (α := α) argv'46 out_stream err_stream
      out_stream := t'49
      err_stream := t'50
      return (t'48, out_stream, err_stream, in_stream)
    | none =>
      let (t'52, t'53, t'54) := Gen.bin.projsync.main (α := α) out_stream err_stream
      out_stream := t'53
      err_stream := t'54
      return (t'52, out_stream, err_stream, in_stream)
  | "proj" | "invproj" =>
    match argv with
    | some argv'56 =>
      let (t'58, t'59, t'60, t'61) := Gen.bin.proj_cli.run (α := α) argv'56 out_stream err_stream in_stream
      out_stream := t'59
      err_stream := t'60
      in_stream := t'61
      return (t'58, out_stream, err_stream, in_stream)
    | none =>
      let (t'63, t'64, t'65, t'66) := Gen.bin.proj_cli.run (α := α) (Gen.outside.arguments (α := α)) out_stream err_stream in_stream
      out_stream := t'64
      err_stream := t'65
      in_stream := t'66
      return (t'63, out_stream, err_stream, in_stream)
  | "geod" | "invgeod" =>
    match argv with
    | some argv'68 =>
      let (t'70, t'71, t'72, t'73) := Gen.bin.geod_cli.run (α := α) argv'68 out_stream err_stream in_stream
      out_stream := t'71
      err_stream := t'72
      in_stream := t'73
      return (t'70, out_stream, err_stream, in_stream)
    | none =>
      let (t'75, t'76, t'77, t'78) := Gen.bin.geod_cli.run (α := α) (Gen.outside.arguments (α := α)) out_stream err_stream in_stream
      out_stream := t'76
      err_stream := t'77
      in_stream := t'78
      return (t'75, out_stream, err_stream, in_stream)
  | _ =>
    return (default, out_stream, err_stream, in_stream)

@[nospecialize] def Gen.bin.usage {α : Type} [Num α] : String :=
  "usage: proj-rs <tool> [arguments]\n\ntools: " ++ (Rs.join (Gen.bin.TOOLS (α := α) : (Array String)) ", ") ++ "\n\nproj-rs serve [--port N] [--open] serves a local page that converts between two CRS.\n\nLinked or copied under a tool's name, proj-rs runs that tool.\nproj-rs <tool> --help prints the usage of a tool; proj-rs --list prints the tool names,\none per line, for the install scripts (tools/dist-cli.sh, tools/dist-cli.ps1)."

@[nospecialize] def Gen.bin.main {α : Type} [Num α] (out_stream : Gen.outside.Sink) (err_stream : Gen.outside.Sink) (in_stream : Gen.outside.File) : (Int × Gen.outside.Sink × Gen.outside.Sink × Gen.outside.File) := Id.run do
  let mut out_stream := out_stream
  let mut err_stream := err_stream
  let mut in_stream := in_stream
  let args := Gen.outside.arguments (α := α)
  let name := (Gen.bin.invoked_name (α := α)) ((Option.map (fun (x__ : String) => x__) (Rs.getO args 0)).getD "")
  if ((Gen.bin.TOOLS (α := α) : (Array String)).contains name) = true then
    let (t'1, t'2, t'3, t'4) := Gen.bin.run_tool (α := α) name none out_stream err_stream in_stream
    out_stream := t'2
    err_stream := t'3
    in_stream := t'4
    return (t'1, out_stream, err_stream, in_stream)
  let some first := Rs.getO args (1 : Int)
    | let t'6 := Gen.outside.Sink.print (α := α) err_stream ((Gen.bin.usage (α := α)) ++ "\n")
      err_stream := t'6
      return ((1 : Int), out_stream, err_stream, in_stream)
  let t'7 := first
  match t'7 with
  | "-h" | "--help" | "help" =>
    let t'10 := Gen.outside.Sink.print (α := α) out_stream ((Gen.bin.usage (α := α)) ++ "\n")
    out_stream := t'10
    return ((0 : Int), out_stream, err_stream, in_stream)
  | "--list" =>
    let t'13 := Gen.outside.Sink.print (α := α) out_stream ((Rs.join (Gen.bin.TOOLS (α := α) : (Array String)) "\n") ++ "\n")
    out_stream := t'13
    return ((0 : Int), out_stream, err_stream, in_stream)
  | "-V" | "--version" =>
    let t'16 := Gen.outside.Sink.print (α := α) out_stream ("proj-rs: " ++ (Gen.bin.RELEASE (α := α) : String) ++ "\n")
    out_stream := t'16
    return ((0 : Int), out_stream, err_stream, in_stream)
  | "serve" =>
    let (t'18, t'19, t'20) := Gen.bin.serve.run (α := α) (Rs.slice args (2 : Int) (Int.ofNat args.size)) out_stream err_stream
    out_stream := t'19
    err_stream := t'20
    return (t'18, out_stream, err_stream, in_stream)
  | _ =>
    let tool := t'7
    if (((Gen.bin.TOOLS (α := α) : (Array String)).contains tool) = true) then
      let (t'21, t'22, t'23, t'24) := Gen.bin.run_tool (α := α) tool (some (Rs.slice args (1 : Int) (Int.ofNat args.size))) out_stream err_stream in_stream
      out_stream := t'22
      err_stream := t'23
      in_stream := t'24
      return (t'21, out_stream, err_stream, in_stream)
    else
      match t'7 with
      | other =>
        let t'27 := Gen.outside.Sink.print (α := α) err_stream ("proj-rs: '" ++ other ++ "' is not a tool\n" ++ (Gen.bin.usage (α := α)) ++ "\n")
        err_stream := t'27
        return ((1 : Int), out_stream, err_stream, in_stream)

end ProjModel
