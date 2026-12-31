-- Written by formal/extract from src/bin/bench.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.bin.bench_main.billion.s00
import ProjModel.Gen.bin.bench_main.billion.s21
import ProjModel.Gen.bin.bench_main.s00
import ProjModel.Gen.bin.bench_main.s01
import ProjModel.Gen.bin.bench_main.s16
import ProjModel.Gen.bin.bench_main.s20
import ProjModel.Gen.bin.bench_main.s21
import ProjModel.Gen.coord
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.helmert
import ProjModel.Gen.lcc.s00
import ProjModel.Gen.lcc.s02
import ProjModel.Gen.merc.s00
import ProjModel.Gen.merc.s02
import ProjModel.Gen.outside.s00
import ProjModel.Gen.root
import ProjModel.Gen.tmerc.s00
import ProjModel.Gen.tmerc.s02
import ProjModel.Gen.tmerc.s03

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.bin.bench_main.main {α : Type} [Num α] (out_stream : Gen.outside.Sink) (err_stream : Gen.outside.Sink) : (Gen.outside.Sink × Gen.outside.Sink) := Id.run do
  let mut out_stream := out_stream
  let mut err_stream := err_stream
  let mut clock := Gen.outside.Clock.started (α := α)
  if (Option.map (fun (x__ : String) => x__) (Rs.getO (Gen.outside.arguments (α := α)) (1 : Int))) = (some "--billion") then
    let (t'1, t'2) := Gen.bin.bench_main.billion.proj_rs (α := α) clock
    clock := t'2
    let (ours_point, ours_array) := t'1
    let mut t'3 : (Option (α × α)) := default
    if (Gen.outside.linked_libproj (α := α)) = true then
      let (t'4, t'5) := Gen.bin.bench_main.billion.libproj (α := α) err_stream
      err_stream := t'5
      t'3 := t'4
    else
      t'3 := Gen.bin.bench_main.billion.libproj_without_libproj (α := α)
    let theirs := t'3
    let libproj := match theirs with | none => "" | some (point, array) => ",\"libproj_convert_s\":" ++ (Num.fixed 3 point) ++ ",\"libproj_convert_array_s\":" ++ (Num.fixed 3 array)
    let t'7 := Gen.outside.Sink.print (α := α) out_stream ("{\"points\":" ++ (toString (Gen.bin.bench_main.billion.TOTAL (α := α) : Int)) ++ ",\"chunk\":" ++ (toString (Gen.bin.bench_main.billion.CHUNK (α := α) : Int)) ++ ",\"pair\":\"EPSG:4326 to EPSG:2154\",\"convert_s\":" ++ (Num.fixed 3 ours_point) ++ ",\"convert_array_s\":" ++ (Num.fixed 3 ours_array) ++ libproj ++ "}\n")
    out_stream := t'7
    return (out_stream, err_stream)
  let zone : Gen.tmerc.UtmZone := ((Gen.tmerc.UtmZone.try_new (α := α)) (31 : Int)).toOption.getD default
  let utm : (Gen.tmerc.Tmerc α) := ((Gen.tmerc.Tmerc.utm (α := α)) zone Gen.tmerc.Hemisphere.North (Gen.ellipsoid.Ellipsoid.wgs84 (α := α))).toOption.getD default
  let l93 := Gen.lcc.Lcc.lambert93 (α := α)
  let web := Gen.merc.Mercator.web (α := α)
  let helmert : (Gen.helmert.Helmert α) := ((Gen.helmert.Helmert.try_new (α := α)) ({ translation_x := (-168.0 : α), translation_y := (-60.0 : α), translation_z := (320.0 : α), rotation_x_arcsec := (0.1 : α), rotation_y_arcsec := (-0.2 : α), rotation_z_arcsec := (0.3 : α), scale_ppm := (1.5 : α), convention := Gen.helmert.HelmertConvention.PositionVector } : (Gen.helmert.HelmertParams α))).toOption.getD default
  let utm_center := (Gen.bin.bench_main.grid (α := α)) (1 : Int) ((2.0 : α), (4.0 : α)) ((43.0 : α), (50.0 : α))
  let utm_edge := (Gen.bin.bench_main.grid (α := α)) (2 : Int) ((0.05 : α), (0.55 : α)) ((43.0 : α), (50.0 : α))
  let france := (Gen.bin.bench_main.grid (α := α)) (3 : Int) ((-4.5 : α), (8.0 : α)) ((41.5 : α), (51.0 : α))
  let world := (Gen.bin.bench_main.grid (α := α)) (4 : Int) ((-180.0 : α), (180.0 : α)) ((-85.0 : α), (85.0 : α))
  let zip := fun (g : ((Array α) × (Array α))) => g.1.zip g.2
  let mut cases : (Array (String × α)) := #[]
  let (t'9, t'10) := Gen.bin.bench_main.scalar_pair (α := α) clock cases "utm31" (zip utm_center) (fun ((lon, lat) : (α × α)) => (Gen.tmerc.Tmerc.forward (α := α) utm lon lat).toOption) (fun (p : (Gen.coord.Projected α)) => Option.map (fun (g : (Gen.coord.Geographic α)) => g.lat_deg) (Gen.tmerc.Tmerc.inverse (α := α) utm p).toOption)
  clock := t'9
  cases := t'10
  let (t'12, t'13) := Gen.bin.bench_main.scalar_pair (α := α) clock cases "lambert93" (zip france) (fun ((lon, lat) : (α × α)) => (Gen.lcc.Lcc.forward (α := α) l93 lon lat).toOption) (fun (p : (Gen.coord.Projected α)) => Option.map (fun (g : (Gen.coord.Geographic α)) => g.lat_deg) (Gen.lcc.Lcc.inverse (α := α) l93 p).toOption)
  clock := t'12
  cases := t'13
  let (t'15, t'16) := Gen.bin.bench_main.scalar_pair (α := α) clock cases "webmerc" (zip world) (fun ((lon, lat) : (α × α)) => (Gen.merc.Mercator.forward (α := α) web lon lat).toOption) (fun (p : (Gen.coord.Projected α)) => Option.map (fun (g : (Gen.coord.Geographic α)) => g.lat_deg) (Gen.merc.Mercator.inverse (α := α) web p).toOption)
  clock := t'15
  cases := t'16
  let mut out := (Array.replicate (Int.toNat (Gen.bin.bench_main.N (α := α) : Int)) (0.0 : α), Array.replicate (Int.toNat (Gen.bin.bench_main.N (α := α) : Int)) (0.0 : α))
  let utm_forward := (fun (a : (Array α)) (b : (Array α)) (out'17 : ((Array α) × (Array α))) => (Id.run do
          let (c, d) := out'17
          let mut c := c
          let mut d := d
          let (t'19, t'20) := Gen.tmerc.Tmerc.forward_batch (α := α) utm a b c d
          c := t'19
          d := t'20
          return (c, d)))
  let l93_forward := (fun (a : (Array α)) (b : (Array α)) (out'21 : ((Array α) × (Array α))) => (Id.run do
          let (c, d) := out'21
          let mut c := c
          let mut d := d
          let (t'23, t'24) := Gen.lcc.Lcc.forward_batch (α := α) l93 a b c d
          c := t'23
          d := t'24
          return (c, d)))
  let web_forward := (fun (a : (Array α)) (b : (Array α)) (out'25 : ((Array α) × (Array α))) => (Id.run do
          let (c, d) := out'25
          let mut c := c
          let mut d := d
          let (t'27, t'28) := Gen.merc.Mercator.forward_batch (α := α) web a b c d
          c := t'27
          d := t'28
          return (c, d)))
  let batches := #[("utm31_batch_center", utm_forward, utm_center), ("utm31_batch_edge", utm_forward, utm_edge), ("lambert93_batch", l93_forward, france)]
  for (name, batch, points) in batches do
    let (t'29, t'30) := Gen.bin.bench_main.time_batch (α := α) clock batch points out
    clock := t'30
    let (ns, after) := t'29
    out := after
    cases := cases.push (name, ns)
  let utm_xy := utm_forward utm_center.1 utm_center.2 (Array.replicate (Int.toNat (Gen.bin.bench_main.N (α := α) : Int)) (0.0 : α), Array.replicate (Int.toNat (Gen.bin.bench_main.N (α := α) : Int)) (0.0 : α))
  let l93_xy := l93_forward france.1 france.2 (Array.replicate (Int.toNat (Gen.bin.bench_main.N (α := α) : Int)) (0.0 : α), Array.replicate (Int.toNat (Gen.bin.bench_main.N (α := α) : Int)) (0.0 : α))
  let web_xy := web_forward world.1 world.2 (Array.replicate (Int.toNat (Gen.bin.bench_main.N (α := α) : Int)) (0.0 : α), Array.replicate (Int.toNat (Gen.bin.bench_main.N (α := α) : Int)) (0.0 : α))
  let utm_inverse := (fun (a : (Array α)) (b : (Array α)) (out'31 : ((Array α) × (Array α))) => (Id.run do
          let (c, d) := out'31
          let mut c := c
          let mut d := d
          let (t'33, t'34) := Gen.tmerc.Tmerc.inverse_batch (α := α) utm a b c d
          c := t'33
          d := t'34
          return (c, d)))
  let l93_inverse := (fun (a : (Array α)) (b : (Array α)) (out'35 : ((Array α) × (Array α))) => (Id.run do
          let (c, d) := out'35
          let mut c := c
          let mut d := d
          let (t'37, t'38) := Gen.lcc.Lcc.inverse_batch (α := α) l93 a b c d
          c := t'37
          d := t'38
          return (c, d)))
  let web_inverse := (fun (a : (Array α)) (b : (Array α)) (out'39 : ((Array α) × (Array α))) => (Id.run do
          let (c, d) := out'39
          let mut c := c
          let mut d := d
          let (t'41, t'42) := Gen.merc.Mercator.inverse_batch (α := α) web a b c d
          c := t'41
          d := t'42
          return (c, d)))
  let more := #[("utm31_inverse_batch", utm_inverse, utm_xy), ("lambert93_inverse_batch", l93_inverse, l93_xy), ("webmerc_batch", web_forward, world), ("webmerc_inverse_batch", web_inverse, web_xy)]
  for (name, batch, points) in more do
    let (t'43, t'44) := Gen.bin.bench_main.time_batch (α := α) clock batch points out
    clock := t'44
    let (ns, after) := t'43
    out := after
    cases := cases.push (name, ns)
  let xyz := (zip france).map (fun ((lon, lat) : (α × α)) => ((4200000.0 : α) + (lon * (1.0e3 : α)), (170000.0 : α), (4780000.0 : α) + (lat * (1.0e3 : α))))
  let (t'45, t'46) := Gen.bin.bench_main.per_point (α := α) clock xyz (fun ((x, y, z) : (α × α × α)) => (Gen.helmert.Helmert.apply (α := α) helmert x y z).1)
  clock := t'46
  let ns := t'45
  cases := cases.push ("helmert7_apply", ns)
  let (t'47, t'48) := Gen.bin.bench_main.catalogue_cases (α := α) clock
  clock := t'48
  cases := cases ++ t'47
  let (t'49, t'50) := Gen.bin.bench_main.facade_cases (α := α) clock
  clock := t'50
  cases := cases ++ t'49
  let (t'51, t'52, t'53) := Gen.bin.bench_main.gpu_cases (α := α) clock err_stream
  clock := t'52
  err_stream := t'53
  cases := cases ++ t'51
  let mut ratios := (Gen.bin.bench_main.libproj_ratios (α := α)) #[("utm31_forward", "+proj=utm +zone=31 +ellps=WGS84", utm_center), ("lambert93_forward", "+proj=lcc +lat_0=46.5 +lat_1=49 +lat_2=44 +lon_0=3 +x_0=700000 +y_0=6600000 +ellps=GRS80", france), ("webmerc_forward", "+proj=merc +a=6378137 +b=6378137 +lat_ts=0 +lon_0=0 +k=1", world)]
  let (t'54, t'55) := Gen.bin.bench_main.libproj_facade (α := α) err_stream
  err_stream := t'55
  ratios := ratios ++ t'54
  let mut rows : String := ""
  for (name, ns'56) in cases do
    let sep := if rows.isEmpty = true then "" else ","
    rows := rows ++ (sep ++ "{\"name\":\"" ++ name ++ "\",\"ns_per_point\":" ++ (Num.fixed 6 ns'56) ++ "}")
  let batch_path := Gen.root.batch_path (α := α)
  let simd := decide (batch_path ≠ "portable")
  let passes := ((Option.map (fun (x__ : String) => Rs.trim x__) ((Rs.lines (Gen.bin.bench_main.GIE_PASSES (α := α) : String)).findSome? (fun (line : String) => Rs.stripPrefix line (Rs.pStr "network ")))).filter (fun (count : String) => (!count.isEmpty) && ((Rs.bytes count).all (fun (byte : Int) => Rs.isDigit byte)))).getD "0"
  let mut ratio_rows : String := ""
  for (name, proj_ns) in ratios do
    let ours : α := (Option.map (fun ((_, ns'57) : (String × α)) => ns'57) (cases.find? (fun ((case, _) : (String × α)) => decide (case = name)))).getD default
    let ratio := ours / proj_ns
    let sep := if ratio_rows.isEmpty = true then "" else ","
    ratio_rows := ratio_rows ++ (sep ++ "{\"name\":\"" ++ name ++ "\",\"libproj_ratio\":" ++ (Num.fixed 6 ratio) ++ ",\"libproj_ns\":" ++ (Num.fixed 6 proj_ns) ++ "}")
  let t'59 := Gen.outside.Sink.print (α := α) out_stream ("{\"impl\":\"proj-rs\",\"version\":\"" ++ (Gen.root.VERSION (α := α) : String) ++ "\",\"simd_build\":" ++ (toString simd) ++ ",\"batch_path\":\"" ++ batch_path ++ "\",\"passes\":" ++ passes ++ ",\"n\":" ++ (toString (Gen.bin.bench_main.N (α := α) : Int)) ++ ",\"libproj\":[" ++ ratio_rows ++ "],\"cases\":[" ++ rows ++ "]}\n")
  out_stream := t'59
  return (out_stream, err_stream)

end ProjModel
