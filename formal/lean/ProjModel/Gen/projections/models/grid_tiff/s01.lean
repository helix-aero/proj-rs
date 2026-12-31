-- Written by formal/extract from src/projections/models/grid_tiff.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.projections.models.grid.s00
import ProjModel.Gen.projections.models.grid_tiff.s00
import ProjModel.Gen.projections.models.inflate
import ProjModel.Gen.projections.tiff_codec
import ProjModel.Gen.projections.tiff_codec.predictor

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.projections.models.grid_tiff.entry_f64s {α : Type} [Num α] (entries : (Array Gen.projections.models.grid_tiff.Entry)) (bytes : (Array Int)) (tag : Int) : (Option (Array α)) := do
  let t'1 ← (Gen.projections.models.grid_tiff.find (α := α)) entries tag
  let entry := t'1
  if entry.kind ≠ (12 : Int) then
    return (← none)
  let t'2 ← (if 0 ≤ entry.n ∧ entry.n ≤ (2 ^ 64 - 1) then Except.ok entry.n else Except.error ()).toOption
  let n := t'2
  let t'3 ← (if 0 ≤ entry.raw ∧ entry.raw ≤ (2 ^ 64 - 1) then Except.ok entry.raw else Except.error ()).toOption
  let start := t'3
  let mut out : (Array α) := #[]
  for index in Rs.rangeI (0 : Int) n do
    let t'4 ← (Gen.projections.models.grid.f64_at (α := α)) bytes (start + (index * (8 : Int))) true
    out := out.push t'4
  some out

@[nospecialize] def Gen.projections.models.grid_tiff.tiff_extent {α : Type} [Num α] (entries : (Array Gen.projections.models.grid_tiff.Entry)) (bytes : (Array Int)) (width : Int) (height : Int) : (Option (Gen.projections.models.grid_tiff.Placed α)) := do
  let mut geographic := true
  let mut pixel_is_area := false
  match (Gen.projections.models.grid_tiff.entry_shorts (α := α)) entries bytes (34735 : Int) with
  | some keys =>
    if (((Int.ofNat keys.size) < (4 : Int)) ∨ ((Int.tmod (Int.ofNat keys.size) (4 : Int)) ≠ (0 : Int))) ∨ ((Rs.idx keys (0 : Int)) ≠ (1 : Int)) then
      return (← none)
    let mut index := (4 : Int)
    for _ in [0:Rs.loopFuel] do
      if ¬ ((index + (3 : Int)) < (Int.ofNat keys.size)) then break
      let key := Rs.idx keys index
      let value := Rs.idx keys (index + (3 : Int))
      if key = (1024 : Int) then
        if value = (1 : Int) then
          geographic := false
        else
          if value ≠ (2 : Int) then
            return (← none)
      else
        if (key = (1025 : Int)) ∧ (value = (1 : Int)) then
          pixel_is_area := true
      index := index + (4 : Int)
  | _ =>
    pure ()
  let mut t'1 : (α × α × α × α) := default
  match (Gen.projections.models.grid_tiff.entry_f64s (α := α)) entries bytes (34264 : Int) with
  | some matrix =>
    if (((Int.ofNat matrix.size) ≠ (16 : Int)) ∨ (¬ Num.eq (Rs.idx matrix (1 : Int)) (0.0 : α))) ∨ (¬ Num.eq (Rs.idx matrix (4 : Int)) (0.0 : α)) then
      return (← none)
    t'1 := (Rs.idx matrix (0 : Int), -(Rs.idx matrix (5 : Int)), Rs.idx matrix (3 : Int), Rs.idx matrix (7 : Int))
  | _ =>
    let t'2 ← (Gen.projections.models.grid_tiff.entry_f64s (α := α)) entries bytes (33550 : Int)
    let scale := t'2
    let t'3 ← (Gen.projections.models.grid_tiff.entry_f64s (α := α)) entries bytes (33922 : Int)
    let tie := t'3
    if ((Int.ofNat scale.size) ≠ (3 : Int)) ∨ ((Int.ofNat tie.size) ≠ (6 : Int)) then
      return (← none)
    let h := Rs.idx scale (0 : Int)
    let v := Rs.idx scale (1 : Int)
    t'1 := (h, v, (Rs.idx tie (3 : Int)) - ((Rs.idx tie (0 : Int)) * h), (Rs.idx tie (4 : Int)) + ((Rs.idx tie (1 : Int)) * v))
  let (h_res, v_res, west, north) := t'1
  let mut west := west
  let mut north := north
  if pixel_is_area = true then
    west := west + ((0.5 : α) * h_res)
    north := north - ((0.5 : α) * v_res)
  let mul := if geographic = true then (Gen.projections.models.grid.DEG_TO_RAD (α := α) : α) else (1.0 : α)
  let extent_west := west * mul
  let mut extent_north := north * mul
  let res_x := h_res * mul
  let res_y := (Num.abs v_res) * mul
  let extent_east := (west + (h_res * ((Gen.projections.models.grid.dim (α := α)) (width - (1 : Int))))) * mul
  let mut extent_south := (north - (v_res * ((Gen.projections.models.grid.dim (α := α)) (height - (1 : Int))))) * mul
  let bottom_up := decide (v_res < (0.0 : α))
  if v_res < (0.0 : α) then
    let t'4 := extent_north
    extent_north := extent_south
    extent_south := t'4
  let pi := (Num.pi : α)
  let sane := (((((!geographic) || ((((decide ((Num.abs extent_west) ≤ ((4.0 : α) * pi))) && (decide ((Num.abs extent_east) ≤ ((4.0 : α) * pi)))) && (decide ((Num.abs extent_north) ≤ (pi + (1.0e-5 : α))))) && (decide ((Num.abs extent_south) ≤ (pi + (1.0e-5 : α)))))) && (decide (extent_west < extent_east))) && (decide (extent_south < extent_north))) && (decide (res_x > (1.0e-10 : α)))) && (decide (res_y > (1.0e-10 : α)))
  if ¬ (sane = true) then
    return (← none)
  some ({ west := extent_west, south := extent_south, east := extent_east, north := extent_north, res_x := res_x, res_y := res_y, geographic := geographic, bottom_up := bottom_up } : (Gen.projections.models.grid_tiff.Placed α))

@[nospecialize] def Gen.projections.models.grid_tiff.open_tiff {α : Type} [Num α] (bytes : (Array Int)) : (Option (Gen.projections.models.grid.Grid α)) := do
  let mut t'1 : Bool := ((decide ((Int.ofNat bytes.size) < (8 : Int))) || (decide ((Rs.idx bytes (0 : Int)) ≠ (73 : Int)))) || (decide ((Rs.idx bytes (1 : Int)) ≠ (73 : Int)))
  if ¬ t'1 then
    let t'2 ← (Gen.projections.models.grid_tiff.u16_at (α := α)) bytes (2 : Int)
    t'1 := decide (t'2 ≠ (42 : Int))
  if t'1 = true then
    return (← none)
  let t'3 ← (Gen.projections.models.grid_tiff.u32_at (α := α)) bytes (4 : Int)
  let t'4 ← (if 0 ≤ t'3 ∧ t'3 ≤ (2 ^ 64 - 1) then Except.ok t'3 else Except.error ()).toOption
  let mut ifd := t'4
  let mut entries : (Array Gen.projections.models.grid_tiff.Entry) := #[]
  let t'5 ← (Gen.projections.models.grid_tiff.u16_at (α := α)) bytes ifd
  let count := t'5
  ifd := ifd + (2 : Int)
  for _ in Rs.rangeI (0 : Int) count do
    let t'6 ← (Gen.projections.models.grid_tiff.u16_at (α := α)) bytes ifd
    let tag := t'6
    let t'7 ← (Gen.projections.models.grid_tiff.u16_at (α := α)) bytes (ifd + (2 : Int))
    let kind := t'7
    let t'8 ← (Gen.projections.models.grid_tiff.u32_at (α := α)) bytes (ifd + (4 : Int))
    let n := t'8
    let t'9 ← (Gen.projections.models.grid_tiff.u32_at (α := α)) bytes (ifd + (8 : Int))
    let raw := t'9
    entries := entries.push ({ tag := tag, kind := kind, n := n, raw := raw } : Gen.projections.models.grid_tiff.Entry)
    ifd := ifd + (12 : Int)
  if (entries.any (fun (entry : Gen.projections.models.grid_tiff.Entry) => (Gen.projections.models.grid_tiff.cut_off (α := α)) entry bytes)) = true then
    return (← none)
  let t'10 ← (Gen.projections.models.grid_tiff.entry_usize (α := α)) entries bytes (256 : Int)
  let width := t'10
  let t'11 ← (Gen.projections.models.grid_tiff.entry_usize (α := α)) entries bytes (257 : Int)
  let height := t'11
  if (((width = (0 : Int)) ∨ (height = (0 : Int))) ∨ (width > (100000 : Int))) ∨ (height > (100000 : Int)) then
    return (← none)
  let samples := ((Gen.projections.models.grid_tiff.entry_usize (α := α)) entries bytes (277 : Int)).getD (1 : Int)
  if (samples = (0 : Int)) ∨ (samples > (16 : Int)) then
    return (← none)
  let compression := ((Gen.projections.models.grid_tiff.entry_u16 (α := α)) entries (259 : Int)).getD (1 : Int)
  if (compression ≠ (1 : Int)) ∧ (compression ≠ (8 : Int)) then
    return (← none)
  let planar := ((Gen.projections.models.grid_tiff.entry_u16 (α := α)) entries (284 : Int)).getD (1 : Int)
  let rows_per := ((Gen.projections.models.grid_tiff.entry_usize (α := α)) entries bytes (278 : Int)).getD height
  if rows_per = (0 : Int) then
    return (← none)
  let mut t'12 : (Option (Int × Int)) := default
  let t'13 := ((Gen.projections.models.grid_tiff.entry_usize (α := α)) entries bytes (322 : Int), (Gen.projections.models.grid_tiff.entry_usize (α := α)) entries bytes (323 : Int))
  match t'13 with
  | (some tile_w, some tile_h) =>
    if ((tile_w > (0 : Int)) ∧ (tile_h > (0 : Int))) then
      t'12 := some (tile_w, tile_h)
    else
      match t'13 with
      | (none, none) =>
        t'12 := none
      | _ =>
        return (← none)
  | _ =>
    match t'13 with
    | (none, none) =>
      t'12 := none
    | _ =>
      return (← none)
  let tile := t'12
  let predictor := ((Gen.projections.models.grid_tiff.entry_u16 (α := α)) entries (317 : Int)).getD (1 : Int)
  if (predictor ≠ (1 : Int)) ∧ (predictor ≠ (3 : Int)) then
    return (← none)
  let t'14 ← (Gen.projections.models.grid_tiff.entry_shorts (α := α)) entries bytes (258 : Int)
  let bits := t'14
  let t'15 ← (Gen.projections.models.grid_tiff.entry_shorts (α := α)) entries bytes (339 : Int)
  let formats := t'15
  if ((Int.ofNat bits.size) ≠ samples) ∨ ((Int.ofNat formats.size) ≠ samples) then
    return (← none)
  if ((bits.any (fun (bit : Int) => decide (bit ≠ (32 : Int)))) = true) ∨ ((formats.any (fun (fmt : Int) => decide (fmt ≠ (3 : Int)))) = true) then
    return (← none)
  let (block_w, block_h, offsets_tag, counts_tag) := match tile with | some (tile_w, tile_h) => (tile_w, tile_h, (324 : Int), (325 : Int)) | none => (width, rows_per, (273 : Int), (279 : Int))
  let across := Int.tdiv (width + block_w - 1) block_w
  let per_plane := across * (Int.tdiv (height + block_h - 1) block_h)
  let t'16 ← (Gen.projections.models.grid_tiff.entry_u32s (α := α)) entries bytes offsets_tag
  let offsets := t'16
  let t'17 ← (Gen.projections.models.grid_tiff.entry_u32s (α := α)) entries bytes counts_tag
  let counts := t'17
  let planes := if planar = (2 : Int) then samples else (1 : Int)
  if ((Int.ofNat offsets.size) ≠ (per_plane * planes)) ∨ ((Int.ofNat counts.size) ≠ (Int.ofNat offsets.size)) then
    return (← none)
  let stride := if planar = (2 : Int) then (1 : Int) else samples
  let t'18 ← Rs.checkedI 0 (2 ^ 64 - 1) (block_w * (4 : Int))
  let t'19 ← Rs.checkedI 0 (2 ^ 64 - 1) (t'18 * stride)
  let row_bytes := t'19
  let t'20 ← Rs.checkedI 0 (2 ^ 64 - 1) (row_bytes * (Rs.imin block_h height))
  let block_bytes := t'20
  let mut blocks : (Array (Array Int)) := #[]
  let mut left := Rs.imax 0 (Rs.imin (2 ^ 64 - 1) ((Int.ofNat bytes.size) * (Gen.projections.models.grid_tiff.DEFLATE_MOST (α := α) : Int)))
  for (offset, count'21) in offsets.zip counts do
    let t'22 ← (if 0 ≤ offset ∧ offset ≤ (2 ^ 64 - 1) then Except.ok offset else Except.error ()).toOption
    let start := t'22
    let t'23 ← (if 0 ≤ count'21 ∧ count'21 ≤ (2 ^ 64 - 1) then Except.ok count'21 else Except.error ()).toOption
    let size := t'23
    let t'24 ← if start ≤ (start + size) ∧ (start + size) ≤ Int.ofNat bytes.size then some (Rs.slice bytes start (start + size)) else none
    let raw := t'24
    let mut t'25 : (Array Int) := default
    if compression = (8 : Int) then
      let t'26 ← (Gen.projections.models.inflate.zlib_decode (α := α)) raw
      let mut decoded := t'26
      decoded := Rs.slice decoded 0 block_bytes
      t'25 := decoded
    else
      t'25 := Rs.slice raw (0 : Int) (Rs.imin size block_bytes)
    let decoded := t'25
    let t'27 ← Rs.checkedI 0 (2 ^ 64 - 1) (left - (Int.ofNat decoded.size))
    left := t'27
    blocks := blocks.push decoded
  if predictor = (3 : Int) then
    for t'29 in Rs.rangeI 0 (Int.ofNat blocks.size) do
      let t'32 := t'29
      let t'35 := Gen.projections.tiff_codec.predictor.undo_predictor (α := α) (Rs.idx blocks t'32) row_bytes stride (32 : Int) Gen.projections.tiff_codec.predictor.Predictor.Float Gen.projections.tiff_codec.ByteOrder.Little
      match t'35 with
      | .ok t'34 =>
        blocks := Rs.setIdx blocks t'32 t'34
      | .error _ => pure ()
      let t'36 ← (Except.map (fun _ => ()) t'35).toOption
  let t'37 ← (Gen.projections.models.grid_tiff.tiff_extent (α := α)) entries bytes width height
  let placed := t'37
  let { west := west, south := south, east := east, north := north, res_x := res_x, res_y := res_y, geographic := geographic, bottom_up := bottom_up } := placed
  let { desc := desc, unit := unit, scale := scale, offset := offset } := (Gen.projections.models.grid_tiff.gdal_bands (α := α)) entries bytes samples
  let missing := Gen.projections.models.grid.Missing.Tiff ((Gen.projections.models.grid_tiff.gdal_nodata (α := α)) entries bytes)
  let t'38 ← Rs.checkedI 0 (2 ^ 64 - 1) (width * height)
  let t'39 ← Rs.checkedI 0 (2 ^ 64 - 1) (t'38 * samples)
  let count'40 := t'39
  if (Int.tdiv (Rs.sumI (blocks.map (fun (x__ : (Array Int)) => Int.ofNat x__.size))) (4 : Int)) < count'40 then
    return (← none)
  let mut values := Array.replicate (Int.toNat count'40) (0.0 : α)
  for tiff_row in Rs.rangeI (0 : Int) height do
    let y_south := if bottom_up = true then tiff_row else ((height - (1 : Int)) - tiff_row)
    let block_row := Int.tdiv tiff_row block_h
    let row_in_block := Int.tmod tiff_row block_h
    for x in Rs.rangeI (0 : Int) width do
      let index_in_plane := (block_row * across) + (Int.tdiv x block_w)
      let col_in_block := Int.tmod x block_w
      for sample in Rs.rangeI (0 : Int) samples do
        let block_index := if planar = (2 : Int) then ((sample * per_plane) + index_in_plane) else index_in_plane
        let t'41 ← Rs.getO blocks block_index
        let block := t'41
        let pixel := if planar = (2 : Int) then (((row_in_block * block_w) + col_in_block) * (4 : Int)) else (((((row_in_block * block_w) + col_in_block) * samples) * (4 : Int)) + (sample * (4 : Int)))
        let t'42 ← (Gen.projections.models.grid.f32_at (α := α)) block pixel true
        let value := t'42
        let slot := (((y_south * width) + x) * samples) + sample
        values := Rs.setIdx values slot (if (Gen.projections.models.grid.Missing.beq (α := α) missing (Gen.projections.models.grid.Missing.Tiff (some value))) = true then value else ((Gen.projections.models.grid_tiff.scaled (α := α)) value (Rs.idx scale sample) (Rs.idx offset sample)))
  some ({ width := width, height := height, samples := samples, values := values, west := west, south := south, east := east, north := north, res_x := res_x, res_y := res_y, geographic := geographic, desc := desc, unit := unit, missing := missing } : (Gen.projections.models.grid.Grid α))

end ProjModel
