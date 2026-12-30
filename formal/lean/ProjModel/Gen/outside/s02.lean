-- Written by formal/extract from formal/extract/model/outside.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.fmath
import ProjModel.Gen.outside.s00
import ProjModel.Gen.projections.gridshift.geotiff.samples.s01
import ProjModel.Gen.projections.models.inflate
import ProjModel.Gen.projections.tiff_codec
import ProjModel.Gen.projections.tiff_codec.predictor
import ProjModel.Gen.simd.math.s00
import ProjModel.Gen.simd.math.s01

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.outside.Decoder.read_chunk {α : Type} [Num α] (self : Gen.outside.Decoder) (index : Int) : (Except Unit (Gen.outside.DecodingResult α)) := do
  let tiled := (Gen.outside.Decoder.get_tag_u32 (α := α) self Gen.outside.Tag.TileWidth).toOption.isSome
  let t'1 ← Gen.outside.Decoder.get_tag_u64_vec (α := α) self (if tiled = true then Gen.outside.Tag.TileOffsets else Gen.outside.Tag.StripOffsets)
  let offsets := t'1
  let t'2 ← Gen.outside.Decoder.get_tag_u64_vec (α := α) self (if tiled = true then Gen.outside.Tag.TileByteCounts else Gen.outside.Tag.StripByteCounts)
  let counts := t'2
  let t'3 ← Rs.okOr (Rs.getO offsets index) ()
  let from' := t'3
  let t'4 ← Rs.okOr (Rs.getO counts index) ()
  let len := t'4
  if (from' + len) > (Int.ofNat self.bytes.size) then
    throw ()
  let stored := Rs.slice self.bytes from' (from' + len)
  let compression := (Gen.outside.Decoder.get_tag_u32 (α := α) self Gen.outside.Tag.Compression).toOption.getD (1 : Int)
  let mut raw : (Array Int) := #[]
  if compression = (1 : Int) then
    raw := stored
  else
    let t'5 ← Rs.okOr ((Gen.projections.models.inflate.zlib_decode (α := α)) stored) ()
    raw := t'5
  let t'6 ← Gen.outside.Decoder.find_tag (α := α) self Gen.outside.Tag.BitsPerSample
  let t'7 ← (Gen.outside.first_of (α := α)) t'6
  let bits := t'7
  let t'8 ← Gen.outside.Decoder.find_tag (α := α) self Gen.outside.Tag.SampleFormat
  let t'9 ← (Gen.outside.first_of (α := α)) t'8
  let format := t'9
  let spp := (Gen.outside.Decoder.get_tag_u32 (α := α) self Gen.outside.Tag.SamplesPerPixel).toOption.getD (1 : Int)
  let planar := (Gen.outside.Decoder.get_tag_u32 (α := α) self Gen.outside.Tag.PlanarConfiguration).toOption.getD (1 : Int)
  let stride := if planar = (2 : Int) then (1 : Int) else spp
  let order := if self.big = true then Gen.projections.tiff_codec.ByteOrder.Big else Gen.projections.tiff_codec.ByteOrder.Little
  let (tile_w, tile_h) := Gen.outside.Decoder.chunk_dimensions (α := α) self
  let row_samples := tile_w * stride
  let row_bytes := row_samples * (Int.tdiv bits (8 : Int))
  let predictor := match (Gen.outside.Decoder.get_tag_u32 (α := α) self Gen.outside.Tag.Predictor).toOption.getD (1 : Int) with | 2 => Gen.projections.tiff_codec.predictor.Predictor.Horizontal | 3 => Gen.projections.tiff_codec.predictor.Predictor.Float | _ => Gen.projections.tiff_codec.predictor.Predictor.Plain
  let t'11 ← Gen.projections.tiff_codec.predictor.undo_predictor (α := α) raw row_bytes stride bits predictor order
  raw := t'11
  let t'12 ← (Gen.projections.gridshift.geotiff.samples.raw_samples (α := α)) raw format bits order
  let values := t'12
  let (data_w, data_h) := Gen.outside.Decoder.chunk_data_dimensions (α := α) self index
  let mut out : (Array α) := #[]
  for row in Rs.rangeI (0 : Int) data_h do
    for k in Rs.rangeI (0 : Int) (data_w * stride) do
      let t'13 ← Rs.okOr (Rs.getO values ((row * row_samples) + k)) ()
      out := out.push t'13
  return Gen.outside.DecodingResult.F32 out

@[nospecialize] def Gen.outside.Packet.sin_cos {α : Type} [Num α] (self : (Gen.outside.Packet α)) : ((Gen.outside.Packet α) × (Gen.outside.Packet α)) :=
  (let k := fun value => Gen.outside.Packet.splat_like (α := α) self value; let fast := Gen.outside.Packet.lt (α := α) (Gen.outside.Packet.abs (α := α) self) (k (Gen.simd.math.REDUCTION_LIMIT (α := α) : α)); let x := (Gen.outside.Packet.select (α := α)) fast self (k (0.0 : α)); let n := Gen.outside.Packet.round (α := α) (Gen.outside.Packet.mul (α := α) x (k (Gen.simd.math.TWO_OVER_PI (α := α) : α))); let r := Gen.outside.Packet.mul_add (α := α) (Gen.outside.Packet.neg (α := α) n) (k (Gen.simd.math.PIO2_HI (α := α) : α)) x; let r'1 := Gen.outside.Packet.mul_add (α := α) (Gen.outside.Packet.neg (α := α) n) (k (Gen.simd.math.PIO2_MID (α := α) : α)) r; let r'2 := Gen.outside.Packet.mul_add (α := α) (Gen.outside.Packet.neg (α := α) n) (k (Gen.simd.math.PIO2_LO (α := α) : α)) r'1; let z := Gen.outside.Packet.mul (α := α) r'2 r'2; let p := (Gen.simd.math.estrin4 (α := α)) z #[(Gen.simd.math.S2 (α := α) : α), (Gen.simd.math.S3 (α := α) : α), (Gen.simd.math.S4 (α := α) : α), (Gen.simd.math.S5 (α := α) : α), (Gen.simd.math.S6 (α := α) : α)]; let sin_r := Gen.outside.Packet.mul_add (α := α) (Gen.outside.Packet.mul (α := α) z r'2) (Gen.outside.Packet.mul_add (α := α) z p (k (Gen.simd.math.S1 (α := α) : α))) r'2; let w2 := Gen.outside.Packet.mul (α := α) z z; let q1 := Gen.outside.Packet.mul_add (α := α) z (Gen.outside.Packet.mul_add (α := α) z (k (Gen.simd.math.C3 (α := α) : α)) (k (Gen.simd.math.C2 (α := α) : α))) (k (Gen.simd.math.C1 (α := α) : α)); let q2 := Gen.outside.Packet.mul_add (α := α) z (Gen.outside.Packet.mul_add (α := α) z (k (Gen.simd.math.C6 (α := α) : α)) (k (Gen.simd.math.C5 (α := α) : α))) (k (Gen.simd.math.C4 (α := α) : α)); let poly := Gen.outside.Packet.mul_add (α := α) (Gen.outside.Packet.mul (α := α) z q1) (k (1.0 : α)) (Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.mul (α := α) w2 w2) q2); let hz := Gen.outside.Packet.mul (α := α) (k (0.5 : α)) z; let w := Gen.outside.Packet.sub (α := α) (k (1.0 : α)) hz; let cos_r := Gen.outside.Packet.add (α := α) w (Gen.outside.Packet.add (α := α) (Gen.outside.Packet.sub (α := α) (Gen.outside.Packet.sub (α := α) (k (1.0 : α)) w) hz) (Gen.outside.Packet.mul (α := α) z poly)); let odd := Gen.outside.Packet.integer_bit_mask (α := α) n (63 : Int); let negative_sin := Gen.outside.Packet.integer_bit_mask (α := α) n (62 : Int); let negative_cos := Gen.outside.Packet.integer_bit_mask (α := α) (Gen.outside.Packet.add (α := α) n (k (1.0 : α))) (62 : Int); let sin := (Gen.outside.Packet.select (α := α)) odd cos_r sin_r; let sin'3 := (Gen.outside.Packet.select (α := α)) negative_sin (Gen.outside.Packet.neg (α := α) sin) sin; let cos := (Gen.outside.Packet.select (α := α)) odd sin_r cos_r; let cos'4 := (Gen.outside.Packet.select (α := α)) negative_cos (Gen.outside.Packet.neg (α := α) cos) cos; let tiny := Gen.outside.Packet.lt (α := α) (Gen.outside.Packet.abs (α := α) x) (k (7.450580596923828e-9 : α)); let sin'5 := (Gen.outside.Packet.select (α := α)) tiny x sin'3; let bad := Gen.outside.PacketMask.not (α := α) fast; ((Gen.simd.math.patch (α := α)) self sin'5 bad (fun (x : α) => Num.sin x), (Gen.simd.math.patch (α := α)) self cos'4 bad (fun (x : α) => Num.cos x)))

@[nospecialize] def Gen.outside.Packet.atan {α : Type} [Num α] (self : (Gen.outside.Packet α)) : (Gen.outside.Packet α) := Id.run do
  let k := fun value => Gen.outside.Packet.splat_like (α := α) self value
  let one := k (1.0 : α)
  let t := Gen.outside.Packet.abs (α := α) self
  if (Gen.outside.PacketMask.all (α := α) (Gen.outside.Packet.lt (α := α) t (k (Gen.simd.math.ATAN_SMALL (α := α) : α)))) = true then
    return (Gen.simd.math.atan_rational (α := α)) self
  let not_big := Gen.outside.Packet.le (α := α) t (k (Gen.simd.math.TAN_3PI_8 (α := α) : α))
  let not_small := Gen.outside.Packet.ge (α := α) t (k (Gen.simd.math.ATAN_SMALL (α := α) : α))
  let num := (Gen.outside.Packet.select (α := α)) not_small ((Gen.outside.Packet.select (α := α)) not_big (Gen.outside.Packet.sub (α := α) t one) (Gen.outside.Packet.neg (α := α) one)) t
  let den := (Gen.outside.Packet.select (α := α)) not_small ((Gen.outside.Packet.select (α := α)) not_big (Gen.outside.Packet.add (α := α) t one) t) one
  let base := (Gen.outside.Packet.select (α := α)) not_big (k (Rs.fracPi4 : α)) (k (Rs.fracPi2 : α))
  let base'1 := (Gen.outside.Packet.select (α := α)) not_small base (k (0.0 : α))
  let low := (Gen.outside.Packet.select (α := α)) not_big (k ((Gen.simd.math.PIO2_MID (α := α) : α) * (0.5 : α))) (k (Gen.simd.math.PIO2_MID (α := α) : α))
  let low'2 := (Gen.outside.Packet.select (α := α)) not_small low (k (0.0 : α))
  return Gen.outside.Packet.copysign (α := α) (Gen.outside.Packet.add (α := α) (Gen.outside.Packet.add (α := α) ((Gen.simd.math.atan_rational (α := α)) (Gen.outside.Packet.div (α := α) num den)) low'2) base'1) self

@[nospecialize] def Gen.outside.Packet.atan2 {α : Type} [Num α] (self : (Gen.outside.Packet α)) (x : (Gen.outside.Packet α)) : (Gen.outside.Packet α) :=
  (let k := fun value => Gen.outside.Packet.splat_like (α := α) self value; let fast := Gen.outside.PacketMask.and (α := α) (Gen.outside.Packet.is_finite (α := α) self) (Gen.outside.Packet.is_finite (α := α) x); let ay := Gen.outside.Packet.abs (α := α) self; let ax := Gen.outside.Packet.abs (α := α) x; let swap := Gen.outside.Packet.gt (α := α) ay ax; let num := (Gen.outside.Packet.select (α := α)) swap ax ay; let den := (Gen.outside.Packet.select (α := α)) swap ay ax; let both_zero := Gen.outside.PacketMask.and (α := α) (Gen.outside.Packet.eq (α := α) ay (k (0.0 : α))) (Gen.outside.Packet.eq (α := α) ax (k (0.0 : α))); let t := (Gen.outside.Packet.select (α := α)) both_zero (k (0.0 : α)) (Gen.outside.Packet.div (α := α) num den); let not_small := Gen.outside.Packet.ge (α := α) t (k (Gen.simd.math.ATAN_SMALL (α := α) : α)); let z := Gen.outside.Packet.div (α := α) ((Gen.outside.Packet.select (α := α)) not_small (Gen.outside.Packet.sub (α := α) t (k (1.0 : α))) t) ((Gen.outside.Packet.select (α := α)) not_small (Gen.outside.Packet.add (α := α) t (k (1.0 : α))) (k (1.0 : α))); let low := (Gen.outside.Packet.select (α := α)) not_small (k ((Gen.simd.math.PIO2_MID (α := α) : α) * (0.5 : α))) (k (0.0 : α)); let high := (Gen.outside.Packet.select (α := α)) not_small (k (Rs.fracPi4 : α)) (k (0.0 : α)); let angle := Gen.outside.Packet.add (α := α) (Gen.outside.Packet.add (α := α) ((Gen.simd.math.atan_rational (α := α)) z) low) high; let x_negative := Gen.outside.Packet.sign_mask (α := α) x; let negated := Gen.outside.Packet.neg (α := α) angle; let signed := (Gen.outside.Packet.select (α := α)) swap ((Gen.outside.Packet.select (α := α)) x_negative angle negated) ((Gen.outside.Packet.select (α := α)) x_negative negated angle); let base_high := (Gen.outside.Packet.select (α := α)) swap (k (Gen.simd.math.PIO2_HI (α := α) : α)) ((Gen.outside.Packet.select (α := α)) x_negative (k (Gen.simd.math.PI_HI (α := α) : α)) (k (0.0 : α))); let base_low := (Gen.outside.Packet.select (α := α)) swap (k (Gen.simd.math.PIO2_MID (α := α) : α)) ((Gen.outside.Packet.select (α := α)) x_negative (k (Gen.simd.math.PI_LO (α := α) : α)) (k (0.0 : α))); let result := Gen.outside.Packet.add (α := α) (Gen.outside.Packet.add (α := α) signed base_low) base_high; (Gen.simd.math.patch2 (α := α)) self x (Gen.outside.Packet.copysign (α := α) result self) (Gen.outside.PacketMask.not (α := α) fast) (fun (x y : α) => Num.atan2 x y))

@[nospecialize] def Gen.outside.Packet.exp {α : Type} [Num α] (self : (Gen.outside.Packet α)) : (Gen.outside.Packet α) :=
  (let k := fun value => Gen.outside.Packet.splat_like (α := α) self value; let fast := Gen.outside.Packet.le (α := α) (Gen.outside.Packet.abs (α := α) self) (k (700.0 : α)); let x := (Gen.outside.Packet.select (α := α)) fast self (k (0.0 : α)); let n := Gen.outside.Packet.round (α := α) (Gen.outside.Packet.mul (α := α) x (k (Gen.simd.math.INV_LN2 (α := α) : α))); let r := Gen.outside.Packet.mul_add (α := α) (Gen.outside.Packet.neg (α := α) n) (k (Gen.simd.math.LN2_HI (α := α) : α)) x; let r'1 := Gen.outside.Packet.mul_add (α := α) (Gen.outside.Packet.neg (α := α) n) (k (Gen.simd.math.LN2_LO (α := α) : α)) r; (Gen.simd.math.patch (α := α)) self (Gen.outside.Packet.scale_pow2 (α := α) ((Gen.simd.math.exp_reduced (α := α)) r'1) n) (Gen.outside.PacketMask.not (α := α) fast) (fun (x : α) => Num.exp x))

@[nospecialize] def Gen.outside.Packet.log {α : Type} [Num α] (self : (Gen.outside.Packet α)) : (Gen.outside.Packet α) :=
  (let k := fun value => Gen.outside.Packet.splat_like (α := α) self value; let fast := (Gen.simd.math.positive_normal (α := α)) self; let x := (Gen.outside.Packet.select (α := α)) fast self (k (1.0 : α)); let (m, e) := (Gen.simd.math.centered_mantissa (α := α)) x; let f := Gen.outside.Packet.sub (α := α) m (k (1.0 : α)); let p := (Gen.simd.math.estrin5 (α := α)) f (Gen.simd.math.LOG_P (α := α) : (Array α)); let q := (Gen.simd.math.estrin5_monic (α := α)) f (Gen.simd.math.LOG_Q (α := α) : (Array α)); let f2 := Gen.outside.Packet.mul (α := α) f f; let ratio := Gen.outside.Packet.div (α := α) (Gen.outside.Packet.mul (α := α) (Gen.outside.Packet.mul (α := α) f2 f) p) q; let result := Gen.outside.Packet.mul_add (α := α) e (k (Gen.simd.math.LN2_LO (α := α) : α)) ratio; let result'1 := Gen.outside.Packet.add (α := α) result (Gen.outside.Packet.mul_add (α := α) (Gen.outside.Packet.neg (α := α) f2) (k (0.5 : α)) f); let result'2 := Gen.outside.Packet.mul_add (α := α) e (k (Gen.simd.math.LN2_HI (α := α) : α)) result'1; (Gen.simd.math.patch (α := α)) self result'2 (Gen.outside.PacketMask.not (α := α) fast) (fun (x : α) => Num.ln x))

@[nospecialize] def Gen.outside.Packet.atanh {α : Type} [Num α] (self : (Gen.outside.Packet α)) : (Gen.outside.Packet α) := Id.run do
  let k := fun value => Gen.outside.Packet.splat_like (α := α) self value
  let one := k (1.0 : α)
  if (Gen.outside.PacketMask.all (α := α) (Gen.outside.Packet.lt (α := α) (Gen.outside.Packet.abs (α := α) self) (k (Gen.simd.math.SERIES_LIMIT (α := α) : α)))) = true then
    let z := Gen.outside.Packet.mul (α := α) self self
    let mut q := k (Rs.idx (Gen.fmath.ATANH_TAIL (α := α) : (Array α)) (11 : Int))
    for coefficient in (Rs.slice (Gen.fmath.ATANH_TAIL (α := α) : (Array α)) (0 : Int) (11 : Int)).reverse do
      q := Gen.outside.Packet.mul_add (α := α) z q (k coefficient)
    return Gen.outside.Packet.mul_add (α := α) (Gen.outside.Packet.mul (α := α) self z) q self
  let ax := Gen.outside.Packet.abs (α := α) self
  let fast := Gen.outside.Packet.lt (α := α) ax one
  let a := (Gen.outside.Packet.select (α := α)) fast ax (k (0.5 : α))
  let u := Gen.outside.Packet.div (α := α) (Gen.outside.Packet.add (α := α) a a) (Gen.outside.Packet.sub (α := α) one a)
  let arg := Gen.outside.Packet.add (α := α) one u
  let value := Gen.outside.Packet.mul (α := α) (k (0.5 : α)) ((Gen.simd.math.log1p_from (α := α)) u arg (Gen.outside.Packet.log (α := α) arg))
  let tiny := Gen.outside.Packet.lt (α := α) a (k (3.725290298461914e-9 : α))
  let value'1 := (Gen.outside.Packet.select (α := α)) tiny a value
  return (Gen.simd.math.patch (α := α)) self (Gen.outside.Packet.copysign (α := α) value'1 self) (Gen.outside.PacketMask.not (α := α) fast) (fun (x : α) => Num.atanh x)

@[nospecialize] def Gen.outside.Packet.hypot {α : Type} [Num α] (self : (Gen.outside.Packet α)) (other : (Gen.outside.Packet α)) : (Gen.outside.Packet α) :=
  (let k := fun value => Gen.outside.Packet.splat_like (α := α) self value; let a := Gen.outside.Packet.abs (α := α) self; let b := Gen.outside.Packet.abs (α := α) other; let big := Gen.outside.Packet.max' (α := α) a b; let fast := Gen.outside.PacketMask.and (α := α) (Gen.outside.PacketMask.and (α := α) (Gen.outside.PacketMask.and (α := α) (Gen.outside.Packet.is_finite (α := α) a) (Gen.outside.Packet.is_finite (α := α) b)) (Gen.outside.Packet.lt (α := α) big (k (1.0e150 : α)))) (Gen.outside.PacketMask.or (α := α) (Gen.outside.Packet.gt (α := α) big (k (1.0e-150 : α))) (Gen.outside.Packet.eq (α := α) big (k (0.0 : α)))); let small := Gen.outside.Packet.min' (α := α) a b; (Gen.simd.math.patch2 (α := α)) self other (Gen.outside.Packet.sqrt (α := α) (Gen.outside.Packet.mul_add (α := α) big big (Gen.outside.Packet.mul (α := α) small small))) (Gen.outside.PacketMask.not (α := α) fast) (fun (x y : α) => Num.hypot x y))

@[nospecialize] def Gen.outside.Packet.powf {α : Type} [Num α] (self : (Gen.outside.Packet α)) (y : (Gen.outside.Packet α)) : (Gen.outside.Packet α) :=
  (let k := fun value => Gen.outside.Packet.splat_like (α := α) self value; let positive := (Gen.simd.math.positive_normal (α := α)) self; let x := (Gen.outside.Packet.select (α := α)) positive self (k (1.0 : α)); let (log_hi, log_lo) := (Gen.simd.math.log_dd (α := α)) x; let z_hi := Gen.outside.Packet.mul (α := α) y log_hi; let z_lo := Gen.outside.Packet.add (α := α) (Gen.outside.Packet.mul_add (α := α) y log_hi (Gen.outside.Packet.neg (α := α) z_hi)) (Gen.outside.Packet.mul (α := α) y log_lo); let fast := Gen.outside.PacketMask.and (α := α) (Gen.outside.PacketMask.and (α := α) positive (Gen.outside.Packet.is_finite (α := α) y)) (Gen.outside.Packet.le (α := α) (Gen.outside.Packet.abs (α := α) z_hi) (k (700.0 : α))); let z_hi'1 := (Gen.outside.Packet.select (α := α)) fast z_hi (k (0.0 : α)); let n := Gen.outside.Packet.round (α := α) (Gen.outside.Packet.mul (α := α) z_hi'1 (k (Gen.simd.math.INV_LN2 (α := α) : α))); let r := Gen.outside.Packet.mul_add (α := α) (Gen.outside.Packet.neg (α := α) n) (k (Gen.simd.math.LN2_HI (α := α) : α)) z_hi'1; let r'2 := Gen.outside.Packet.add (α := α) (Gen.outside.Packet.mul_add (α := α) (Gen.outside.Packet.neg (α := α) n) (k (Gen.simd.math.LN2_LO (α := α) : α)) r) ((Gen.outside.Packet.select (α := α)) fast z_lo (k (0.0 : α))); (Gen.simd.math.patch2 (α := α)) self y (Gen.outside.Packet.scale_pow2 (α := α) ((Gen.simd.math.exp_reduced (α := α)) r'2) n) (Gen.outside.PacketMask.not (α := α) fast) (fun (x y : α) => Num.powf x y))

@[nospecialize] def Gen.outside.Packet.asinh {α : Type} [Num α] (self : (Gen.outside.Packet α)) : (Gen.outside.Packet α) := Id.run do
  let k := fun value => Gen.outside.Packet.splat_like (α := α) self value
  let one := k (1.0 : α)
  if (Gen.outside.PacketMask.all (α := α) (Gen.outside.Packet.lt (α := α) (Gen.outside.Packet.abs (α := α) self) (k (Gen.simd.math.SERIES_LIMIT (α := α) : α)))) = true then
    let z := Gen.outside.Packet.mul (α := α) self self
    let mut p := k (Rs.idx (Gen.fmath.ASINH_SERIES (α := α) : (Array α)) (10 : Int))
    for coefficient in (Rs.slice (Gen.fmath.ASINH_SERIES (α := α) : (Array α)) (0 : Int) (10 : Int)).reverse do
      p := Gen.outside.Packet.mul_add (α := α) z p (k coefficient)
    return Gen.outside.Packet.mul_add (α := α) (Gen.outside.Packet.mul (α := α) self z) p self
  let ax := Gen.outside.Packet.abs (α := α) self
  let fast := Gen.outside.Packet.lt (α := α) ax (k (1.0e150 : α))
  let a := (Gen.outside.Packet.select (α := α)) fast ax one
  let small := Gen.outside.Packet.lt (α := α) a (k (2.0 : α))
  let t := Gen.outside.Packet.mul (α := α) a a
  let u := Gen.outside.Packet.add (α := α) a (Gen.outside.Packet.div (α := α) t (Gen.outside.Packet.add (α := α) one (Gen.outside.Packet.sqrt (α := α) (Gen.outside.Packet.add_one (α := α) t))))
  let wide := Gen.outside.Packet.add (α := α) (Gen.outside.Packet.mul (α := α) (k (2.0 : α)) a) (Gen.outside.Packet.div (α := α) one (Gen.outside.Packet.add (α := α) (Gen.outside.Packet.sqrt (α := α) (Gen.outside.Packet.add_one (α := α) t)) a))
  let arg := (Gen.outside.Packet.select (α := α)) small (Gen.outside.Packet.add (α := α) one u) wide
  let log := Gen.outside.Packet.log (α := α) arg
  let value := (Gen.outside.Packet.select (α := α)) small ((Gen.simd.math.log1p_from (α := α)) u arg log) log
  let tiny := Gen.outside.Packet.lt (α := α) a (k (3.725290298461914e-9 : α))
  let value'1 := (Gen.outside.Packet.select (α := α)) tiny a value
  return (Gen.simd.math.patch (α := α)) self (Gen.outside.Packet.copysign (α := α) value'1 self) (Gen.outside.PacketMask.not (α := α) fast) (fun (x : α) => Num.asinh x)

@[nospecialize] def Gen.outside.Packet.tan {α : Type} [Num α] (self : (Gen.outside.Packet α)) : (Gen.outside.Packet α) :=
  (let (sin, cos) := Gen.outside.Packet.sin_cos (α := α) self; Gen.outside.Packet.div (α := α) sin cos)

end ProjModel
