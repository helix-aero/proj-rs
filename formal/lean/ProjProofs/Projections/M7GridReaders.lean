import ProjProofs.LemmasA
import ProjProofs.Reals
import ProjModel.Gen.projections.gridshift.ntv1.s00
import ProjModel.Gen.projections.gridshift.ntv2.s00
import ProjModel.Gen.projections.gridshift.tiles.s01
import ProjModel.Gen.projections.gridshift.s00
import ProjModel.Gen.projections.gridshift.geotiff.coded.s01
import ProjModel.Gen.projections.gridshift.geotiff.ifd.s00
import ProjModel.Gen.projections.gridshift.tiles.s05

/-! Grid files: the signature of each format, the byte order, and which samples and codings are read. -/

namespace ProjModel.Gen.projections.gridshift
open ProjModel ProjModel.LotA

variable {α : Type} [Num α]

theorem m7_prefix_head (a : Int) (l : List Int) (bytes : Array Int)
    (h : (a :: l).isPrefixOf bytes.toList = true) : bytes.toList.head? = some a := by
  rw [List.isPrefixOf_iff_prefix] at h
  obtain ⟨r, hr⟩ := h
  rw [← hr]; rfl

/-- The three binary signatures never fit the same file: what opens as NTv2 is neither NTv1 nor CTable2, and
what opens as NTv1 is not CTable2. -/
theorem m7_signatures_apart (bytes : Array Int) :
    (ntv2.is_ntv2 (α := α) bytes = true → ntv1.is_ntv1 (α := α) bytes = false ∧ is_ctable2 (α := α) bytes = false) ∧
    (ntv1.is_ntv1 (α := α) bytes = true → is_ctable2 (α := α) bytes = false) := by
  have n2 : ntv2.is_ntv2 (α := α) bytes = true → bytes.toList.head? = some 78 := by
    intro h
    unfold ntv2.is_ntv2 at h
    simp only [Bool.and_eq_true] at h
    exact m7_prefix_head _ _ _ h.1.2
  have n1 : ntv1.is_ntv1 (α := α) bytes = true → bytes.toList.head? = some 72 := by
    intro h
    unfold ntv1.is_ntv1 at h
    simp only [Bool.and_eq_true] at h
    exact m7_prefix_head _ _ _ h.1.1.2
  have ct : is_ctable2 (α := α) bytes = true → bytes.toList.head? = some 67 := by
    intro h
    unfold is_ctable2 at h
    exact m7_prefix_head _ _ _ h
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ?_⟩
  · by_contra c
    have := n1 (by simpa using c)
    rw [n2 h] at this; exact absurd this (by decide)
  · by_contra c
    have := ct (by simpa using c)
    rw [n2 h] at this; exact absurd this (by decide)
  · by_contra c
    have := ct (by simpa using c)
    rw [n1 h] at this; exact absurd this (by decide)

/-- A file taken for NTv1 has at least 160 bytes, and one taken for NTv2 at least 55: the bytes the test itself
reads are there. -/
theorem m7_signature_size (bytes : Array Int) :
    (ntv1.is_ntv1 (α := α) bytes = true → 160 ≤ bytes.size) ∧
    (ntv2.is_ntv2 (α := α) bytes = true → 55 ≤ bytes.size) := by
  constructor
  · intro h
    unfold ntv1.is_ntv1 at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have := h.1.1.1
    simp at this; omega
  · intro h
    unfold ntv2.is_ntv2 at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have := h.1.1
    simp at this; omega

/-- In an NTv2 file, a number in one byte order is the number in the other order of the same bytes turned round. -/
theorem m7_ntv2_orders (b0 b1 b2 b3 : Int) :
    ntv2.read_u32 (α := α) #[b0, b1, b2, b3] ntv2.Order.Big =
      ntv2.read_u32 (α := α) #[b3, b2, b1, b0] ntv2.Order.Little ∧
    ntv2.read_u32 (α := α) #[b0, b1, b2, b3] ntv2.Order.Little = Rs.leInt #[b0, b1, b2, b3] := by
  constructor <;> simp [ntv2.read_u32, Rs.slice, Id.run, pure]

/-- The same for the eight bytes of a real number; NTv1 always reads the big-endian order of NTv2. -/
theorem m7_real_orders (b0 b1 b2 b3 b4 b5 b6 b7 : Int) :
    ntv2.read_f64 (α := α) #[b0, b1, b2, b3, b4, b5, b6, b7] ntv2.Order.Big =
      ntv2.read_f64 (α := α) #[b7, b6, b5, b4, b3, b2, b1, b0] ntv2.Order.Little ∧
    ntv1.read_f64 (α := α) #[b0, b1, b2, b3, b4, b5, b6, b7] =
      ntv2.read_f64 (α := α) #[b0, b1, b2, b3, b4, b5, b6, b7] ntv2.Order.Big := by
  constructor <;> simp [ntv2.read_f64, ntv1.read_f64, Rs.slice, Id.run, pure]

/-- The number of records in an NTv1 file is a signed number of 32 bits, most significant byte first. -/
theorem m7_ntv1_i32 (b0 b1 b2 b3 : Int) :
    ntv1.read_i32 (α := α) #[b0, b1, b2, b3] = Rs.wrapI 32 (Rs.leInt #[b3, b2, b1, b0]) := by
  simp [ntv1.read_i32, Rs.slice, Id.run, pure]

/-- An NTv2 header has eleven records of sixteen bytes; an NTv1 header is one record longer. -/
theorem m7_headers :
    ntv2.HEADER (α := α) = 176 ∧ ntv1.HEADER (α := α) = 192 ∧
    ntv2.RECORD (α := α) = 16 ∧ ntv1.RECORD (α := α) = 16 ∧
    ntv1.HEADER (α := α) = ntv2.HEADER (α := α) + ntv1.RECORD (α := α) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A shift of 3600 seconds of arc is one degree in radians, in both NTv formats (real numbers, so without the
rounding to 32 bits). -/
theorem m7_arcseconds :
    ntv2.seconds_to_rad (3600 : ℝ) = Real.pi / 180 ∧
    3600 * ntv1.ARCSEC_TO_RAD (α := ℝ) = ntv1.DEG_TO_RAD (α := ℝ) ∧
    ARCSEC (α := ℝ) = ntv2.ARCSEC_TO_RAD (α := ℝ) := by
  refine ⟨?_, ?_, rfl⟩
  · change (3600 : ℝ) * (Real.pi / (180.0 : ℝ) / (3600.0 : ℝ)) = _
    norm_num; ring
  · change (3600 : ℝ) * (Real.pi / (180.0 : ℝ) / (3600.0 : ℝ)) = Real.pi / (180.0 : ℝ)
    norm_num; ring

/-- The name of a sub-grid keeps one character for each byte. -/
theorem m7_latin8_length (bytes : Array Int) : (ntv2.latin8 (α := α) bytes).length = bytes.size := by
  unfold ntv2.latin8; simp

/-- Work on a grid whose tiles are all in memory is run once: its answer, or its error, comes out unchanged, and
nothing is reported as changed. -/
theorem m7_with_tiles {T : Type} [Inhabited T] (body : Unit → Except Gen.engine.TransformError T)
    (read : Unit → Option T) :
    tiles.with_tiles (α := α) body = body () ∧ tiles.with_tiles_watch (α := α) body = (body (), false) ∧
    tiles.read_samples (α := α) read = read () := by
  refine ⟨rfl, rfl, ?_⟩
  unfold tiles.read_samples tiles.with_tiles
  cases read () <;> rfl

/-- The samples read are whole numbers of 16 or 32 bits, signed or not, and real numbers of 32 or 64 bits. -/
theorem m7_supported (format bits : Int) :
    geotiff.ifd.supported_sample (α := α) format bits = true ↔
      ((format = 1 ∨ format = 2) ∧ (bits = 16 ∨ bits = 32)) ∨ (format = 3 ∧ (bits = 32 ∨ bits = 64)) := by
  unfold geotiff.ifd.supported_sample
  split <;> simp_all
  omega

/-- A compression is never both decoded here and listed as one that is not; and PackBits, of code 32773, is
decoded whatever the kind of sample. -/
theorem m7_codings (c p bits format : Int) :
    (geotiff.coded.is_undecoded (α := α) c = true → geotiff.coded.coded_of (α := α) c p bits format = none) ∧
    (1 ≤ p → p ≤ 3 → geotiff.coded.coded_of (α := α) 32773 p bits format = some tiles.Coded.PackBits) := by
  constructor
  · intro h
    unfold geotiff.coded.is_undecoded at h
    simp only [decide_eq_true_eq] at h
    rcases h with rfl | rfl | rfl | rfl <;> rfl
  · intro h1 h3
    unfold geotiff.coded.coded_of
    simp [h1, h3]

/-- A predictor other than 1, 2 or 3 is refused with LZW and with PackBits. -/
theorem m7_bad_predictor (c p bits format : Int) (h : p < 1 ∨ 3 < p) :
    geotiff.coded.coded_of (α := α) c p bits format = none := by
  have n : ¬ (1 ≤ p ∧ p ≤ 3) := by omega
  unfold geotiff.coded.coded_of
  dsimp only
  split
  · simp_all
  · split <;> simp_all

/-- An image whose coding is not decoded here holds no usable value: it reads as infinite at every pixel, inside
the image or not, never as a plausible shift. -/
theorem m7_undecoded (x y sample width spp : Int) :
    (tiles.Samples.Undecoded : tiles.Samples α).get x y sample width spp = some Num.infinity := rfl

/-- In an image held in memory the bands of a pixel stand side by side, the pixels of a row after one another,
the rows after one another; past the end there is no value. -/
theorem m7_flat (v : Array α) (x y sample width spp : Int) :
    (tiles.Samples.Flat v).get x y sample width spp = Rs.getO v ((y * width + x) * spp + sample) := rfl

end ProjModel.Gen.projections.gridshift
