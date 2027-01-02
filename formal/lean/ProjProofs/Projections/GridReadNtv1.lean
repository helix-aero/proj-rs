import ProjProofs.Projections.RestNtv1
import ProjProofs.Projections.GridLocate

/-! # NTv1: the grid returned is the header and the records of the file -/

namespace ProjModel.Gen.projections.gridshift.ReadJ4

open ProjModel.LotC ProjModel.Gen.projections.gridshift ProjModel.Gen.projections.gridshift.ntv1

/-- The big-endian double at byte `o` of an NTv1 file. -/
noncomputable def n1D (b : Array Int) (o : Int) : ℝ := ntv1.read_f64 (Rs.slice b o (o + 8))

/-- The header: degrees, longitudes negated (they are positive west in the file). -/
structure N1Header (b : Array Int) (g : ntv2.NtvGrid ℝ) : Prop where
  records : read_i32 (α := ℝ) (Rs.slice b 8 12) = 12
  south : g.extent.south = n1D b 24 * DEG_TO_RAD
  north : g.extent.north = n1D b 40 * DEG_TO_RAD
  east : g.extent.east = -n1D b 56 * DEG_TO_RAD
  west : g.extent.west = -n1D b 72 * DEG_TO_RAD
  res : g.extent.res_y = n1D b 88 * DEG_TO_RAD ∧ g.extent.res_x = n1D b 104 * DEG_TO_RAD
  ordered : g.extent.west < g.extent.east ∧ g.extent.south < g.extent.north

private theorem sub_slice (b : Array Int) (lo hi i j : Int) (h0 : 0 ≤ lo) (hi0 : 0 ≤ i) (hj : 0 ≤ j)
    (h : lo + j ≤ hi) : Rs.slice (Rs.slice b lo hi) i j = Rs.slice b (lo + i) (lo + j) := by
  unfold Rs.slice
  rw [Array.extract_extract]
  congr 1
  · omega
  · omega

private theorem castJ4 {c : Prop} [Decidable c] {a b : Int}
    (h : Except.mapError (fun (_ : Unit) => ()) (if c then Except.ok a else Except.error ()) = Except.ok b) :
    b = a ∧ c := by
  split at h
  · injection h with h; exact ⟨h.symm, ‹c›⟩
  · cases h

private theorem checkedJ4 {x y : Int} (h : Rs.okOr (Rs.checkedI 0 (2 ^ 64 - 1) x) () = Except.ok y) : y = x := by
  unfold Rs.checkedI Rs.okOr at h
  split at h
  · rename_i w hw
    split at hw
    · injection hw with hw
      injection h with h
      omega
    · cases hw
  · cases h

set_option maxRecDepth 100000 in
/-- **An accepted NTv1 file**: the header of the grid is the big-endian degrees of bytes 24 to 112, the file holds
`192 + 16 * width * height` bytes at least, and node `(row, col)`, counted west to east, is the record at byte
`192 + 16 * (row * width + width - 1 - col)`: latitude then longitude shift in seconds, the longitude negated. -/
theorem load_reads (bytes : Array Int) (g : ntv2.NtvGrid ℝ) (ok : ntv1.load bytes = .ok g) :
    N1Header bytes g ∧ 192 + 16 * (g.width * g.height) ≤ (bytes.size : Int) ∧
      g.samples.size = (g.width * g.height * 2).toNat ∧
      ∀ row col : Int, 0 ≤ row → row < g.height → 0 ≤ col → col < g.width →
        let o := 192 + 16 * (row * g.width + (g.width - 1 - col))
        Rs.idx g.samples ((row * g.width + col) * 2) = ntv1.f32_from_f64 (n1D bytes o * ARCSEC_TO_RAD) ∧
          Rs.idx g.samples ((row * g.width + col) * 2 + 1)
            = ntv1.f32_from_f64 (-n1D bytes (o + 8) * ARCSEC_TO_RAD) := by
  unfold ntv1.load at ok
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
  split at ok
  · cases ok
  rename_i hfirst
  have eH : (ntv1.HEADER (α := ℝ) : Int) = 192 := rfl
  have eR : (ntv1.RECORD (α := ℝ) : Int) = 16 := rfl
  rw [not_or, not_not, eH] at hfirst
  repeat' (split at ok <;> try (cases ok; done))
  rename_i hdim _ columns hcu _ rows hru _ rec hrec _ len hlen _ endv hend hfit _ grid hloop
  obtain ⟨e1, c1⟩ := castJ4 hcu
  obtain ⟨e2, c2⟩ := castJ4 hru
  simp only [← e1, ← e2] at *
  have e3 := checkedJ4 hrec
  subst rec
  have e4 := checkedJ4 hlen
  have e5 := checkedJ4 hend
  rw [e4, eR, eH] at e5
  subst endv
  injection ok with ok
  subst ok
  have hmul : 0 ≤ columns * rows := mul_nonneg c1.1 c2.1
  have hin : 192 + 16 * (columns * rows) ≤ (bytes.size : Int) := by
    rw [not_lt] at hfit
    simp only [Int.ofNat_eq_natCast] at hfit
    omega
  have f := ntv1.fill_nodesE7 (α := ℝ) (data := Rs.slice bytes (ntv1.HEADER (α := ℝ)) (192 + columns * rows * 16))
    (w := _) (h := _) (run := hloop) (hw := c1.1) (hh := c2.1) (g := ?g) (fg := ?fg) (gs := ?gs)
  case fg =>
    intro row sm t h
    split at h
    · cases h
    injection h with h
    exact ⟨_, ‹_›, h.symm⟩
  case gs =>
    intro row col sm t
    intro h record
    injection h with h
    exact h.symm
  have spec := Extent.try_new_spec _ _ _ _ _ _ _ _ ‹Extent.try_new _ _ _ _ _ _ _ = _›
  obtain ⟨⟨hwe, hsn, -, -⟩, -, w0, s0, e0, n0, rx0, ry0, -⟩ := spec
  have en : ∀ i j : Int, j = i + 8 → ntv1.read_f64 (α := ℝ) (Rs.slice bytes i j) = n1D bytes i := by
    intro i j h; unfold n1D; rw [h]
  refine ⟨⟨hfirst.2, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hin, f.1, ?_⟩
  · exact s0.trans (by rw [en 24 32 (by omega)])
  · exact n0.trans (by rw [en 40 48 (by omega)])
  · exact e0.trans (by rw [en 56 64 (by omega)])
  · exact w0.trans (by rw [en 72 80 (by omega)])
  · exact ry0.trans (by rw [en 88 96 (by omega)])
  · exact rx0.trans (by rw [en 104 112 (by omega)])
  · exact w0.trans_lt (hwe.trans_eq e0.symm)
  · exact s0.trans_lt (hsn.trans_eq n0.symm)
  intro row col hr0 hr1 hc0 hc1
  have hr1' : row < rows := hr1
  have hc1' : col < columns := hc1
  have hk0 : 0 ≤ row * columns + (columns - 1 - col) := by
    have := mul_nonneg hr0 c1.1; omega
  have hk1 : row * columns + (columns - 1 - col) + 1 ≤ columns * rows := by
    have := mul_le_mul_of_nonneg_right (show row + 1 ≤ rows by omega) c1.1
    rw [add_mul, one_mul, mul_comm rows] at this
    omega
  obtain ⟨v1, v2⟩ := f.2 row col hr0 hr1 hc0 hc1
  have sl : ∀ i j : Int, 0 ≤ i → 0 ≤ j → 192 + j ≤ 192 + columns * rows * 16 →
      Rs.slice (Rs.slice bytes (ntv1.HEADER (α := ℝ)) (192 + columns * rows * 16)) i j
        = Rs.slice bytes (192 + i) (192 + j) := by
    intro i j a b c
    rw [eH]; exact sub_slice bytes _ _ i j (by omega) a b c
  have a1 := sl ((row * columns + (columns - 1 - col)) * 16) ((row * columns + (columns - 1 - col)) * 16 + 8)
    (by omega) (by omega) (by omega)
  have a2 := sl ((row * columns + (columns - 1 - col)) * 16 + 8) ((row * columns + (columns - 1 - col)) * 16 + 16)
    (by omega) (by omega) (by omega)
  have eo : 192 + 16 * (row * columns + (columns - 1 - col))
      = 192 + (row * columns + (columns - 1 - col)) * 16 := by omega
  show Rs.idx grid ((row * columns + col) * 2)
        = ntv1.f32_from_f64 (n1D bytes (192 + 16 * (row * columns + (columns - 1 - col))) * ARCSEC_TO_RAD)
      ∧ Rs.idx grid ((row * columns + col) * 2 + 1)
        = ntv1.f32_from_f64 (-n1D bytes (192 + 16 * (row * columns + (columns - 1 - col)) + 8) * ARCSEC_TO_RAD)
  rw [eo]
  constructor
  · rw [v1, a1, en _ _ (by omega)]
  · rw [v2, a2, en _ _ (by omega), add_assoc]

end ProjModel.Gen.projections.gridshift.ReadJ4
