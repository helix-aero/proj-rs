import ProjProofs.LemmasC
import ProjModel.Gen.projections.gridshift.s06

/-! # Reading a sample of a grid held in memory: which cell, which scale -/

namespace ProjModel.Gen.projections.gridshift.ReadJ4

open ProjModel.LotC ProjModel.Gen.projections.gridshift

/-- The cell of `(sample, x, y)`: rows stored north to south are counted from the other end. -/
def cellOf (node : Node ℝ) (sample x y : Int) : Int :=
  (((if node.bottom_up = true then y else node.height - 1 - y) * node.width) + x) * node.spp + sample

/-- What the file's scale and offset of a band make of a stored number. The nodata value is left as it is. -/
noncomputable def scaled (node : Node ℝ) (sample : Int) (raw : ℝ) : ℝ :=
  if node.nodata = some raw then raw
  else match Rs.getO node.scale sample with
    | some s => raw * s + (Rs.getO node.offset sample).getD 0
    | none => raw

/-- A node held in memory whose array has one number per band of each pixel, with sizes of the `i32` and band ranges. -/
structure FlatOk (node : Node ℝ) (v : Array ℝ) : Prop where
  flat : node.samples = .Flat v
  width : 0 ≤ node.width ∧ node.width < 2 ^ 31
  height : 0 ≤ node.height ∧ node.height < 2 ^ 31
  size : (v.size : Int) = node.height * node.width * node.spp

/-- The cell of a pixel inside the grid is inside the array. -/
theorem cellOf_range (node : Node ℝ) (sample x y : Int) (hx : 0 ≤ x) (hxw : x < node.width) (hy : 0 ≤ y)
    (hyh : y < node.height) (hs : 0 ≤ sample) (hsp : sample < node.spp) :
    0 ≤ cellOf node sample x y ∧ cellOf node sample x y < node.height * node.width * node.spp := by
  unfold cellOf
  set r := if node.bottom_up = true then y else node.height - 1 - y with hr
  have r0 : 0 ≤ r := by rw [hr]; split <;> omega
  have r1 : r + 1 ≤ node.height := by rw [hr]; split <;> omega
  have a : 0 ≤ r * node.width := mul_nonneg r0 (by omega)
  have b : r * node.width + x + 1 ≤ node.height * node.width := by
    have := mul_le_mul_of_nonneg_right r1 (show 0 ≤ node.width by omega)
    rw [add_mul, one_mul] at this
    omega
  have c := mul_le_mul_of_nonneg_right b (show 0 ≤ node.spp by omega)
  rw [add_mul, one_mul] at c
  have d : 0 ≤ (r * node.width + x) * node.spp := mul_nonneg (by omega) (by omega)
  constructor <;> omega

/-- **Reading a sample inside the grid** always gives a value, the one of the cell `cellOf` with the band's scale and
offset applied: it never falls outside the array. -/
theorem value_cell (node : Node ℝ) (v : Array ℝ) (ok : FlatOk node v) (sample x y : Int) (hx : 0 ≤ x)
    (hxw : x < node.width) (hy : 0 ≤ y) (hyh : y < node.height) (hs : 0 ≤ sample) (hsp : sample < node.spp) :
    ∃ raw : ℝ, v[(cellOf node sample x y).toNat]? = some raw ∧
      node.value sample x y = some (scaled node sample raw) := by
  obtain ⟨c0, c1⟩ := cellOf_range node sample x y hx hxw hy hyh hs hsp
  have hlt : (cellOf node sample x y).toNat < v.size := by
    have := ok.size
    omega
  refine ⟨v[(cellOf node sample x y).toNat], Array.getElem?_eq_getElem hlt, ?_⟩
  have hw := ok.width
  have hh := ok.height
  set r := if node.bottom_up = true then y else node.height - 1 - y with hr
  have r0 : 0 ≤ r ∧ r < node.height := by rw [hr]; split <;> omega
  have get : tiles.Samples.get node.samples x r sample node.width node.spp
      = some v[(cellOf node sample x y).toNat] := by
    have e : ((r * node.width + x) * node.spp + sample) = cellOf node sample x y := rfl
    rw [ok.flat]
    unfold tiles.Samples.get
    simp only [Rs.getO]
    rw [e, Array.getElem?_eq_getElem hlt]
  unfold Node.value
  rw [if_neg (by omega), ← hr]
  simp only [if_pos (show 0 ≤ x ∧ x ≤ 2 ^ 64 - 1 by omega), if_pos (show 0 ≤ r ∧ r ≤ 2 ^ 64 - 1 by omega),
    if_pos (show 0 ≤ node.width ∧ node.width ≤ 2 ^ 64 - 1 by omega), Except.toOption, get, bind, Option.bind,
    pure]
  unfold scaled
  generalize v[(cellOf node sample x y).toNat] = raw
  have nd : ((Option.map (fun nodata : ℝ => decide ((decide (Num.eq raw nodata)) = true)) node.nodata).getD false) = true
      ↔ node.nodata = some raw := by
    cases node.nodata with
    | none => simp
    | some n => simp [num_eq, eq_comm]
  by_cases c : node.nodata = some raw
  · rw [if_pos (nd.mpr c), if_pos c]
  · rw [if_neg (fun h => c (nd.mp h)), if_neg c]
    cases Rs.getO node.scale sample with
    | none => rfl
    | some s => simp [f32_from_f64, zero_lit]; rfl

/-- **Rows stored north to south are read as their mirror image**: such a node and the south-to-north node whose rows
are those in reverse order give the same value at every pixel inside the grid. -/
theorem value_north_first (node flipped : Node ℝ) (v w : Array ℝ) (ok : FlatOk node v) (okf : FlatOk flipped w)
    (down : node.bottom_up = false) (up : flipped.bottom_up = true)
    (same : flipped.width = node.width ∧ flipped.height = node.height ∧ flipped.spp = node.spp ∧
      flipped.scale = node.scale ∧ flipped.offset = node.offset ∧ flipped.nodata = node.nodata)
    (rows : ∀ r x s : Int, 0 ≤ r → r < node.height → 0 ≤ x → x < node.width → 0 ≤ s → s < node.spp →
      w[((r * node.width + x) * node.spp + s).toNat]?
        = v[(((node.height - 1 - r) * node.width + x) * node.spp + s).toNat]?)
    (sample x y : Int) (hx : 0 ≤ x) (hxw : x < node.width) (hy : 0 ≤ y) (hyh : y < node.height) (hs : 0 ≤ sample)
    (hsp : sample < node.spp) : flipped.value sample x y = node.value sample x y := by
  obtain ⟨ew, eh, es, esc, eo, en⟩ := same
  obtain ⟨a, ha, va⟩ := value_cell node v ok sample x y hx hxw hy hyh hs hsp
  obtain ⟨b, hb, vb⟩ := value_cell flipped w okf sample x y hx (ew ▸ hxw) hy (eh ▸ hyh) hs (es ▸ hsp)
  have e : a = b := by
    have r := rows y x sample hy hyh hx hxw hs hsp
    have e1 : cellOf flipped sample x y = (y * node.width + x) * node.spp + sample := by
      unfold cellOf; rw [if_pos up, ew, es]
    have e2 : cellOf node sample x y = ((node.height - 1 - y) * node.width + x) * node.spp + sample := by
      unfold cellOf; rw [if_neg (by rw [down]; decide)]
    rw [← e1, ← e2, ha, hb] at r
    exact (Option.some.inj r).symm
  rw [va, vb, e]
  unfold scaled
  rw [esc, eo, en]

end ProjModel.Gen.projections.gridshift.ReadJ4
