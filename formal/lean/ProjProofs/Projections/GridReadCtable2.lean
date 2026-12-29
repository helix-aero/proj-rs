import ProjProofs.LemmasC
import ProjProofs.Projections.GridLocate
import ProjModel.Gen.projections.gridshift.s06

/-! # CTable2 horizontal grids: what an accepted file is turned into -/

namespace ProjModel.Gen.projections.gridshift.ReadJ4

open ProjModel.LotC ProjModel.Gen.projections.gridshift

/-- The little-endian double whose eight bytes start at `o`. -/
noncomputable def leD (b : Array Int) (o : Int) : ℝ := Num.ofBits (Rs.leInt (Rs.slice b o (o + 8)))

/-- The little-endian float whose four bytes start at `o`. -/
noncomputable def leS (b : Array Int) (o : Int) : ℝ := Num.ofBits32 (Rs.leInt (Rs.slice b o (o + 4)))

/-- The little-endian signed 32 bit integer at `o`. -/
def leI (b : Array Int) (o : Int) : Int := Rs.wrapI 32 (Rs.leInt (Rs.slice b o (o + 4)))

private theorem le_f64_ok (b : Array Int) (o : Int) (v : ℝ) (h : le_f64 b o = .ok v) : v = leD b o := by
  unfold le_f64 Rs.okOr at h
  by_cases c : o ≤ o + 8 ∧ o + 8 ≤ Int.ofNat b.size
  · rw [if_pos c] at h; injection h with h; exact h.symm
  · rw [if_neg c] at h; cases h

private theorem le_f32_ok (b : Array Int) (o : Int) (v : ℝ) (h : le_f32 b o = .ok v) : v = leS b o := by
  unfold le_f32 Rs.okOr at h
  by_cases c : o ≤ o + 4 ∧ o + 4 ≤ Int.ofNat b.size
  · rw [if_pos c] at h; injection h with h; exact h.symm
  · rw [if_neg c] at h; cases h

private theorem le_i32_ok (b : Array Int) (o : Int) (v : Int) (h : le_i32 (α := ℝ) b o = .ok v) : v = leI b o := by
  unfold le_i32 Rs.okOr at h
  by_cases c : o ≤ o + 4 ∧ o + 4 ≤ Int.ofNat b.size
  · rw [if_pos c] at h; injection h with h; exact h.symm
  · rw [if_neg c] at h; cases h

private theorem wrap32_le (x : Int) : Rs.wrapI 32 x < 2 ^ 31 := by
  unfold Rs.wrapI
  simp only
  have h1 := Int.emod_lt_of_pos x (show (0 : Int) < 2 ^ 32 by norm_num)
  split <;> omega

private theorem slice_tail (b : Array Int) (lo i j : Int) (h0 : 0 ≤ lo) (hi0 : 0 ≤ i) (hj : 0 ≤ j)
    (h : lo + j ≤ b.size) : Rs.slice (Rs.slice b lo (Int.ofNat b.size)) i j = Rs.slice b (lo + i) (lo + j) := by
  unfold Rs.slice
  rw [Array.extract_extract]
  congr 1
  · omega
  · simp only [Int.ofNat_eq_natCast, Int.toNat_natCast]; omega

private theorem insert_single_ct {α : Type} [Num α] (node : Node α) (hp : node.parent_name = "")
    (hn : node.grid_name = "") (hm : node.meta' = #[]) (hi : node.inherit = none) :
    GridSet.insert (GridSet.fresh (α := α)) node Attach.Extent
      = { nodes := #[node], roots := #[0], first_root := some 0, null := false } := by
  cases node
  simp only at hp hn hm hi
  subst hp hn hm hi
  unfold GridSet.insert GridSet.fresh GridSet.note_root Node.own_meta
  simp [Rs.mapGet, Id.run, pure, bind]

/-- What the header of an accepted CTable2 file satisfies: west and south in radians at bytes 96 and 104, the steps at
112 and 120, the number of columns and rows at 128 and 132. -/
structure CtHeader (b : Array Int) : Prop where
  cols : 2 ≤ leI b 128
  rows : 2 ≤ leI b 132
  west : |leD b 96| ≤ 4 * Real.pi
  south : |leD b 104| ≤ Real.pi + 1.0e-5
  steps : 1.0e-10 < leD b 112 ∧ 1.0e-10 < leD b 120
  length : 160 + leI b 128 * leI b 132 * 8 ≤ (b.size : Int)

/-- The one node of an accepted CTable2 file. The north edge is stated for square cells only. -/
structure CtNode (b : Array Int) (node : Node ℝ) : Prop where
  width : node.width = leI b 128
  height : node.height = leI b 132
  west : node.extent.west = leD b 96
  south : node.extent.south = leD b 104
  east : node.extent.east = leD b 96 + leD b 112 * ((leI b 128 : ℝ) - 1)
  north : leD b 112 = leD b 120 → node.extent.north = leD b 104 + leD b 120 * ((leI b 132 : ℝ) - 1)
  res : node.extent.res_x = leD b 112 ∧ node.extent.res_y = leD b 120
  south_up : node.bottom_up = true
  layout : node.spp = 2 ∧ node.scale = #[] ∧ node.offset = #[] ∧ node.nodata = none ∧ node.vertical = none
  horizontal : node.horizontal = some { lat := 1, lon := 0, to_radian := 1.0, positive_east := false }
  samples : ∃ v : Array ℝ, node.samples = .Flat v ∧ (v.size : Int) = 2 * (leI b 128 * leI b 132) ∧
    ∀ i : ℕ, (i : Int) < leI b 128 * leI b 132 →
      v[2 * i]? = some (leS b (160 + i * 8)) ∧ v[2 * i + 1]? = some (leS b (160 + i * 8 + 4))

set_option maxRecDepth 100000 in
/-- **An accepted CTable2 file**: the header is in range, the file holds `160 + 8 * columns * rows` bytes at least, and
the set is one south-up node whose node `i` is the pair of little-endian floats at byte `160 + 8 i`, longitude shift
first (west positive) then latitude shift. -/
theorem from_ctable2_reads (b : Array Int) (set : GridSet ℝ) (h : GridSet.from_ctable2 b = .ok set) :
    CtHeader b ∧ ∃ node : Node ℝ, set = { nodes := #[node], roots := #[0], first_root := some 0, null := false } ∧
      CtNode b node := by
  unfold GridSet.from_ctable2 at h
  simp only [except_pure, except_throw, except_bind_ok, except_bind_error] at h
  split at h
  · cases h
  obtain ⟨x0, hx0, h⟩ := bind_eq_ok h
  obtain ⟨y0, hy0, h⟩ := bind_eq_ok h
  obtain ⟨dx, hdx, h⟩ := bind_eq_ok h
  obtain ⟨dy, hdy, h⟩ := bind_eq_ok h
  obtain ⟨cols, hc, h⟩ := bind_eq_ok h
  obtain ⟨rows, hr, h⟩ := bind_eq_ok h
  have ehx0 := le_f64_ok _ _ _ hx0
  subst ehx0
  have ehy0 := le_f64_ok _ _ _ hy0
  subst ehy0
  have ehdx := le_f64_ok _ _ _ hdx
  subst ehdx
  have ehdy := le_f64_ok _ _ _ hdy
  subst ehdy
  have ehc := le_i32_ok _ _ _ hc
  subst ehc
  have ehr := le_i32_ok _ _ _ hr
  subst ehr
  split at h
  · cases h
  rename_i hdom
  simp only [not_or, num_le, num_gt, num_abs, not_lt, not_le] at hdom
  obtain ⟨⟨⟨⟨⟨hcp, hrp⟩, hwest⟩, hsouth⟩, hxs⟩, hys⟩ := hdom
  have hwu : leI b 128 < 2 ^ 31 := wrap32_le _
  have hhu : leI b 132 < 2 ^ 31 := wrap32_le _
  have hmul : 0 ≤ leI b 128 * leI b 132 := mul_nonneg (le_of_lt hcp) (le_of_lt hrp)
  have hmul' : leI b 128 * leI b 132 ≤ 2 ^ 31 * 2 ^ 31 :=
    mul_le_mul (le_of_lt hwu) (le_of_lt hhu) (le_of_lt hrp) (by norm_num)
  obtain ⟨count, hcount, h⟩ := bind_eq_ok h
  have ec : count = leI b 128 * leI b 132 := by
    rw [if_pos (show 0 ≤ leI b 128 ∧ leI b 128 ≤ 2 ^ 64 - 1 from ⟨le_of_lt hcp, by omega⟩),
      if_pos (show 0 ≤ leI b 132 ∧ leI b 132 ≤ 2 ^ 64 - 1 from ⟨le_of_lt hrp, by omega⟩)] at hcount
    simp only [Except.toOption, Option.bind, Rs.checkedI] at hcount
    rw [if_pos ⟨hmul, by omega⟩] at hcount
    injection hcount with e; exact e.symm
  obtain ⟨data, hdata, h⟩ := bind_eq_ok h
  have hd : 160 ≤ (b.size : Int) ∧ data = Rs.slice b 160 (Int.ofNat b.size) := by
    unfold Rs.okOr at hdata
    by_cases c : (160 : Int) ≤ Int.ofNat b.size ∧ Int.ofNat b.size ≤ Int.ofNat b.size
    · rw [if_pos c] at hdata
      injection hdata with e; exact ⟨c.1, e.symm⟩
    · rw [if_neg c] at hdata; cases hdata
  obtain ⟨h160, rfl⟩ := hd
  obtain ⟨needed, hneed, h⟩ := bind_eq_ok h
  have en : needed = count * 8 := by
    unfold Rs.checkedI Rs.okOr at hneed
    split at hneed
    · rename_i w hw
      split at hw
      · injection hw with hw
        injection hneed with e
        omega
      · cases hw
    · cases hneed
  split at h
  · cases h
  rename_i hlen
  have hsize : ((Rs.slice b 160 (Int.ofNat b.size)).size : Int) = b.size - 160 := by
    simp only [Rs.slice, Array.size_extract, Int.ofNat_eq_natCast, Int.toNat_natCast]
    omega
  have hlen' : 160 + count * 8 ≤ (b.size : Int) := by
    simp only [Int.ofNat_eq_natCast] at hlen hsize
    omega
  obtain ⟨samples, hs, h⟩ := bind_eq_ok h
  have hcount0 : 0 ≤ count := by omega
  have hsm : (samples.size : Int) = 2 * count ∧ ∀ i : ℕ, (i : Int) < count →
      samples[2 * i]? = some (leS b (160 + i * 8)) ∧ samples[2 * i + 1]? = some (leS b (160 + i * 8 + 4)) := by
    refine range_inv_e 0 count hcount0 _ samples _
      (fun k (v : Array ℝ) => (v.size : Int) = 2 * k ∧ ∀ i : ℕ, (i : Int) < k →
        v[2 * i]? = some (leS b (160 + i * 8)) ∧ v[2 * i + 1]? = some (leS b (160 + i * 8 + 4)))
      _ ⟨by simp, fun i hi => by omega⟩ (fun _ x => x) ?_ hs
    intro k v t hk0 hk1 ⟨hsz, hall⟩ hf
    obtain ⟨lon, hlon, hf⟩ := bind_eq_ok hf
    obtain ⟨lat, hlat, hf⟩ := bind_eq_ok hf
    injection hf with hf
    subst hf
    have e1 : lon = leS b (160 + k * 8) := by
      rw [le_f32_ok _ _ _ hlon]
      unfold leS
      rw [slice_tail b 160 (k * 8) (k * 8 + 4) (by omega) (by omega) (by omega) (by omega),
        show (160 : Int) + (k * 8 + 4) = 160 + k * 8 + 4 by omega]
    have e2 : lat = leS b (160 + k * 8 + 4) := by
      rw [le_f32_ok _ _ _ hlat]
      unfold leS
      rw [slice_tail b 160 (k * 8 + 4) (k * 8 + 4 + 4) (by omega) (by omega) (by omega) (by omega),
        show (160 : Int) + (k * 8 + 4 + 4) = 160 + k * 8 + 4 + 4 by omega,
        show (160 : Int) + (k * 8 + 4) = 160 + k * 8 + 4 by omega]
    refine ⟨by simp; omega, fun i hi => ?_⟩
    have hsz' : (v.size : Int) = 2 * k := hsz
    by_cases c : (i : Int) < k
    · have := hall i c
      constructor
      · rw [Array.getElem?_push, if_neg (by simp; omega), Array.getElem?_push, if_neg (by omega)]
        exact this.1
      · rw [Array.getElem?_push, if_neg (by simp; omega), Array.getElem?_push, if_neg (by omega)]
        exact this.2
    · have ik : (i : Int) = k := by omega
      constructor
      · rw [Array.getElem?_push, if_neg (by simp; omega), Array.getElem?_push, if_pos (by omega), e1, ik]
      · rw [Array.getElem?_push, if_pos (by simp; omega), e2, ik]
  obtain ⟨extent, he, h⟩ := bind_eq_ok h
  rw [insert_single_ct _ rfl rfl rfl rfl] at h
  rw [if_neg (by simp)] at h
  injection h with h
  have hme : ∀ (r : Except Unit (Extent ℝ)) (x : Extent ℝ),
      Except.mapError (fun () => Fail.Invalid) r = .ok x → r = .ok x := by
    intro r x hx
    cases r with
    | error e => cases hx
    | ok a => injection hx with hx; rw [hx]
  have spec := Extent.try_new_spec _ _ _ _ _ _ _ _ (hme _ _ he)
  obtain ⟨⟨hwe, hsn, -, -⟩, -, w0, s0, e0, n0, rx0, ry0, -⟩ := spec
  have cast : ∀ n : ℤ, (Num.ofInt n : ℝ) = n := fun _ => rfl
  have e1 : extent.east = leD b 96 + leD b 112 * ((leI b 128 : ℝ) - 1) := by
    rw [e0]; norm_num [num_mul, num_add, num_sub, cast]
  have n1 : extent.north = leD b 104 + leD b 112 * ((leI b 132 : ℝ) - 1) := by
    rw [n0]; norm_num [num_mul, num_add, num_sub, cast]
  have two : ∀ (n : Int) (s : ℝ), 0 < n → 0 < s * ((n : ℝ) - 1) → 2 ≤ n := by
    intro n s hn hp
    by_contra hc
    have : n = 1 := by omega
    subst this
    simp at hp
  have c2 : 2 ≤ leI b 128 := by
    refine two _ (leD b 112) hcp ?_
    have : leD b 96 < leD b 96 + leD b 112 * ((leI b 128 : ℝ) - 1) := by rw [← e1, e0]; exact hwe
    linarith
  have r2 : 2 ≤ leI b 132 := by
    refine two _ (leD b 112) hrp ?_
    have : leD b 104 < leD b 104 + leD b 112 * ((leI b 132 : ℝ) - 1) := by rw [← n1, n0]; exact hsn
    linarith
  have hsouth' : |leD b 104| ≤ Real.pi + 1.0e-5 := hsouth
  have hwest' : |leD b 96| ≤ 4 * Real.pi := by
    have : (4.0 : ℝ) = 4 := by norm_num
    rw [this] at hwest; exact hwest
  refine ⟨⟨c2, r2, hwest', hsouth', ⟨hxs, hys⟩, by rw [← ec]; exact hlen'⟩, _, h.symm, ?_⟩
  refine ⟨rfl, rfl, w0, s0, e1, fun eq => ?_, ⟨rx0, ry0⟩, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl,
    samples, rfl, by rw [← ec]; exact hsm.1, by rw [← ec]; exact hsm.2⟩
  show extent.north = _
  rw [n1, eq]

/-- **A CTable2 node read back**: band 0 (longitude shift, west positive) and band 1 (latitude shift) of node
`(x, y)`, `y` counted from the south, are the two little-endian floats at byte `160 + 8 (y * columns + x)`. -/
theorem ctable2_value (b : Array Int) (set : GridSet ℝ) (h : GridSet.from_ctable2 b = .ok set) (x y : Int)
    (hx : 0 ≤ x) (hxw : x < leI b 128) (hy : 0 ≤ y) (hyh : y < leI b 132) :
    ∃ node : Node ℝ, set.nodes = #[node] ∧
      node.value 0 x y = some (leS b (160 + (y * leI b 128 + x) * 8)) ∧
      node.value 1 x y = some (leS b (160 + (y * leI b 128 + x) * 8 + 4)) := by
  obtain ⟨-, node, rfl, n⟩ := from_ctable2_reads b set h
  refine ⟨node, rfl, ?_⟩
  obtain ⟨v, hv, hsize, hall⟩ := n.samples
  have wu : leI b 128 < 2 ^ 31 := wrap32_le _
  have hu : leI b 132 < 2 ^ 31 := wrap32_le _
  have k0 : 0 ≤ y * leI b 128 + x := by
    have := mul_nonneg hy (show 0 ≤ leI b 128 by omega); omega
  have k1 : y * leI b 128 + x < leI b 128 * leI b 132 := by
    have := mul_le_mul_of_nonneg_right (show y + 1 ≤ leI b 132 by omega) (show 0 ≤ leI b 128 by omega)
    rw [add_mul, one_mul, mul_comm (leI b 132)] at this
    omega
  have get := hall (y * leI b 128 + x).toNat (by omega)
  rw [Int.toNat_of_nonneg k0] at get
  have read : ∀ (s : Int) (w : ℝ), 0 ≤ s → s < 2 → v[((y * leI b 128 + x) * 2 + s).toNat]? = some w →
      node.value s x y = some w := by
    intro s w s0 s1 hw
    have g : tiles.Samples.get node.samples x y s (leI b 128) 2 = some w := by
      rw [hv]
      unfold tiles.Samples.get
      simpa only [Rs.getO] using hw
    have sp : node.spp = 2 := n.layout.1
    have sc : node.scale = #[] := n.layout.2.1
    have nd : node.nodata = none := n.layout.2.2.2.1
    unfold Node.value
    rw [n.width, n.height, sp, if_neg (by omega), if_pos n.south_up]
    simp only [if_pos (show 0 ≤ x ∧ x ≤ 2 ^ 64 - 1 by omega), if_pos (show 0 ≤ y ∧ y ≤ 2 ^ 64 - 1 by omega),
      if_pos (show 0 ≤ leI b 128 ∧ leI b 128 ≤ 2 ^ 64 - 1 by omega), Except.toOption, g, bind, Option.bind, pure, sc,
      nd, Rs.getO]
    simp
  constructor
  · refine read 0 _ (by omega) (by omega) ?_
    rw [show ((y * leI b 128 + x) * 2 + 0).toNat = 2 * (y * leI b 128 + x).toNat by omega]
    exact get.1
  · refine read 1 _ (by omega) (by omega) ?_
    rw [show ((y * leI b 128 + x) * 2 + 1).toNat = 2 * (y * leI b 128 + x).toNat + 1 by omega]
    exact get.2

end ProjModel.Gen.projections.gridshift.ReadJ4
