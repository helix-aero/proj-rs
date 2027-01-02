import ProjProofs.LemmasC
import ProjModel.Gen.projections.gridshift.s06
import ProjModel.Gen.projections.gridshift.s07

/-! # `hgridshift` with a CTable2 file: from the bytes of the file to the point moved -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel.X4Ctable2

open Gen.projections.gridshift LotC

theorem x4_try_new_spec (d : Domain) (w s e n rx ry : ℝ) (ext : Extent ℝ) (h : Extent.try_new d w s e n rx ry = .ok ext) :
    (w < e ∧ s < n ∧ 1.0e-10 < rx ∧ 1.0e-10 < ry) ∧
    (d = .Geographic → |w| ≤ 4 * Real.pi ∧ |e| ≤ 4 * Real.pi ∧ |n| ≤ Real.pi + 1.0e-5 ∧ |s| ≤ Real.pi + 1.0e-5) ∧
    ext.west = w ∧ ext.south = s ∧ ext.east = e ∧ ext.north = n ∧ ext.res_x = rx ∧ ext.res_y = ry ∧
    ext.inv_x * rx = 1 ∧ ext.inv_y * ry = 1 ∧ (ext.geographic = true ↔ d = .Geographic) := by
  unfold Extent.try_new at h
  simp only [except_pure, except_throw, num_lt, num_le, num_gt, num_abs, num_pi, num_add, num_mul, num_div] at h
  split_ifs at h with c <;> cases h
  obtain ⟨⟨⟨⟨a, we⟩, sn⟩, hx⟩, hy⟩ := c
  have px : (0 : ℝ) < rx := lt_trans (by norm_num) hx
  have py : (0 : ℝ) < ry := lt_trans (by norm_num) hy
  refine ⟨⟨we, sn, hx, hy⟩, fun hd => ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, by simp⟩
  · simp [hd, show (4.0 : ℝ) = 4 by norm_num] at a
    exact ⟨a.1.1.1, a.1.1.2, a.1.2, a.2⟩
  · rw [one_lit]; exact one_div_mul_cancel px.ne'
  · rw [one_lit]; exact one_div_mul_cancel py.ne'

/-- The little-endian double whose eight bytes start at `o`. -/
noncomputable def x4_leD (b : Array Int) (o : Int) : ℝ := Num.ofBits (Rs.leInt (Rs.slice b o (o + 8)))

/-- The little-endian float whose four bytes start at `o`. -/
noncomputable def x4_leS (b : Array Int) (o : Int) : ℝ := Num.ofBits32 (Rs.leInt (Rs.slice b o (o + 4)))

/-- The little-endian signed 32 bit integer at `o`. -/
def x4_leI (b : Array Int) (o : Int) : Int := Rs.wrapI 32 (Rs.leInt (Rs.slice b o (o + 4)))

theorem x4_le_f64_ok (b : Array Int) (o : Int) (v : ℝ) (h : le_f64 b o = .ok v) : v = x4_leD b o := by
  unfold le_f64 Rs.okOr at h
  by_cases c : o ≤ o + 8 ∧ o + 8 ≤ Int.ofNat b.size
  · rw [if_pos c] at h; injection h with h; exact h.symm
  · rw [if_neg c] at h; cases h

theorem x4_le_f32_ok (b : Array Int) (o : Int) (v : ℝ) (h : le_f32 b o = .ok v) : v = x4_leS b o := by
  unfold le_f32 Rs.okOr at h
  by_cases c : o ≤ o + 4 ∧ o + 4 ≤ Int.ofNat b.size
  · rw [if_pos c] at h; injection h with h; exact h.symm
  · rw [if_neg c] at h; cases h

theorem x4_le_i32_ok (b : Array Int) (o : Int) (v : Int) (h : le_i32 (α := ℝ) b o = .ok v) : v = x4_leI b o := by
  unfold le_i32 Rs.okOr at h
  by_cases c : o ≤ o + 4 ∧ o + 4 ≤ Int.ofNat b.size
  · rw [if_pos c] at h; injection h with h; exact h.symm
  · rw [if_neg c] at h; cases h

theorem x4_wrap32_le (x : Int) : Rs.wrapI 32 x < 2 ^ 31 := by
  unfold Rs.wrapI
  simp only
  have h1 := Int.emod_lt_of_pos x (show (0 : Int) < 2 ^ 32 by norm_num)
  split <;> omega

theorem x4_slice_tail (b : Array Int) (lo i j : Int) (h0 : 0 ≤ lo) (hi0 : 0 ≤ i) (hj : 0 ≤ j)
    (h : lo + j ≤ b.size) : Rs.slice (Rs.slice b lo (Int.ofNat b.size)) i j = Rs.slice b (lo + i) (lo + j) := by
  unfold Rs.slice
  rw [Array.extract_extract]
  congr 1
  · omega
  · simp only [Int.ofNat_eq_natCast, Int.toNat_natCast]; omega

theorem x4_insert_single_ct {α : Type} [Num α] (node : Node α) (hp : node.parent_name = "")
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
structure X4Header (b : Array Int) : Prop where
  cols : 2 ≤ x4_leI b 128
  rows : 2 ≤ x4_leI b 132
  west : |x4_leD b 96| ≤ 4 * Real.pi
  south : |x4_leD b 104| ≤ Real.pi + 1.0e-5
  steps : 1.0e-10 < x4_leD b 112 ∧ 1.0e-10 < x4_leD b 120
  length : 160 + x4_leI b 128 * x4_leI b 132 * 8 ≤ (b.size : Int)

/-- The one node of an accepted CTable2 file. -/
structure X4Node (b : Array Int) (node : Node ℝ) : Prop where
  width : node.width = x4_leI b 128
  height : node.height = x4_leI b 132
  west : node.extent.west = x4_leD b 96
  south : node.extent.south = x4_leD b 104
  east : node.extent.east = x4_leD b 96 + x4_leD b 112 * ((x4_leI b 128 : ℝ) - 1)
  north : node.extent.north = x4_leD b 104 + x4_leD b 120 * ((x4_leI b 132 : ℝ) - 1)
  res : node.extent.res_x = x4_leD b 112 ∧ node.extent.res_y = x4_leD b 120
  south_up : node.bottom_up = true
  layout : node.spp = 2 ∧ node.scale = #[] ∧ node.offset = #[] ∧ node.nodata = none ∧ node.vertical = none ∧ node.children = #[]
  horizontal : node.horizontal = some { lat := 1, lon := 0, to_radian := 1.0, positive_east := false }
  samples : ∃ v : Array ℝ, node.samples = .Flat v ∧ (v.size : Int) = 2 * (x4_leI b 128 * x4_leI b 132) ∧
    ∀ i : ℕ, (i : Int) < x4_leI b 128 * x4_leI b 132 →
      v[2 * i]? = some (x4_leS b (160 + i * 8)) ∧ v[2 * i + 1]? = some (x4_leS b (160 + i * 8 + 4))

set_option maxRecDepth 100000 in
/-- **An accepted CTable2 file**: the header is in range, the file holds `160 + 8 * columns * rows` bytes at least, and
the set is one south-up node whose node `i` is the pair of little-endian floats at byte `160 + 8 i`, longitude shift
first (west positive) then latitude shift. -/
theorem x4_from_ctable2_reads (b : Array Int) (set : GridSet ℝ) (h : GridSet.from_ctable2 b = .ok set) :
    X4Header b ∧ ∃ node : Node ℝ, set = { nodes := #[node], roots := #[0], first_root := some 0, null := false } ∧
      X4Node b node := by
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
  have ehx0 := x4_le_f64_ok _ _ _ hx0
  subst ehx0
  have ehy0 := x4_le_f64_ok _ _ _ hy0
  subst ehy0
  have ehdx := x4_le_f64_ok _ _ _ hdx
  subst ehdx
  have ehdy := x4_le_f64_ok _ _ _ hdy
  subst ehdy
  have ehc := x4_le_i32_ok _ _ _ hc
  subst ehc
  have ehr := x4_le_i32_ok _ _ _ hr
  subst ehr
  split at h
  · cases h
  rename_i hdom
  simp only [not_or, num_le, num_gt, num_abs, not_lt, not_le] at hdom
  obtain ⟨⟨⟨⟨⟨hcp, hrp⟩, hwest⟩, hsouth⟩, hxs⟩, hys⟩ := hdom
  have hwu : x4_leI b 128 < 2 ^ 31 := x4_wrap32_le _
  have hhu : x4_leI b 132 < 2 ^ 31 := x4_wrap32_le _
  have hmul : 0 ≤ x4_leI b 128 * x4_leI b 132 := mul_nonneg (le_of_lt hcp) (le_of_lt hrp)
  have hmul' : x4_leI b 128 * x4_leI b 132 ≤ 2 ^ 31 * 2 ^ 31 :=
    mul_le_mul (le_of_lt hwu) (le_of_lt hhu) (le_of_lt hrp) (by norm_num)
  obtain ⟨count, hcount, h⟩ := bind_eq_ok h
  have ec : count = x4_leI b 128 * x4_leI b 132 := by
    rw [if_pos (show 0 ≤ x4_leI b 128 ∧ x4_leI b 128 ≤ 2 ^ 64 - 1 from ⟨le_of_lt hcp, by omega⟩),
      if_pos (show 0 ≤ x4_leI b 132 ∧ x4_leI b 132 ≤ 2 ^ 64 - 1 from ⟨le_of_lt hrp, by omega⟩)] at hcount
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
      samples[2 * i]? = some (x4_leS b (160 + i * 8)) ∧ samples[2 * i + 1]? = some (x4_leS b (160 + i * 8 + 4)) := by
    refine range_inv_e 0 count hcount0 _ samples _
      (fun k (v : Array ℝ) => (v.size : Int) = 2 * k ∧ ∀ i : ℕ, (i : Int) < k →
        v[2 * i]? = some (x4_leS b (160 + i * 8)) ∧ v[2 * i + 1]? = some (x4_leS b (160 + i * 8 + 4)))
      _ ⟨by simp, fun i hi => by omega⟩ (fun _ x => x) ?_ hs
    intro k v t hk0 hk1 ⟨hsz, hall⟩ hf
    obtain ⟨lon, hlon, hf⟩ := bind_eq_ok hf
    obtain ⟨lat, hlat, hf⟩ := bind_eq_ok hf
    injection hf with hf
    subst hf
    have e1 : lon = x4_leS b (160 + k * 8) := by
      rw [x4_le_f32_ok _ _ _ hlon]
      unfold x4_leS
      rw [x4_slice_tail b 160 (k * 8) (k * 8 + 4) (by omega) (by omega) (by omega) (by omega),
        show (160 : Int) + (k * 8 + 4) = 160 + k * 8 + 4 by omega]
    have e2 : lat = x4_leS b (160 + k * 8 + 4) := by
      rw [x4_le_f32_ok _ _ _ hlat]
      unfold x4_leS
      rw [x4_slice_tail b 160 (k * 8 + 4) (k * 8 + 4 + 4) (by omega) (by omega) (by omega) (by omega),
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
  rw [x4_insert_single_ct _ rfl rfl rfl rfl] at h
  rw [if_neg (by simp)] at h
  injection h with h
  have hme : ∀ (r : Except Unit (Extent ℝ)) (x : Extent ℝ),
      Except.mapError (fun () => Fail.Invalid) r = .ok x → r = .ok x := by
    intro r x hx
    cases r with
    | error e => cases hx
    | ok a => injection hx with hx; rw [hx]
  have spec := x4_try_new_spec _ _ _ _ _ _ _ _ (hme _ _ he)
  obtain ⟨⟨hwe, hsn, -, -⟩, -, w0, s0, e0, n0, rx0, ry0, -⟩ := spec
  have cast : ∀ n : ℤ, (Num.ofInt n : ℝ) = n := fun _ => rfl
  have e1 : extent.east = x4_leD b 96 + x4_leD b 112 * ((x4_leI b 128 : ℝ) - 1) := by
    rw [e0]; norm_num [num_mul, num_add, num_sub, cast]
  have n1 : extent.north = x4_leD b 104 + x4_leD b 120 * ((x4_leI b 132 : ℝ) - 1) := by
    rw [n0]; norm_num [num_mul, num_add, num_sub, cast]
  have two : ∀ (n : Int) (s : ℝ), 0 < n → 0 < s * ((n : ℝ) - 1) → 2 ≤ n := by
    intro n s hn hp
    by_contra hc
    have : n = 1 := by omega
    subst this
    simp at hp
  have c2 : 2 ≤ x4_leI b 128 := by
    refine two _ (x4_leD b 112) hcp ?_
    have : x4_leD b 96 < x4_leD b 96 + x4_leD b 112 * ((x4_leI b 128 : ℝ) - 1) := by rw [← e1, e0]; exact hwe
    linarith
  have r2 : 2 ≤ x4_leI b 132 := by
    refine two _ (x4_leD b 120) hrp ?_
    have : x4_leD b 104 < x4_leD b 104 + x4_leD b 120 * ((x4_leI b 132 : ℝ) - 1) := by rw [← n1, n0]; exact hsn
    linarith
  have hsouth' : |x4_leD b 104| ≤ Real.pi + 1.0e-5 := hsouth
  have hwest' : |x4_leD b 96| ≤ 4 * Real.pi := by
    have : (4.0 : ℝ) = 4 := by norm_num
    rw [this] at hwest; exact hwest
  refine ⟨⟨c2, r2, hwest', hsouth', ⟨hxs, hys⟩, by rw [← ec]; exact hlen'⟩, _, h.symm, ?_⟩
  refine ⟨rfl, rfl, w0, s0, e1, n1, ⟨rx0, ry0⟩, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
    samples, rfl, by rw [← ec]; exact hsm.1, by rw [← ec]; exact hsm.2⟩

/-- **A CTable2 node read back**: band 0 (longitude shift, west positive) and band 1 (latitude shift) of node
`(x, y)`, `y` counted from the south, are the two little-endian floats at byte `160 + 8 (y * columns + x)`. -/
theorem x4_ctable2_value (b : Array Int) (set : GridSet ℝ) (h : GridSet.from_ctable2 b = .ok set) (x y : Int)
    (hx : 0 ≤ x) (hxw : x < x4_leI b 128) (hy : 0 ≤ y) (hyh : y < x4_leI b 132) :
    ∃ node : Node ℝ, set.nodes = #[node] ∧
      node.value 0 x y = some (x4_leS b (160 + (y * x4_leI b 128 + x) * 8)) ∧
      node.value 1 x y = some (x4_leS b (160 + (y * x4_leI b 128 + x) * 8 + 4)) := by
  obtain ⟨-, node, rfl, n⟩ := x4_from_ctable2_reads b set h
  refine ⟨node, rfl, ?_⟩
  obtain ⟨v, hv, hsize, hall⟩ := n.samples
  have wu : x4_leI b 128 < 2 ^ 31 := x4_wrap32_le _
  have hu : x4_leI b 132 < 2 ^ 31 := x4_wrap32_le _
  have k0 : 0 ≤ y * x4_leI b 128 + x := by
    have := mul_nonneg hy (show 0 ≤ x4_leI b 128 by omega); omega
  have k1 : y * x4_leI b 128 + x < x4_leI b 128 * x4_leI b 132 := by
    have := mul_le_mul_of_nonneg_right (show y + 1 ≤ x4_leI b 132 by omega) (show 0 ≤ x4_leI b 128 by omega)
    rw [add_mul, one_mul, mul_comm (x4_leI b 132)] at this
    omega
  have get := hall (y * x4_leI b 128 + x).toNat (by omega)
  rw [Int.toNat_of_nonneg k0] at get
  have read : ∀ (s : Int) (w : ℝ), 0 ≤ s → s < 2 → v[((y * x4_leI b 128 + x) * 2 + s).toNat]? = some w →
      node.value s x y = some w := by
    intro s w s0 s1 hw
    have g : tiles.Samples.get node.samples x y s (x4_leI b 128) 2 = some w := by
      rw [hv]
      unfold tiles.Samples.get
      simpa only [Rs.getO] using hw
    have sp : node.spp = 2 := n.layout.1
    have sc : node.scale = #[] := n.layout.2.1
    have nd : node.nodata = none := n.layout.2.2.2.1
    unfold Node.value
    rw [n.width, n.height, sp, if_neg (by omega), if_pos n.south_up]
    simp only [if_pos (show 0 ≤ x ∧ x ≤ 2 ^ 64 - 1 by omega), if_pos (show 0 ≤ y ∧ y ≤ 2 ^ 64 - 1 by omega),
      if_pos (show 0 ≤ x4_leI b 128 ∧ x4_leI b 128 ≤ 2 ^ 64 - 1 by omega), Except.toOption, g, bind, Option.bind, pure, sc,
      nd, Rs.getO]
    simp
  constructor
  · refine read 0 _ (by omega) (by omega) ?_
    rw [show ((y * x4_leI b 128 + x) * 2 + 0).toNat = 2 * (y * x4_leI b 128 + x).toNat by omega]
    exact get.1
  · refine read 1 _ (by omega) (by omega) ?_
    rw [show ((y * x4_leI b 128 + x) * 2 + 1).toNat = 2 * (y * x4_leI b 128 + x).toNat + 1 by omega]
    exact get.2

/-- The broken line through the values `v`, one at each whole number. -/
noncomputable def x4_line (v : ℤ → ℝ) (X : ℝ) : ℝ := (1 - Int.fract X) * v ⌊X⌋ + Int.fract X * v (⌊X⌋ + 1)

/-- The sheet through the values `v` of the nodes of a grid: a broken line along each axis. -/
noncomputable def x4_sheet (v : ℤ → ℤ → ℝ) (X Y : ℝ) : ℝ := x4_line (fun j => x4_line (fun i => v i j) X) Y

theorem x4_sheet_rows (v : ℤ → ℤ → ℝ) (X Y : ℝ) :
    x4_sheet v X Y = (1 - Int.fract Y) * x4_line (fun i => v i ⌊Y⌋) X + Int.fract Y * x4_line (fun i => v i (⌊Y⌋ + 1)) X := rfl

theorem x4_line_steps (v : ℤ → ℝ) (L : ℝ) (h : ∀ i, |v (i + 1) - v i| ≤ L) (i : ℤ) (n : ℕ) : |v (i + n) - v i| ≤ L * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have a := h (i + n)
    rw [abs_le] at a ih ⊢
    push_cast
    rw [← add_assoc]
    constructor <;> nlinarith [a.1, a.2, ih.1, ih.2]

/-- The broken line goes up or down no faster than from one value to the next. -/
theorem x4_line_lip (v : ℤ → ℝ) (L : ℝ) (h : ∀ i, |v (i + 1) - v i| ≤ L) (X X' : ℝ) : |x4_line v X - x4_line v X'| ≤ L * |X - X'| := by
  have L0 : 0 ≤ L := le_trans (abs_nonneg _) (h 0)
  have le : ∀ X X' : ℝ, X ≤ X' → |x4_line v X - x4_line v X'| ≤ L * (X' - X) := by
    intro X X' hx
    have f0 := Int.fract_nonneg X
    have f1 := (Int.fract_lt_one X).le
    have g0 := Int.fract_nonneg X'
    have g1 := (Int.fract_lt_one X').le
    have e : (⌊X⌋ : ℝ) + Int.fract X = X := Int.floor_add_fract X
    have e' : (⌊X'⌋ : ℝ) + Int.fract X' = X' := Int.floor_add_fract X'
    have d := h ⌊X⌋
    have d' := h ⌊X'⌋
    have m := Int.floor_mono hx
    unfold x4_line
    generalize Int.fract X = f at *
    generalize Int.fract X' = g at *
    rcases eq_or_lt_of_le m with c | c
    · rw [← c] at e' ⊢
      have k : (1 - f) * v ⌊X⌋ + f * v (⌊X⌋ + 1) - ((1 - g) * v ⌊X⌋ + g * v (⌊X⌋ + 1)) = (f - g) * (v (⌊X⌋ + 1) - v ⌊X⌋) := by ring
      rw [k, abs_mul, show X' - X = g - f by linarith, abs_of_nonpos (by linarith : f - g ≤ 0), show -(f - g) = g - f by ring, mul_comm]
      exact mul_le_mul_of_nonneg_right d (by linarith)
    · obtain ⟨n, hn⟩ := Int.le.dest (show ⌊X⌋ + 1 ≤ ⌊X'⌋ by omega)
      have s := x4_line_steps v L h (⌊X⌋ + 1) n
      rw [hn] at s
      have cn : (⌊X⌋ : ℝ) + 1 + n = ⌊X'⌋ := by exact_mod_cast hn
      have k : (1 - f) * v ⌊X⌋ + f * v (⌊X⌋ + 1) - ((1 - g) * v ⌊X'⌋ + g * v (⌊X'⌋ + 1)) =
          -((1 - f) * (v (⌊X⌋ + 1) - v ⌊X⌋)) - (v ⌊X'⌋ - v (⌊X⌋ + 1)) - g * (v (⌊X'⌋ + 1) - v ⌊X'⌋) := by ring
      rw [k]
      have a1 : |(1 - f) * (v (⌊X⌋ + 1) - v ⌊X⌋)| ≤ (1 - f) * L := by rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - f)]; exact mul_le_mul_of_nonneg_left d (by linarith)
      have a2 : |g * (v (⌊X'⌋ + 1) - v ⌊X'⌋)| ≤ g * L := by rw [abs_mul, abs_of_nonneg g0]; exact mul_le_mul_of_nonneg_left d' g0
      have t : X' - X = (1 - f) + n + g := by linarith
      rw [t]
      rw [abs_le] at a1 a2 s ⊢
      constructor <;> nlinarith [a1.1, a1.2, a2.1, a2.2, s.1, s.2]
  rcases le_total X X' with c | c
  · rw [abs_of_nonpos (by linarith : X - X' ≤ 0), show -(X - X') = X' - X by ring]; exact le X X' c
  · rw [abs_of_nonneg (by linarith : 0 ≤ X - X'), abs_sub_comm]; exact le X' X c

/-- A mean of two numbers no greater than `B` is no greater than `B`. -/
theorem x4_mean (f a b B : ℝ) (f0 : 0 ≤ f) (f1 : f ≤ 1) (ha : |a| ≤ B) (hb : |b| ≤ B) : |(1 - f) * a + f * b| ≤ B := by
  rw [abs_le] at *
  constructor <;> nlinarith [mul_nonneg f0 (sub_nonneg.mpr hb.2), mul_nonneg f0 (by linarith [hb.1] : 0 ≤ B + b), mul_nonneg (sub_nonneg.mpr f1) (sub_nonneg.mpr ha.2),
    mul_nonneg (sub_nonneg.mpr f1) (by linarith [ha.1] : 0 ≤ B + a)]

theorem x4_line_node (v : ℤ → ℝ) (i : ℤ) : x4_line v i = v i := by simp [x4_line]

/-- `floor_i32` is the floor on the whole `i32` range, negative values included. -/
theorem x4_floor (v : ℝ) (h0 : -2147483648 ≤ v) (h1 : v < 2147483647) : floor_i32 v = ⌊v⌋ := by
  by_cases hv : 0 ≤ v
  · have hf0 : (0 : ℤ) ≤ ⌊v⌋ := Int.floor_nonneg.mpr hv
    have hf1 : ⌊v⌋ < 2147483647 := by rw [Int.floor_lt]; exact_mod_cast h1
    have r0 : (0 : ℝ) ≤ (⌊v⌋ : ℝ) := by exact_mod_cast hf0
    have r1 : (⌊v⌋ : ℝ) < 2147483647 := by exact_mod_cast hf1
    unfold floor_i32
    simp only [num_isFinite, not_true, if_false, num_floor, num_le, num_lt, num_ge, num_gt, zero_lit, num_ofInt, if_true, id_run, id_pure,
      show (2147483647.0 : ℝ) = 2147483647 by norm_num]
    rw [if_neg (by simp [r0, r1]), if_neg]
    · exact satInt_int _ _ _ (by omega) (by omega)
    · push Not
      constructor
      · push_cast; linarith
      · push_cast; linarith
  have hf0 : (-2147483648 : ℤ) ≤ ⌊v⌋ := by rw [Int.le_floor]; exact_mod_cast h0
  have hf1 : ⌊v⌋ < 0 := by rw [Int.floor_lt]; push_cast; linarith
  have r0 : (-2147483648 : ℝ) ≤ (⌊v⌋ : ℝ) := by exact_mod_cast hf0
  have r1 : (⌊v⌋ : ℝ) < 0 := by exact_mod_cast hf1
  unfold floor_i32
  simp only [num_isFinite, not_true, if_false, num_floor, num_le, num_lt, num_ge, num_gt, zero_lit, num_ofInt, if_true, id_run, id_pure,
    show (2147483647.0 : ℝ) = 2147483647 by norm_num]
  rw [if_neg (fun h => by linarith [h.2]), if_neg]
  · exact satInt_int _ _ _ (by omega) (by omega)
  · push Not
    constructor
    · push_cast; linarith
    · push_cast; linarith

theorem x4_snap (i n : ℤ) (f : ℝ) (h0 : 0 ≤ i) (h1 : i + 1 < n) : snap_index i f n = some (i, f) := by
  simp only [snap_index]
  rw [if_neg (by omega), if_neg (by omega)]

theorem x4_axis (i w : ℤ) (X : ℝ) (i0 : 0 ≤ i) (i1 : i + 1 < w) (hw : w ≤ 2147483647) (lo : (i : ℝ) ≤ X)
    (hi : X ≤ i + 1) :
    ∃ k : ℤ, ∃ f : ℝ, snap_index (floor_i32 X) (X - (floor_i32 X : ℝ)) w = some (k, f) ∧
      ((k = i ∧ f = X - i) ∨ (k = i + 1 ∧ f = 0 ∧ X = i + 1 ∧ i + 2 < w)) := by
  have iR : (0 : ℝ) ≤ i := by exact_mod_cast i0
  have wR : (i : ℝ) + 2 ≤ 2147483647 := by exact_mod_cast (show i + 2 ≤ 2147483647 by omega)
  have X0 : 0 ≤ X := le_trans iR lo
  rcases lt_or_eq_of_le hi with h | h
  · have fl : ⌊X⌋ = i := Int.floor_eq_iff.mpr ⟨lo, h⟩
    rw [x4_floor X (by linarith) (by linarith), fl]
    exact ⟨i, X - i, x4_snap _ _ _ i0 i1, Or.inl ⟨rfl, rfl⟩⟩
  · have fl : ⌊X⌋ = i + 1 := by
      rw [h]
      exact_mod_cast Int.floor_intCast (R := ℝ) (i + 1)
    rw [x4_floor X (by linarith) (by linarith), fl]
    have z : X - ((i + 1 : ℤ) : ℝ) = 0 := by rw [h]; push_cast; ring
    rw [z]
    by_cases c : i + 2 < w
    · exact ⟨i + 1, 0, x4_snap _ _ _ (by omega) (by omega), Or.inr ⟨rfl, rfl, h, c⟩⟩
    · refine ⟨i, 1, ?_, Or.inl ⟨rfl, by rw [h]; ring⟩⟩
      simp only [snap_index, num_gt, num_lt, num_sub, num_mul, REL, zero_lit, one_lit]
      rw [if_neg (by omega), if_pos (by omega), if_pos ⟨by omega, by norm_num⟩, add_sub_cancel_right]


theorem x4_line_closed (v : ℤ → ℝ) (i : ℤ) (X : ℝ) (lo : (i : ℝ) ≤ X) (hi : X ≤ i + 1) : x4_line v X = (1 - (X - i)) * v i + (X - i) * v (i + 1) := by
  rcases lt_or_eq_of_le hi with h | h
  · have fl : ⌊X⌋ = i := Int.floor_eq_iff.mpr ⟨lo, h⟩
    rw [x4_line, ← Int.self_sub_floor, fl]
  · have e : X = ((i + 1 : ℤ) : ℝ) := by rw [h]; push_cast; ring
    rw [e, x4_line_node]; push_cast; ring

/-- The number `i` brought into `0 .. n - 1`. -/
def x4_clamp (n i : ℤ) : ℤ := max 0 (min i (n - 1))

/-- The shift of a horizontal grid at two offsets from its south-west corner, for the nodes `lon` and `lat`. -/
noncomputable def x4_shift (node : Node ℝ) (lon lat : ℤ → ℤ → ℝ) (g : ℝ × ℝ) : ℝ × ℝ :=
  (x4_sheet (fun i j => lon (x4_clamp node.width i) (x4_clamp node.height j)) (g.1 / node.extent.res_x) (g.2 / node.extent.res_y),
    x4_sheet (fun i j => lat (x4_clamp node.width i) (x4_clamp node.height j)) (g.1 / node.extent.res_x) (g.2 / node.extent.res_y))

/-- On its whole rectangle, edges included, a horizontal grid whose nodes all hold data gives one field: the two sheets through the nodes. -/
theorem x4_h_field (node : Node ℝ) (lon lat : ℤ → ℤ → ℝ) (g : ℝ × ℝ) (hw : 2 ≤ node.width ∧ node.width ≤ 2147483647) (hh : 2 ≤ node.height ∧ node.height ≤ 2147483647)
    (hx : 0 < node.extent.res_x) (hy : 0 < node.extent.res_y)
    (nodes : ∀ k l : ℤ, 0 ≤ k → k < node.width → 0 ≤ l → l < node.height → h_corner node k l = some (lon k l, lat k l))
    (e0 : 0 ≤ g.1) (e1 : g.1 ≤ (node.width - 1) * node.extent.res_x) (n0 : 0 ≤ g.2) (n1 : g.2 ≤ (node.height - 1) * node.extent.res_y) :
    h_interpolate node g.1 g.2 = some (x4_shift node lon lat g) := by
  have pick : ∀ (w : ℤ) (X : ℝ), 2 ≤ w → 0 ≤ X → X ≤ w - 1 → ∃ i : ℤ, 0 ≤ i ∧ i + 1 < w ∧ (i : ℝ) ≤ X ∧ X ≤ i + 1 := by
    intro w X w2 X0 X1
    have f0 : 0 ≤ ⌊X⌋ := Int.floor_nonneg.mpr X0
    by_cases c : ⌊X⌋ + 1 < w
    · exact ⟨⌊X⌋, f0, c, Int.floor_le X, (Int.lt_floor_add_one X).le⟩
    · have a : (w : ℝ) - 1 ≤ ⌊X⌋ := by exact_mod_cast (show w - 1 ≤ ⌊X⌋ by omega)
      have b := Int.floor_le X
      exact ⟨w - 2, by omega, by omega, by push_cast; linarith, by push_cast; linarith⟩
  obtain ⟨i, i0, i1, il, ih⟩ := pick node.width (g.1 / node.extent.res_x) hw.1 (div_nonneg e0 hx.le) ((div_le_iff₀ hx).mpr e1)
  obtain ⟨j, j0, j1, jl, jh⟩ := pick node.height (g.2 / node.extent.res_y) hh.1 (div_nonneg n0 hy.le) ((div_le_iff₀ hy).mpr n1)
  obtain ⟨kx, fx, sx, cx⟩ := x4_axis i node.width (g.1 / node.extent.res_x) i0 i1 hw.2 il ih
  obtain ⟨ky, fy, sy, cy⟩ := x4_axis j node.height (g.2 / node.extent.res_y) j0 j1 hh.2 jl jh
  have k0 : 0 ≤ kx := by omega
  have k1 : kx + 1 < node.width := by omega
  have l0 : 0 ≤ ky := by omega
  have l1 : ky + 1 < node.height := by omega
  have cl : ∀ n k : ℤ, 0 ≤ k → k < n → x4_clamp n k = k := fun n k a b => by unfold x4_clamp; omega
  have same : ∀ v : ℤ → ℤ → ℝ, x4_sheet (fun i j => v (x4_clamp node.width i) (x4_clamp node.height j)) (g.1 / node.extent.res_x) (g.2 / node.extent.res_y) =
      (1 - fx) * (1 - fy) * v kx ky + fx * (1 - fy) * v (kx + 1) ky + (1 - fx) * fy * v kx (ky + 1) + fx * fy * v (kx + 1) (ky + 1) := by
    intro v
    have bx : (kx : ℝ) ≤ g.1 / node.extent.res_x ∧ g.1 / node.extent.res_x ≤ kx + 1 ∧ fx = g.1 / node.extent.res_x - kx := by
      rcases cx with ⟨a, b⟩ | ⟨a, b, c, d⟩
      · rw [a]; exact ⟨il, ih, b⟩
      · rw [a, b, c]; push_cast; exact ⟨le_refl _, by linarith, by ring⟩
    have by' : (ky : ℝ) ≤ g.2 / node.extent.res_y ∧ g.2 / node.extent.res_y ≤ ky + 1 ∧ fy = g.2 / node.extent.res_y - ky := by
      rcases cy with ⟨a, b⟩ | ⟨a, b, c, d⟩
      · rw [a]; exact ⟨jl, jh, b⟩
      · rw [a, b, c]; push_cast; exact ⟨le_refl _, by linarith, by ring⟩
    unfold x4_sheet
    rw [x4_line_closed _ ky _ by'.1 by'.2.1]
    simp only [x4_line_closed _ kx _ bx.1 bx.2.1, cl node.width kx k0 (by omega), cl node.width (kx + 1) (by omega) k1, cl node.height ky l0 (by omega), cl node.height (ky + 1) (by omega) l1, ← bx.2.2, ← by'.2.2]
    ring
  unfold h_interpolate x4_shift
  rw [same lon, same lat]
  simp only [num_div, num_ofInt, num_sub, sx, sy, Option.bind_eq_bind, Option.bind_some,
    nodes kx ky k0 (by omega) l0 (by omega), nodes (kx + 1) ky (by omega) k1 l0 (by omega),
    nodes kx (ky + 1) k0 (by omega) (by omega) l1, nodes (kx + 1) (ky + 1) (by omega) k1 (by omega) l1,
    num_add, num_mul, one_lit, Option.some.injEq, Prod.mk.injEq]


/-- A file with one grid in it, that is not the null grid and holds no finer one: every point of its rectangle is found in that grid. -/
theorem x4_found (set : GridSet ℝ) (r : ℤ) (x y : ℝ) (hn : set.null = false) (hr : set.roots = #[r]) (hc : (Rs.idx set.nodes r).children = #[])
    (e0 : 0 ≤ (Rs.idx set.nodes r).extent.res_x) (e1 : 0 ≤ (Rs.idx set.nodes r).extent.res_y)
    (hx : (Rs.idx set.nodes r).extent.west ≤ x ∧ x ≤ (Rs.idx set.nodes r).extent.east) (hy : (Rs.idx set.nodes r).extent.south ≤ y ∧ y ≤ (Rs.idx set.nodes r).extent.north) :
    find_horizontal #[set] x y = some (.At set r) := by
  have eps : 0 ≤ (Rs.idx set.nodes r).extent.epsilon := by
    simp only [Extent.epsilon, num_add, num_mul, REL]; positivity
  have inside : point_in (Rs.idx set.nodes r).extent x y (Rs.idx set.nodes r).extent.epsilon = true := by
    generalize (Rs.idx set.nodes r).extent = e at *
    generalize e.epsilon = d at *
    unfold point_in
    simp only [num_add, num_sub, num_ge, num_le, num_lt, num_gt, id_run, id_pure]
    rw [if_neg (not_not.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩), if_neg (by linarith [hx.1] : ¬ x + d < e.west), if_neg (by linarith [hx.2] : ¬ e.east < x - d)]
    have : (decide (e.west ≤ x + d) && decide (x - d ≤ e.east)) = true := by
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    split_ifs <;> first | rfl | exact this
  have deep : GridSet.deepest set r x y .Horizontal = r := by
    have leaf : GridSet.child_at set r x y .Horizontal = none := by
      unfold GridSet.child_at
      rw [hc]; rfl
    unfold GridSet.deepest
    refine LotC.while_inv Rs.loopFuel r _ (· = r) (· = r) (fun _ => 0) rfl (by simp [Rs.loopFuel]) ?_
    rintro _ s rfl
    exact .inl ⟨s, by simp only [leaf]; rfl, rfl⟩
  have loc : GridSet.locate set x y .Horizontal = some (.Grid r) := by
    unfold GridSet.locate
    simp only [hn, hr, ← Array.forIn_toList, List.forIn_cons, inside, deep, Bool.false_eq_true, if_false, if_true]
    rfl
  unfold find_horizontal
  simp only [← Array.forIn_toList, List.forIn_cons, loc]
  rfl


/-- `hgridshift` with a CTable2 file, from its bytes to the point: on the whole rectangle of the file, edges included, the point moves by the two sheets through the pairs of the file, the first number of a pair taken
off the longitude (the file counts its shifts to the west) and the second one added to the latitude; column `i` and row `j` of the file are `i` steps east and `j` steps north of the corner of the header. -/
theorem x4_step (self : Horizontal ℝ) (b : Array ℤ) (set : GridSet ℝ) (ok : GridSet.from_ctable2 b = .ok set) (c : Gen.engine.Coord ℝ) (ent : enter self.prepare .Forward c = .ok c) (W S dx dy : ℝ) (cols rows : ℤ)
    (hW : W = x4_leD b 96) (hS : S = x4_leD b 104) (hdx : dx = x4_leD b 112) (hdy : dy = x4_leD b 120) (hc : cols = x4_leI b 128) (hr : rows = x4_leI b 132)
    (x0 : W ≤ c.x) (x1 : c.x ≤ W + (cols - 1) * dx) (y0 : S ≤ c.y) (y1 : c.y ≤ S + (rows - 1) * dy) :
    self.apply #[set] c .Forward = .ok
      ⟨c.x - x4_sheet (fun i j => x4_leS b (160 + 8 * (x4_clamp rows j * cols + x4_clamp cols i))) ((c.x - W) / dx) ((c.y - S) / dy),
        c.y + x4_sheet (fun i j => x4_leS b (160 + 8 * (x4_clamp rows j * cols + x4_clamp cols i) + 4)) ((c.x - W) / dx) ((c.y - S) / dy), c.z, c.t⟩ := by
  obtain ⟨H, node, hset, n⟩ := x4_from_ctable2_reads b set ok
  have nodes : Rs.idx set.nodes 0 = node := by rw [hset]; rfl
  have w32 : x4_leI b 128 < 2 ^ 31 := x4_wrap32_le _
  have h32 : x4_leI b 132 < 2 ^ 31 := x4_wrap32_le _
  have c2 := H.cols
  have r2 := H.rows
  have px : 0 < node.extent.res_x := by rw [n.res.1]; exact lt_trans (by norm_num) H.steps.1
  have py : 0 < node.extent.res_y := by rw [n.res.2]; exact lt_trans (by norm_num) H.steps.2
  have ex : node.extent.east = W + (cols - 1) * dx := by rw [n.east, hW, hdx, hc]; ring
  have ny : node.extent.north = S + (rows - 1) * dy := by rw [n.north, hS, hdy, hr]; ring
  have wx : node.extent.west = W := by rw [n.west, hW]
  have sy : node.extent.south = S := by rw [n.south, hS]
  have corner : ∀ k l : ℤ, 0 ≤ k → k < node.width → 0 ≤ l → l < node.height → h_corner node k l = some (-x4_leS b (160 + 8 * (l * cols + k)), x4_leS b (160 + 8 * (l * cols + k) + 4)) := by
    intro k l k0 k1 l0 l1
    rw [n.width] at k1
    rw [n.height] at l1
    obtain ⟨node', e, v0, v1⟩ := x4_ctable2_value b set ok k l k0 k1 l0 l1
    obtain rfl : node = node' := by rw [hset] at e; simpa using e
    rw [← hc, mul_comm _ 8] at v0 v1
    have nd : ∀ v, node.nodata_value v = false := by intro v; simp [Node.nodata_value, n.layout.2.2.2.1, num_isNan]
    unfold h_corner
    simp only [n.horizontal, Option.bind_eq_bind, Option.bind_some, v0, v1, nd]
    simp [round_factor, Gen.projections.gridshift.f32_from_f64, num_mul, one_lit, Num.toF32, num_neg]
  have found := x4_found set 0 c.x c.y (by rw [hset]) (by rw [hset]) (by rw [nodes]; exact n.layout.2.2.2.2.2) (by rw [nodes]; exact px.le) (by rw [nodes]; exact py.le) (by rw [nodes, wx, ex]; exact ⟨x0, x1⟩) (by rw [nodes, sy, ny]; exact ⟨y0, y1⟩)
  have field := x4_h_field node (fun i j => -x4_leS b (160 + 8 * (j * cols + i))) (fun i j => x4_leS b (160 + 8 * (j * cols + i) + 4)) (c.x - W, c.y - S) (by rw [n.width]; omega) (by rw [n.height]; omega) px py corner
    (by dsimp only; linarith) (by dsimp only; rw [n.width, n.res.1, ← hc, ← hdx]; linarith) (by dsimp only; linarith) (by dsimp only; rw [n.height, n.res.2, ← hr, ← hdy]; linarith)
  have eps : 0 ≤ node.extent.epsilon := by
    simp only [Extent.epsilon, num_add, num_mul, REL]; positivity
  have norm : h_normalize node.extent c.x c.y = (c.x - W, c.y - S) := by
    unfold h_normalize
    simp only [num_sub, num_add, num_lt, num_gt, zero_lit, id_run, id_pure, wx, sy, ex]
    rw [if_neg (by linarith), if_neg (by linarith)]
  have neg : ∀ (v : ℤ → ℤ → ℝ) (X Y : ℝ), x4_sheet (fun i j => -v i j) X Y = -x4_sheet v X Y := by intro v X Y; unfold x4_sheet x4_line; ring
  unfold x4_shift at field
  dsimp only at field
  rw [n.width, n.height, n.res.1, n.res.2, ← hc, ← hr, ← hdx, ← hdy, neg (fun i j => x4_leS b (160 + 8 * (x4_clamp rows j * cols + x4_clamp cols i)))] at field
  unfold Horizontal.apply
  dsimp only
  rw [if_neg (by rw [hset]; simp), ent]
  simp only [except_bind_ok, show (#[set] : Array (GridSet ℝ)).isEmpty = false from rfl, Bool.false_eq_true, if_false, found, nodes, norm, field, not_false_eq_true, if_true]
  simp only [num_add, sub_eq_add_neg]
  rfl

end ProjModel.X4Ctable2
