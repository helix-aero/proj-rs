import ProjProofs.LemmasC
import ProjModel.Gen.projections.gridshift.ntv2.s01
import ProjModel.Gen.projections.gridshift.s06

/-! # NTv2: every record of the file is the shift at its place on the ground -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel.X4Ntv2

open Gen.projections.gridshift Gen.projections.gridshift.ntv2 LotC

def X4NodeE7 {α : Type} [Num α] [Inhabited α] (data : Array Int) (o : Order) (w : Int) (s : Array α) (row col : Int) : Prop :=
  ∃ lat lon : α, read_f32_at data ((row * w + col) * 4) o = .ok lat ∧
    read_f32_at data ((row * w + col) * 4 + 1) o = .ok lon ∧
    Rs.idx s ((row * w + (w - 1 - col)) * 2) = seconds_to_rad lat ∧
    Rs.idx s ((row * w + (w - 1 - col)) * 2 + 1) = -seconds_to_rad lon

theorem x4_node_keepE7 {α : Type} [Num α] [Inhabited α] (data : Array Int) (o : Order) (w row col r c : Int) (s : Array α) (a b : α)
    (hw : 0 ≤ col ∧ col < w) (hc : 0 ≤ c ∧ c < w) (hr : 0 ≤ r) (hrow : 0 ≤ row)
    (hne : r < row ∨ (r = row ∧ c < col))
    (hs : ((row * w + (w - 1 - col)) * 2 + 1).toNat < s.size) (h : X4NodeE7 data o w s r c) :
    X4NodeE7 data o w (Rs.setIdx (Rs.setIdx s ((row * w + (w - 1 - col)) * 2) a)
      ((row * w + (w - 1 - col)) * 2 + 1) b) r c := by
  obtain ⟨lat, lon, h1, h2, h3, h4⟩ := h
  have hd : 0 ≤ row * w + (w - 1 - col) := by
    have := mul_nonneg hrow (show 0 ≤ w by omega); omega
  have he : 0 ≤ r * w + (w - 1 - c) := by
    have := mul_nonneg hr (show 0 ≤ w by omega); omega
  have hk : r * w + (w - 1 - c) ≠ row * w + (w - 1 - col) := by
    rcases hne with hlt | ⟨rfl, hlt⟩
    · have := mul_le_mul_of_nonneg_right (show r + 1 ≤ row by omega) (show 0 ≤ w by omega)
      rw [add_mul, one_mul] at this
      omega
    · omega
  refine ⟨lat, lon, h1, h2, ?_, ?_⟩
  all_goals
    rw [idx_setIdx _ _ _ _ (by omega) (by omega) (by rw [setIdx_size]; exact hs),
      if_neg (by omega), idx_setIdx _ _ _ _ (by omega) (by omega) (by omega), if_neg (by omega)]
    assumption

theorem x4_fill_nodesE7 {α : Type} [Num α] [Inhabited α] (data : Array Int) (o : Order) (w h : Int) (grid : Array α) (hw : 0 ≤ w) (hh : 0 ≤ h)
    (f : Int → Array α → Except Unit (ForInStep (Array α)))
    (g : Int → Int → Array α → Except Unit (ForInStep (Array α)))
    (fg : ∀ row s t, f row s = .ok t → ∃ s', forIn (Rs.rangeI 0 w) s (g row) = .ok s' ∧ t = .yield s')
    (gs : ∀ row col s t, g row col s = .ok t → ∃ lat lon : α,
      read_f32_at data ((row * w + col) * 4) o = .ok lat ∧ read_f32_at data ((row * w + col) * 4 + 1) o = .ok lon ∧
      t = .yield (Rs.setIdx (Rs.setIdx s ((row * w + (w - 1 - col)) * 2) (seconds_to_rad lat))
        ((row * w + (w - 1 - col)) * 2 + 1) (-seconds_to_rad lon)))
    (run : forIn (Rs.rangeI 0 h) (Array.replicate (h * w * 2).toNat (0.0 : α)) f = .ok grid) :
    grid.size = (h * w * 2).toNat ∧
      ∀ row col : Int, 0 ≤ row → row < h → 0 ≤ col → col < w → X4NodeE7 data o w grid row col := by
  refine range_inv_e 0 h hh _ grid _
    (fun row (s : Array α) => s.size = (h * w * 2).toNat ∧
      ∀ r c : Int, 0 ≤ r → r < row → 0 ≤ c → c < w → X4NodeE7 data o w s r c)
    (fun s => s.size = (h * w * 2).toNat ∧
      ∀ r c : Int, 0 ≤ r → r < h → 0 ≤ c → c < w → X4NodeE7 data o w s r c)
    ⟨by simp, fun r c _ _ _ _ => by omega⟩ (fun _ x => x) ?_ run
  intro row s t hr0 hr1 ⟨hsize, hall⟩ hf
  obtain ⟨s', hin, rfl⟩ := fg _ _ _ hf
  refine range_inv_e 0 w hw _ s' _
    (fun col (s2 : Array α) => s2.size = (h * w * 2).toNat ∧
      (∀ r c : Int, 0 ≤ r → r < row → 0 ≤ c → c < w → X4NodeE7 data o w s2 r c) ∧
      ∀ c : Int, 0 ≤ c → c < col → X4NodeE7 data o w s2 row c)
    (fun s2 => s2.size = (h * w * 2).toNat ∧
      ∀ r c : Int, 0 ≤ r → r < row + 1 → 0 ≤ c → c < w → X4NodeE7 data o w s2 r c)
    ⟨hsize, hall, fun c _ _ => by omega⟩ ?_ ?_ hin
  · intro s2 ⟨h1, h2, h3⟩
    refine ⟨h1, fun r c a b d e => ?_⟩
    rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp b) with hlt | rfl
    · exact h2 r c a hlt d e
    · exact h3 c d e
  intro col s2 t hc0 hc1 ⟨h1, h2, h3⟩ hf
  obtain ⟨lat, lon, hlat, hlon, rfl⟩ := gs _ _ _ _ hf
  have hd : 0 ≤ row * w + (w - 1 - col) := by
    have := mul_nonneg hr0 hw; omega
  have hlt : ((row * w + (w - 1 - col)) * 2 + 1).toNat < s2.size := by
    have := mul_le_mul_of_nonneg_right (show row + 1 ≤ h by omega) hw
    rw [add_mul, one_mul] at this
    rw [h1]; omega
  refine ⟨by simpa using h1, fun r c a b d e => ?_, fun c a b => ?_⟩
  · exact x4_node_keepE7 data o w row col r c s2 _ _ ⟨hc0, hc1⟩ ⟨d, e⟩ a hr0 (.inl b) hlt (h2 r c a b d e)
  · rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp b) with hcl | rfl
    · exact x4_node_keepE7 data o w row col row c s2 _ _ ⟨hc0, hc1⟩ ⟨a, by omega⟩ hr0 hr0 (.inr ⟨rfl, hcl⟩) hlt
        (h3 c a hcl)
    · refine ⟨lat, lon, hlat, hlon, ?_, ?_⟩
      · rw [idx_setIdx _ _ _ _ (by omega) (by omega) (by rw [setIdx_size]; exact hlt), if_neg (by omega),
          idx_setIdx _ _ _ _ (by omega) (by omega) (by omega), if_pos rfl]
      · rw [idx_setIdx _ _ _ _ (by omega) (by omega) (by rw [setIdx_size]; exact hlt), if_pos rfl]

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

/-- The real number of 64 bits at byte `o`, in the byte order of the file. -/
noncomputable def x4_nD (b : Array Int) (ord : Order) (o : Int) : ℝ := read_f64 (Rs.slice b o (o + 8)) ord

/-- The real number of 32 bits at byte `o`, in the byte order of the file. -/
noncomputable def x4_nF (b : Array Int) (ord : Order) (o : Int) : ℝ :=
  match ord with
  | .Little => Num.ofBits32 (Rs.leInt (Rs.slice b o (o + 4)))
  | .Big => Num.ofBits32 (Rs.leInt (Rs.slice b o (o + 4)).reverse)

/-- The number of records that the header at byte `c` gives (`GS_COUNT`). -/
noncomputable def x4_nCount (b : Array Int) (ord : Order) (c : Int) : Int := read_u32 (α := ℝ) (Rs.slice b (c + 168) (c + 172)) ord

structure X4GridAt (b : Array Int) (ord : Order) (c : Int) (g : NtvGrid ℝ) : Prop where
  magic : Rs.slice b c (c + 8) = #[83, 85, 66, 95, 78, 65, 77, 69]
  name : g.grid_name = latin8 (α := ℝ) (Rs.slice b (c + 8) (c + 16))
  parent : g.parent_name = latin8 (α := ℝ) (Rs.slice b (c + 24) (c + 32))
  south : g.extent.south = x4_nD b ord (c + 72) * ARCSEC_TO_RAD
  north : g.extent.north = x4_nD b ord (c + 88) * ARCSEC_TO_RAD
  east : g.extent.east = -x4_nD b ord (c + 104) * ARCSEC_TO_RAD
  west : g.extent.west = -x4_nD b ord (c + 120) * ARCSEC_TO_RAD
  res : g.extent.res_y = x4_nD b ord (c + 136) * ARCSEC_TO_RAD ∧ g.extent.res_x = x4_nD b ord (c + 152) * ARCSEC_TO_RAD
  steps : 0 < g.extent.res_x ∧ 0 < g.extent.res_y
  ordered : g.extent.west < g.extent.east ∧ g.extent.south < g.extent.north
  width : 1 ≤ g.width
  height : 1 ≤ g.height
  count : x4_nCount b ord c / g.width = g.height ∧ g.width * g.height ≤ x4_nCount b ord c
  inside : c + 176 + 16 * x4_nCount b ord c ≤ (b.size : Int)
  size : g.samples.size = (g.height * g.width * 2).toNat
  nodes : ∀ row col : Int, 0 ≤ row → row < g.height → 0 ≤ col → col < g.width →
    Rs.idx g.samples ((row * g.width + (g.width - 1 - col)) * 2)
        = seconds_to_rad (x4_nF b ord (c + 176 + 16 * (row * g.width + col))) ∧
      Rs.idx g.samples ((row * g.width + (g.width - 1 - col)) * 2 + 1)
        = -seconds_to_rad (x4_nF b ord (c + 176 + 16 * (row * g.width + col) + 4))

inductive X4Chain (b : Array Int) (ord : Order) (start : Int) : List (NtvGrid ℝ) → Int → Prop
  | nil : X4Chain b ord start [] start
  | snoc {l c g} : X4Chain b ord start l c → X4GridAt b ord c g →
      X4Chain b ord start (l ++ [g]) (c + 176 + 16 * x4_nCount b ord c)

theorem x4_sub_slice (b : Array Int) (lo hi i j : Int) (h0 : 0 ≤ lo) (hi0 : 0 ≤ i) (hj : 0 ≤ j)
    (h : lo + j ≤ hi) : Rs.slice (Rs.slice b lo hi) i j = Rs.slice b (lo + i) (lo + j) := by
  unfold Rs.slice
  rw [Array.extract_extract]
  congr 1
  · omega
  · omega

theorem x4_f32_at (b : Array Int) (lo hi index : Int) (ord : Order) (v : ℝ) (h0 : 0 ≤ lo) (hi0 : 0 ≤ index)
    (hfit : lo + (index * 4 + 4) ≤ hi)
    (h : read_f32_at (Rs.slice b lo hi) index ord = .ok v) : v = x4_nF b ord (lo + index * 4) := by
  unfold read_f32_at at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases h
  rename_i start hstart
  have es : start = index * 4 := by
    unfold Rs.checkedI Rs.okOr at hstart
    split at hstart
    · rename_i w hw
      split at hw
      · injection hw with hw
        injection hstart with e
        omega
      · cases hw
    · cases hstart
  subst es
  split at h
  · cases h
  injection h with h
  rw [x4_sub_slice b lo hi (index * 4) (index * 4 + 4) h0 (by omega) (by omega) hfit] at h
  unfold x4_nF
  rw [show lo + index * 4 + 4 = lo + (index * 4 + 4) by omega]
  exact h.symm

theorem x4_u32_nonneg (b : Array Int) (hb : ∀ x ∈ b, 0 ≤ x) (lo hi : Int) (ord : Order) :
    0 ≤ read_u32 (α := ℝ) (Rs.slice b lo hi) ord := by
  have le0 : ∀ l : List Int, (∀ x ∈ l, 0 ≤ x) → 0 ≤ l.foldr (fun x n => x + 256 * n) 0 := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro h
      have h1 := h a (by simp)
      have h2 := ih (fun x hx => h x (by simp [hx]))
      rw [List.foldr_cons]; omega
  have sub : ∀ (a : Array Int) (i j : Int), (∀ x ∈ a, 0 ≤ x) → ∀ x ∈ Rs.slice a i j, 0 ≤ x := by
    intro a i j ha x hx
    unfold Rs.slice at hx
    obtain ⟨k, hk, rfl⟩ := Array.mem_extract_iff_getElem.mp hx
    exact ha _ (Array.getElem_mem _)
  have mem := sub _ 0 4 (sub b lo hi hb)
  unfold read_u32
  cases ord <;> simp only [Id.run, pure, Rs.leInt] <;> refine le0 _ (fun x hx => mem x ?_) <;> simpa using hx

theorem x4_castJ4 {c : Prop} [Decidable c] {a b : Int}
    (h : Except.mapError (fun (_ : Unit) => ()) (if c then Except.ok a else Except.error ()) = Except.ok b) :
    b = a ∧ c := by
  split at h
  · injection h with h; exact ⟨h.symm, ‹c›⟩
  · cases h

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem x4_load_places (bytes : Array Int) (gs : Array (NtvGrid ℝ)) (hb : ∀ x ∈ bytes, 0 ≤ x)
    (ok : load bytes = .ok gs) :
    ∃ ord : Order, ∃ count e : Int,
      ord = (if Rs.idx bytes 8 = 11 then Order.Little else Order.Big) ∧
      count = read_u32 (α := ℝ) (Rs.slice bytes 40 44) ord ∧ 1 ≤ count ∧ count ≤ 10000 ∧ gs.size = count.toNat ∧
      X4Chain bytes ord 176 gs.toList e ∧ e ≤ (bytes.size : Int) := by
  unfold load at ok
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
  split at ok
  · cases ok
  rename_i hfirst
  have eH : (HEADER (α := ℝ) : Int) = 176 := rfl
  have h176 : 176 ≤ (bytes.size : Int) := by
    rw [not_or, not_lt, eH] at hfirst
    simpa using hfirst.1
  generalize hord : (if Rs.idx bytes 8 = 11 then Order.Little else Order.Big) = order at ok
  generalize hcount : read_u32 (α := ℝ) (Rs.slice bytes 40 44) order = count at ok
  have hc0 : 0 ≤ count := hcount ▸ x4_u32_nonneg bytes hb 40 44 order
  split at ok
  · cases ok
  rename_i hcnt
  split at ok
  · cases ok
  rename_i s hs
  simp only [Except.ok.injEq] at ok
  subst ok
  have key : s.2.size = count.toNat ∧ X4Chain bytes order 176 s.2.toList s.1 ∧ s.1 ≤ (bytes.size : Int) := by
    refine range_inv_e 0 count hc0 _ s _
      (fun i st => st.2.size = i.toNat ∧ X4Chain bytes order 176 st.2.toList st.1 ∧ st.1 ≤ (bytes.size : Int)
        ∧ 176 ≤ st.1)
      (fun st => st.2.size = count.toNat ∧ X4Chain bytes order 176 st.2.toList st.1 ∧ st.1 ≤ (bytes.size : Int))
      ?_ (fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩) ?_ hs
    · exact ⟨by simp, X4Chain.nil, h176, le_refl _⟩
    intro i st t hi0 hi1 hP hf
    obtain ⟨hsize, hchain, hle, hge⟩ := hP
    repeat' (split at hf <;> try (cases hf; done))
    rename_i hlen1 hmagic _ extent hext _ columns hcols _ rows hrows hdim _ cu hcu _ ru hru hdiv _ gsn hgs _ len hlen
      _ fin hfin hlen2 _ cw hcw _ rw' hrw _ grid hloop
    obtain ⟨e1, -⟩ := x4_castJ4 hcu
    obtain ⟨e2, -⟩ := x4_castJ4 hru
    obtain ⟨e3, -⟩ := x4_castJ4 hgs
    obtain ⟨e4, -⟩ := x4_castJ4 hcw
    obtain ⟨e5, -⟩ := x4_castJ4 hrw
    subst cu ru gsn cw rw'
    simp only [Except.ok.injEq] at hf
    subst t
    simp only [not_or, not_le] at hdim
    simp only [not_or, not_not] at hdiv
    have sl : ∀ i j : Int, 0 ≤ i → 0 ≤ j → j ≤ 176 →
        Rs.slice (Rs.slice bytes st.1 (st.1 + HEADER (α := ℝ))) i j = Rs.slice bytes (st.1 + i) (st.1 + j) := by
      intro i j a b c
      exact x4_sub_slice bytes _ _ i j (by omega) a b (by rw [eH]; omega)
    rw [sl 0 8 (by omega) (by omega) (by omega), add_zero] at hmagic
    simp only [sl 72 80 (by omega) (by omega) (by omega), sl 88 96 (by omega) (by omega) (by omega),
      sl 104 112 (by omega) (by omega) (by omega), sl 120 128 (by omega) (by omega) (by omega),
      sl 136 144 (by omega) (by omega) (by omega), sl 152 160 (by omega) (by omega) (by omega)] at hext
    have en : ∀ i j : Int, j = i + 8 →
        read_f64 (α := ℝ) (Rs.slice bytes (st.1 + i) (st.1 + j)) order = x4_nD bytes order (st.1 + i) := by
      intro i j h; unfold x4_nD; rw [h, add_assoc]
    simp only [en 72 80 (by omega), en 88 96 (by omega), en 104 112 (by omega), en 120 128 (by omega),
      en 136 144 (by omega), en 152 160 (by omega)] at hext
    have ec : read_u32 (α := ℝ) (Rs.slice (Rs.slice bytes st.1 (st.1 + HEADER (α := ℝ))) 168 172) order
        = x4_nCount bytes order st.1 := by rw [sl 168 172 (by omega) (by omega) (by omega)]; rfl
    rw [ec] at hdiv hlen
    have hn0 : 0 ≤ x4_nCount bytes order st.1 := x4_u32_nonneg bytes hb _ _ order
    have elen : len = x4_nCount bytes order st.1 * 16 := by
      unfold Rs.checkedI Rs.okOr at hlen
      split at hlen
      · rename_i w hw
        split at hw
        · injection hw with hw
          injection hlen with e
          omega
        · cases hw
      · cases hlen
    subst len
    obtain rfl : fin = st.1 + HEADER (α := ℝ) + x4_nCount bytes order st.1 * 16 := by
      unfold Rs.checkedI Rs.okOr at hfin
      split at hfin
      · rename_i w hw
        split at hw
        · injection hw with hw
          injection hfin with e
          omega
        · cases hw
      · cases hfin
    rw [eH] at hlen2 hloop
    have hin : st.1 + 176 + 16 * x4_nCount bytes order st.1 ≤ (bytes.size : Int) := by
      rw [not_lt] at hlen2
      simp only [Int.ofNat_eq_natCast] at hlen2
      omega
    have hquot : x4_nCount bytes order st.1 / columns = rows := by
      rw [← Int.tdiv_eq_ediv_of_nonneg hn0]; exact hdiv.2
    have hmul : columns * rows ≤ x4_nCount bytes order st.1 := by
      rw [← hquot]; exact Int.mul_ediv_self_le (by omega)
    have f := x4_fill_nodesE7 (α := ℝ)
      (data := Rs.slice bytes (st.1 + 176) (st.1 + 176 + x4_nCount bytes order st.1 * 16)) (o := order)
      (w := _) (h := _) (run := hloop) (hw := Int.le_of_lt hdim.1) (hh := Int.le_of_lt hdim.2)
      (g := ?g) (fg := ?fg) (gs := ?gs)
    case fg =>
      intro row sm t h
      split at h
      · cases h
      injection h with h
      exact ⟨_, ‹_›, h.symm⟩
    case gs =>
      intro row col sm t h
      split at h
      · cases h
      rename_i lat hlat
      split at h
      · cases h
      rename_i lon hlon
      injection h with h
      exact ⟨lat, lon, hlat, hlon, h.symm⟩
    have spec := x4_try_new_spec _ _ _ _ _ _ _ _ hext
    obtain ⟨⟨hwe, hsn, hrx, hry⟩, -, w0, s0, e0, n0, rx0, ry0, -⟩ := spec
    have at_ : X4GridAt bytes order st.1 ⟨columns, rows, extent, grid, latin8 (α := ℝ)
        (Rs.slice (Rs.slice bytes st.1 (st.1 + HEADER (α := ℝ))) 8 16),
        latin8 (α := ℝ) (Rs.slice (Rs.slice bytes st.1 (st.1 + HEADER (α := ℝ))) 24 32)⟩ := by
      refine ⟨not_not.mp hmagic, by rw [sl 8 16 (by omega) (by omega) (by omega)],
        by rw [sl 24 32 (by omega) (by omega) (by omega)], s0, n0, e0, w0, ⟨ry0, rx0⟩, ⟨by rw [rx0]; exact lt_trans (by norm_num) hrx, by rw [ry0]; exact lt_trans (by norm_num) hry⟩,
        ⟨by rw [w0, e0]; exact hwe, by rw [s0, n0]; exact hsn⟩, hdim.1, hdim.2, ⟨hquot, hmul⟩, hin, f.1, ?_⟩
      intro row col hr0 hr1 hc0' hc1
      obtain ⟨lat, lon, hlat, hlon, v1, v2⟩ := f.2 row col hr0 hr1 hc0' hc1
      have hk0 : 0 ≤ row * columns + col := by
        have := mul_nonneg hr0 (show 0 ≤ columns by have := hdim.1; omega); omega
      have hk1 : row * columns + col + 1 ≤ columns * rows := by
        have := mul_le_mul_of_nonneg_right (show row + 1 ≤ rows by exact Int.add_one_le_of_lt hr1)
          (show 0 ≤ columns by have := hdim.1; omega)
        rw [add_mul, one_mul] at this
        rw [mul_comm columns rows]
        have : col + 1 ≤ columns := Int.add_one_le_of_lt hc1
        omega
      have elat := x4_f32_at bytes _ _ _ order lat (by omega) (by omega) (by omega) hlat
      have elon := x4_f32_at bytes _ _ _ order lon (by omega) (by omega) (by omega) hlon
      rw [show st.1 + 176 + (row * columns + col) * 4 * 4 = st.1 + 176 + 16 * (row * columns + col) by omega] at elat
      rw [show st.1 + 176 + ((row * columns + col) * 4 + 1) * 4
        = st.1 + 176 + 16 * (row * columns + col) + 4 by omega] at elon
      exact ⟨by rw [v1, elat], by rw [v2, elon]⟩
    have next := X4Chain.snoc hchain at_
    have ecur : st.1 + HEADER (α := ℝ) + x4_nCount bytes order st.1 * 16
        = st.1 + 176 + 16 * x4_nCount bytes order st.1 := by rw [eH]; omega
    refine ⟨by simp [hsize]; omega, ?_, ?_, ?_⟩
    · show X4Chain bytes order 176 (st.2.push _).toList _
      rw [Array.toList_push, ecur]
      exact next
    · show st.1 + HEADER (α := ℝ) + x4_nCount bytes order st.1 * 16 ≤ _
      omega
    · show 176 ≤ st.1 + HEADER (α := ℝ) + x4_nCount bytes order st.1 * 16
      omega
  exact ⟨order, count, s.1, rfl, hcount.symm, by omega, by omega, key.1, key.2.1, key.2.2⟩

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

theorem x4_sheet_node (v : ℤ → ℤ → ℝ) (i j : ℤ) : x4_sheet v i j = v i j := by unfold x4_sheet; rw [x4_line_node, x4_line_node]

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


/-- Where the header of sub-grid `k` starts: after the 176 bytes of the header of the file, each sub-grid takes 176 bytes of header and 16 bytes for each record. -/
noncomputable def x4_start (b : Array ℤ) (ord : Order) : ℕ → ℤ
  | 0 => 176
  | k + 1 => x4_start b ord k + 176 + 16 * x4_nCount b ord (x4_start b ord k)

theorem x4_chain (b : Array ℤ) (ord : Order) (l : List (NtvGrid ℝ)) (e : ℤ) (h : X4Chain b ord 176 l e) :
    e = x4_start b ord l.length ∧ ∀ k g, l[k]? = some g → X4GridAt b ord (x4_start b ord k) g := by
  induction h with
  | nil => exact ⟨rfl, fun k g h => by simp at h⟩
  | @snoc l c g _ at_ ih =>
    obtain ⟨rfl, ih⟩ := ih
    refine ⟨by rw [List.length_append]; rfl, fun k g' h => ?_⟩
    rcases Nat.lt_trichotomy k l.length with q | q | q
    · rw [List.getElem?_append_left q] at h; exact ih k g' h
    · subst q; simp at h; rw [← h]; exact at_
    · rw [List.getElem?_eq_none (by simp; omega)] at h; cases h

/-- The grid that `GridSet::from_ntv2` makes of a sub-grid, before it is put in the tree. -/
noncomputable def x4_made (g : NtvGrid ℝ) : Node ℝ :=
  { width := g.width, height := g.height, extent := g.extent, bottom_up := true, spp := 2, samples := tiles.Samples.Flat g.samples, scale := #[], offset := #[], nodata := none, meta' := #[],
    grid_name := g.grid_name, parent_name := g.parent_name, children := #[], inherit := none, horizontal := some { lat := 0, lon := 1, to_radian := 1.0, positive_east := true }, vertical := none }

theorem x4_made_corner (g : NtvGrid ℝ) (size : g.samples.size = (g.height * g.width * 2).toNat) (w1 : g.width ≤ 2147483647) (h1 : g.height ≤ 2147483647) (k l : ℤ) (k0 : 0 ≤ k) (k1 : k < g.width) (l0 : 0 ≤ l) (l1 : l < g.height) :
    h_corner (x4_made g) k l = some (Rs.idx g.samples ((l * g.width + k) * 2 + 1), Rs.idx g.samples ((l * g.width + k) * 2)) := by
  have p0 : 0 ≤ l * g.width := mul_nonneg l0 (by omega)
  have p1 : l * g.width + k + 1 ≤ g.height * g.width := by
    have := mul_le_mul_of_nonneg_right (show l + 1 ≤ g.height by omega) (show 0 ≤ g.width by omega)
    rw [add_mul, one_mul] at this; omega
  have read : ∀ i : ℤ, 0 ≤ i → i < g.height * g.width * 2 → Rs.getO g.samples i = some (Rs.idx g.samples i) := by
    intro i i0 i1
    have : i.toNat < g.samples.size := by rw [size]; omega
    unfold Rs.getO Rs.idx
    rw [Array.getElem?_eq_getElem this, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem this]; rfl
  have val : ∀ s : ℤ, 0 ≤ s → s < 2 → (x4_made g).value s k l = some (Rs.idx g.samples ((l * g.width + k) * 2 + s)) := by
    intro s s0 s1
    unfold Node.value x4_made
    dsimp only
    rw [if_neg (by omega), if_pos rfl, if_pos ⟨k0, by omega⟩, if_pos ⟨l0, by omega⟩, if_pos ⟨by omega, by omega⟩]
    simp only [Except.toOption, Option.bind_eq_bind, Option.bind_some, tiles.Samples.get]
    rw [read _ (by omega) (by omega)]
    simp [Rs.getO]
  have nd : ∀ v, (x4_made g).nodata_value v = false := by intro v; simp [Node.nodata_value, x4_made, num_isNan]
  unfold h_corner
  simp only [show (x4_made g).horizontal = some { lat := 0, lon := 1, to_radian := 1.0, positive_east := true } from rfl, Option.bind_eq_bind, Option.bind_some, val 0 (by omega) (by omega), val 1 (by omega) (by omega), nd]
  simp [round_factor, Gen.projections.gridshift.f32_from_f64, num_mul, one_lit, Num.toF32]

/-- An NTv2 file on the ground: `k` is the number of a sub-grid, `S` and `E` its south and east limits, `dy` and `dx` its steps, as its header gives them, in seconds of arc, longitudes counted to the west.
Its record number `row * columns + col` stands at the latitude `S + row dy` and the longitude `E + col dx` west; at this place the shift is that of the record, its first number to the north and its second one to
the west, in either byte order, when the west limit of the header is `columns - 1` steps from the east one. -/
theorem x4_record (bytes : Array ℤ) (gs : Array (NtvGrid ℝ)) (hb : ∀ x ∈ bytes, 0 ≤ x) (ok : load bytes = .ok gs) (few : bytes.size ≤ 34359738352) :
    ∃ ord : Order, ord = (if Rs.idx bytes 8 = 11 then Order.Little else Order.Big) ∧ x4_start bytes ord gs.size ≤ bytes.size ∧ ∀ (k : ℕ) (g : NtvGrid ℝ), gs[k]? = some g → ∀ (S E W dy dx : ℝ) (c : ℤ), c = x4_start bytes ord k →
      S = x4_nD bytes ord (c + 72) → E = x4_nD bytes ord (c + 104) → W = x4_nD bytes ord (c + 120) → dy = x4_nD bytes ord (c + 136) → dx = x4_nD bytes ord (c + 152) →
      2 ≤ g.width → 2 ≤ g.height → W = E + (g.width - 1) * dx → ∀ row col : ℤ, 0 ≤ row → row < g.height → 0 ≤ col → col < g.width →
      h_interpolate (x4_made g) (-(E + col * dx) * ARCSEC_TO_RAD - g.extent.west) ((S + row * dy) * ARCSEC_TO_RAD - g.extent.south) =
        some (-x4_nF bytes ord (c + 176 + 16 * (row * g.width + col) + 4) * ARCSEC_TO_RAD, x4_nF bytes ord (c + 176 + 16 * (row * g.width + col)) * ARCSEC_TO_RAD) := by
  obtain ⟨ord, count, e, ho, -, -, -, -, ch, he⟩ := x4_load_places bytes gs hb ok
  obtain ⟨rfl, at_⟩ := x4_chain bytes ord _ _ ch
  refine ⟨ord, ho, by simpa using he, ?_⟩
  rintro k g hk S E W dy dx c rfl rfl rfl rfl rfl rfl w2 h2 west row col r0 r1 c0 c1
  have A := at_ k g (by simpa using hk)
  have area : g.width * g.height ≤ 2147483647 := by
    have a := A.count.2
    have b := A.inside
    have st : ∀ k, 176 ≤ x4_start bytes ord k := by
      intro k
      induction k with
      | zero => exact le_refl _
      | succ k ih =>
        have := x4_u32_nonneg bytes hb (x4_start bytes ord k + 168) (x4_start bytes ord k + 172) ord
        show 176 ≤ x4_start bytes ord k + 176 + 16 * x4_nCount bytes ord (x4_start bytes ord k)
        unfold x4_nCount; omega
    have := st k
    have : 0 ≤ g.width * g.height := by positivity
    omega
  have w1 : g.width ≤ 2147483647 := by nlinarith
  have h1 : g.height ≤ 2147483647 := by nlinarith
  have rp := A.res
  obtain ⟨c', hc⟩ : ∃ c', c' = x4_start bytes ord k := ⟨_, rfl⟩
  rw [← hc] at A rp west ⊢
  have ex : -(x4_nD bytes ord (c' + 104) + col * x4_nD bytes ord (c' + 152)) * ARCSEC_TO_RAD - g.extent.west = ((g.width - 1 - col : ℤ) : ℝ) * g.extent.res_x := by
    rw [A.west, rp.2, west]; push_cast; ring
  have ey : (x4_nD bytes ord (c' + 72) + row * x4_nD bytes ord (c' + 136)) * ARCSEC_TO_RAD - g.extent.south = ((row : ℤ) : ℝ) * g.extent.res_y := by
    rw [A.south, rp.1]; ring
  rw [ex, ey]
  have bound : ∀ (i n : ℤ) (q : ℝ), 0 < q → 0 ≤ i → i < n → 0 ≤ (i : ℝ) * q ∧ (i : ℝ) * q ≤ (n - 1) * q := by
    intro i n q q0 i0 i1
    have a : (0 : ℝ) ≤ i := by exact_mod_cast i0
    have b : (i : ℝ) ≤ n - 1 := by exact_mod_cast (show i ≤ n - 1 by omega)
    exact ⟨mul_nonneg a q0.le, mul_le_mul_of_nonneg_right b q0.le⟩
  have bx := bound (g.width - 1 - col) g.width _ A.steps.1 (by omega) (by omega)
  have by' := bound row g.height _ A.steps.2 r0 r1
  have field := x4_h_field (x4_made g) (fun i j => Rs.idx g.samples ((j * g.width + i) * 2 + 1)) (fun i j => Rs.idx g.samples ((j * g.width + i) * 2)) (((g.width - 1 - col : ℤ) : ℝ) * g.extent.res_x, ((row : ℤ) : ℝ) * g.extent.res_y)
    ⟨w2, w1⟩ ⟨h2, h1⟩ A.steps.1 A.steps.2 (fun i j i0 i1 j0 j1 => x4_made_corner g A.size w1 h1 i j i0 i1 j0 j1) bx.1 bx.2 by'.1 by'.2
  refine field.trans ?_
  have cl : ∀ n i : ℤ, 0 ≤ i → i < n → x4_clamp n i = i := fun n i a b => by unfold x4_clamp; omega
  unfold x4_shift
  dsimp only
  rw [show (x4_made g).extent = g.extent from rfl, show (x4_made g).width = g.width from rfl, show (x4_made g).height = g.height from rfl, mul_div_cancel_right₀ _ A.steps.1.ne', mul_div_cancel_right₀ _ A.steps.2.ne',
    x4_sheet_node, x4_sheet_node, cl g.width (g.width - 1 - col) (by omega) (by omega), cl g.height row r0 r1]
  have n := A.nodes row col r0 r1 c0 c1
  have sr : ∀ v : ℝ, seconds_to_rad v = v * ARCSEC_TO_RAD := by intro v; simp [seconds_to_rad, ntv2.f32_from_f64, num_mul, Num.toF32]
  rw [sr, sr] at n
  rw [n.1, n.2, neg_mul]

end ProjModel.X4Ntv2
