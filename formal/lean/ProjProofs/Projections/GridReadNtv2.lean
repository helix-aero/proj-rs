import ProjProofs.Projections.RestNtv2
import ProjProofs.Projections.GridLocate

/-! # NTv2: every sub-grid is the block of the file at its place -/

namespace ProjModel.Gen.projections.gridshift.ReadJ4

open ProjModel.LotC ProjModel.Gen.projections.gridshift ProjModel.Gen.projections.gridshift.ntv2

/-- The double at byte `o`, in the file's byte order. -/
noncomputable def nD (b : Array Int) (ord : Order) (o : Int) : ℝ := read_f64 (Rs.slice b o (o + 8)) ord

/-- The float at byte `o`, in the file's byte order. -/
noncomputable def nF (b : Array Int) (ord : Order) (o : Int) : ℝ :=
  match ord with
  | .Little => Num.ofBits32 (Rs.leInt (Rs.slice b o (o + 4)))
  | .Big => Num.ofBits32 (Rs.leInt (Rs.slice b o (o + 4)).reverse)

/-- `GS_COUNT` of the sub-grid whose header starts at `c`. -/
noncomputable def nCount (b : Array Int) (ord : Order) (c : Int) : Int := read_u32 (α := ℝ) (Rs.slice b (c + 168) (c + 172)) ord

/-- Grid `g` is what the sub-grid at byte `c` of the file says: header fields in arc-seconds, the two longitudes
negated, and data record `row * width + col` (counted east to west) stored at column `width - 1 - col`. -/
structure GridAt (b : Array Int) (ord : Order) (c : Int) (g : NtvGrid ℝ) : Prop where
  magic : Rs.slice b c (c + 8) = #[83, 85, 66, 95, 78, 65, 77, 69]
  name : g.grid_name = latin8 (α := ℝ) (Rs.slice b (c + 8) (c + 16))
  parent : g.parent_name = latin8 (α := ℝ) (Rs.slice b (c + 24) (c + 32))
  south : g.extent.south = nD b ord (c + 72) * ARCSEC_TO_RAD
  north : g.extent.north = nD b ord (c + 88) * ARCSEC_TO_RAD
  east : g.extent.east = -nD b ord (c + 104) * ARCSEC_TO_RAD
  west : g.extent.west = -nD b ord (c + 120) * ARCSEC_TO_RAD
  res : g.extent.res_y = nD b ord (c + 136) * ARCSEC_TO_RAD ∧ g.extent.res_x = nD b ord (c + 152) * ARCSEC_TO_RAD
  ordered : g.extent.west < g.extent.east ∧ g.extent.south < g.extent.north
  width : 1 ≤ g.width
  height : 1 ≤ g.height
  count : nCount b ord c / g.width = g.height ∧ g.width * g.height ≤ nCount b ord c
  inside : c + 176 + 16 * nCount b ord c ≤ (b.size : Int)
  size : g.samples.size = (g.height * g.width * 2).toNat
  nodes : ∀ row col : Int, 0 ≤ row → row < g.height → 0 ≤ col → col < g.width →
    Rs.idx g.samples ((row * g.width + (g.width - 1 - col)) * 2)
        = seconds_to_rad (nF b ord (c + 176 + 16 * (row * g.width + col))) ∧
      Rs.idx g.samples ((row * g.width + (g.width - 1 - col)) * 2 + 1)
        = -seconds_to_rad (nF b ord (c + 176 + 16 * (row * g.width + col) + 4))

/-- The sub-grids follow one another: each starts where the previous one ends, `176 + 16 * GS_COUNT` bytes on. -/
inductive Chain (b : Array Int) (ord : Order) (start : Int) : List (NtvGrid ℝ) → Int → Prop
  | nil : Chain b ord start [] start
  | snoc {l c g} : Chain b ord start l c → GridAt b ord c g →
      Chain b ord start (l ++ [g]) (c + 176 + 16 * nCount b ord c)

private theorem sub_slice (b : Array Int) (lo hi i j : Int) (h0 : 0 ≤ lo) (hi0 : 0 ≤ i) (hj : 0 ≤ j)
    (h : lo + j ≤ hi) : Rs.slice (Rs.slice b lo hi) i j = Rs.slice b (lo + i) (lo + j) := by
  unfold Rs.slice
  rw [Array.extract_extract]
  congr 1
  · omega
  · omega

private theorem f32_at (b : Array Int) (lo hi index : Int) (ord : Order) (v : ℝ) (h0 : 0 ≤ lo) (hi0 : 0 ≤ index)
    (hfit : lo + (index * 4 + 4) ≤ hi)
    (h : read_f32_at (Rs.slice b lo hi) index ord = .ok v) : v = nF b ord (lo + index * 4) := by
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
  rw [sub_slice b lo hi (index * 4) (index * 4 + 4) h0 (by omega) (by omega) hfit] at h
  unfold nF
  rw [show lo + index * 4 + 4 = lo + (index * 4 + 4) by omega]
  exact h.symm

private theorem u32_nonneg (b : Array Int) (hb : ∀ x ∈ b, 0 ≤ x) (lo hi : Int) (ord : Order) :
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

private theorem castJ4 {c : Prop} [Decidable c] {a b : Int}
    (h : Except.mapError (fun (_ : Unit) => ()) (if c then Except.ok a else Except.error ()) = Except.ok b) :
    b = a ∧ c := by
  split at h
  · injection h with h; exact ⟨h.symm, ‹c›⟩
  · cases h

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- **An accepted NTv2 file of bytes**: the byte order is little when byte 8 is 11 and big otherwise, the sub-grid
count of bytes 40..44 is in `1..10000`, and the grids returned are, in order, the sub-grids of the file laid end to
end from byte 176, none of them reading past the end of the file. -/
theorem load_places (bytes : Array Int) (gs : Array (NtvGrid ℝ)) (hb : ∀ x ∈ bytes, 0 ≤ x)
    (ok : load bytes = .ok gs) :
    ∃ ord : Order, ∃ count e : Int,
      ord = (if Rs.idx bytes 8 = 11 then Order.Little else Order.Big) ∧
      count = read_u32 (α := ℝ) (Rs.slice bytes 40 44) ord ∧ 1 ≤ count ∧ count ≤ 10000 ∧ gs.size = count.toNat ∧
      Chain bytes ord 176 gs.toList e ∧ e ≤ (bytes.size : Int) := by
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
  have hc0 : 0 ≤ count := hcount ▸ u32_nonneg bytes hb 40 44 order
  split at ok
  · cases ok
  rename_i hcnt
  split at ok
  · cases ok
  rename_i s hs
  simp only [Except.ok.injEq] at ok
  subst ok
  have key : s.2.size = count.toNat ∧ Chain bytes order 176 s.2.toList s.1 ∧ s.1 ≤ (bytes.size : Int) := by
    refine range_inv_e 0 count hc0 _ s _
      (fun i st => st.2.size = i.toNat ∧ Chain bytes order 176 st.2.toList st.1 ∧ st.1 ≤ (bytes.size : Int)
        ∧ 176 ≤ st.1)
      (fun st => st.2.size = count.toNat ∧ Chain bytes order 176 st.2.toList st.1 ∧ st.1 ≤ (bytes.size : Int))
      ?_ (fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩) ?_ hs
    · exact ⟨by simp, Chain.nil, h176, le_refl _⟩
    intro i st t hi0 hi1 hP hf
    obtain ⟨hsize, hchain, hle, hge⟩ := hP
    repeat' (split at hf <;> try (cases hf; done))
    rename_i hlen1 hmagic _ extent hext _ columns hcols _ rows hrows hdim _ cu hcu _ ru hru hdiv _ gsn hgs _ len hlen
      _ fin hfin hlen2 _ cw hcw _ rw' hrw _ grid hloop
    obtain ⟨e1, -⟩ := castJ4 hcu
    obtain ⟨e2, -⟩ := castJ4 hru
    obtain ⟨e3, -⟩ := castJ4 hgs
    obtain ⟨e4, -⟩ := castJ4 hcw
    obtain ⟨e5, -⟩ := castJ4 hrw
    subst cu ru gsn cw rw'
    simp only [Except.ok.injEq] at hf
    subst t
    simp only [not_or, not_le] at hdim
    simp only [not_or, not_not] at hdiv
    have sl : ∀ i j : Int, 0 ≤ i → 0 ≤ j → j ≤ 176 →
        Rs.slice (Rs.slice bytes st.1 (st.1 + HEADER (α := ℝ))) i j = Rs.slice bytes (st.1 + i) (st.1 + j) := by
      intro i j a b c
      exact sub_slice bytes _ _ i j (by omega) a b (by rw [eH]; omega)
    rw [sl 0 8 (by omega) (by omega) (by omega), add_zero] at hmagic
    simp only [sl 72 80 (by omega) (by omega) (by omega), sl 88 96 (by omega) (by omega) (by omega),
      sl 104 112 (by omega) (by omega) (by omega), sl 120 128 (by omega) (by omega) (by omega),
      sl 136 144 (by omega) (by omega) (by omega), sl 152 160 (by omega) (by omega) (by omega)] at hext
    have en : ∀ i j : Int, j = i + 8 →
        read_f64 (α := ℝ) (Rs.slice bytes (st.1 + i) (st.1 + j)) order = nD bytes order (st.1 + i) := by
      intro i j h; unfold nD; rw [h, add_assoc]
    simp only [en 72 80 (by omega), en 88 96 (by omega), en 104 112 (by omega), en 120 128 (by omega),
      en 136 144 (by omega), en 152 160 (by omega)] at hext
    have ec : read_u32 (α := ℝ) (Rs.slice (Rs.slice bytes st.1 (st.1 + HEADER (α := ℝ))) 168 172) order
        = nCount bytes order st.1 := by rw [sl 168 172 (by omega) (by omega) (by omega)]; rfl
    rw [ec] at hdiv hlen
    have hn0 : 0 ≤ nCount bytes order st.1 := u32_nonneg bytes hb _ _ order
    have elen : len = nCount bytes order st.1 * 16 := by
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
    obtain rfl : fin = st.1 + HEADER (α := ℝ) + nCount bytes order st.1 * 16 := by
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
    have hin : st.1 + 176 + 16 * nCount bytes order st.1 ≤ (bytes.size : Int) := by
      rw [not_lt] at hlen2
      simp only [Int.ofNat_eq_natCast] at hlen2
      omega
    have hquot : nCount bytes order st.1 / columns = rows := by
      rw [← Int.tdiv_eq_ediv_of_nonneg hn0]; exact hdiv.2
    have hmul : columns * rows ≤ nCount bytes order st.1 := by
      rw [← hquot]; exact Int.mul_ediv_self_le (by omega)
    have f := ntv2.fill_nodesE7 (α := ℝ)
      (data := Rs.slice bytes (st.1 + 176) (st.1 + 176 + nCount bytes order st.1 * 16)) (o := order)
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
    have spec := Extent.try_new_spec _ _ _ _ _ _ _ _ hext
    obtain ⟨⟨hwe, hsn, -, -⟩, -, w0, s0, e0, n0, rx0, ry0, -⟩ := spec
    have at_ : GridAt bytes order st.1 ⟨columns, rows, extent, grid, latin8 (α := ℝ)
        (Rs.slice (Rs.slice bytes st.1 (st.1 + HEADER (α := ℝ))) 8 16),
        latin8 (α := ℝ) (Rs.slice (Rs.slice bytes st.1 (st.1 + HEADER (α := ℝ))) 24 32)⟩ := by
      refine ⟨not_not.mp hmagic, by rw [sl 8 16 (by omega) (by omega) (by omega)],
        by rw [sl 24 32 (by omega) (by omega) (by omega)], s0, n0, e0, w0, ⟨ry0, rx0⟩,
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
      have elat := f32_at bytes _ _ _ order lat (by omega) (by omega) (by omega) hlat
      have elon := f32_at bytes _ _ _ order lon (by omega) (by omega) (by omega) hlon
      rw [show st.1 + 176 + (row * columns + col) * 4 * 4 = st.1 + 176 + 16 * (row * columns + col) by omega] at elat
      rw [show st.1 + 176 + ((row * columns + col) * 4 + 1) * 4
        = st.1 + 176 + 16 * (row * columns + col) + 4 by omega] at elon
      exact ⟨by rw [v1, elat], by rw [v2, elon]⟩
    have next := Chain.snoc hchain at_
    have ecur : st.1 + HEADER (α := ℝ) + nCount bytes order st.1 * 16
        = st.1 + 176 + 16 * nCount bytes order st.1 := by rw [eH]; omega
    refine ⟨by simp [hsize]; omega, ?_, ?_, ?_⟩
    · show Chain bytes order 176 (st.2.push _).toList _
      rw [Array.toList_push, ecur]
      exact next
    · show st.1 + HEADER (α := ℝ) + nCount bytes order st.1 * 16 ≤ _
      omega
    · show 176 ≤ st.1 + HEADER (α := ℝ) + nCount bytes order st.1 * 16
      omega
  exact ⟨order, count, s.1, rfl, hcount.symm, by omega, by omega, key.1, key.2.1, key.2.2⟩

end ProjModel.Gen.projections.gridshift.ReadJ4
