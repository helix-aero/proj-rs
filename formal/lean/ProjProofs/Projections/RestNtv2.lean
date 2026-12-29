import ProjProofs.LemmasC
import ProjModel.Gen.projections.gridshift.ntv2.s01

/-! # NTv2: what an accepted file is turned into -/

namespace ProjModel.Gen.projections.gridshift.ntv2

open ProjModel.LotC

variable {α : Type} [Num α]

/-- The file is refused when shorter than its 176 byte overview header or when the units are not `SECONDS`. -/
theorem load_refuses_header (bytes : Array Int)
    (h : (Int.ofNat bytes.size) < 176 ∨ Rs.slice bytes 56 63 ≠ #[83, 69, 67, 79, 78, 68, 83]) :
    load (α := α) bytes = .error () := by
  have e : (HEADER (α := α) : Int) = 176 := rfl
  unfold load
  rw [e, if_pos h]
  rfl

/-- Node `(row, col)`, counted west to east, is record `(row, width - 1 - col)` of the data, counted east to west,
with the longitude shift negated. -/
def NodeE7 [Inhabited α] (data : Array Int) (o : Order) (w : Int) (s : Array α) (row col : Int) : Prop :=
  ∃ lat lon : α, read_f32_at data ((row * w + col) * 4) o = .ok lat ∧
    read_f32_at data ((row * w + col) * 4 + 1) o = .ok lon ∧
    Rs.idx s ((row * w + (w - 1 - col)) * 2) = seconds_to_rad lat ∧
    Rs.idx s ((row * w + (w - 1 - col)) * 2 + 1) = -seconds_to_rad lon

/-- One grid as accepted: not empty, two numbers per node, every node filled from its record. -/
structure GridOkE7 [Inhabited α] (g : NtvGrid α) : Prop where
  width : 1 ≤ g.width
  height : 1 ≤ g.height
  size : g.samples.size = (g.height * g.width * 2).toNat
  values : ∃ data : Array Int, ∃ o : Order, ∀ row col : Int, 0 ≤ row → row < g.height → 0 ≤ col → col < g.width →
    NodeE7 data o g.width g.samples row col

/-- Writing the two numbers of one node keeps every other node. -/
theorem node_keepE7 [Inhabited α] (data : Array Int) (o : Order) (w row col r c : Int) (s : Array α) (a b : α)
    (hw : 0 ≤ col ∧ col < w) (hc : 0 ≤ c ∧ c < w) (hr : 0 ≤ r) (hrow : 0 ≤ row)
    (hne : r < row ∨ (r = row ∧ c < col))
    (hs : ((row * w + (w - 1 - col)) * 2 + 1).toNat < s.size) (h : NodeE7 data o w s r c) :
    NodeE7 data o w (Rs.setIdx (Rs.setIdx s ((row * w + (w - 1 - col)) * 2) a)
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

/-- The two nested loops of `load`: they keep the array size and fill every node. -/
theorem fill_nodesE7 [Inhabited α] (data : Array Int) (o : Order) (w h : Int) (grid : Array α) (hw : 0 ≤ w) (hh : 0 ≤ h)
    (f : Int → Array α → Except Unit (ForInStep (Array α)))
    (g : Int → Int → Array α → Except Unit (ForInStep (Array α)))
    (fg : ∀ row s t, f row s = .ok t → ∃ s', forIn (Rs.rangeI 0 w) s (g row) = .ok s' ∧ t = .yield s')
    (gs : ∀ row col s t, g row col s = .ok t → ∃ lat lon : α,
      read_f32_at data ((row * w + col) * 4) o = .ok lat ∧ read_f32_at data ((row * w + col) * 4 + 1) o = .ok lon ∧
      t = .yield (Rs.setIdx (Rs.setIdx s ((row * w + (w - 1 - col)) * 2) (seconds_to_rad lat))
        ((row * w + (w - 1 - col)) * 2 + 1) (-seconds_to_rad lon)))
    (run : forIn (Rs.rangeI 0 h) (Array.replicate (h * w * 2).toNat (0.0 : α)) f = .ok grid) :
    grid.size = (h * w * 2).toNat ∧
      ∀ row col : Int, 0 ≤ row → row < h → 0 ≤ col → col < w → NodeE7 data o w grid row col := by
  refine range_inv_e 0 h hh _ grid _
    (fun row (s : Array α) => s.size = (h * w * 2).toNat ∧
      ∀ r c : Int, 0 ≤ r → r < row → 0 ≤ c → c < w → NodeE7 data o w s r c)
    (fun s => s.size = (h * w * 2).toNat ∧
      ∀ r c : Int, 0 ≤ r → r < h → 0 ≤ c → c < w → NodeE7 data o w s r c)
    ⟨by simp, fun r c _ _ _ _ => by omega⟩ (fun _ x => x) ?_ run
  intro row s t hr0 hr1 ⟨hsize, hall⟩ hf
  obtain ⟨s', hin, rfl⟩ := fg _ _ _ hf
  refine range_inv_e 0 w hw _ s' _
    (fun col (s2 : Array α) => s2.size = (h * w * 2).toNat ∧
      (∀ r c : Int, 0 ≤ r → r < row → 0 ≤ c → c < w → NodeE7 data o w s2 r c) ∧
      ∀ c : Int, 0 ≤ c → c < col → NodeE7 data o w s2 row c)
    (fun s2 => s2.size = (h * w * 2).toNat ∧
      ∀ r c : Int, 0 ≤ r → r < row + 1 → 0 ≤ c → c < w → NodeE7 data o w s2 r c)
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
  · exact node_keepE7 data o w row col r c s2 _ _ ⟨hc0, hc1⟩ ⟨d, e⟩ a hr0 (.inl b) hlt (h2 r c a b d e)
  · rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp b) with hcl | rfl
    · exact node_keepE7 data o w row col row c s2 _ _ ⟨hc0, hc1⟩ ⟨a, by omega⟩ hr0 hr0 (.inr ⟨rfl, hcl⟩) hlt
        (h3 c a hcl)
    · refine ⟨lat, lon, hlat, hlon, ?_, ?_⟩
      · rw [idx_setIdx _ _ _ _ (by omega) (by omega) (by rw [setIdx_size]; exact hlt), if_neg (by omega),
          idx_setIdx _ _ _ _ (by omega) (by omega) (by omega), if_pos rfl]
      · rw [idx_setIdx _ _ _ _ (by omega) (by omega) (by rw [setIdx_size]; exact hlt), if_pos rfl]

private theorem castE7 {c : Prop} [Decidable c] {a b : Int}
    (h : Except.mapError (fun (_ : Unit) => ()) (if c then Except.ok a else Except.error ()) = Except.ok b) : b = a := by
  split at h
  · injection h with h; exact h.symm
  · cases h

set_option maxHeartbeats 1000000 in
/-- Accepted files: between 1 and 10000 grids are returned, and each satisfies `GridOkE7`. The byte array and order in
`GridOkE7.values` are existential: they are not tied to `bytes`. -/
theorem load_grids [Inhabited α] (bytes : Array Int) (gs : Array (NtvGrid α))
    (hb : ∀ x ∈ bytes, 0 ≤ x) (ok : load (α := α) bytes = .ok gs) :
    ∃ count : Int, 1 ≤ count ∧ count ≤ 10000 ∧ gs.size = count.toNat ∧ ∀ g ∈ gs, GridOkE7 g := by
  unfold load at ok
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
  split at ok
  · cases ok
  generalize (if Rs.idx bytes 8 = 11 then Order.Little else Order.Big) = order at ok
  generalize hcount : read_u32 (α := α) (Rs.slice bytes 40 44) order = count at ok
  have hc0 : 0 ≤ count := by
    have le0 : ∀ l : List Int, (∀ x ∈ l, 0 ≤ x) → 0 ≤ l.foldr (fun x n => x + 256 * n) 0 := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        intro h
        have h1 := h a (by simp)
        have h2 := ih (fun x hx => h x (by simp [hx]))
        rw [List.foldr_cons]; omega
    have mem : ∀ x ∈ Rs.slice (Rs.slice bytes 40 44) 0 4, 0 ≤ x := by
      intro x hx
      unfold Rs.slice at hx
      obtain ⟨i, hi, rfl⟩ := Array.mem_extract_iff_getElem.mp hx
      simp only [Array.getElem_extract]
      exact hb _ (Array.getElem_mem _)
    rw [← hcount]
    unfold read_u32
    cases order <;> simp only [Id.run, pure, Rs.leInt] <;> refine le0 _ (fun x hx => mem x ?_) <;> simpa using hx
  split at ok
  · cases ok
  rename_i hcnt
  refine ⟨count, by omega, by omega, ?_⟩
  split at ok
  · cases ok
  rename_i s hs
  simp only [Except.ok.injEq] at ok
  subst ok
  refine range_inv_e 0 count hc0 _ s _
    (fun i st => st.2.size = i.toNat ∧ ∀ g ∈ st.2, GridOkE7 g)
    (fun st => st.2.size = count.toNat ∧ ∀ g ∈ st.2, GridOkE7 g)
    ?_ (fun _ h => h) ?_ hs
  · simp
  intro i st t hi0 hi1 hP hf
  obtain ⟨hsize, hall⟩ := hP
  repeat' (split at hf <;> try (cases hf; done))
  rename_i hdim _ cu hcu _ ru hru _ _ gsn hgs _ len hlen _ _ cw hcw _ rw' hrw _ grid hloop
  have e1 := castE7 hcw
  have e2 := castE7 hrw
  subst cw rw'
  simp only [Except.ok.injEq] at hf
  subst t
  simp only [not_or, not_le] at hdim
  refine ⟨by simp [hsize]; omega, fun g hg => ?_⟩
  rcases Array.mem_push.mp hg with hg | hg
  · exact hall g hg
  subst hg
  have f := fill_nodesE7 (α := α) (data := Rs.slice bytes (st.1 + HEADER (α := α)) (st.1 + HEADER (α := α) + ‹Int›)) (o := order)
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
  exact ⟨hdim.1, hdim.2, f.1, _, _, f.2⟩

end ProjModel.Gen.projections.gridshift.ntv2
