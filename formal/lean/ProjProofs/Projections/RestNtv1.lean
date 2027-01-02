import ProjProofs.LemmasC
import ProjModel.Gen.projections.gridshift.ntv1.s02

/-! # NTv1: what an accepted file is turned into -/

namespace ProjModel.Gen.projections.gridshift.ntv1

open ProjModel.LotC

variable {α : Type} [Num α]

/-- Node `(row, col)`, counted west to east, is the 16 byte record `(row, w - 1 - col)` of the data, counted east to
west: latitude then longitude shift in seconds, converted to radians, the longitude negated. -/
def NodeE7 [Inhabited α] (data : Array Int) (w : Int) (s : Array α) (row col : Int) : Prop :=
  let record := (row * w + (w - 1 - col)) * 16
  Rs.idx s ((row * w + col) * 2) =
      f32_from_f64 (read_f64 (Rs.slice data record (record + 8)) * ARCSEC_TO_RAD) ∧
    Rs.idx s ((row * w + col) * 2 + 1) =
      f32_from_f64 (-read_f64 (α := α) (Rs.slice data (record + 8) (record + 16)) * ARCSEC_TO_RAD)

theorem node_keepE7 [Inhabited α] (data : Array Int) (w row col r c : Int) (s : Array α) (a b : α)
    (hw : 0 ≤ col ∧ col < w) (hc : 0 ≤ c ∧ c < w) (hr : 0 ≤ r) (hrow : 0 ≤ row)
    (hne : r < row ∨ (r = row ∧ c < col))
    (hs : ((row * w + col) * 2 + 1).toNat < s.size) (h : NodeE7 data w s r c) :
    NodeE7 data w (Rs.setIdx (Rs.setIdx s ((row * w + col) * 2) a) ((row * w + col) * 2 + 1) b) r c := by
  obtain ⟨h3, h4⟩ := h
  have hd : 0 ≤ row * w + col := by
    have := mul_nonneg hrow (show 0 ≤ w by omega); omega
  have he : 0 ≤ r * w + c := by
    have := mul_nonneg hr (show 0 ≤ w by omega); omega
  have hk : r * w + c ≠ row * w + col := by
    rcases hne with hlt | ⟨rfl, hlt⟩
    · have := mul_le_mul_of_nonneg_right (show r + 1 ≤ row by omega) (show 0 ≤ w by omega)
      rw [add_mul, one_mul] at this
      omega
    · omega
  refine ⟨?_, ?_⟩
  all_goals
    rw [idx_setIdx _ _ _ _ (by omega) (by omega) (by rw [setIdx_size]; exact hs),
      if_neg (by omega), idx_setIdx _ _ _ _ (by omega) (by omega) (by omega), if_neg (by omega)]
    assumption

/-- The two nested loops of `load`: they keep the array size and fill every node. -/
theorem fill_nodesE7 [Inhabited α] (data : Array Int) (w h : Int) (grid : Array α) (hw : 0 ≤ w) (hh : 0 ≤ h)
    (f : Int → Array α → Except Unit (ForInStep (Array α)))
    (g : Int → Int → Array α → Except Unit (ForInStep (Array α)))
    (fg : ∀ row s t, f row s = .ok t → ∃ s', forIn (Rs.rangeI 0 w) s (g row) = .ok s' ∧ t = .yield s')
    (gs : ∀ row col s t, g row col s = .ok t →
      let record := (row * w + (w - 1 - col)) * 16
      t = .yield (Rs.setIdx (Rs.setIdx s ((row * w + col) * 2)
        (f32_from_f64 (read_f64 (Rs.slice data record (record + 8)) * ARCSEC_TO_RAD)))
        ((row * w + col) * 2 + 1)
        (f32_from_f64 (-read_f64 (α := α) (Rs.slice data (record + 8) (record + 16)) * ARCSEC_TO_RAD))))
    (run : forIn (Rs.rangeI 0 h) (Array.replicate (w * h * 2).toNat (0.0 : α)) f = .ok grid) :
    grid.size = (w * h * 2).toNat ∧
      ∀ row col : Int, 0 ≤ row → row < h → 0 ≤ col → col < w → NodeE7 data w grid row col := by
  refine range_inv_e 0 h hh _ grid _
    (fun row (s : Array α) => s.size = (w * h * 2).toNat ∧
      ∀ r c : Int, 0 ≤ r → r < row → 0 ≤ c → c < w → NodeE7 data w s r c)
    (fun s => s.size = (w * h * 2).toNat ∧
      ∀ r c : Int, 0 ≤ r → r < h → 0 ≤ c → c < w → NodeE7 data w s r c)
    ⟨by simp, fun r c _ _ _ _ => by omega⟩ (fun _ x => x) ?_ run
  intro row s t hr0 hr1 ⟨hsize, hall⟩ hf
  obtain ⟨s', hin, rfl⟩ := fg _ _ _ hf
  refine range_inv_e 0 w hw _ s' _
    (fun col (s2 : Array α) => s2.size = (w * h * 2).toNat ∧
      (∀ r c : Int, 0 ≤ r → r < row → 0 ≤ c → c < w → NodeE7 data w s2 r c) ∧
      ∀ c : Int, 0 ≤ c → c < col → NodeE7 data w s2 row c)
    (fun s2 => s2.size = (w * h * 2).toNat ∧
      ∀ r c : Int, 0 ≤ r → r < row + 1 → 0 ≤ c → c < w → NodeE7 data w s2 r c)
    ⟨hsize, hall, fun c _ _ => by omega⟩ ?_ ?_ hin
  · intro s2 ⟨h1, h2, h3⟩
    refine ⟨h1, fun r c a b d e => ?_⟩
    rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp b) with hlt | rfl
    · exact h2 r c a hlt d e
    · exact h3 c d e
  intro col s2 t hc0 hc1 ⟨h1, h2, h3⟩ hf
  have := gs _ _ _ _ hf
  subst this
  have hd : 0 ≤ row * w + col := by
    have := mul_nonneg hr0 hw; omega
  have hlt : ((row * w + col) * 2 + 1).toNat < s2.size := by
    have := mul_le_mul_of_nonneg_right (show row + 1 ≤ h by omega) hw
    rw [add_mul, one_mul, mul_comm h] at this
    rw [h1]; omega
  refine ⟨by simpa using h1, fun r c a b d e => ?_, fun c a b => ?_⟩
  · exact node_keepE7 data w row col r c s2 _ _ ⟨hc0, hc1⟩ ⟨d, e⟩ a hr0 (.inl b) hlt (h2 r c a b d e)
  · rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp b) with hcl | rfl
    · exact node_keepE7 data w row col row c s2 _ _ ⟨hc0, hc1⟩ ⟨a, by omega⟩ hr0 hr0 (.inr ⟨rfl, hcl⟩) hlt
        (h3 c a hcl)
    · refine ⟨?_, ?_⟩
      · rw [idx_setIdx _ _ _ _ (by omega) (by omega) (by rw [setIdx_size]; exact hlt), if_neg (by omega),
          idx_setIdx _ _ _ _ (by omega) (by omega) (by omega), if_pos rfl]
      · rw [idx_setIdx _ _ _ _ (by omega) (by omega) (by rw [setIdx_size]; exact hlt), if_pos rfl]

private theorem castE7 {c : Prop} [Decidable c] {a b : Int}
    (h : Except.mapError (fun (_ : Unit) => ()) (if c then Except.ok a else Except.error ()) = Except.ok b) :
    c ∧ b = a := by
  split at h
  · injection h with h; exact ⟨‹_›, h.symm⟩
  · cases h

/-- The one grid of an accepted file: at most `2^31 - 1` nodes, two numbers per node, every node filled from a record
of some byte array `data` (existential: the statement does not tie it to `bytes`). -/
theorem load_grid [Inhabited α] (bytes : Array Int) (g : ntv2.NtvGrid α) (ok : load (α := α) bytes = .ok g) :
    0 ≤ g.width ∧ 0 ≤ g.height ∧ g.width * g.height ≤ 2147483647 ∧
      g.samples.size = (g.width * g.height * 2).toNat ∧
      ∃ data : Array Int, ∀ row col : Int, 0 ≤ row → row < g.height → 0 ≤ col → col < g.width →
        NodeE7 data g.width g.samples row col := by
  unfold load at ok
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ok
  repeat' (split at ok <;> try (cases ok; done))
  rename_i hdim _ cols hcols _ rows hrows _ rec hrec _ len hlen _ endv hend _ _ grid hloop
  obtain ⟨c1, e1⟩ := castE7 hcols
  obtain ⟨c2, e2⟩ := castE7 hrows
  subst cols rows
  have hr : ∀ {x y : Int}, Rs.okOr (Rs.checkedI 0 (2 ^ 64 - 1) x) () = Except.ok y → y = x := by
    intro x y h
    unfold Rs.checkedI Rs.okOr at h
    split at h
    · rename_i heq
      split at heq
      · injection heq with heq; injection h with h; omega
      · cases heq
    · cases h
  have e3 := hr hrec
  subst rec
  injection ok with ok
  subst ok
  have f := fill_nodesE7 (α := α) (data := Rs.slice bytes (HEADER (α := α)) endv) (w := _) (h := _) (run := hloop)
    (hw := c1.1) (hh := c2.1) (g := ?g) (fg := ?fg) (gs := ?gs)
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
  exact ⟨c1.1, c2.1, le_of_not_gt hdim, f.1, _, f.2⟩

end ProjModel.Gen.projections.gridshift.ntv1
