import ProjProofs.LemmasC
import ProjModel.Gen.projections.models.grid.s00
import ProjModel.Gen.projections.models.grid_tiff.s00
import ProjModel.Gen.projections.models.grid_tiff.s01

/-! # Grid files: CTABLE V2, and the lists of numbers of a TIFF -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace ProjModel.Gen.projections.models

open LotC

theorem n7_ob {β γ : Type} {x : Option β} {k : β → Option γ} {r : γ} (hx : (x >>= k) = some r) : ∃ a, x = some a ∧ k a = some r := by
  cases x with
  | none => cases hx
  | some a => exact ⟨a, rfl, hx⟩

theorem n7_peel {γ : Type} {c : Prop} [Decidable c] {x y : Option γ} {r : γ} (h : (if c then x else y) = some r) (hx : x = none) : ¬ c ∧ y = some r := by
  split_ifs at h with k
  · rw [hx] at h; cases h
  · exact ⟨k, h⟩

/-- A loop that pushes what `g` reads for each index of a list. -/
theorem n7_fill {β : Type} (g : ℤ → Option β) (l : List ℤ) (f : ℤ → Array β → Option (ForInStep (Array β)))
    (hf : ∀ i a, f i a = (g i).bind fun v => some (.yield (a.push v))) :
    ∀ a r, forIn l a f = some r → r.size = a.size + l.length ∧ (∀ k, k < a.size → r[k]? = a[k]?) ∧ ∀ k (hk : k < l.length), g l[k] = r[a.size + k]? := by
  induction l with
  | nil => intro a r h; cases h; simp
  | cons i l ih =>
    intro a r h
    rw [List.forIn_cons, hf] at h
    cases e : g i with
    | none => rw [e] at h; cases h
    | some v =>
      rw [e] at h
      obtain ⟨h1, h2, h3⟩ := ih (a.push v) r h
      refine ⟨by rw [h1]; simp; omega, fun k hk => ?_, fun k hk => ?_⟩
      · rw [h2 k (by simp; omega)]; simp [Array.getElem?_push]; omega
      · cases k with
        | zero => rw [Nat.add_zero, h2 a.size (by simp)]; simp [e]
        | succ k =>
          have := h3 k (by simpa using hk)
          simp only [List.getElem_cons_succ]
          rw [this]; congr 1; simp; omega

/-- A list of doubles of a TIFF (kind 12): exactly the count of the entry, the number `i` read at its offset plus `8 i`, inside the file. -/
theorem n7_entry_f64s (entries : Array grid_tiff.Entry) (bytes : Array ℤ) (tag : ℤ) (out : Array ℝ) (h : grid_tiff.entry_f64s entries bytes tag = some out) :
    ∃ e, grid_tiff.find (α := ℝ) entries tag = some e ∧ e.kind = 12 ∧ (out.size : ℤ) = e.n ∧
      ∀ i : ℕ, i < out.size → grid.f64_at (α := ℝ) bytes (e.raw + i * 8) true = out[i]? := by
  unfold grid_tiff.entry_f64s at h
  obtain ⟨e, h1, h⟩ := n7_ob h
  obtain ⟨k, h⟩ := n7_peel h rfl
  obtain ⟨n, h2, h⟩ := n7_ob h
  obtain ⟨start, h3, h⟩ := n7_ob h
  obtain ⟨r, h4, h⟩ := n7_ob h
  cases h
  have en : n = e.n ∧ 0 ≤ e.n := by split_ifs at h2 with c <;> cases h2; exact ⟨rfl, c.1⟩
  have es : start = e.raw := by split_ifs at h3 with c <;> cases h3; rfl
  rw [← Array.forIn_toList] at h4
  obtain ⟨k1, -, k3⟩ := n7_fill (fun i => grid.f64_at (α := ℝ) bytes (start + i * 8) true) _ _ (fun i a => rfl) _ _ h4
  have len : (Rs.rangeI 0 n).toList.length = n.toNat := by simp [Rs.rangeI]
  rw [len] at k1
  refine ⟨e, h1, not_not.mp k, by rw [k1]; simp; omega, fun i hi => ?_⟩
  have := k3 i (by rw [len]; simp at k1; omega)
  simpa [Rs.rangeI, es] using this

/-- A list of short numbers of a TIFF (kind 3): exactly the count of the entry, never empty. One or two numbers are in the entry itself, the
low half first; more are read at the offset of the entry, two bytes each, inside the file. -/
theorem n7_entry_shorts (entries : Array grid_tiff.Entry) (bytes : Array ℤ) (tag : ℤ) (out : Array ℤ) (h : grid_tiff.entry_shorts (α := ℝ) entries bytes tag = some out) :
    ∃ e, grid_tiff.find (α := ℝ) entries tag = some e ∧ e.kind = 3 ∧ (out.size : ℤ) = e.n ∧ 1 ≤ e.n ∧
      (e.n = 1 → 0 ≤ e.raw → out = #[e.raw % 65536]) ∧ (e.n = 2 → 0 ≤ e.raw → out = #[e.raw % 65536, e.raw / 65536] ∧ e.raw < 2 ^ 32) ∧
      (3 ≤ e.n → ∀ i : ℕ, i < out.size → grid_tiff.u16_at (α := ℝ) bytes (e.raw + i * 2) = out[i]?) := by
  unfold grid_tiff.entry_shorts at h
  obtain ⟨e, h1, h⟩ := n7_ob h
  obtain ⟨k, h⟩ := n7_peel h rfl
  obtain ⟨n, h2, h⟩ := n7_ob h
  have en : n = e.n ∧ 0 ≤ e.n := by split_ifs at h2 with c <;> cases h2; exact ⟨rfl, c.1⟩
  obtain ⟨rfl, e0⟩ := en
  obtain ⟨n0, h⟩ := n7_peel h rfl
  have low : 0 ≤ e.raw → Rs.bitAnd e.raw 65535 = e.raw % 65536 := by
    intro r0; 
    unfold Rs.bitAnd
    rw [show ((65535 : ℤ).toNat) = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [Int.ofNat_eq_natCast]; push_cast; rw [Int.toNat_of_nonneg r0]
  refine ⟨e, h1, not_not.mp k, ?_⟩
  rcases ite_eq_iff.mp h with ⟨n1, h'⟩ | ⟨n1, h'⟩
  · obtain ⟨v, h3, h'⟩ := n7_ob h'
    cases h'
    refine ⟨by simp [n1], by omega, fun _ r0 => ?_, fun c => by omega, fun c => by omega⟩
    rw [← low r0]; split_ifs at h3 with c <;> cases h3; rfl
  clear h
  rcases ite_eq_iff.mp h' with ⟨n2, h⟩ | ⟨n2, h⟩
  · obtain ⟨v, h3, h⟩ := n7_ob h
    obtain ⟨w, h4, h⟩ := n7_ob h
    cases h
    refine ⟨by simp [n2.1], by omega, fun c => by omega, fun _ r0 => ?_, fun c => by omega⟩
    have hv : v = e.raw % 65536 := by rw [← low r0]; split_ifs at h3 with c <;> cases h3; rfl
    have hw : w = e.raw / 65536 ∧ w ≤ 65535 := by
      split_ifs at h4 with c <;> cases h4
      exact ⟨by simp [Rs.shr], by norm_num at c; exact c.2⟩
    exact ⟨by rw [hv, hw.1], by omega⟩
  obtain ⟨start, h3, h⟩ := n7_ob h
  obtain ⟨r, h4, h⟩ := n7_ob h
  cases h
  have es : start = e.raw := by split_ifs at h3 with c <;> cases h3; rfl
  have n2' : e.n ≠ 2 := fun c => n2 ⟨c, not_not.mp k⟩
  rw [← Array.forIn_toList] at h4
  obtain ⟨k1, -, k3⟩ := n7_fill (fun i => grid_tiff.u16_at (α := ℝ) bytes (start + i * 2)) _ _ (fun i a => rfl) _ _ h4
  have len : (Rs.rangeI 0 e.n).toList.length = e.n.toNat := by simp [Rs.rangeI]
  rw [len] at k1
  refine ⟨by rw [k1]; simp; omega, by omega, fun c => absurd c n1, fun c => absurd c n2', fun _ i hi => ?_⟩
  have := k3 i (by rw [len]; simp at k1; omega)
  simpa [Rs.rangeI, es] using this

/-- A CTABLE V2 file that opens: two numbers a node, sides and steps positive, the west and the south inside the bounds that PROJ asks, the
east and the north on the last nodes, and all the numbers inside the file. -/
theorem n7_open_ctable2 (bytes : Array ℤ) (g : grid.Grid ℝ) (h : grid.open_ctable2 bytes = some g) :
    (g.values.size : ℤ) = 2 * (g.width * g.height) ∧ g.samples = 2 ∧ 0 < g.width ∧ 0 < g.height ∧ g.geographic = true ∧
      |g.west| ≤ 4 * Real.pi ∧ |g.south| ≤ Real.pi + 1e-5 ∧ 1e-10 < g.res_x ∧ 1e-10 < g.res_y ∧
      g.east = g.west + g.res_x * (g.width - 1) ∧ g.north = g.south + g.res_y * (g.height - 1) ∧
      160 + g.width * g.height * 8 ≤ (bytes.size : ℤ) := by
  unfold grid.open_ctable2 at h
  obtain ⟨c0, h⟩ := n7_peel h rfl
  obtain ⟨west, -, h⟩ := n7_ob h
  obtain ⟨south, -, h⟩ := n7_ob h
  obtain ⟨res_x, -, h⟩ := n7_ob h
  obtain ⟨res_y, -, h⟩ := n7_ob h
  obtain ⟨c1, h⟩ := n7_peel h rfl
  obtain ⟨w0, -, h⟩ := n7_ob h
  obtain ⟨w, hw, h⟩ := n7_ob h
  obtain ⟨t0, -, h⟩ := n7_ob h
  obtain ⟨t, ht, h⟩ := n7_ob h
  obtain ⟨c2, h⟩ := n7_peel h rfl
  obtain ⟨count, hc, h⟩ := n7_ob h
  rcases ite_eq_iff.mp h with ⟨q, h⟩ | ⟨-, h⟩
  swap
  · obtain ⟨_, e, -⟩ := n7_ob h
    cases e
  obtain ⟨data, hd, h⟩ := n7_ob h
  obtain ⟨c3, h⟩ := n7_peel h rfl
  obtain ⟨values, hv, h⟩ := n7_ob h
  cases h
  have ew : 0 ≤ w := by split_ifs at hw with c <;> cases hw; exact c.1
  have et : 0 ≤ t := by split_ifs at ht with c <;> cases ht; exact c.1
  have ec : count = w * t := by unfold Rs.checkedI at hc; split_ifs at hc; cases hc; rfl
  have count0 : 0 ≤ count := by rw [ec]; exact mul_nonneg ew et
  have ed : (data.size : ℤ) = bytes.size - 160 := by
    rw [← Option.some.inj hd]
    simp only [Rs.slice, Array.size_extract, Int.ofNat_eq_natCast]
    simp only [Int.ofNat_eq_natCast] at q
    omega
  simp only [num_abs, num_pi, num_ofScientific, not_or, not_lt, not_le] at c1
  obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := c1
  have sz : (values.size : ℤ) = 2 * count := by
    rw [← Array.forIn_toList] at hv
    have key : ∀ (l : List ℤ) (a r : Array ℝ) (f : ℤ → Array ℝ → Option (ForInStep (Array ℝ))),
        (∀ i a t, f i a = some t → ∃ v v', t = .yield ((a.push v).push v')) → forIn l a f = some r → r.size = a.size + 2 * l.length := by
      intro l
      induction l with
      | nil => intro a r f _ hf; cases hf; simp
      | cons i l ih =>
        intro a r f hstep hf
        rw [List.forIn_cons] at hf
        obtain ⟨t, ht, hf⟩ := n7_ob hf
        obtain ⟨v, v', rfl⟩ := hstep _ _ _ ht
        have := ih _ _ f hstep hf
        simp at this ⊢; omega
    have := key _ _ _ _ (by
      intro i a t ht
      obtain ⟨v, -, ht⟩ := n7_ob ht
      obtain ⟨v', -, ht⟩ := n7_ob ht
      cases ht; exact ⟨v, v', rfl⟩) hv
    rw [this]
    simp [Rs.rangeI]
    omega
  simp only [Int.ofNat_eq_natCast] at c3
  rw [Int.tdiv_eq_ediv_of_nonneg (by omega)] at c3
  have dim : ∀ n : ℤ, grid.dim (α := ℝ) (n - 1) = (n : ℝ) - 1 := by intro n; simp [grid.dim]
  refine ⟨by simp only [sz, ec], rfl, by simp only; omega, by simp only; omega, rfl, by norm_num at a1 ⊢; exact a1, by norm_num at a2 ⊢; exact a2,
    by norm_num at a3 ⊢; exact a3, by norm_num at a4 ⊢; exact a4, by simp only [dim], by simp only [dim], ?_⟩
  simp only
  rw [ec] at c3
  omega

end ProjModel.Gen.projections.models
