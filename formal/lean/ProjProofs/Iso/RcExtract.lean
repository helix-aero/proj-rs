import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.model.s04

/-! # The parts of a coordinate reference system: geographic, vertical, horizontal, datum -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.model.Crs

open LotC

theorem horizontal_of_geographic (n : ℕ) : ∀ (c : Crs ℝ) g, extract_geographic_crs.deep n c = some g → is_horizontal.deep n c = true := by
  induction n with
  | zero => intro c g h; cases h
  | succ n ih =>
    intro c g h
    change extract_geographic_crs.once _ c = _ at h
    show is_horizontal.once _ c = true
    unfold extract_geographic_crs.once at h
    unfold is_horizontal.once
    cases c <;> simp only [reduceCtorEq] at h ⊢
    · rename_i b
      obtain ⟨x, hx, e⟩ := Array.exists_of_findSome?_eq_some h
      rw [Array.any_eq_true']
      exact ⟨x, hx, ih x g e⟩
    · exact ih _ g h
    · rename_i d
      split_ifs at h with k
      rw [k]; rfl

/-- A system that holds a geographic one is horizontal, compound, bound and derived ones included. -/
theorem geographic_is_horizontal (c : Crs ℝ) (g : GeographicCRS ℝ) (h : c.extract_geographic_crs = some g) : c.is_horizontal = true :=
  horizontal_of_geographic (Rs.loopFuel + 1) c g h

/-- No compound system in it: a chain of bound and derived ones. -/
inductive Single : Crs ℝ → Prop
  | geographic (c) : Single (.Geographic c)
  | geodetic (c) : Single (.Geodetic c)
  | projected (c) : Single (.Projected c)
  | vertical (c) : Single (.Vertical c)
  | engineering (c) : Single (.Engineering c)
  | derived_projected (c) : Single (.DerivedProjected c)
  | temporal (c) : Single (.Temporal c)
  | parametric (c) : Single (.Parametric c)
  | bound (c) : Single c.source → Single (.Bound c)
  | derived (c) : Single c.base → Single (.Derived c)

theorem vertical_deep (n : ℕ) : ∀ (c : Crs ℝ) v, Single c → extract_vertical_crs.deep n c = some v →
    is_horizontal.deep n c = false ∧ extract_geographic_crs.deep n c = none := by
  induction n with
  | zero => intro c g s h; cases h
  | succ n ih =>
    intro c v s h
    change extract_vertical_crs.once _ c = _ at h
    show is_horizontal.once _ c = false ∧ extract_geographic_crs.once _ c = none
    unfold extract_vertical_crs.once at h
    unfold is_horizontal.once extract_geographic_crs.once
    cases s <;> simp only [reduceCtorEq] at h ⊢
    · exact ⟨trivial, trivial⟩
    · rename_i s; exact ih _ v s h
    · split_ifs at h with k
      rw [k]; exact ⟨rfl, rfl⟩

/-- Out of a compound, a system that holds a vertical one is not horizontal and holds no geographic one. -/
theorem vertical_not_horizontal (c : Crs ℝ) (v : VerticalCRS ℝ) (s : Single c) (h : c.extract_vertical_crs = some v) :
    c.is_horizontal = false ∧ c.extract_geographic_crs = none :=
  vertical_deep (Rs.loopFuel + 1) c v s h

theorem frame_deep (n : ℕ) : ∀ (c : Crs ℝ) g, Single c → extract_geographic_crs.deep n c = some g → geodetic_frame.deep n c = g.datum' := by
  induction n with
  | zero => intro c g s h; cases h
  | succ n ih =>
    intro c g s h
    change extract_geographic_crs.once _ c = _ at h
    show geodetic_frame.once _ c = _
    unfold extract_geographic_crs.once at h
    unfold geodetic_frame.once
    cases s <;> simp only [reduceCtorEq, Option.some.injEq] at h ⊢
    · rw [h]
    · rename_i c
      cases c <;> simp only [reduceCtorEq, Option.some.injEq] at h
      rw [← h]; rfl
    · rename_i c
      cases e : c.base_crs <;> rw [e] at h <;> simp only [reduceCtorEq, Option.some.injEq] at h
      rw [← h]; rfl
    · rename_i c
      cases n with
      | zero => cases h
      | succ n =>
        change extract_geographic_crs.once (extract_geographic_crs.deep n) (.Projected c.base_crs) = _ at h
        unfold extract_geographic_crs.once at h
        simp only at h
        cases e : c.base_crs.base_crs <;> rw [e] at h <;> simp only [reduceCtorEq, Option.some.injEq] at h
        rw [← h]; rfl
    · rename_i s; exact ih _ g s h
    · rename_i s
      split_ifs at h with k
      exact ih _ g s h

/-- Out of a compound, the datum of a system is the one of the geographic system it holds. -/
theorem frame_of_geographic (c : Crs ℝ) (g : GeographicCRS ℝ) (s : Single c) (h : c.extract_geographic_crs = some g) : c.geodetic_frame = g.datum' :=
  frame_deep (Rs.loopFuel + 1) c g s h

/-- Systems whose compound, bound and derived layers are at most `n` deep. -/
inductive Within : ℕ → Crs ℝ → Prop
  | geographic (n) (c) : Within n (.Geographic c)
  | geodetic (n) (c) : Within n (.Geodetic c)
  | projected (n) (c) : Within n (.Projected c)
  | vertical (n) (c) : Within n (.Vertical c)
  | engineering (n) (c) : Within n (.Engineering c)
  | derived_projected (n) (c) : Within n (.DerivedProjected c)
  | temporal (n) (c) : Within n (.Temporal c)
  | parametric (n) (c) : Within n (.Parametric c)
  | bound (n) (c) : Within n c.source → Within (n + 1) (.Bound c)
  | derived (n) (c) : Within n c.base → Within (n + 1) (.Derived c)
  | compound (n) (c) : (∀ x ∈ c.components, Within n x) → Within (n + 1) (.Compound c)

private theorem any_congr {β : Type} (a : Array β) (f g : β → Bool) (h : ∀ x ∈ a, f x = g x) : a.any f = a.any g := by
  rw [Bool.eq_iff_iff, Array.any_eq_true', Array.any_eq_true']
  exact ⟨fun ⟨x, hx, e⟩ => ⟨x, hx, (h x hx) ▸ e⟩, fun ⟨x, hx, e⟩ => ⟨x, hx, (h x hx).symm ▸ e⟩⟩

private theorem find_congr {β γ : Type} (a : Array β) (f g : β → Option γ) (h : ∀ x ∈ a, f x = g x) : a.findSome? f = a.findSome? g := by
  rw [← Array.findSome?_toList, ← Array.findSome?_toList]
  have h : ∀ x ∈ a.toList, f x = g x := fun x hx => h x (Array.mem_toList_iff.mp hx)
  generalize a.toList = l at h
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.findSome?_cons, h b (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem is_horizontal_enough (n m : ℕ) : ∀ c : Crs ℝ, Within n c → is_horizontal.deep (n + 1 + m) c = is_horizontal.deep (n + 1) c := by
  induction n with
  | zero => intro c h; rw [show 0 + 1 + m = m + 1 by omega]; cases h <;> rfl
  | succ n ih =>
    intro c h
    rw [show n + 1 + 1 + m = (n + 1 + m) + 1 by omega]
    show is_horizontal.once _ c = is_horizontal.once _ c
    unfold is_horizontal.once
    cases h <;> simp only
    · exact ih _ (by assumption)
    · exact any_congr _ _ _ fun x hx => ih x (by rename_i h; exact h x hx)

theorem extract_geographic_enough (n m : ℕ) : ∀ c : Crs ℝ, Within n c → extract_geographic_crs.deep (n + 2 + m) c = extract_geographic_crs.deep (n + 2) c := by
  induction n with
  | zero =>
    intro c h
    rw [show 0 + 2 + m = m + 2 by omega]
    cases h with
    | geodetic _ c => cases c <;> rfl
    | _ => rfl
  | succ n ih =>
    intro c h
    rw [show n + 1 + 2 + m = (n + 2 + m) + 1 by omega]
    show extract_geographic_crs.once _ c = extract_geographic_crs.once _ c
    unfold extract_geographic_crs.once
    cases h with
    | geodetic _ c => cases c <;> simp only
    | derived_projected _ c => exact ih _ (.projected _ _)
    | bound _ c h => exact ih _ h
    | derived _ c h => simp only [niche.DerivedCRS.base_crs, ih _ h]
    | compound _ c h => exact find_congr _ _ _ fun x hx => ih x (h x hx)
    | _ => simp only

theorem extract_vertical_enough (n m : ℕ) : ∀ c : Crs ℝ, Within n c → extract_vertical_crs.deep (n + 1 + m) c = extract_vertical_crs.deep (n + 1) c := by
  induction n with
  | zero => intro c h; rw [show 0 + 1 + m = m + 1 by omega]; cases h <;> rfl
  | succ n ih =>
    intro c h
    rw [show n + 1 + 1 + m = (n + 1 + m) + 1 by omega]
    show extract_vertical_crs.once _ c = extract_vertical_crs.once _ c
    unfold extract_vertical_crs.once
    cases h <;> simp only
    · exact ih _ (by assumption)
    · rw [ih _ (by assumption)]
    · exact find_congr _ _ _ fun x hx => ih x (by rename_i h; exact h x hx)

/-- A compound system (components less than 999 999 deep) is horizontal when one of its components is, and what is taken out of it, geographic or vertical,
comes from the first component that has one. -/
theorem compound_parts (c : CompoundCRS ℝ) (h : ∀ x ∈ c.components, Within 999998 x) :
    is_horizontal (.Compound c) = c.components.any is_horizontal ∧ extract_geographic_crs (.Compound c) = c.components.findSome? extract_geographic_crs ∧
    extract_vertical_crs (.Compound c) = c.components.findSome? extract_vertical_crs := by
  refine ⟨?_, ?_, ?_⟩
  · exact any_congr c.components _ _ fun x hx =>
      (is_horizontal_enough 999998 1 x (h x hx)).trans (is_horizontal_enough 999998 2 x (h x hx)).symm
  · exact find_congr c.components _ _ fun x hx => (extract_geographic_enough 999998 1 x (h x hx)).symm
  · exact find_congr c.components _ _ fun x hx =>
      (extract_vertical_enough 999998 1 x (h x hx)).trans (extract_vertical_enough 999998 2 x (h x hx)).symm

end ProjModel.Gen.iso19111.model.Crs
