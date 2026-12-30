import ProjProofs.Reals
import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.wkt_import.s04

/-! # A unit that the WKT text does not write is never taken without a word -/

namespace ProjModel.R3Warn

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.wkt_import

private theorem r3_recover (p q : WktParser ℝ) (m : String) (h : p.recover m = .ok q) :
    p.strict = false ∧ q = { p with warnings := p.warnings.push m } := by
  unfold WktParser.recover at h
  cases s : p.strict with
  | true => simp only [s, ite_true] at h; cases h
  | false => simp only [s, Bool.false_eq_true, ite_false] at h; cases h; exact ⟨rfl, rfl⟩

private theorem r3_missing (p q : WktParser ℝ) (s : String) (u : UnitOfMeasure ℝ) (h : p.missing_unit s u = .ok q) :
    p.strict = false ∧ ∃ m, q = { p with warnings := p.warnings.push m } := by
  unfold WktParser.missing_unit at h
  dsimp only at h
  split_ifs at h
  all_goals
    split at h
    · rename_i r hr
      rw [hr] at h
      cases h
      exact ⟨(r3_recover _ _ _ hr).1, _, (r3_recover _ _ _ hr).2⟩
    · rename_i e he
      rw [he] at h; cases h

/-- Every accepted unit of lengths is one of the node, or the fallback; the fallback is only for a lenient reader, when the node has no unit,
and one warning says so. -/
theorem r3_linear_or_warn (p q : WktParser ℝ) (n : WktNode) (d u : UnitOfMeasure ℝ) (h : p.linear_or_warn n d = .ok (u, q)) :
    p.unit_in n .Linear = .ok (some u, q)
      ∨ u = d ∧ ∃ r m, p.unit_in n .Linear = .ok (none, r) ∧ r.strict = false ∧ q = { r with warnings := r.warnings.push m } := by
  unfold WktParser.linear_or_warn at h
  dsimp only at h
  cases e : p.unit_in n .Linear with
  | error x => rw [e] at h; cases h
  | ok x =>
    obtain ⟨v, r⟩ := x
    rw [e] at h
    cases v with
    | some v => cases h; exact Or.inl rfl
    | none =>
      change (r.missing_unit n.value d >>= fun q => pure (d, q)) = _ at h
      cases w : r.missing_unit n.value d with
      | error x => rw [w] at h; cases h
      | ok x =>
        rw [w] at h; cases h
        obtain ⟨h1, m, h2⟩ := r3_missing _ _ _ _ w
        exact Or.inr ⟨rfl, r, m, rfl, h1, h2⟩

/-- Every accepted unit of angles is an angular one of the node, or the fallback; the fallback is only for a lenient reader, when the node has no
unit or one that is not of angles, and one warning says so. -/
theorem r3_angular_or_warn (p q : WktParser ℝ) (n : WktNode) (d u : UnitOfMeasure ℝ) (h : p.angular_or_warn n d = .ok (u, q)) :
    p.unit_in n .Angular = .ok (some u, q) ∧ u.kind = .Angular
      ∨ u = d ∧ ∃ v r m, p.unit_in n .Angular = .ok (v, r) ∧ (∀ w, v = some w → w.kind ≠ .Angular) ∧ r.strict = false
          ∧ q = { r with warnings := r.warnings.push m } := by
  unfold WktParser.angular_or_warn at h
  dsimp only at h
  cases e : p.unit_in n .Angular with
  | error x => rw [e] at h; cases h
  | ok x =>
    obtain ⟨v, r⟩ := x
    rw [e] at h
    have rest : (∀ w, v = some w → w.kind ≠ .Angular) → (r.missing_unit n.value d >>= fun q => pure (d, q)) = .ok (u, q) →
        u = d ∧ ∃ v' r' m, (Except.ok (v, r) : Except FactoryError _) = .ok (v', r') ∧ (∀ w, v' = some w → w.kind ≠ .Angular) ∧ r'.strict = false
          ∧ q = { r' with warnings := r'.warnings.push m } := by
      intro hv h
      cases w : r.missing_unit n.value d with
      | error x => rw [w] at h; cases h
      | ok x =>
        rw [w] at h; cases h
        obtain ⟨h1, m, h2⟩ := r3_missing _ _ _ _ w
        exact ⟨rfl, v, r, m, rfl, hv, h1, h2⟩
    cases v with
    | some v =>
      by_cases k : v.kind = .Angular
      · change (if v.kind = .Angular then _ else _) = _ at h
        rw [ite_eq_left k] at h
        cases h; exact Or.inl ⟨rfl, k⟩
      · change (if v.kind = .Angular then _ else _) = _ at h
        rw [ite_eq_right k] at h
        exact Or.inr (rest (fun w hw => by cases hw; exact k) h)
    | none => exact Or.inr (rest (fun w hw => by cases hw) h)

end ProjModel.R3Warn
