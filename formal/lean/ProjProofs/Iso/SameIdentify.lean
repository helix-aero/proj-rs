import ProjProofs.Iso.ModelAxisEquiv
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.model.s04

/-! # What the confidence of `identify` (without a database) says about the match -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.equiv.Same

open LotC Gen.iso19111.model Gen.iso19111.equiv

private theorem forIn_found {β γ : Type} (l : List β)
    (f : β → Option (Array γ) × PUnit → Id (ForInStep (Option (Array γ) × PUnit))) (Q : β → Array γ → Prop)
    (h : ∀ c ∈ l, f c (none, ⟨⟩) = ForInStep.yield (none, ⟨⟩) ∨
      ∃ r, f c (none, ⟨⟩) = ForInStep.done (some r, ⟨⟩) ∧ Q c r) :
    (forIn (m := Id) l (none, ⟨⟩) f).1 = none ∨ ∃ r, (forIn (m := Id) l (none, ⟨⟩) f).1 = some r ∧ ∃ c ∈ l, Q c r := by
  induction l with
  | nil => exact Or.inl rfl
  | cons a l ih =>
    rw [List.forIn_cons]
    rcases h a (by simp) with e | ⟨r, e, q⟩
    · rw [e]
      rcases ih (fun c m => h c (by simp [m])) with n | ⟨r, s, c, m, q⟩
      · exact Or.inl n
      · exact Or.inr ⟨r, s, c, by simp [m], q⟩
    · rw [e]
      exact Or.inr ⟨r, rfl, a, by simp, q⟩

/-- `identify` returns at most one candidate, among EPSG:4326, 4267 and 4269, with confidence 100, 90, 70 or 25. Above 25
the datum anchor and the axes match (swapped latitude and longitude only for an implicit system); 100 and 25 mean the very
same name, 25 with a different datum or axes. -/
theorem identify_confidence (g : GeodeticCRS ℝ) (c : Crs ℝ) (k : ℤ) (h : (c, k) ∈ g.identify) :
    g.identify = #[(c, k)] ∧
    ∃ cand ∈ [GeodeticCRS.Geographic GeographicCRS.epsg_4326, GeodeticCRS.Geographic GeographicCRS.epsg_4267,
        GeodeticCRS.Geographic GeographicCRS.epsg_4269],
      c = candidate_as_crs cand ∧ (k = 100 ∨ k = 90 ∨ k = 70 ∨ k = 25) ∧ (k = 100 ∨ k = 25 → g.name = cand.name) ∧
      ∃ order : IdentifyAxisOrder,
        (order = .Implicit → ∃ x, g = .Geographic x ∧ x.implicit_cs = true) ∧
        (identify_equivalent g cand order = true ↔ k ≠ 25) := by
  unfold Gen.iso19111.model.GeodeticCRS.identify at h ⊢
  simp only [id_run, id_pure, id_bind] at h ⊢
  obtain ⟨order, ho⟩ : ∃ o : IdentifyAxisOrder, o = (match g with
    | GeodeticCRS.Geographic crs => if crs.implicit_cs = true then IdentifyAxisOrder.Implicit else IdentifyAxisOrder.Exact
    | _ => IdentifyAxisOrder.Exact) := ⟨_, rfl⟩
  have implicit : order = .Implicit → ∃ x, g = .Geographic x ∧ x.implicit_cs = true := by
    intro e
    rw [ho] at e
    cases g with
    | Geographic x =>
      refine ⟨x, rfl, ?_⟩
      simp only at e
      split_ifs at e with i
      exact i
    | _ => cases e
  rw [← Array.forIn_toList] at h ⊢
  have found : ∀ (f : GeodeticCRS ℝ → Option (Array (Crs ℝ × ℤ)) × PUnit →
        Id (ForInStep (Option (Array (Crs ℝ × ℤ)) × PUnit))),
      (∀ cand : GeodeticCRS ℝ, f cand (none, ⟨⟩) = ForInStep.yield (none, ⟨⟩) ∨
        ∃ r, f cand (none, ⟨⟩) = ForInStep.done (some r, ⟨⟩) ∧ ∃ k' : ℤ, r = #[(candidate_as_crs cand, k')] ∧
          (k' = 100 ∨ k' = 90 ∨ k' = 70 ∨ k' = 25) ∧ (k' = 100 ∨ k' = 25 → g.name = cand.name) ∧
          (identify_equivalent g cand order = true ↔ k' ≠ 25)) →
      ∀ l : List (GeodeticCRS ℝ), (forIn (m := Id) l (none, ⟨⟩) f).1 = none ∨
        ∃ r, (forIn (m := Id) l (none, ⟨⟩) f).1 = some r ∧ ∃ cand ∈ l, ∃ k' : ℤ, r = #[(candidate_as_crs cand, k')] ∧
          (k' = 100 ∨ k' = 90 ∨ k' = 70 ∨ k' = 25) ∧ (k' = 100 ∨ k' = 25 → g.name = cand.name) ∧
          (identify_equivalent g cand order = true ↔ k' ≠ 25) :=
    fun f hf l => forIn_found l f _ (fun cand _ => hf cand)
  have step := found (fun candidate _ =>
      if equivalent_name (α := ℝ) g.name candidate.name = true ∧ identify_equivalent g candidate order = true then
        if decide (g.name = candidate.name) = true then
          ForInStep.done (some #[(candidate_as_crs candidate, 100)], ⟨⟩)
        else ForInStep.done (some #[(candidate_as_crs candidate, 90)], ⟨⟩)
      else if decide (g.name = candidate.name) = true ∧ ¬identify_equivalent g candidate order = true then
        ForInStep.done (some #[(candidate_as_crs candidate, 25)], ⟨⟩)
      else if identify_equivalent g candidate order = true then
        ForInStep.done (some #[(candidate_as_crs candidate, 70)], ⟨⟩)
      else ForInStep.yield (none, ⟨⟩)) (fun cand => by
    by_cases e : identify_equivalent g cand order = true <;> by_cases n : g.name = cand.name <;>
      by_cases q : equivalent_name (α := ℝ) g.name cand.name = true
    · have n' : decide (g.name = cand.name) = true := decide_eq_true n
      simp only [e, n', q, decide_true, decide_false, Bool.false_eq_true, not_true, not_false_eq_true, and_true,
        and_false, true_and, false_and, and_self, if_true, if_false]
      exact Or.inr ⟨_, rfl, 100, rfl, Or.inl rfl, fun _ => n, iff_of_true trivial (by decide)⟩
    · have n' : decide (g.name = cand.name) = true := decide_eq_true n
      simp only [e, n', q, decide_true, decide_false, Bool.false_eq_true, not_true, not_false_eq_true, and_true,
        and_false, true_and, false_and, and_self, if_true, if_false]
      exact Or.inr ⟨_, rfl, 70, rfl, Or.inr (Or.inr (Or.inl rfl)), fun h => (by rcases h with h | h <;> cases h), iff_of_true trivial (by decide)⟩
    · have n' : decide (g.name = cand.name) = false := decide_eq_false n
      simp only [e, n', q, decide_true, decide_false, Bool.false_eq_true, not_true, not_false_eq_true, and_true,
        and_false, true_and, false_and, and_self, if_true, if_false]
      exact Or.inr ⟨_, rfl, 90, rfl, Or.inr (Or.inl rfl), fun h => (by rcases h with h | h <;> cases h), iff_of_true trivial (by decide)⟩
    · have n' : decide (g.name = cand.name) = false := decide_eq_false n
      simp only [e, n', q, decide_true, decide_false, Bool.false_eq_true, not_true, not_false_eq_true, and_true,
        and_false, true_and, false_and, and_self, if_true, if_false]
      exact Or.inr ⟨_, rfl, 70, rfl, Or.inr (Or.inr (Or.inl rfl)), fun h => (by rcases h with h | h <;> cases h), iff_of_true trivial (by decide)⟩
    · have n' : decide (g.name = cand.name) = true := decide_eq_true n
      simp only [e, n', q, decide_true, decide_false, Bool.false_eq_true, not_true, not_false_eq_true, and_true,
        and_false, true_and, false_and, and_self, if_true, if_false]
      exact Or.inr ⟨_, rfl, 25, rfl, Or.inr (Or.inr (Or.inr rfl)), fun _ => n, iff_of_false not_false (by decide)⟩
    · have n' : decide (g.name = cand.name) = true := decide_eq_true n
      simp only [e, n', q, decide_true, decide_false, Bool.false_eq_true, not_true, not_false_eq_true, and_true,
        and_false, true_and, false_and, and_self, if_true, if_false]
      exact Or.inr ⟨_, rfl, 25, rfl, Or.inr (Or.inr (Or.inr rfl)), fun _ => n, iff_of_false not_false (by decide)⟩
    · have n' : decide (g.name = cand.name) = false := decide_eq_false n
      simp only [e, n', q, decide_true, decide_false, Bool.false_eq_true, not_true, not_false_eq_true, and_true,
        and_false, true_and, false_and, and_self, if_true, if_false]
      exact Or.inl trivial
    · have n' : decide (g.name = cand.name) = false := decide_eq_false n
      simp only [e, n', q, decide_true, decide_false, Bool.false_eq_true, not_true, not_false_eq_true, and_true,
        and_false, true_and, false_and, and_self, if_true, if_false]
      exact Or.inl trivial)
    [GeodeticCRS.Geographic GeographicCRS.epsg_4326, GeodeticCRS.Geographic GeographicCRS.epsg_4267,
      GeodeticCRS.Geographic GeographicCRS.epsg_4269]
  subst ho
  cases g
  all_goals
    rcases step with e | ⟨r, e, cand, m, k', er, a, b, d⟩
    · erw [e] at h
      simp at h
    · erw [e] at h ⊢
      have h' : (c, k) ∈ r := h
      rw [er] at h'
      simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      exact ⟨er, cand, m, rfl, a, b, _, implicit, d⟩

/-- What the anchor behind a confidence of 70 or more guarantees: the same ellipsoid to the last digit and meridians
within `1e-12` radian when both sides carry a datum, and only the same ensemble name when both carry an ensemble. -/
theorem identify_anchor_parts (l r : GeographicCRS ℝ) (order : IdentifyAxisOrder)
    (h : identify_equivalent (.Geographic l) (.Geographic r) order = true) :
    (∃ f g, l.datum' = some f ∧ r.datum' = some g ∧ frame_equivalent_by f g .Strict = true) ∨
      (l.datum' = none ∧ r.datum' = none ∧ ∃ a b, l.datum_ensemble = some a ∧ r.datum_ensemble = some b ∧
        same_name (α := ℝ) a.name b.name = true) := by
  unfold identify_equivalent identify_anchors at h
  simp only [Bool.and_eq_true] at h
  have a := h.1
  unfold geographic_anchor at a
  simp only [id_run, id_pure, id_bind, ne_eq, not_true, if_false] at a
  cases x : l.datum' <;> cases y : r.datum' <;> cases z : l.datum_ensemble <;> cases w : r.datum_ensemble <;>
    simp only [x, y, z, w, Bool.false_eq_true] at a
  all_goals first
    | exact Or.inl ⟨_, _, rfl, rfl, a⟩
    | exact Or.inr ⟨rfl, rfl, _, _, rfl, rfl, a⟩

/-- `same_geographic_base`: both have a datum that is strictly equivalent, and their first axes are in units of one name
and exactly the same size. -/
theorem same_geographic_base_exact (l r : GeographicCRS ℝ) (h : same_geographic_base l r = true) :
    ∃ f g a b, datum_frame l = some f ∧ datum_frame r = some g ∧ frame_equivalent_by f g .Strict = true ∧
      l.coordinate_system'.axes'[0]? = some a ∧ r.coordinate_system'.axes'[0]? = some b ∧
      a.unit'.name' = b.unit'.name' ∧ a.unit'.factor = b.unit'.factor := by
  unfold same_geographic_base at h
  cases u : datum_frame l with
  | none => simp [u, id_run] at h
  | some f =>
    cases v : datum_frame r with
    | none => simp [u, v, id_run] at h
    | some g =>
      simp only [u, v, id_run, id_pure, id_bind] at h
      split_ifs at h with e
      have z : ∀ x : Array (Axis ℝ), Rs.getO x 0 = x[0]? := fun _ => rfl
      rw [z, z] at h
      cases p : l.coordinate_system'.axes'[0]? <;> cases q : r.coordinate_system'.axes'[0]? <;>
        simp only [p, q, Option.map_none, Option.map_some, Bool.false_eq_true] at h
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
      exact ⟨f, g, _, _, rfl, rfl, e, rfl, rfl, h.1, h.2⟩

end ProjModel.Gen.iso19111.equiv.Same
