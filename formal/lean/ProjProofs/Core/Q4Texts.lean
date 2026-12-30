import ProjProofs.LemmasC
import ProjProofs.Iso.M8Names
import ProjProofs.Core.TextShrink
import ProjModel.Gen.crs.s00
import ProjModel.Gen.error
import ProjModel.Gen.gie
import ProjModel.Gen.api.catalog.s00

/-! # Axes, units, messages and names

Over any `Num`. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.Q4Texts

open LotC M8Names

variable {α : Type} [Num α]

/-! ## Axes and methods of the database -/

/-- The kind of an axis does not depend on the case of its name and orientation. A latitude is an axis whose name says so, whatever its
orientation; a longitude is one whose name says so and does not say latitude. -/
theorem q4_classify_axis (n o n' o' : String) (hn : Rs.eqIgnoreCase n n' = true) (ho : Rs.eqIgnoreCase o o' = true) :
    Gen.crs.classify_axis (α := α) n o = Gen.crs.classify_axis (α := α) n' o' ∧
      (Gen.crs.classify_axis (α := α) n o = some .Lat ↔ "latitude".toList <:+: (Rs.lower n).toList) ∧
      (Gen.crs.classify_axis (α := α) n o = some .Lon ↔ "longitude".toList <:+: (Rs.lower n).toList ∧ ¬ "latitude".toList <:+: (Rs.lower n).toList) := by
  unfold Rs.eqIgnoreCase at hn ho
  rw [beq_iff_eq] at hn ho
  refine ⟨by unfold Gen.crs.classify_axis; rw [hn, ho], ?_, ?_⟩ <;>
  · rw [← contains_iff]
    try rw [← contains_iff]
    unfold Gen.crs.classify_axis
    dsimp only
    split_ifs <;> simp_all

/-- A method reads a grid when its name says so, in any case. -/
theorem q4_grid_method (n n' : String) : (Gen.crs.grid_method (α := α) n = true ↔ "grid".toList <:+: (Rs.lower n).toList ∨
    "deformation".toList <:+: (Rs.lower n).toList ∨ "tinshift".toList <:+: (Rs.lower n).toList) ∧
      (Rs.eqIgnoreCase n n' = true → Gen.crs.grid_method (α := α) n = Gen.crs.grid_method (α := α) n') := by
  refine ⟨?_, fun h => ?_⟩
  · unfold Gen.crs.grid_method
    simp only [Bool.or_eq_true, contains_iff, or_assoc]
  · unfold Rs.eqIgnoreCase at h; rw [beq_iff_eq] at h
    unfold Gen.crs.grid_method; rw [h]

/-! ## Numbers written -/

/-- `format_f64` is the number with 15 decimals, less some zeros of its end: no other digit is lost, and the point is still there if it was. -/
theorem q4_format_f64 (v : α) : ∃ k : ℕ, (Num.fixed 15 v).toList = (Gen.crs.format_f64 v).toList ++ List.replicate k '0' ∧
    ('.' ∈ (Num.fixed 15 v).toList ↔ '.' ∈ (Gen.crs.format_f64 v).toList) := by
  have weak : ∀ r : String, (∃ k : ℕ, (Num.fixed 15 v).toList = r.toList ++ List.replicate k '0') →
      ∃ k : ℕ, (Num.fixed 15 v).toList = r.toList ++ List.replicate k '0' ∧ ('.' ∈ (Num.fixed 15 v).toList ↔ '.' ∈ r.toList) := by
    rintro r ⟨k, h⟩
    refine ⟨k, h, ?_⟩
    rw [h, List.mem_append]
    constructor
    · rintro (q | q)
      · exact q
      · exact absurd (List.eq_of_mem_replicate q) (by decide)
    · exact Or.inl
  refine weak _ ?_
  unfold Gen.crs.format_f64
  simp only [id_run, id_pure, id_bind]
  split
  · next dot _ =>
    have go : ∀ (l : List ℕ) (t : String) (f : ℕ → String → Id (ForInStep String)),
        (∀ i t, (∃ t', f i t = .done t' ∧ t' = t) ∨ (Rs.endsWith t (Rs.pChar '0') = true ∧ f i t = .yield (String.ofList t.toList.dropLast))) →
        ∃ k : ℕ, t.toList = (Id.run (forIn l t f)).toList ++ List.replicate k '0' := by
      intro l
      induction l with
      | nil => intro t f _; exact ⟨0, by rw [List.forIn_nil]; simp⟩
      | cons a l ih =>
        intro t f hf
        rw [List.forIn_cons]
        rcases hf a t with ⟨t', h, rfl⟩ | ⟨h0, h⟩
        · rw [h]; exact ⟨0, by rw [List.replicate_zero, List.append_nil]; rfl⟩
        · rw [h]
          obtain ⟨k, hk⟩ := ih (String.ofList t.toList.dropLast) f hf
          refine ⟨k + 1, ?_⟩
          obtain ⟨i, hi⟩ := List.getLast?_eq_some_iff.1 ((TextE2S.endsWith_char _ _).1 h0)
          rw [String.toList_ofList, hi, List.dropLast_concat] at hk
          rw [hi]
          rw [List.replicate_succ', ← List.append_assoc]
          congr 1
          rw [hi, List.dropLast_concat] at *
          exact hk
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    refine go _ _ _ ?_
    intro i t
    split
    · exact .inl ⟨t, rfl, rfl⟩
    · next h => exact .inr ⟨(not_not.1 h).1, rfl⟩
  · exact ⟨0, by simp⟩

/-! ## Messages -/

/-- Each error of an ellipsoid or of a projection writes its own message, after what was written, and never fails: two errors with the same
message are the same. -/
theorem q4_error_messages (e e' : Gen.error.EllipsoidError) (p p' : Gen.error.ProjectionError) (s : String) :
    (∃ t, t ≠ "" ∧ Gen.error.EllipsoidError.fmt (α := α) e s = .ok (s ++ t)) ∧ (∃ t, t ≠ "" ∧ Gen.error.ProjectionError.fmt (α := α) p s = .ok (s ++ t)) ∧
      (Gen.error.EllipsoidError.fmt (α := α) e "" = Gen.error.EllipsoidError.fmt (α := α) e' "" → e = e') ∧
      (Gen.error.ProjectionError.fmt (α := α) p "" = Gen.error.ProjectionError.fmt (α := α) p' "" → p = p') := by
  refine ⟨⟨_, ?_, rfl⟩, ⟨_, ?_, rfl⟩, fun h => ?_, fun h => ?_⟩
  · cases e <;> decide
  · cases p <;> decide
  · have h := Except.ok.inj h
    simp only [String.empty_append] at h
    revert h
    cases e <;> cases e' <;> decide +kernel
  · have h := Except.ok.inj h
    simp only [String.empty_append] at h
    revert h
    cases p <;> cases p' <;> decide +kernel

/-- What a refusal of a projection becomes: `NonFinite` stays, and the rest is either a point outside the domain or an invalid coordinate. In a
test file, two errors have the same name only if they are `InvalidCoord` and `NonFinite`. -/
theorem q4_error_kinds (p : Gen.error.ProjectionError) (e e' : Gen.engine.TransformError) :
    (Gen.engine.TransformError.from_ProjectionError (α := α) p = .NonFinite ↔ p = .NonFinite) ∧
      (Gen.engine.TransformError.from_ProjectionError (α := α) p = .InvalidCoord ↔ p = .InvalidScale ∨ p = .InvalidZone) ∧
      (Gen.engine.TransformError.from_ProjectionError (α := α) p = .OutsideDomain ↔ p = .OutsideDomain ∨ p = .InvalidLatitude ∨ p = .InvalidParallel ∨ p = .DegenerateCone) ∧
      (Gen.gie.errno_name (α := α) e = Gen.gie.errno_name (α := α) e' → e = e' ∨ (e = .InvalidCoord ∧ e' = .NonFinite) ∨ (e = .NonFinite ∧ e' = .InvalidCoord)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases p <;> simp [Gen.engine.TransformError.from_ProjectionError]
  · cases p <;> simp [Gen.engine.TransformError.from_ProjectionError]
  · cases p <;> simp [Gen.engine.TransformError.from_ProjectionError]
  · cases e <;> cases e' <;> simp [Gen.gie.errno_name]

/-! ## Names -/

/-- The key an error names is the one given, `k_0` for `k`, `a` for `R`, or `parameter` for a key that is not in the list; naming it again changes nothing. -/
theorem q4_leak_key (key : String) : Gen.engine.leak_key (α := α) (Gen.engine.leak_key (α := α) key) = Gen.engine.leak_key (α := α) key ∧
    (Gen.engine.leak_key (α := α) key = key ∨ (key = "k" ∧ Gen.engine.leak_key (α := α) key = "k_0") ∨ (key = "R" ∧ Gen.engine.leak_key (α := α) key = "a") ∨
      Gen.engine.leak_key (α := α) key = "parameter") := by
  constructor
  · conv_lhs => arg 1; unfold Gen.engine.leak_key
    conv_rhs => unfold Gen.engine.leak_key
    split <;> rfl
  · unfold Gen.engine.leak_key
    split <;> simp

/-- A kind of the catalogue is told from the type written in the database; a type that is not one of the eight, and no other, is `Other`. -/
theorem q4_catalog_kind (a b : String) (h : Gen.api.catalog.CatalogKind.from_type_name (α := α) a = Gen.api.catalog.CatalogKind.from_type_name (α := α) b) :
    a = b ∨ Gen.api.catalog.CatalogKind.from_type_name (α := α) a = .Other := by
  revert h
  unfold Gen.api.catalog.CatalogKind.from_type_name
  split <;> split <;> simp

end ProjModel.Q4Texts
