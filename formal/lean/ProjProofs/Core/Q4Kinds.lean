import ProjProofs.LemmasC
import ProjModel.Gen.dms
import ProjModel.Gen.engine.s01
import ProjModel.Gen.crs.s17
import ProjModel.Gen.api.catalog.s05
import ProjModel.Gen.api.context.s05

/-! # Which steps can follow, which letters are written, what a filter lets through -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.Q4Kinds

open Gen.engine LotC

variable {α : Type} [Num α]

/-- In a pipeline, a longitude and latitude can be read by every step that reads angles, a projection included, while what a projection or `cart` writes can be read by none of
them forward: it takes an inverse. The inverse of a projection reads what another projection writes, never what `cart` writes. -/
theorem q4_chaining (l : LongLat α) (c : Classic α) (n : NativeProjected α) (g : GeocentIdentity α) (t : CartStep α) :
    (∀ s ∈ [l.toStep, c.toStep, n.toStep, g.toStep, t.toStep], kinds_compatible (α := α) (kind_out false l.toStep) (kind_in false s) = true) ∧
      (∀ s ∈ [l.toStep, c.toStep, n.toStep, g.toStep, t.toStep], kinds_compatible (α := α) (kind_out false c.toStep) (kind_in false s) = false ∧
        kinds_compatible (α := α) (kind_out false n.toStep) (kind_in false s) = false ∧ kinds_compatible (α := α) (kind_out false g.toStep) (kind_in false s) = false ∧
        kinds_compatible (α := α) (kind_out false t.toStep) (kind_in false s) = false) ∧
      kinds_compatible (α := α) (kind_out false c.toStep) (kind_in true n.toStep) = true ∧ kinds_compatible (α := α) (kind_out false c.toStep) (kind_in true t.toStep) = false ∧
      kinds_compatible (α := α) (kind_out false g.toStep) (kind_in true t.toStep) = true := by
  refine ⟨?_, ?_, rfl, rfl, rfl⟩
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- A NUL letter is no letter: an angle that is not negative is then written as with the sign `-`, without a hemisphere. -/
theorem q4_rtodms_no_letter (v : ℝ) (hv : 0 ≤ v) (n : Char) (f : Gen.dms.DmsFormat) (room : Int) :
    Gen.dms.rtodms v (.Hemisphere '\x00' n) f room = Gen.dms.rtodms v .Minus f room ∧
      ∀ c, Gen.dms.letter_of (α := ℝ) c = none ↔ c = '\x00' := by
  have z : (0.0 : ℝ) = 0 := by norm_num
  constructor
  · have h : ¬ (v < (0.0 : ℝ)) := by rw [z]; exact not_lt.2 hv
    unfold Gen.dms.rtodms
    simp only [num_lt, num_ofScientific, h, ite_false]
    rfl
  · intro c; unfold Gen.dms.letter_of; simp

/-- A named ellipsoid is refused for one reason only, and both modules tell the refusal of an operation with the same words. -/
theorem q4_refusals (name : String) (e e' : CreateError) (h : named_ellipsoid (α := α) name = .error e) :
    e = .NoShape ∧ Gen.crs.create_error (α := α) e' = Gen.proj.from_create (α := α) e' := by
  refine ⟨?_, rfl⟩
  have all : ∀ x : Except Gen.error.EllipsoidError (Gen.ellipsoid.Ellipsoid α), Except.mapError (ell_err (α := α)) x = .error e → e = .NoShape := by
    intro x hx
    cases x with
    | ok _ => cases hx
    | error q => cases hx; cases q <;> rfl
  unfold named_ellipsoid at h
  dsimp only at h
  split at h
  · exact all _ h
  · cases h; rfl

/-- Asking for the deprecated CRS too only adds lines to the list: those of the list without them are the ones of the list with them that are not deprecated, in
the same order. -/
theorem q4_deprecated_adds (c : Gen.api.context.Context α) (f : Gen.api.catalog.CrsFilter) (a b : Array (Gen.api.catalog.CrsEntry α))
    (ha : c.crs_catalog.list (f.deprecated' (α := α) .Exclude) = .ok a) (hb : c.crs_catalog.list (f.deprecated' (α := α) .Include) = .ok b) :
    a = b.filter fun e => !e.deprecated := by
  unfold Gen.api.catalog.CrsCatalog.list at ha hb
  obtain ⟨db, h1, ha⟩ := bind_eq_ok ha
  obtain ⟨db', h1', hb⟩ := bind_eq_ok hb
  rw [h1] at h1'; cases h1'
  obtain ⟨rows, h2, ha⟩ := bind_eq_ok ha
  obtain ⟨rows', h2', hb⟩ := bind_eq_ok hb
  have : rows' = rows := by
    have := h2'.symm.trans h2; exact Except.ok.inj this
  subst this
  cases ha; cases hb
  rw [Array.filter_map, Array.filter_filter]
  congr 1

end ProjModel.Q4Kinds
