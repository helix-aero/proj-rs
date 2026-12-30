import ProjProofs.Iso.ModelAxisEquiv
import ProjProofs.Iso.Equiv
import ProjProofs.Iso.SameOrder

/-! # `iso19111::equiv`: which datum a system is compared by -/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace ProjModel.Gen.iso19111.equiv

open LotC Gen.iso19111.model

/-- Two systems go together only when both have a PROJ.4 extension or neither has: an equivalence relation, the text is not read. -/
theorem m1_extensions_equivalence : _root_.Equivalence (fun a b : Identified ℝ => extensions_compatible a b = true) := by
  refine ⟨fun a => ?_, fun h => ?_, fun h k => ?_⟩ <;> simp only [extensions_compatible, decide_eq_true_eq] at *
  · exact h.symm
  · exact h.trans k

/-- The same for the three kinds of geodetic system, whatever the kinds. -/
theorem m1_geodetic_extensions (l r : GeodeticCRS ℝ) : geodetic_extensions_compatible l r = true ↔
    (Crs.identified (.Geodetic l)).extension_proj4.isSome = (Crs.identified (.Geodetic r)).extension_proj4.isSome := by
  cases l <;> cases r <;> simp [geodetic_extensions_compatible, Crs.identified]

/-- Ensembles are compared by name alone: the members and the accuracy do not count. -/
theorem m1_ensemble_by_name (l r : DatumEnsemble ℝ) :
    (ensemble_equivalent l r = true ↔ Rs.lower l.identified.name = Rs.lower r.identified.name) ∧ l.is_equivalent_to r = ensemble_equivalent l r := by
  refine ⟨?_, rfl⟩
  unfold ensemble_equivalent same_name Rs.eqIgnoreCase
  simp [DatumEnsemble.name]

/-- A frame without a reference epoch does not move, and then its deformation model is not looked at. -/
theorem m1_static_motion (f : GeodeticReferenceFrame ℝ) (v : VerticalReferenceFrame ℝ) :
    (geodetic_motion f = none ↔ f.frame_epoch = none) ∧ (vertical_motion v = none ↔ v.frame_epoch = none) := by
  simp [geodetic_motion, vertical_motion, GeodeticReferenceFrame.frame_reference_epoch, VerticalReferenceFrame.frame_reference_epoch]

/-- With a datum, the datum itself; the ensemble is not looked at. -/
theorem m1_frame_of_datum (f : GeodeticReferenceFrame ℝ) (e : Option (DatumEnsemble ℝ)) : frame_of (some f) e = some f := rfl

/-- Nothing without either. -/
theorem m1_frame_of_none : frame_of (α := ℝ) none none = none := rfl

/-- An ensemble whose first member is a geodetic frame counts as a static datum on the ellipsoid and prime meridian of that
member, under the name of the datum that the ensemble replaces, or its own. -/
theorem m1_frame_of_ensemble (e : DatumEnsemble ℝ) (f : GeodeticReferenceFrame ℝ) (t : List (Datum ℝ)) (h : e.members = ⟨.Geodetic f :: t⟩) :
    ∃ g, frame_of none (some e) = some g ∧ g.ellipsoid = f.ellipsoid ∧ g.prime_meridian = f.prime_meridian ∧ g.frame_epoch = none ∧
      g.deformation_model = none ∧ g.name = (ensemble_name_as_datum (α := ℝ) e.name).getD e.name := by
  refine ⟨⟨Identified.named ((ensemble_name_as_datum (α := ℝ) e.name).getD e.name), f.ellipsoid, f.prime_meridian, none, none⟩, ?_, rfl, rfl, rfl, rfl, rfl⟩
  have : ∀ φ : Datum ℝ → Option (GeodeticReferenceFrame ℝ), φ (.Geodetic f) = some f → e.members'.findSome? φ = some f := by
    intro φ hφ
    simp [DatumEnsemble.members', h, hφ]
  unfold frame_of
  simp only [bind, Option.bind]
  rw [this _ rfl]; rfl

/-- The replaced name is one of three; every other ensemble keeps its own. -/
theorem m1_ensemble_name (n d : String) : ensemble_name_as_datum (α := ℝ) n = some d ↔
    (n, d) ∈ [("World Geodetic System 1984 ensemble", "World Geodetic System 1984"),
      ("European Terrestrial Reference System 1989 ensemble", "European Terrestrial Reference System 1989"),
      ("Greenland Reference 1996 ensemble", "Greenland 1996")] := by
  unfold ensemble_name_as_datum
  constructor
  · intro h
    split at h <;> cases h <;> simp
  · intro h
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-- Only a geographic or a geodetic system has a geodetic datum of its own; a projected, compound or bound one is not looked into. -/
theorem m1_geodetic_frame_kinds (c : Crs ℝ) (h : (geodetic_frame c).isSome) : (∃ g, c = .Geographic g) ∨ ∃ g, c = .Geodetic g := by
  cases c <;> first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, rfl⟩ | cases h

/-- A geographic system has the same datum written as a `Geographic` or as a `Geodetic` system. -/
theorem m1_geodetic_frame_wrap (g : GeographicCRS ℝ) :
    geodetic_frame (.Geodetic (.Geographic g)) = datum_frame g ∧ geodetic_frame (candidate_as_crs (.Geographic g)) = datum_frame g := ⟨rfl, rfl⟩

/-- The system made of a candidate keeps its datum, its name and its identifiers. -/
theorem m1_candidate (g : GeodeticCRS ℝ) : geodetic_frame (candidate_as_crs g) = frame_of g.datum g.datum_ensemble ∧
    (candidate_as_crs g).name = g.name ∧ (candidate_as_crs g).identifiers = g.identifiers := by
  cases g <;> exact ⟨rfl, rfl, rfl⟩

/-- A system without a geodetic datum is on the datum of nothing. -/
theorem m1_datum_to_frame (c : Crs ℝ) (f : GeodeticReferenceFrame ℝ) : datum_equivalent_to_frame c f = true ↔
    ∃ g, geodetic_frame c = some g ∧ frame_equivalent_by g f .Equivalent = true := by
  unfold datum_equivalent_to_frame
  cases geodetic_frame c <;> simp

/-- Datums of two kinds are never equivalent. -/
theorem m1_datum_kinds (l r : Datum ℝ) (h : datum_equivalent l r = true) : l.ctorIdx = r.ctorIdx := by
  cases l <;> cases r <;> first | rfl | cases h

/-- A datum is equivalent to itself, a moving one when its model name is under 400000 characters. -/
theorem m1_datum_refl (d : Datum ℝ) (h : ∀ f, d = .Geodetic f → (f.deformation_model'.getD "").toList.length < 400000)
    (k : ∀ f, d = .Vertical f → (f.deformation_model'.getD "").toList.length < 400000) : datum_equivalent d d = true := by
  cases d with
  | Geodetic f => exact Same.frame_strict_refl f (h f rfl)
  | Engineering f => exact same_name_refl _
  | Vertical f =>
    have m : models_equivalent (α := ℝ) (vertical_motion f) (vertical_motion f) = true := by
      cases e : vertical_motion f with
      | none => rfl
      | some x =>
        have : x = f.deformation_model'.getD "" := by
          unfold vertical_motion at e
          cases q : f.frame_reference_epoch <;> simp [q] at e
          exact e.symm
        rw [this]
        exact equivalent_name_with_refl _ _ (k f rfl)
    have n : object_name_equivalent (α := ℝ) f.name f.name .Strict = true := by
      unfold object_name_equivalent; rw [names_strict]; exact same_name_refl _
    have p : epoch_equivalent f.frame_reference_epoch f.frame_reference_epoch .Strict = true := by
      cases f.frame_reference_epoch <;> simp [epoch_equivalent]
    show vertical_equivalent f f .Strict = true
    unfold vertical_equivalent
    rw [m, n, p]; simp

/-- The heights of a datum and those of an ensemble are never on one anchor. -/
theorem m1_vertical_anchor (l r : VerticalCRS ℝ) (h : vertical_anchor l r = true) :
    (∃ f g, l.datum = some f ∧ r.datum = some g ∧ Rs.lower f.name = Rs.lower g.name ∧ f.frame_epoch = g.frame_epoch) ∨
    (l.datum = none ∧ r.datum = none ∧ ∃ d e, l.ensemble = some d ∧ r.ensemble = some e ∧ Rs.lower d.name = Rs.lower e.name) := by
  unfold vertical_anchor VerticalCRS.datum' VerticalCRS.datum_ensemble at h
  cases a : l.datum <;> cases b : r.datum <;> simp only [a, b] at h
  · cases c : l.ensemble <;> cases d : r.ensemble <;> simp only [c, d] at h <;> try cases h
    refine .inr ⟨rfl, rfl, _, _, rfl, rfl, ?_⟩
    simpa [ensemble_equivalent, same_name, Rs.eqIgnoreCase] using h
  · cases h
  · cases h
  · refine .inl ⟨_, _, rfl, rfl, ?_⟩
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    refine ⟨by simpa [same_name, Rs.eqIgnoreCase] using h.1.1, ?_⟩
    have := h.1.2
    unfold same_epoch VerticalReferenceFrame.frame_reference_epoch at this
    revert this
    rename_i f g
    cases f.frame_epoch <;> cases g.frame_epoch <;> simp

end ProjModel.Gen.iso19111.equiv
