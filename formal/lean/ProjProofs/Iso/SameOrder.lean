import ProjProofs.Iso.ModelAxisEquiv
import ProjProofs.Iso.ModelParams
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.model.s08
import ProjModel.Gen.iso19111.model.s04

/-! # Whether "equivalent" depends on the order of the two systems -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.equiv.Same

open LotC Gen.iso19111.model Gen.iso19111.equiv

private theorem cs_axes_comm (l r : Array (Axis ℝ)) : cs_axes_match l r = cs_axes_match r l := by
  unfold cs_axes_match
  have := zip_all_comm (axis_equivalent (α := ℝ)) axis_equivalent_comm l.toList r.toList
  rw [← Array.all_toList, ← Array.all_toList, Array.toList_zip, Array.toList_zip]
  simp only [eq_comm (a := Int.ofNat l.size)]
  exact congrArg _ this

private theorem extensions_comm (a b : Identified ℝ) : extensions_compatible a b = extensions_compatible b a := by
  unfold extensions_compatible
  exact decide_eq_decide.mpr eq_comm

private theorem ensemble_comm (a b : DatumEnsemble ℝ) : ensemble_equivalent a b = ensemble_equivalent b a := by
  unfold ensemble_equivalent
  exact same_name_comm _ _

/-- The deformation models of the two datums, when both sides carry one, compare alike in either order. -/
def DatumsAgree (a b : Option (GeodeticReferenceFrame ℝ)) : Prop :=
  ∀ f g, a = some f → b = some g → ModelsAgree (geodetic_motion f) (geodetic_motion g)

private theorem anchor_strict_comm (l r : GeographicCRS ℝ) (hm : DatumsAgree l.datum' r.datum') : geographic_anchor l r .Strict = geographic_anchor r l .Strict := by
  unfold geographic_anchor frame_equivalent
  simp only [id_run, id_pure, id_bind, ne_eq, not_true, if_false]
  revert hm
  cases l.datum' <;> cases r.datum' <;> cases l.datum_ensemble <;> cases r.datum_ensemble <;> intro hm <;>
    first
      | (simp only [ensemble_comm]; done)
      | exact frame_strict_comm _ _ (hm _ _ rfl rfl)

/-- Strict equivalence of two geographic CRS does not depend on their order, when their deformation models compare alike. -/
theorem geographic_strict_comm (l r : GeographicCRS ℝ) (hm : DatumsAgree l.datum' r.datum') : l.is_equivalent_to r = r.is_equivalent_to l := by
  unfold Gen.iso19111.model.GeographicCRS.is_equivalent_to Gen.iso19111.model.GeographicCRS.is_equivalent_to_with
    geographic_equivalent
  simp only [id_run, id_pure, id_bind, true_and, ne_eq, reduceCtorEq, not_false_eq_true, true_or, if_true]
  rw [same_name_comm r.name, extensions_comm r.identified, ← anchor_strict_comm l r hm, cs_axes_match_for, cs_axes_match_for]
  simp only [id_run, id_pure, if_true]
  rw [cs_axes_comm r.coordinate_system'.axes']

private theorem geodetic_anchor_strict_comm (a b : Option (GeodeticReferenceFrame ℝ) × Option (DatumEnsemble ℝ))
    (hm : DatumsAgree a.1 b.1) : geodetic_anchor_equivalent a b .Strict = geodetic_anchor_equivalent b a .Strict := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  unfold geodetic_anchor_equivalent
  cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;>
    simp only [id_run, id_pure, id_bind, ne_eq, not_true, if_false, ensemble_comm] <;>
    exact frame_strict_comm _ _ (hm _ _ rfl rfl)

/-- The datum of a geodetic CRS, `none` for an ensemble. -/
noncomputable def datumOf : GeodeticCRS ℝ → Option (GeodeticReferenceFrame ℝ)
  | .Geographic c => c.datum'
  | .Geocentric c => c.datum'
  | .Spherical c => c.datum

/-- Nor does it for any pair of geodetic CRS (geographic, geocentric or spherical). -/
theorem geodetic_strict_comm (l r : GeodeticCRS ℝ) (hm : DatumsAgree (datumOf l) (datumOf r)) :
    geodetic_equivalent l r .Strict = geodetic_equivalent r l .Strict := by
  cases l <;> cases r <;> unfold geodetic_equivalent <;> simp only
  · exact geographic_strict_comm _ _ hm
  · rw [same_name_comm, extensions_comm, geodetic_anchor_strict_comm _ _ hm, cs_axes_match_for, cs_axes_match_for]
    simp only [id_run, id_pure, if_true]
    rw [cs_axes_comm]
  · rw [same_name_comm, extensions_comm, geodetic_anchor_strict_comm _ _ hm, cs_axes_match_for, cs_axes_match_for]
    simp only [id_run, id_pure, if_true]
    rw [cs_axes_comm]

/-- Two transformations compare the same way in either order (name, method code, parameters). -/
theorem transformation_comm (l r : Transformation ℝ) : transformation_equivalent l r = transformation_equivalent r l := by
  unfold transformation_equivalent
  have z := zip_all_comm (parameter_equivalent (α := ℝ)) parameter_equivalent_comm l.parameters'.toList r.parameters'.toList
  rw [← Array.all_toList, ← Array.all_toList, Array.toList_zip, Array.toList_zip, same_name_comm, z]
  simp only [eq_comm]

/-- A datum compared with itself is strictly equivalent (deformation model named in fewer than 400 000 characters). -/
theorem frame_strict_refl (f : GeodeticReferenceFrame ℝ) (hs : (f.deformation_model'.getD "").toList.length < 400000) : frame_equivalent_by f f .Strict = true := by
  have m : meridian_equivalent_criterion f.prime_meridian' f.prime_meridian' .Strict = true := by
    unfold meridian_equivalent_criterion object_name_equivalent
    simp only [names_strict, same_name_refl, if_true, Bool.true_and, decide_eq_true_eq, num_abs, num_sub, sub_self, abs_zero]
    show (0 : ℝ) ≤ 1.0e-12
    norm_num
  have e : ellipsoid_equivalent_by f.ellipsoid' f.ellipsoid' (same_name (α := ℝ)) = true := by
    unfold ellipsoid_equivalent_by
    cases f.ellipsoid'.semi_minor_axis <;> simp [same_name_refl]
  have d : models_equivalent (α := ℝ) (geodetic_motion f) (geodetic_motion f) = true := by
    unfold models_equivalent geodetic_motion
    cases f.frame_reference_epoch
    · rfl
    · exact equivalent_name_with_refl _ _ hs
  unfold frame_equivalent_by datum_name_equivalent
  simp only [d, names_strict, same_name_refl, Bool.true_or, epoch_equivalent_refl, if_true, e, m, Bool.and_self]

/-- Under `ExceptAxisOrder` the order of the two CRS can decide: give one a `+proj4` extension and the other swapped
axes; the answer is yes one way and no the other (as PROJ 9.9.1's retry on swapped axes does). -/
theorem except_axis_order_not_symmetric (g : GeographicCRS ℝ) (a b : Axis ℝ) (text : String)
    (haxes : g.coordinate_system'.axes' = #[a, b]) (hdir : a.direction' ≠ b.direction')
    (hext : g.identified.extension_proj4 = none) (hanchor : geographic_anchor g g .ExceptAxisOrder = true) :
    let l := { g with identified := { g.identified with extension_proj4 := some text } }
    let r := { g with coordinate_system := { g.coordinate_system with axes := #[b, a] } }
    l.is_equivalent_to_with r .ExceptAxisOrder = true ∧ r.is_equivalent_to_with l .ExceptAxisOrder = false := by
  intro l r
  have al : geographic_anchor l r .ExceptAxisOrder = true := hanchor
  have lax : ∀ x : Axis ℝ, ∀ y : Axis ℝ, x.direction' = y.direction' → x.unit' = y.unit' →
      ∀ x' y' : Axis ℝ, x'.direction' = y'.direction' → x'.unit' = y'.unit' →
      cs_axes_match_for #[x, x'] #[y, y'] .ExceptAxisOrder = true := by
    intro x y hd hu x' y' hd' hu'
    have p : ∀ v : ℝ, 0 ≤ 1.0e-10 * |v| := fun v => mul_nonneg (by norm_num) (abs_nonneg v)
    unfold cs_axes_match_for
    simp [hd, hu, hd', hu', p, num_ofScientific]
  have la : l.coordinate_system'.axes' = #[a, b] := haxes
  have ra : r.coordinate_system'.axes' = #[b, a] := rfl
  have le : l.identified.extension_proj4 = some text := rfl
  have re : r.identified.extension_proj4 = none := hext
  have c1 : extensions_compatible l.identified r.identified = false := by
    simp [extensions_compatible, le, re]
  have c2 : extensions_compatible r.identified l.identified = false := by
    simp [extensions_compatible, le, re]
  have rev : (#[b, a] : Array (Axis ℝ)).reverse = #[a, b] := by simp
  have two : Int.ofNat (#[b, a] : Array (Axis ℝ)).size = 2 := by rfl
  constructor
  · unfold Gen.iso19111.model.GeographicCRS.is_equivalent_to_with geographic_equivalent
    simp only [id_run, id_pure, id_bind, reduceCtorEq, false_and, if_false, c1, Bool.false_eq_true, ne_eq,
      not_true, re, Option.isSome_none, or_self, ra, la, al, rev, two, if_true, Bool.true_and]
    exact lax a a rfl rfl b b rfl rfl
  · unfold Gen.iso19111.model.GeographicCRS.is_equivalent_to_with geographic_equivalent
    simp only [id_run, id_pure, id_bind, reduceCtorEq, false_and, if_false, c2, Bool.false_eq_true, ne_eq,
      not_true, le, Option.isSome_some, or_true, if_true]

end ProjModel.Gen.iso19111.equiv.Same
