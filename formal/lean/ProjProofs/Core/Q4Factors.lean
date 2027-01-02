import ProjProofs.LemmasC
import ProjModel.Gen.gie_api.s17
import ProjModel.Gen.engine.s04

/-! # `gie_api`: factors of a CRS, and the lists -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.Q4Factors

open Gen.gie_api LotC

section any
variable {α : Type} [Num α]

/-- The longitudes and latitudes factors are given for. -/
def Q4InRange (lon lat : α) : Prop := ¬ (Num.abs lat - Rs.fracPi2 > (FACTOR_EPS (α := α)) ∨ Num.abs lon > 10.0)

theorem q4_range (lon lat : α) (h : ¬ Q4InRange lon lat) : check_factor_range lon lat = .error .InvalidCoord := by
  unfold check_factor_range; rw [ite_eq_left (not_not.1 h)]; rfl

theorem q4_metres_range (op : Gen.engine.Operation α) (lon lat m : α) (f : Factors α) (h : op.factors_in_metres lon lat m = .ok f) : Q4InRange lon lat := by
  by_contra hc
  unfold Gen.engine.Operation.factors_in_metres at h; rw [q4_range _ _ hc] at h; cases h

theorem q4_factors_range (op : Gen.engine.Operation α) (lon lat : α) (f : Factors α) (h : op.factors lon lat = .ok f) : Q4InRange lon lat := by
  by_contra hc
  unfold Gen.engine.Operation.factors at h
  split at h
  · unfold unit_factors at h; rw [q4_range _ _ hc] at h; cases h
  · exact hc (q4_metres_range _ _ _ _ _ h)

theorem q4_of_mapError {ε ε' β : Type} {f : ε → ε'} {x : Except ε β} {a : β} (h : Except.mapError f x = .ok a) : x = .ok a := by
  cases x with
  | error _ => cases h
  | ok _ => cases h; rfl

/-- A CRS that has a map projection: projected, or a compound whose first part has one. -/
inductive Q4Mapped : Gen.iso19111.model.Crs α → Prop
  | projected (p) : Q4Mapped (.Projected p)
  | derived (p) : Q4Mapped (.DerivedProjected p)
  | compound (c first) : Rs.getO c.components' 0 = some first → Q4Mapped first → Q4Mapped (.Compound c)

theorem q4_crs_factors_deep (n : ℕ) : ∀ (crs : Gen.iso19111.model.Crs α) (lon lat : α) (f : Factors α),
    crs_factors_of.deep n crs lon lat = .ok f → Q4Mapped crs ∧ Q4InRange lon lat := by
  induction n with
  | zero => intro _ _ _ _ h; cases h
  | succ n ih =>
    intro crs lon lat f h
    change crs_factors_of.once (crs_factors_of.deep n) crs lon lat = .ok f at h
    unfold crs_factors_of.once at h
    cases crs with
    | Compound c =>
      obtain ⟨first, h1, h⟩ := bind_eq_ok h
      obtain ⟨k1, k2⟩ := ih _ _ _ _ h
      refine ⟨.compound c first ?_ k1, k2⟩
      revert h1
      cases Rs.getO c.components' 0 with
      | none => intro e; cases e
      | some x => intro e; cases e; rfl
    | Projected p =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨op, _, h⟩ := bind_eq_ok h
      exact ⟨.projected p, q4_factors_range op _ _ _ (q4_of_mapError h)⟩
    | DerivedProjected p =>
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      obtain ⟨op, _, h⟩ := bind_eq_ok h
      exact ⟨.derived p, q4_metres_range op _ _ _ _ (q4_of_mapError h)⟩
    | _ => cases h

/-- Factors are only given for a CRS with a map projection (projected, or a compound whose first part is), at a longitude under ten radians and a
latitude that is not over the pole; a geographic, vertical or other CRS is refused. -/
theorem q4_crs_factors_of (crs : Gen.iso19111.model.Crs α) (lon lat : α) (f : Factors α) (h : crs_factors_of crs lon lat = .ok f) :
    Q4Mapped crs ∧ Q4InRange lon lat := q4_crs_factors_deep (Rs.loopFuel + 1) crs lon lat f h

/-- The same from a text: it must first name a CRS. -/
theorem q4_crs_factors (text : String) (lon lat : α) (f : Factors α) (h : crs_factors text lon lat = .ok f) :
    ∃ db crs, Gen.iso19111.factory.DatabaseContext.create (α := α) = .ok db ∧ Gen.iso19111.json.create_from_user_input text db = .ok crs ∧
      Q4Mapped crs ∧ Q4InRange lon lat := by
  unfold crs_factors at h
  obtain ⟨db, h1, h⟩ := bind_eq_ok h
  obtain ⟨crs, h2, h⟩ := bind_eq_ok h
  exact ⟨db, crs, q4_of_mapError h1, q4_of_mapError h2, q4_crs_factors_of crs lon lat f h⟩

/-! ## The lists -/

/-- No name comes twice in the lists of the operations, of the ellipsoids and of the prime meridians, nor in the catalogue of the operations
written here: a name is one entry. -/
theorem q4_lists_nodup : (list_operations (α := α)).toList.Nodup ∧ (list_ellps (α := α)).toList.Nodup ∧
    ((list_prime_meridians (α := α)).toList.map Prod.fst).Nodup ∧ ((Gen.engine.catalogue (α := α)).toList.map fun b => b.name).Nodup := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold list_operations OPERATIONS; decide +kernel
  · unfold list_ellps Gen.ellipsoid.PJ_ELLPS; simp only [List.map_toArray, List.map_cons, List.map_nil]; decide +kernel
  · unfold list_prime_meridians Gen.iso19111.projstring.PRIME_MERIDIANS; simp only [List.map_cons, List.map_nil]; decide +kernel
  · unfold Gen.engine.catalogue Gen.engine.CATALOGUE; simp only [List.map_cons, List.map_nil]; decide +kernel

end any

/-- The prime meridians of the list are at less than half a turn, and Greenwich is the only one at 0. -/
theorem q4_prime_meridians : ∀ r ∈ (list_prime_meridians (α := ℝ)).toList, |r.2| < 180 ∧ (r.2 = 0 ↔ r.1 = "greenwich") := by
  unfold list_prime_meridians Gen.iso19111.projstring.PRIME_MERIDIANS
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, num_ofScientific, num_add, num_div, num_neg, num_sub]
  norm_num [abs_lt]

end ProjModel.Q4Factors
