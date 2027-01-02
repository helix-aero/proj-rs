import ProjProofs.Iso.ModelAxisEquiv
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.geodetic_ops.s02
import ProjModel.Gen.iso19111.model.s04

/-! # "Equivalent" `+proj4` texts, projection methods and engineering systems -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.equiv.Same

open LotC Gen.iso19111.model Gen.iso19111.equiv Gen.iso19111.geodetic_ops

private theorem sorted_eq_iff (a b : List String) :
    a.mergeSort (fun x y => Rs.cmpS x y != .gt) = b.mergeSort (fun x y => Rs.cmpS x y != .gt) ↔ a.Perm b := by
  set le : String → String → Bool := fun x y => Rs.cmpS x y != .gt with h
  have e : ∀ x y : String, le x y = true ↔ x ≤ y := by
    intro x y
    simp only [h, Rs.cmpS, bne_iff_ne, ne_eq, compare_gt_iff_gt, gt_iff_lt, not_lt]
  have tr : ∀ x y z : String, le x y = true → le y z = true → le x z = true := by
    intro x y z p q
    rw [e] at *; exact le_trans p q
  have tot : ∀ x y : String, (le x y || le y x) = true := by
    intro x y
    rw [Bool.or_eq_true, e, e]; exact le_total x y
  constructor
  · intro q
    exact (List.mergeSort_perm a le).symm.trans (q ▸ List.mergeSort_perm b le)
  · intro p
    refine List.Perm.eq_of_pairwise (le := fun x y => le x y = true) (fun x y _ _ p q => ?_)
      (List.pairwise_mergeSort tr tot a) (List.pairwise_mergeSort tr tot b)
      ((List.mergeSort_perm a le).trans (p.trans (List.mergeSort_perm b le).symm))
    rw [e] at p q; exact le_antisymm p q

/-- Two `+proj4` texts are equivalent exactly when their words, leading `+` removed, are the same words with the same
multiplicities, in any order. -/
theorem proj_extensions_iff (l r : String) : proj_extensions_equivalent (α := ℝ) l r = true ↔
    ((Rs.words l).toList.map fun t => Rs.trimStartMatches t (Rs.pChar '+')).Perm
      ((Rs.words r).toList.map fun t => Rs.trimStartMatches t (Rs.pChar '+')) := by
  unfold proj_extensions_equivalent
  simp only [id_run, id_pure, decide_eq_true_eq, Rs.sortBy, Array.toList_map]
  exact Iff.trans ⟨fun h => by simpa only [List.toList_toArray] using congrArg Array.toList h, fun h => congrArg _ h⟩
    (sorted_eq_iff _ _)

/-- The parameter test of such a pair does not depend on the order. -/
theorem spherical_pair_comm (l r : Conversion ℝ) : spherical_pair_parameters_match l r = spherical_pair_parameters_match r l := by
  unfold spherical_pair_parameters_match
  exact Bool.and_comm _ _

/-- When it accepts, each parameter of one side has, on the other, a parameter of the same code with the same value and unit
name, or else is zero. -/
theorem spherical_pair_covered (l r : Conversion ℝ) (h : spherical_pair_parameters_match l r = true) (p : Parameter ℝ)
    (hp : p ∈ l.parameters') :
    (∃ q ∈ r.parameters', q.code' = p.code' ∧ parameter_value_equivalent p q = true) ∨
      ∃ m, p.value' = .Measure m ∧ m.value = 0 := by
  unfold spherical_pair_parameters_match at h
  simp only [Bool.and_eq_true] at h
  have k := h.1
  rw [← Array.all_toList, List.all_eq_true] at k
  have k := k p (Array.mem_toList_iff.mpr hp)
  cases f : r.parameters'.find? (fun c => decide (c.code' = p.code')) with
  | some q =>
    rw [f] at k
    have c := Array.find?_some f
    exact Or.inl ⟨q, Array.mem_of_find?_eq_some f, of_decide_eq_true c, k⟩
  | none =>
    rw [f] at k
    refine Or.inr ?_
    cases v : p.value' <;> simp only [v, Bool.false_eq_true] at k
    case Measure m =>
      split_ifs at k with z
      refine ⟨m, rfl, ?_⟩
      have z0 : (0.0 : ℝ) = 0 := by norm_num
      rw [z0] at z
      exact z

/-- `X`/`Y` against easting/northing is recognised in either order. -/
theorem cartesian_xy_comm (l r : CoordinateSystem ℝ) : cartesian_xy_versus_en l r = cartesian_xy_versus_en r l := by
  unfold cartesian_xy_versus_en
  cases l <;> cases r <;> simp only [id_run, id_pure, id_bind]
  rename_i a b
  by_cases s : Int.ofNat a.axes'.size ≠ 2 ∨ Int.ofNat b.axes'.size ≠ 2
  · rw [if_pos s, if_pos (Or.symm s)]
  · rw [if_neg s, if_neg (fun h => s (Or.symm h))]
    simp only [and_comm, Bool.or_comm]

/-- Its names are read by position: `X, Y` matches `Easting, Northing`, never `Northing, Easting`. -/
theorem cartesian_xy_names (l r : CoordinateSystem ℝ) (h : cartesian_xy_versus_en l r = true) :
    ∃ a b, l = .Cartesian a ∧ r = .Cartesian b ∧ a.axes'.size = 2 ∧ b.axes'.size = 2 ∧
      (((Rs.idx a.axes' 0).name' = "X" ∧ (Rs.idx a.axes' 1).name' = "Y" ∧ (Rs.idx b.axes' 0).name' = "Easting" ∧
          (Rs.idx b.axes' 1).name' = "Northing") ∨
        ((Rs.idx b.axes' 0).name' = "X" ∧ (Rs.idx b.axes' 1).name' = "Y" ∧ (Rs.idx a.axes' 0).name' = "Easting" ∧
          (Rs.idx a.axes' 1).name' = "Northing")) := by
  unfold cartesian_xy_versus_en at h
  cases l <;> cases r <;> simp only [id_run, id_pure, id_bind, Bool.false_eq_true] at h
  rename_i a b
  split_ifs at h with s u
  refine ⟨a, b, rfl, rfl, ?_⟩
  rw [not_or, not_ne_iff, not_ne_iff] at s
  refine ⟨Int.ofNat.inj s.1, Int.ofNat.inj s.2, ?_⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨x, y⟩, z⟩, w⟩ | ⟨⟨⟨x, y⟩, z⟩, w⟩
  · exact Or.inl ⟨x, z, y, w⟩
  · exact Or.inr ⟨x, z, y, w⟩

end ProjModel.Gen.iso19111.equiv.Same
