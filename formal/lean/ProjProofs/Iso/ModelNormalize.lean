import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.normalize.s04

/-! # `iso19111::normalize`: the axis order for display -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.normalize

open LotC Gen.iso19111.model

theorem setIdx_swap (a b : Axis ℝ) (l : List (Axis ℝ)) :
    Rs.setIdx (Rs.setIdx (a :: b :: l).toArray 0 (Rs.idx (a :: b :: l).toArray 1)) 1 (Rs.idx (a :: b :: l).toArray 0)
      = (b :: a :: l).toArray := rfl

/-- Reversing a geographic CRS exchanges the two first axes, drops the identifiers of its coordinate system, and nothing else
of that system changes. -/
theorem reversed_geographic_axes (g : GeographicCRS ℝ) (a b : Axis ℝ) (l : List (Axis ℝ))
    (h : g.coordinate_system.axes = (a :: b :: l).toArray) :
    (reversed_geographic g).coordinate_system.axes = (b :: a :: l).toArray ∧
      (reversed_geographic g).coordinate_system.identified.identifiers = #[] := by
  unfold reversed_geographic
  simp only [id_run, id_pure, h, setIdx_swap, and_self]

theorem reverse_cartesian_axes (cs : CartesianCS ℝ) (a b : Axis ℝ) (l : List (Axis ℝ)) (h : cs.axes = (a :: b :: l).toArray) :
    (reverse_cartesian cs).axes = (b :: a :: l).toArray ∧ (reverse_cartesian cs).identified.identifiers = #[] := by
  unfold reverse_cartesian
  simp only [id_run, id_pure, h, setIdx_swap, and_self]

/-- Reversing twice gives the axes of a geographic CRS back. -/
theorem reversed_geographic_twice (g : GeographicCRS ℝ) (a b : Axis ℝ) (l : List (Axis ℝ))
    (h : g.coordinate_system.axes = (a :: b :: l).toArray) :
    (reversed_geographic (reversed_geographic g)).coordinate_system.axes = g.coordinate_system.axes := by
  rw [(reversed_geographic_axes _ b a l (reversed_geographic_axes g a b l h).1).1, h]

theorem reverse_cartesian_twice (cs : CartesianCS ℝ) (a b : Axis ℝ) (l : List (Axis ℝ)) (h : cs.axes = (a :: b :: l).toArray) :
    (reverse_cartesian (reverse_cartesian cs)).axes = cs.axes := by
  rw [(reverse_cartesian_axes _ b a l (reverse_cartesian_axes cs a b l h).1).1, h]

/-- Once the two first axes are exchanged, they no longer ask to be: normalising the axis order twice is normalising it
once. -/
theorem switched_once (a b : Axis ℝ) (l : List (Axis ℝ)) (h : axes_are_switched (a :: b :: l).toArray = true) :
    axes_are_switched (b :: a :: l).toArray = false := by
  have ex : ∀ x p q : ℝ, |x - p| < 1.0e-10 → |x - q| < 1.0e-10 → |p - q| < 1 := by
    intro x p q h2 h3
    have e : (1.0e-10 : ℝ) ≤ 1 / 4 := by norm_num
    have := abs_sub_le p x q
    rw [abs_sub_comm p x] at this
    linarith
  unfold axes_are_switched at h ⊢
  simp only [id_run, id_pure, List.size_toArray, List.length_cons, le_add_iff_nonneg_left, zero_le, not_true, if_false,
    idx0, idx1, num_sub, num_abs, num_lt, num_ofScientific] at h ⊢
  generalize Axis.direction' a = da at h ⊢
  generalize Axis.direction' b = db at h ⊢
  generalize Axis.meridian' a = ma at h ⊢
  generalize Axis.meridian' b = mb at h ⊢
  split at h
  · rename_i e
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ e
    rfl
  · rename_i e
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ e
    cases ma <;> cases mb <;> simp_all
    intro k
    have := ex _ _ _ h.2 k
    norm_num at this
  · rename_i e
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ e
    cases ma <;> cases mb <;> simp_all
    rcases h with ⟨-, h2⟩ | ⟨-, h2⟩ <;> constructor <;> intro k <;>
      (try rw [← sub_neg_eq_add] at h2) <;> have := ex _ _ _ h2 k <;> norm_num at this
  · exact absurd h (by simp)

theorem stripSuffix_append (n s : String) : Rs.stripSuffix (n ++ s) (Rs.pStr s) = some n := by
  have len : (n ++ s).length = n.toList.length + s.toList.length := by
    rw [← String.length_toList, String.toList_append, List.length_append]
  have sl : s.length = s.toList.length := String.length_toList.symm
  have at_ : ∀ k, (Rs.pStr s ((n ++ s).toList.drop k) == some ((n ++ s).length - k)) = true ↔ k = n.toList.length ∨
      (n ++ s).length < k ∧ s.toList = [] := by
    intro k
    simp only [Rs.pStr, String.toList_append, beq_iff_eq]
    constructor
    · intro h
      split at h
      · rename_i p
        have e := Option.some.inj h
        rcases le_or_gt k (n ++ s).length with q | q
        · left; omega
        · right
          exact ⟨q, List.length_eq_zero_iff.mp (by omega)⟩
      · cases h
    · rintro (rfl | ⟨q, e⟩)
      · simp [len, sl]
      · have d : (n.toList ++ s.toList).drop k = [] := List.drop_eq_nil_of_le (by
          rw [List.length_append]; omega)
        rw [d, e]
        have : (n ++ s).length - k = 0 := by omega
        simp [this, sl, e]
        have : n.length = n.toList.length := String.length_toList.symm
        omega
  have found : (List.range ((n ++ s).length + 1)).find? (fun k => Rs.pStr s ((n ++ s).toList.drop k) == some ((n ++ s).length - k))
      = some n.toList.length := by
    rw [List.find?_range_eq_some]
    refine ⟨(at_ _).mpr (Or.inl rfl), List.mem_range.mpr (by omega), fun j hj => ?_⟩
    rw [Bool.not_eq_true', ← Bool.not_eq_true, at_]
    rintro (rfl | ⟨q, -⟩) <;> omega
  unfold Rs.stripSuffix
  rw [found]
  simp

/-- The name of a reversed object, reversed again, is the name it had, when that name carries neither suffix. -/
theorem reverse_identified_name_twice (i : Identified ℝ)
    (h1 : Rs.stripSuffix i.name (Rs.pStr (NORMALIZED_SUFFIX (α := ℝ))) = none)
    (h2 : Rs.stripSuffix i.name (Rs.pStr " (with axis order reversed)") = none) :
    (reverse_identified (reverse_identified i none) none).name = i.name := by
  have once : ∀ j : Identified ℝ, (reverse_identified j none).name =
      (match Rs.stripSuffix j.name (Rs.pStr (NORMALIZED_SUFFIX (α := ℝ))) with
        | some base => base
        | _ => (match Rs.stripSuffix j.name (Rs.pStr " (with axis order reversed)") with
          | some base => base
          | _ => j.name ++ NORMALIZED_SUFFIX (α := ℝ))) := by
    intro j
    unfold reverse_identified
    simp only [id_run, id_pure]
    split_ifs <;> rfl
  rw [once, once i, h1, h2]
  simp only [stripSuffix_append]

end ProjModel.Gen.iso19111.normalize
