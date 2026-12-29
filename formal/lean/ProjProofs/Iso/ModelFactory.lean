import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.model.s10

/-! # `iso19111::model` factories: exactly what they refuse -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.model

open LotC

/-- A Cartesian system is accepted exactly with 2 or 3 axes that all have the unit name of the first, and it keeps them. -/
theorem cartesian_create_ok (axes : Array (Axis ℝ)) :
    (∃ cs, CartesianCS.create axes = .ok cs ∧ cs.axes = axes) ↔
      (axes.size = 2 ∨ axes.size = 3) ∧ ∀ a ∈ axes, a.unit.name = (Rs.idx axes 0).unit.name := by
  have e2 : Int.ofNat axes.size = 2 ↔ axes.size = 2 := by simp only [Int.ofNat_eq_natCast]; omega
  have e3 : Int.ofNat axes.size = 3 ↔ axes.size = 3 := by simp only [Int.ofNat_eq_natCast]; omega
  unfold CartesianCS.create CartesianCS.create_allowing_mixed_units
  simp only [e2, e3, ne_eq]
  by_cases h : axes.size = 2 ∨ axes.size = 3
  · have n : ¬ (¬ axes.size = 2 ∧ ¬ axes.size = 3) := by omega
    simp only [h, if_true, n, if_false]
    by_cases u : (axes.any fun a => decide (¬ a.unit.name' = (Rs.idx axes 0).unit.name')) = true
    · simp only [u, if_true]
      refine iff_of_false (fun ⟨cs, c, _⟩ => by simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at c) (fun k => ?_)
      obtain ⟨i, hi, p⟩ := Array.any_eq_true.mp u
      exact (of_decide_eq_true p) (k.2 _ (Array.getElem_mem hi))
    · simp only [u, Bool.false_eq_true, if_false]
      refine iff_of_true ⟨_, rfl, rfl⟩ ⟨trivial, fun a ha => ?_⟩
      by_contra c
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp ha
      exact u (Array.any_eq_true.mpr ⟨i, hi, decide_eq_true c⟩)
  · have n : ¬ axes.size = 2 ∧ ¬ axes.size = 3 := by omega
    refine iff_of_false (fun ⟨cs, c, _⟩ => ?_) (fun k => h k.1)
    rw [if_neg h, if_pos n] at c
    simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at c

/-- An accepted datum ensemble has at least two members, all of one datum type, and keeps its members and accuracy. -/
theorem ensemble_create_ok (name : String) (members : Array (Datum ℝ)) (acc : ℝ) (d : DatumEnsemble ℝ)
    (h : DatumEnsemble.create name members acc = .ok d) :
    2 ≤ members.size ∧ (∀ m ∈ members, m.ctorIdx = (Rs.idx members 0).ctorIdx) ∧ d.members = members ∧ d.accuracy = acc := by
  unfold DatumEnsemble.create at h
  by_cases a : Int.ofNat members.size < 2
  · have a' : members.size ≤ 1 := by simp only [Int.ofNat_eq_natCast] at a; omega
    simp [a', throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  have two : 2 ≤ members.size := by simp only [Int.ofNat_eq_natCast] at a; omega
  by_cases b : (members.any fun m => decide (Int.ofNat m.ctorIdx ≠ Int.ofNat (Rs.idx members 0).ctorIdx)) = true
  · simp only [a, b, if_false, if_true, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at h
    cases h
  have same : ∀ m ∈ members, m.ctorIdx = (Rs.idx members 0).ctorIdx := by
    intro m hm
    by_contra c
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hm
    exact b (Array.any_eq_true.mpr ⟨i, hi, decide_eq_true (fun e => c (Int.ofNat.inj e))⟩)
  refine ⟨two, same, ?_⟩
  simp only [a, b, Bool.false_eq_true, if_false] at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · split at h
    · cases h
    · cases h; exact ⟨rfl, rfl⟩
  · cases h; exact ⟨rfl, rfl⟩

/-- A geodetic CRS takes a datum or an ensemble: neither, or both, is refused. -/
theorem geodetic_create_needs_one (name : String) (datum : Option (GeodeticReferenceFrame ℝ)) (ens : Option (DatumEnsemble ℝ))
    (cs : CoordinateSystem ℝ) (h : datum.isSome = ens.isSome) : ∃ msg, GeodeticCRS.create name datum ens cs = .error (.Invalid msg) := by
  unfold GeodeticCRS.create
  cases datum <;> cases ens <;> simp_all [throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- A compound CRS is refused with fewer than two components, and with two horizontal ones. -/
theorem compound_create_refuses (name : String) (cs : Array (Crs ℝ))
    (h : cs.size < 2 ∨ 1 < (cs.filter fun c => Crs.is_horizontal c).size) : ∃ msg, CompoundCRS.create name cs = .error (.Invalid msg) := by
  unfold CompoundCRS.create
  by_cases a : Int.ofNat cs.size < 2
  · have a' : cs.size ≤ 1 := by simp only [Int.ofNat_eq_natCast] at a; omega
    simp [a', throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  have b : 1 < Int.ofNat (cs.filter fun c => Crs.is_horizontal c).size := by
    simp only [Int.ofNat_eq_natCast] at a ⊢; omega
  simp only [a, b, if_false, if_true, gt_iff_lt, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure]
  exact ⟨_, rfl⟩

end ProjModel.Gen.iso19111.model
