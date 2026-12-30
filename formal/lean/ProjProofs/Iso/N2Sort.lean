import ProjProofs.LemmasC
import ProjProofs.Iso.RcSortLoop
import ProjModel.Gen.crs.s15
import ProjModel.Gen.iso19111.select.s04
import ProjModel.Gen.iso19111.projfam.s01

/-! # `iso19111::select`: the candidates sorted, what is said of each, and the area named by a user -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.iso19111.select

open LotC ProjModel.Gen.iso19111.model ProjModel.Gen.iso19111.factory

/-- **`sort_candidates`**, on less than a million operations whose names are each of one side of the pairs of `ntf_preference`: the same
operations come back, each as many times. The sort never loses one, repeats one or makes one up. -/
theorem n2_sort_candidates (r : Unit → Gen.crs.ignf_definition.Cycle ℝ) (l : Array (CoordinateOperation ℝ)) (db : DatabaseContext ℝ)
    (s t : Crs ℝ) (g : GridAvailabilityUse) (n : AlternativeGridNames) (x : SortExtents ℝ) (small : l.size < 1000000)
    (names : ∀ o ∈ l, OneOfPair ((r ()).part2.iso19111_select_characteristics o db s t g n x).name) :
    (sort_candidates.once r l db s t g n x).toList.Perm l.toList := by
  unfold sort_candidates.once
  have p := (sort_keeps_all (l.map fun o => (o, (r ()).part2.iso19111_select_characteristics o db s t g n x)) (by simpa using small) (by
    intro q hq
    obtain ⟨o, ho, rfl⟩ := Array.mem_map.mp (Array.mem_toList_iff.mp hq)
    exact names o ho)).1
  have q := p.map Prod.fst
  simpa [Function.comp_def] using q

variable {α : Type} [Num α]

/-- **What is said of an operation**: it can be exported exactly when its PROJ pipeline can be written, and has no step counted when not;
when the grids at hand count, an operation whose grids are all there has grids that are all known. -/
theorem n2_characteristics (r : Unit → Gen.crs.ignf_definition.Cycle α) (o : CoordinateOperation α) (db : DatabaseContext α)
    (s t : Crs α) (g : GridAvailabilityUse) (n : AlternativeGridNames) (x : SortExtents α) :
    let c := characteristics.once r o db s t g n x
    (c.exportable = true ↔ ∃ text, (r ()).part2.iso19111_select_export' o s t db = .ok text) ∧
    (c.exportable = false → c.proj_step_count = 0 ∧ c.xyz_gridshift = false) ∧
    (g ≠ .UseForSorting → c.grids_available = true) ∧
    (g = .UseForSorting → c.grids_available = true → c.grids_known = true) := by
  intro c
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [c, characteristics.once]
    cases (r ()).part2.iso19111_select_export' o s t db with
    | ok v => simp
    | error v => simp
  · simp only [c, characteristics.once]
    cases (r ()).part2.iso19111_select_export' o s t db with
    | ok v => simp
    | error v => simp
  · intro h
    simp [c, characteristics.once, h]
  · intro h
    simp only [c, characteristics.once, h, ne_eq, not_true, decide_false, Bool.false_or, Array.all_eq_true, Bool.or_eq_true]
    exact fun k i hi => Or.inr (k i hi)

/-- **The area named by a user** is the extent of the only area of the registry with this name, or else of the only one that looks like it;
several areas that fit give nothing. -/
theorem n2_area_of_interest_from_name (name : String) (e : ObjectDomain α) (h : area_of_interest_from_name name = some e) :
    ∃ db a k, DatabaseContext.create (α := α) = .ok db ∧
      (AuthorityFactory.create db a).create_extent k = .ok e ∧
      (AuthorityFactory.list_area_of_use_from_name (AuthorityFactory.create (α := α) db "") name .Exact = .ok #[(a, k)] ∨
        (∃ l, AuthorityFactory.list_area_of_use_from_name (AuthorityFactory.create (α := α) db "") name .Exact = .ok l ∧ l.size ≠ 1) ∧
          AuthorityFactory.list_area_of_use_from_name (AuthorityFactory.create (α := α) db "") name .Approximate = .ok #[(a, k)]) := by
  have ok : ∀ {ε β : Type} {y : Except ε β} {v : β}, y.toOption = some v → y = .ok v := by
    intro ε β y v h
    cases y with
    | error _ => cases h
    | ok _ => cases h; rfl
  unfold area_of_interest_from_name at h
  obtain ⟨db, hdb, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.mp h
  have last : ∀ m : Array (String × String), (if m.size = 1 then
      (AuthorityFactory.create_extent (AuthorityFactory.create (α := α) db (Rs.idx m 0).1) (Rs.idx m 0).2).toOption else none) = some e →
      ∃ a k, m = #[(a, k)] ∧ (AuthorityFactory.create db a).create_extent k = .ok e := by
    intro m h
    split at h
    · rename_i hm
      obtain ⟨x, rfl⟩ := Array.size_eq_one_iff.mp hm
      exact ⟨x.1, x.2, rfl, ok h⟩
    · cases h
  by_cases q : (Int.ofNat l.size) ≠ (1 : ℤ)
  · replace h := (ite_eq_left q).symm.trans h
    obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a, k, rfl, w⟩ := last m h
    exact ⟨db, a, k, ok hdb, w, Or.inr ⟨⟨l, ok hl, fun e => q (by rw [e]; rfl)⟩, ok hm⟩⟩
  · replace h := (ite_eq_right q).symm.trans h
    obtain ⟨a, k, rfl, w⟩ := last l h
    exact ⟨db, a, k, ok hdb, w, Or.inl (ok hl)⟩

end ProjModel.Gen.iso19111.select

namespace ProjModel.Gen.iso19111.projfam

open LotC

/-- **`peirce_q`** is written only for the pole and an unscaled map: accepted if and only if the latitude is within 1e-10 of one of the
poles and the scale within 1e-10 of 1. -/
theorem n2_check_peirce (lat k : ℝ) :
    check_peirce_q_export lat k = .ok () ↔ |(|lat| - Real.pi / 2)| ≤ 1e-10 ∧ |k - 1| ≤ 1e-10 := by
  have a : (Num.abs (Num.abs lat - Rs.fracPi2) > (1.0e-10 : ℝ)) ↔ ¬ |(|lat| - Real.pi / 2)| ≤ 1e-10 := by
    rw [not_le]
    simp only [num_abs, fracPi2_real]
    norm_num
  have b : (Num.abs (k - (1.0 : ℝ)) > (1.0e-10 : ℝ)) ↔ ¬ |k - 1| ≤ 1e-10 := by
    rw [not_le]
    simp only [num_abs]
    norm_num
  unfold check_peirce_q_export
  by_cases h : |(|lat| - Real.pi / 2)| ≤ 1e-10
  · have h' := fun x => a.mp x h
    by_cases h2 : |k - 1| ≤ 1e-10
    · have h2' := fun x => b.mp x h2
      refine ⟨fun _ => ⟨h, h2⟩, fun _ => ?_⟩
      exact (ite_eq_right h').trans (ite_eq_right h2')
    · refine ⟨fun e => ?_, fun e => absurd e.2 h2⟩
      cases ((ite_eq_right h').trans (ite_eq_left (b.mpr h2))).symm.trans e
  · refine ⟨fun e => ?_, fun e => absurd e.1 h⟩
    cases (ite_eq_left (a.mpr h)).symm.trans e

end ProjModel.Gen.iso19111.projfam
