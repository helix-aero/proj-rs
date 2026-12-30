import ProjProofs.LemmasC
import ProjModel.Gen.crs.s18

/-! # `crs`: the keys, the numbers and the choice of the steps

The answers of the database are not in the model: a statement here holds for every answer. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.M6CrsSteps

open Gen.crs LotC

variable {α : Type} [Num α]

/-! ## Numbers and keys -/

/-- A length without a factor is refused, a scale without one is already a scale; with a factor both are multiplied. -/
theorem m6_to_metres_scale (v f : α) :
    to_metres v (some f) = .ok (v * f) ∧ (∃ e, to_metres v none = .error e) ∧
      (¬ Num.abs (f - (1.0 : α)) < (1.0e-12 : α) → to_scale v (some f) = .ok (v * f)) ∧
      (Num.abs (f - (1.0 : α)) < (1.0e-12 : α) → to_scale v (some f) = .ok v) ∧ (∀ c, ∃ r, to_scale v c = .ok r) := by
  refine ⟨rfl, ⟨_, rfl⟩, fun h => ?_, fun h => ?_, fun c => ?_⟩
  · unfold to_scale; simp only [Option.getD_some]; rw [ite_eq_right h]
  · unfold to_scale; simp only [Option.getD_some]; rw [ite_eq_left h]
  · unfold to_scale; dsimp only; split <;> exact ⟨_, rfl⟩

/-- The figure of the Earth in a step: the inverse flattening when it is positive, else the small axis, else a sphere. -/
theorem m6_ellipsoid_clause (e : Earth α) :
    (∀ rf, e.rf = some rf → rf > (0.0 : α) → ellipsoid_clause e = "+a=" ++ format_f64 e.a ++ " +rf=" ++ format_f64 rf) ∧
    ((e.rf = none ∨ ∃ rf, e.rf = some rf ∧ ¬ rf > (0.0 : α)) → ellipsoid_clause e = "+a=" ++ format_f64 e.a ++ " +b=" ++ format_f64 (e.b.getD e.a)) := by
  constructor
  · intro rf h h2
    unfold ellipsoid_clause
    rw [h, Option.filter_some, ite_eq_left (by simpa using h2)]
  · intro h
    have : e.rf.filter (fun rf => decide (rf > (0.0 : α))) = none := by
      rcases h with h | ⟨rf, h, h2⟩
      · rw [h]; rfl
      · rw [h, Option.filter_some, ite_eq_right (by simpa using h2)]
    unfold ellipsoid_clause
    rw [this]
    cases e.b <;> rfl

/-- The word of the parameters most used, for every method: the false origin, the scale and the second parallel always have
the same; the latitude of the origin, the first parallel, the longitude and the azimuth have another one for the methods
listed. -/
theorem m6_param_use (m : Int) :
    param_use (α := α) m 8806 = .Key "x_0" ∧ param_use (α := α) m 8807 = .Key "y_0" ∧ param_use (α := α) m 8802 = .Key "lon_0" ∧
      param_use (α := α) m 8805 = .Key "k_0" ∧ param_use (α := α) m 8824 = .Key "lat_2" ∧
      param_use (α := α) m 8801 = .Key (if m = 9827 then "lat_1" else "lat_0") ∧
      param_use (α := α) m 8823 = .Key (if m = 9834 ∨ m = 9835 ∨ m = 1028 ∨ m = 1029 ∨ m = 9805 then "lat_ts" else "lat_1") ∧
      param_use (α := α) m 8812 = .Key (if m = 9812 ∨ m = 9815 then "lonc" else "lon_0") ∧
      param_use (α := α) m 8813 = .Key (if m = 9813 then "azi" else "alpha") := by
  unfold param_use
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [id_run, id_pure] <;> split <;> simp_all

/-- Only one projection is computed on a sphere of the size of the Earth: the one of the web maps; its code is 1024. -/
theorem m6_method_spec_sphere (m : Int) (s : MethodSpec) (h : method_spec (α := α) m = some s) : s.sphere_radius = true ↔ m = 1024 := by
  unfold method_spec at h
  simp only [id_run, id_pure] at h
  split at h <;> first
    | (cases h; done)
    | (have h := Option.some.inj h; subst h; simp)

/-! ## The choice of the steps -/

theorem min_mem {β : Type} (f : β → β → Ordering) (l : Array β) (x : β) (h : Rs.minBy f l = some x) : x ∈ l := by
  unfold Rs.minBy at h
  rw [← Array.foldl_toList] at h
  have key : ∀ (l : List β) (m : Option β) (x : β), l.foldl (fun m x => match m with
      | none => some x
      | some y => if f y x == .gt then some x else some y) m = some x → x ∈ l ∨ m = some x := by
    intro l
    induction l with
    | nil => intro m x h; exact .inr h
    | cons a l ih =>
      intro m x h
      rcases ih _ x h with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · cases m with
        | none => cases h; exact .inl List.mem_cons_self
        | some y =>
          dsimp only at h
          split at h
          · cases h; exact .inl List.mem_cons_self
          · exact .inr h
  rcases key _ _ x h with h | h
  · simpa using h
  · cases h

/-- A pair of the short way is refused before the database is opened when one of the two is not an EPSG code. -/
theorem m6_epsg_pipeline (s t : String) (h : authority_code (α := α) (Rs.trim s) = none ∨ authority_code (α := α) (Rs.trim t) = none) :
    ∃ e, epsg_pipeline (α := α) s t = .error e := by
  unfold epsg_pipeline epsg_selection
  rcases h with h | h
  · simp only [h]; exact ⟨_, rfl⟩
  · simp only [h]
    cases authority_code (α := α) (Rs.trim s) <;> exact ⟨_, rfl⟩

end ProjModel.M6CrsSteps
