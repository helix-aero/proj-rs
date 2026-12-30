import ProjProofs.LemmasA
import ProjModel.Gen.projections.misc.s02
import ProjModel.Gen.projections.more.s02
import ProjModel.Gen.projections.simple.s02
import ProjModel.Gen.projections.sphere2.s02
import ProjModel.Gen.projections.s2.s02

/-! # Projections that only go forward, and which family answers to which name -/

namespace ProjModel.Gen.projections

variable {α : Type} [Num α]

/-- The projections of `misc` that only go forward say so for every point, and never return a wrong one. -/
theorem m7_misc_no_inverse (x y : α) :
    misc.August.inverse ⟨⟩ x y = .error .NoInverse ∧ misc.Boggs.inverse ⟨⟩ x y = .error .NoInverse ∧
    misc.Denoy.inverse ⟨⟩ x y = .error .NoInverse ∧ misc.Larr.inverse ⟨⟩ x y = .error .NoInverse ∧
    misc.Lask.inverse ⟨⟩ x y = .error .NoInverse ∧ misc.Wag7.inverse ⟨⟩ x y = .error .NoInverse :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The same for `more`, whatever the parameters of the projection. -/
theorem m7_more_no_inverse (r : more.Rpoly α) (u : more.Urm5 α) (v : more.Vandg23) (w : more.Vandg4) (x y : α) :
    more.Rpoly.inverse r x y = .error .NoInverse ∧ more.Urm5.inverse u x y = .error .NoInverse ∧
    more.Vandg23.inverse v x y = .error .NoInverse ∧ more.Vandg4.inverse w x y = .error .NoInverse :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The same for `simple` and `sphere2`. -/
theorem m7_sphere_no_inverse (t : simple.Tcc) (b : sphere2.Bacon) (g : sphere2.Gins8) (x y : α) :
    simple.Tcc.inverse t x y = .error .NoInverse ∧ sphere2.Bacon.inverse b x y = .error .NoInverse ∧
    sphere2.Gins8.inverse g x y = .error .NoInverse := ⟨rfl, rfl, rfl⟩

theorem m7_misc_names (n : String) : (misc.extra_keys (α := α) n).isSome = true ↔
    n ∈ ["august", "boggs", "denoy", "larr", "lask", "nell", "putp2", "wag7"] := by
  unfold misc.extra_keys
  split <;> simp_all

theorem m7_more_names (n : String) : (more.extra_keys (α := α) n).isSome = true ↔
    n ∈ ["urm5", "rpoly", "vandg", "natearth", "natearth2", "poly", "vandg2", "vandg3", "vandg4", "nicol"] := by
  unfold more.extra_keys
  dsimp only [Id.run]
  split <;> simp_all [pure]

theorem m7_simple_names (n : String) : (simple.extra_keys (α := α) n).isSome = true ↔
    n ∈ ["fouc_s", "wag3", "wink1", "mill", "gall", "eck1", "eck2", "eck3", "eck4", "eck5", "putp1", "wag6", "kav7",
      "cc", "tcc", "tcea", "crast", "fahey", "comill", "wag2", "collg"] := by
  unfold simple.extra_keys
  dsimp only [Id.run]
  split <;> simp_all [pure]

theorem m7_sphere2_names (n : String) : (sphere2.extra_keys (α := α) n).isSome = true ↔
    n ∈ ["hammer", "wink2", "loxim", "gn_sinu", "urmfps", "kav5", "qua_aut", "fouc", "mbt_s", "moll", "wag4", "wag5",
      "tobmerc", "putp3", "putp3p", "putp4p", "weren", "putp5", "putp5p", "putp6", "putp6p", "sinu", "eck6", "mbtfps",
      "hatano", "mbt_fps", "nell_h", "mbtfpp", "mbtfpq", "bacon", "apian", "ortel", "times", "wag1", "gins8",
      "goode"] := by
  unfold sphere2.extra_keys
  dsimp only [Id.run]
  split <;> simp_all [pure]

theorem m7_s2_names (n : String) : (s2.extra_keys (α := α) n).isSome = true ↔ n = "s2" := by
  unfold s2.extra_keys
  split <;> simp_all

/-- No name is answered by two of the five families: the order in which they are asked does not matter. -/
theorem m7_families_apart (n : String) :
    ((misc.extra_keys (α := α) n).isSome = true → (more.extra_keys (α := α) n).isSome = false ∧
      (simple.extra_keys (α := α) n).isSome = false ∧ (sphere2.extra_keys (α := α) n).isSome = false ∧
      (s2.extra_keys (α := α) n).isSome = false) ∧
    ((more.extra_keys (α := α) n).isSome = true → (simple.extra_keys (α := α) n).isSome = false ∧
      (sphere2.extra_keys (α := α) n).isSome = false ∧ (s2.extra_keys (α := α) n).isSome = false) ∧
    ((simple.extra_keys (α := α) n).isSome = true → (sphere2.extra_keys (α := α) n).isSome = false ∧
      (s2.extra_keys (α := α) n).isSome = false) ∧
    ((sphere2.extra_keys (α := α) n).isSome = true → (s2.extra_keys (α := α) n).isSome = false) := by
  simp only [← Bool.not_eq_true, m7_misc_names, m7_more_names, m7_simple_names, m7_sphere2_names, m7_s2_names]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> fin_cases h <;> decide

/-- `s2` takes angles and gives a projected point, and its unit projection is on the frame of the step itself. -/
theorem m7_s2_step (s : s2.S2 α) :
    s2.S2.input_kind s = .Angular ∧ s2.S2.output_kind s = .Projected ∧
    ∃ u, s2.S2.unit_projection s = some u ∧ u.frame = s.frame ∧ u.forward.lam0 = s2.S2.lam0 s :=
  ⟨rfl, rfl, _, rfl, rfl, rfl⟩

end ProjModel.Gen.projections
