import ProjProofs.LemmasC
import ProjModel.Gen.projections.gridshift.s10

/-! # `gridshift` and `xyzgridshift`: which parameters and which grids are accepted -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel.Gen.projections.gridshift

open LotC

theorem n7_pre' {β σ ε : Type} (l : List β) (f : β → σ → Except ε (ForInStep σ)) (P : List β → σ → Prop)
    (hf : ∀ a ∈ l, ∀ pre s t, P pre s → f a s = .ok t → ∃ s', t = .yield s' ∧ P (pre ++ [a]) s') :
    ∀ pre s r, P pre s → forIn l s f = .ok r → P (pre ++ l) r := by
  induction l with
  | nil => intro pre s r h e; cases e; simpa using h
  | cons a l ih =>
    intro pre s r h e
    rw [List.forIn_cons] at e
    obtain ⟨t, e1, e2⟩ := bind_eq_ok e
    obtain ⟨s', rfl, h'⟩ := hf a (by simp) pre s t h e1
    have := ih (fun b hb => hf b (by simp [hb])) (pre ++ [a]) s' r h' e2
    simpa using this

/-- What `gridshift` keeps of its parameters: the types and the offsets are those that `classify` found, the interpolation is the one asked
or that of the grid, the height is left alone exactly when `no_z_transform` is there, and `coord_type` never changes the kind of
coordinates of a grid that was read: it is refused when it says another one. -/
theorem n7_generic (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (grids : String) (r : Generic ℝ) (h : generic params frame grids = .ok r) :
    ∃ sets m, load_all grids (open_generic (α := ℝ)) = .ok sets ∧ classify sets = .ok m ∧ r.sets = GridSets.new grids open_generic sets ∧
      r.model.main = m.main ∧ r.model.aux = m.aux ∧ r.model.mix = m.mix ∧ r.model.offset_x = m.offset_x ∧ r.model.offset_y = m.offset_y ∧
      ((Gen.engine.Params.text (α := ℝ) params "interpolation" = none ∧ r.model.interpolation = .FromGrid) ∨
        (Gen.engine.Params.text (α := ℝ) params "interpolation" = some "bilinear" ∧ r.model.interpolation = .Bilinear) ∨
        (Gen.engine.Params.text (α := ℝ) params "interpolation" = some "biquadratic" ∧ r.model.interpolation = .Biquadratic)) ∧
      r.model.height = (if Gen.engine.Params.flag (α := ℝ) params "no_z_transform" then .Skip else m.height) ∧
      ((Gen.engine.Params.text (α := ℝ) params "coord_type" = none ∧ r.model.space = m.space) ∨
        (Gen.engine.Params.text (α := ℝ) params "coord_type" = some "projected" ∧ r.model.space = .Projected ∧ (m.space = .Projected ∨ sets = #[])) ∨
        (Gen.engine.Params.text (α := ℝ) params "coord_type" = some "geographic" ∧ r.model.space = .Geographic ∧ m.space = .Geographic)) := by
  unfold generic at h
  obtain ⟨sets, h1, h⟩ := bind_eq_ok h
  simp only [except_throw] at h
  split at h
  case h_4 => cases h
  all_goals
    rename_i t
    obtain ⟨m, h2, h⟩ := bind_eq_ok h
    refine ⟨sets, m, h1, h2, ?_⟩
    simp only [t]
    rcases ct : Gen.engine.Params.text (α := ℝ) params "coord_type" with _ | k
    · simp only [ct] at h
      by_cases f : Gen.engine.Params.flag (α := ℝ) params "no_z_transform" = true <;> simp only [f] at h ⊢ <;> cases h <;> simp
    · simp only [ct] at h
      by_cases k1 : k = "projected"
      · subst k1
        by_cases f : Gen.engine.Params.flag (α := ℝ) params "no_z_transform" = true <;> simp only [f] at h ⊢ <;>
          by_cases c : m.space ≠ Domain.Projected ∧ ¬ sets.isEmpty = true <;> simp only [c, Bool.false_eq_true, if_true, if_false, ne_eq, not_false_eq_true, and_self] at h <;> cases h <;>
          (rw [not_and_or, not_not, not_not, Array.isEmpty_iff] at c; simpa using c)
      · by_cases k2 : k = "geographic"
        · subst k2
          by_cases f : Gen.engine.Params.flag (α := ℝ) params "no_z_transform" = true <;> simp only [f] at h ⊢ <;>
            cases e : m.space <;> simp only [e, reduceCtorEq, Bool.false_eq_true, if_true, if_false] at h <;> cases h <;> simp [e]
        · exfalso
          by_cases f : Gen.engine.Params.flag (α := ℝ) params "no_z_transform" = true <;> simp only [f] at h <;> simp [k1, k2] at h

/-- Every grid that `xyzgridshift` accepts can be read in metres: at least three bands, and the three bands of the translation say no unit
or the metre. The list is not empty, the grid is read at the point given unless `grid_ref` is `output_crs`, any other word is refused, and
the multiplier is the one asked, or one. -/
theorem n7_xyz_shift (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (grids : String) (r : XyzShift ℝ) (h : xyz_shift params frame grids = .ok r) :
    ∃ sets, load_all grids (open_generic (α := ℝ)) = .ok sets ∧ sets ≠ #[] ∧ r.sets = GridSets.new grids open_generic sets ∧
      (∀ set ∈ sets, set.null = false → ∀ node ∈ set.nodes, 3 ≤ node.spp ∧
        ∀ band, band = (translation_bands node).1 ∨ band = (translation_bands node).2.1 ∨ band = (translation_bands node).2.2 →
          Node.own_meta (α := ℝ) node (i32_band (α := ℝ) band) "UNITTYPE" = "" ∨ Node.own_meta (α := ℝ) node (i32_band (α := ℝ) band) "UNITTYPE" = "metre") ∧
      (((Gen.engine.Params.text (α := ℝ) params "grid_ref" = none ∨ Gen.engine.Params.text (α := ℝ) params "grid_ref" = some "input_crs") ∧ r.grid_ref_is_input = true) ∨
        (Gen.engine.Params.text (α := ℝ) params "grid_ref" = some "output_crs" ∧ r.grid_ref_is_input = false)) ∧
      ∃ v, Gen.engine.Params.number (α := ℝ) params "multiplier" = .ok v ∧ r.multiplier = v.getD 1 := by
  unfold xyz_shift at h
  obtain ⟨sets, h1, h⟩ := bind_eq_ok h
  simp only [except_throw] at h
  refine ⟨sets, h1, ?_⟩
  split at h
  · cases h
  rename_i ne
  refine ⟨by simpa using ne, ?_⟩
  have good : ∀ r', forIn sets.toList () (fun (set : GridSet ℝ) (_ : Unit) => (if set.null = true then .ok (.yield ()) else do
        let _ ← forIn set.nodes () (fun (node : Node ℝ) (_ : Unit) => (if node.spp < (3 : ℤ) then .error (Gen.engine.CreateError.IllegalValue "grids") else do
          let _ ← forIn #[(translation_bands (α := ℝ) node).1, (translation_bands (α := ℝ) node).2.1, (translation_bands (α := ℝ) node).2.2] () (fun (band : ℤ) (_ : Unit) =>
            (if ¬ (Node.own_meta (α := ℝ) node (i32_band (α := ℝ) band) "UNITTYPE").isEmpty = true ∧ Node.own_meta (α := ℝ) node (i32_band (α := ℝ) band) "UNITTYPE" ≠ "metre" then
              .error (Gen.engine.CreateError.IllegalValue "grids") else .ok (.yield ()) : Except Gen.engine.CreateError (ForInStep Unit)))
          .ok (.yield ()) : Except Gen.engine.CreateError (ForInStep Unit)))
        .ok (.yield ()) : Except Gen.engine.CreateError (ForInStep Unit))) = .ok r' →
      ∀ set ∈ sets, set.null = false → ∀ node ∈ set.nodes, 3 ≤ node.spp ∧
        ∀ band, band = (translation_bands node).1 ∨ band = (translation_bands node).2.1 ∨ band = (translation_bands node).2.2 →
          Node.own_meta (α := ℝ) node (i32_band (α := ℝ) band) "UNITTYPE" = "" ∨ Node.own_meta (α := ℝ) node (i32_band (α := ℝ) band) "UNITTYPE" = "metre" := by
    intro r' e
    have := n7_pre' sets.toList _ (fun pre _ => ∀ set ∈ pre, set.null = false → ∀ node ∈ set.nodes, 3 ≤ node.spp ∧
        ∀ band, band = (translation_bands node).1 ∨ band = (translation_bands node).2.1 ∨ band = (translation_bands node).2.2 →
          Node.own_meta (α := ℝ) node (i32_band (α := ℝ) band) "UNITTYPE" = "" ∨ Node.own_meta (α := ℝ) node (i32_band (α := ℝ) band) "UNITTYPE" = "metre") ?_ [] _ _ (by simp) e
    · simpa using this
    · intro set _ pre _ t hp ht
      try simp only at ht
      split_ifs at ht with nul
      · cases ht
        refine ⟨_, rfl, fun s hs => ?_⟩
        rcases List.mem_append.mp hs with hs | hs
        · exact hp s hs
        · rw [List.mem_singleton.mp hs, nul]; intro k; cases k
      · obtain ⟨_, e1, e2⟩ := bind_eq_ok ht
        cases e2
        refine ⟨_, rfl, fun s hs => ?_⟩
        rcases List.mem_append.mp hs with hs | hs
        · exact hp s hs
        rw [List.mem_singleton.mp hs]
        intro _
        rw [← Array.forIn_toList] at e1
        have := n7_pre' set.nodes.toList _ (fun pre _ => ∀ node ∈ pre, 3 ≤ node.spp ∧
          ∀ band, band = (translation_bands node).1 ∨ band = (translation_bands node).2.1 ∨ band = (translation_bands node).2.2 →
            Node.own_meta (α := ℝ) node (i32_band (α := ℝ) band) "UNITTYPE" = "" ∨ Node.own_meta (α := ℝ) node (i32_band (α := ℝ) band) "UNITTYPE" = "metre") ?_ [] _ _ (by simp) e1
        · simpa using this
        · intro node _ pre _ t hp ht
          try simp only at ht
          split_ifs at ht with few
          obtain ⟨_, f1, f2⟩ := bind_eq_ok ht
          cases f2
          refine ⟨_, rfl, fun s hs => ?_⟩
          rcases List.mem_append.mp hs with hs | hs
          · exact hp s hs
          rw [List.mem_singleton.mp hs]
          refine ⟨not_lt.mp few, ?_⟩
          rw [← Array.forIn_toList] at f1
          have := n7_pre' _ _ (fun pre _ => ∀ band ∈ pre, Node.own_meta (α := ℝ) node (i32_band (α := ℝ) band) "UNITTYPE" = "" ∨ Node.own_meta (α := ℝ) node (i32_band (α := ℝ) band) "UNITTYPE" = "metre") ?_ [] _ _ (by simp) f1
          · simpa using this
          · intro band _ pre _ t hp ht
            try simp only at ht
            split_ifs at ht with u
            cases ht
            refine ⟨_, rfl, fun s hs => ?_⟩
            rcases List.mem_append.mp hs with hs | hs
            · exact hp s hs
            rw [List.mem_singleton.mp hs]
            rw [not_and_or, not_not, not_not, String.isEmpty_iff] at u
            exact u
  have fin : ∀ b : Bool, (do
      let m ← Gen.engine.Params.number (α := ℝ) params "multiplier"
      if ¬ Num.isFinite (m.getD (1.0 : ℝ)) = true then .error (Gen.engine.CreateError.IllegalValue "multiplier") else do
      let _ ← forIn sets.toList () (fun (set : GridSet ℝ) (_ : Unit) => (if set.null = true then .ok (.yield ()) else do
        let _ ← forIn set.nodes () (fun (node : Node ℝ) (_ : Unit) => (if node.spp < (3 : ℤ) then .error (Gen.engine.CreateError.IllegalValue "grids") else do
          let _ ← forIn #[(translation_bands (α := ℝ) node).1, (translation_bands (α := ℝ) node).2.1, (translation_bands (α := ℝ) node).2.2] () (fun (band : ℤ) (_ : Unit) =>
            (if ¬ (Node.own_meta (α := ℝ) node (i32_band (α := ℝ) band) "UNITTYPE").isEmpty = true ∧ Node.own_meta (α := ℝ) node (i32_band (α := ℝ) band) "UNITTYPE" ≠ "metre" then
              .error (Gen.engine.CreateError.IllegalValue "grids") else .ok (.yield ()) : Except Gen.engine.CreateError (ForInStep Unit)))
          .ok (.yield ()) : Except Gen.engine.CreateError (ForInStep Unit)))
        .ok (.yield ()) : Except Gen.engine.CreateError (ForInStep Unit)))
      .ok ({ sets := GridSets.new grids open_generic sets, grid_ref_is_input := b, multiplier := m.getD (1.0 : ℝ), earth := frame.earth, a := Gen.ellipsoid.Ellipsoid.a' frame.earth, es := Gen.ellipsoid.Ellipsoid.es' frame.earth } : XyzShift ℝ)) = .ok r →
      r.sets = GridSets.new grids open_generic sets ∧ (∀ set ∈ sets, set.null = false → ∀ node ∈ set.nodes, 3 ≤ node.spp ∧
        ∀ band, band = (translation_bands node).1 ∨ band = (translation_bands node).2.1 ∨ band = (translation_bands node).2.2 →
          Node.own_meta (α := ℝ) node (i32_band (α := ℝ) band) "UNITTYPE" = "" ∨ Node.own_meta (α := ℝ) node (i32_band (α := ℝ) band) "UNITTYPE" = "metre") ∧
      r.grid_ref_is_input = b ∧ ∃ v, Gen.engine.Params.number (α := ℝ) params "multiplier" = .ok v ∧ r.multiplier = v.getD 1 := by
    intro b h
    obtain ⟨v, h3, h⟩ := bind_eq_ok h
    split_ifs at h
    obtain ⟨r', h4, h⟩ := bind_eq_ok h
    have g := good r' h4
    cases h
    exact ⟨rfl, g, rfl, v, h3, by norm_num⟩
  split at h
  · rename_i t
    obtain ⟨a, b, c, d⟩ := fin true (by rw [Array.forIn_toList]; exact h)
    exact ⟨a, b, Or.inl ⟨Or.inl t, c⟩, d⟩
  · rename_i t
    obtain ⟨a, b, c, d⟩ := fin true (by rw [Array.forIn_toList]; exact h)
    exact ⟨a, b, Or.inl ⟨Or.inr t, c⟩, d⟩
  · rename_i t
    obtain ⟨a, b, c, d⟩ := fin false (by rw [Array.forIn_toList]; exact h)
    exact ⟨a, b, Or.inr ⟨t, c⟩, d⟩
  · cases h

end ProjModel.Gen.projections.gridshift
