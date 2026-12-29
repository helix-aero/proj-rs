import ProjProofs.Iso.PipeHelmert
import ProjProofs.Core.PipeTextInvert
import ProjProofs.Iso.ProjTextMeridian
import ProjModel.Gen.iso19111.transform_export.s05

/-! # `iso19111::transform_export`: the longitude rotation shifts longitudes by parameter 8602 -/

set_option linter.unusedSimpArgs false

namespace ProjProofs.ExportLongitude
open ProjModel ProjModel.Gen.iso19111.pipeline ProjModel.Gen.iso19111.transform_export ProjModel.Gen.iso19111.model
open ProjModel.Gen.iso19111.projstring ProjProofs.PipeHelmert ProjProofs.PipeInv LotC

/-- The offset in degrees the exporter computes, taken back to radians, is the SI value of the parameter. -/
theorem offset_radians (op : Transformation ℝ) :
    Rs.toRadians (numeric (α := ℝ) op 8602 (UnitOfMeasure.conversion_to_si (α := ℝ) (UnitOfMeasure.degree (α := ℝ)))) =
      si_value (α := ℝ) op 8602 := by
  have h1 : (180.0 : ℝ) = 180 := by norm_num
  have hp : (Num.pi : ℝ) = Real.pi := rfl
  unfold numeric UnitOfMeasure.conversion_to_si UnitOfMeasure.degree
  simp only [Rs.toRadians, hp, h1, num_div, num_mul]
  have := Real.pi_ne_zero
  norm_num

/-- A `longlat` step whose `+pm=` adds `δ` radians to longitudes, within `1e-10`: run forward PROJ subtracts the
meridian, run inverted it adds it. -/
def Shifts (s : Step) (e : List (String × String)) (δ : ℝ) : Prop :=
  s.name = "longlat" ∧ ∃ pm : List Param, s.params.toList = (e.map fun kv => ⟨kv.1, kv.2⟩) ++ pm ∧
    ((δ = 0 ∧ pm = [] ∧ s.inverted = true) ∨
     (∃ name degrees, pm = [⟨"pm", name⟩] ∧ (name, degrees) ∈ (PRIME_MERIDIANS (α := ℝ)).toList ∧
       |(if s.inverted then 1 else -1) * (degrees * (Real.pi / 180)) - δ| < 1e-10) ∨
     (pm = [⟨"pm", proj_number (α := ℝ) (δ * (180 / Real.pi))⟩] ∧ s.inverted = true))

theorem ellipsoid_built (e : Ellipsoid ℝ) (f : PipelineFormatter) (name : String) (ps : List (String × String)) :
    ellipsoid_steps (α := ℝ) (some e) (built f name ps) =
      built f name (ps ++ (ellipsoid_params (α := ℝ) e).toList) := by
  unfold ellipsoid_steps
  simp only [Id.run]
  rw [← Array.forIn_toList]
  generalize (ellipsoid_params (α := ℝ) e).toList = l
  have : ∀ (l : List (String × String)) (ps : List (String × String)),
      (forIn (m := Id) l (built f name ps) fun x r =>
        pure (ForInStep.yield (PipelineFormatter.add_param (α := ℝ) r x.1 x.2))) = built f name (ps ++ l) := by
    intro l
    induction l with
    | nil => intro ps; rw [List.append_nil]; rfl
    | cons a l ih =>
      intro ps
      rw [List.forIn_cons, param_built]
      refine (ih (ps ++ [(a.1, a.2)])).trans ?_
      rw [List.append_assoc]; rfl
  exact this l ps

theorem invert_one (f : PipelineFormatter) (name : String) (ps : List (String × String)) (g : PipelineFormatter)
    (h : g = built (PipelineFormatter.start_inversion (α := ℝ) f) name ps) :
    PipelineFormatter.stop_inversion (α := ℝ) g =
      { f with steps := f.steps.push (PipeInv.flip ⟨name, false, (ps.map fun kv => (⟨kv.1, kv.2⟩ : Param)).toArray⟩) } := by
  subst h
  rw [stop_inversion_eq _ f.steps #[⟨name, false, (ps.map fun kv => (⟨kv.1, kv.2⟩ : Param)).toArray⟩] f.inversions
    (by unfold built; rw [Array.push_eq_append]; rfl) rfl]
  have r : ∀ x : Step, (#[x].map PipeInv.flip).reverse = #[PipeInv.flip x] := fun x => by
    apply Array.toList_inj.mp; simp
  rw [Array.push_eq_append, r]
  rfl

theorem swap_plain (ps : List Param) (h : ∀ p ∈ ps, p.key ≠ "omit_fwd" ∧ p.key ≠ "omit_inv") :
    ps.map swapParam = ps := by
  conv => rhs; rw [← List.map_id ps]
  apply List.map_congr_left
  intro p hp
  have := h p hp
  simp [swapParam, Param.is, this.1, this.2]

/-- What the exporter writes between the two unit blocks of a longitude rotation of `δ` radians. -/
theorem rotation_step (e : Ellipsoid ℝ) (g : PipelineFormatter) (δ degrees : ℝ) (hd : Rs.toRadians degrees = δ)
    (hk : ∀ kv ∈ (ellipsoid_params (α := ℝ) e).toList, kv.1 ≠ "omit_fwd" ∧ kv.1 ≠ "omit_inv") :
    ∃ s : Step, Shifts s (ellipsoid_params (α := ℝ) e).toList δ ∧
      (match (if (decide (¬ Num.eq degrees (0.0 : ℝ))) then
            some (well_known_pm_name (α := ℝ) (Rs.toRadians (-degrees))) else none).join with
        | some name => PipelineFormatter.add_param (α := ℝ)
            (ellipsoid_steps (α := ℝ) (some e) (PipelineFormatter.add_step (α := ℝ) g "longlat")) "pm" name
        | _ => PipelineFormatter.stop_inversion (α := ℝ)
            (match prime_meridian_radians_params (α := ℝ) (Rs.toRadians degrees) with
             | some (key, value) => PipelineFormatter.add_param (α := ℝ)
                (ellipsoid_steps (α := ℝ) (some e) (PipelineFormatter.add_step (α := ℝ)
                  (PipelineFormatter.start_inversion (α := ℝ) g) "longlat")) key value
             | _ => ellipsoid_steps (α := ℝ) (some e) (PipelineFormatter.add_step (α := ℝ)
                  (PipelineFormatter.start_inversion (α := ℝ) g) "longlat"))) =
      { g with steps := g.steps.push s } := by
  have z0 : (0.0 : ℝ) = 0 := zero_lit
  have hpi := Real.pi_ne_zero
  have rad : ∀ x : ℝ, Rs.toRadians x = x * (Real.pi / 180) := by
    intro x
    have h1 : (180.0 : ℝ) = 180 := by norm_num
    have hp : (Num.pi : ℝ) = Real.pi := rfl
    simp only [Rs.toRadians, hp, h1, num_div, num_mul]
    try ring
  have zero : degrees = 0 ↔ δ = 0 := by
    rw [← hd, rad]
    exact ⟨fun h => by rw [h, zero_mul], fun h => (mul_eq_zero.mp h).resolve_right (by positivity)⟩
  have neg : Rs.toRadians (-degrees) = -δ := by rw [← hd, rad, rad]; ring
  set E := (ellipsoid_params (α := ℝ) e).toList with hE
  have plain : ∀ extra : List (String × String), (∀ kv ∈ extra, kv.1 ≠ "omit_fwd" ∧ kv.1 ≠ "omit_inv") →
      PipeInv.flip ⟨"longlat", false, ((E ++ extra).map fun kv => (⟨kv.1, kv.2⟩ : Param)).toArray⟩ =
        ⟨"longlat", true, ((E ++ extra).map fun kv => (⟨kv.1, kv.2⟩ : Param)).toArray⟩ := by
    intro extra hx
    unfold PipeInv.flip
    have : ((E ++ extra).map fun kv => (⟨kv.1, kv.2⟩ : Param)).map swapParam =
        (E ++ extra).map fun kv => (⟨kv.1, kv.2⟩ : Param) := by
      apply swap_plain
      intro p hp
      obtain ⟨kv, hkv, rfl⟩ := List.mem_map.mp hp
      rcases List.mem_append.mp hkv with h | h
      exacts [hk kv h, hx kv h]
    simp only [List.map_toArray, this, Bool.not_false]
  rw [add_step_built, add_step_built, ellipsoid_built, ellipsoid_built, List.nil_append, ← hE, neg, hd]
  have inverted : ∀ extra : List (String × String), (∀ kv ∈ extra, kv.1 ≠ "omit_fwd" ∧ kv.1 ≠ "omit_inv") →
      PipelineFormatter.stop_inversion (α := ℝ)
        (built (PipelineFormatter.start_inversion (α := ℝ) g) "longlat" (E ++ extra)) =
      { g with steps := g.steps.push ⟨"longlat", true,
          ((E ++ extra).map fun kv => (⟨kv.1, kv.2⟩ : Param)).toArray⟩ } := by
    intro extra hx
    rw [invert_one g "longlat" (E ++ extra) _ rfl, plain extra hx]
  have fallback : ∃ s : Step, Shifts s E δ ∧
      PipelineFormatter.stop_inversion (α := ℝ)
        (match prime_meridian_radians_params (α := ℝ) δ with
         | some (key, value) => PipelineFormatter.add_param (α := ℝ)
            (built (PipelineFormatter.start_inversion (α := ℝ) g) "longlat" E) key value
         | _ => built (PipelineFormatter.start_inversion (α := ℝ) g) "longlat" E) =
      { g with steps := g.steps.push s } := by
    rcases ProjProofs.ProjTextG6.pm_written δ with ⟨h0, hn⟩ | ⟨_, name, d, hn, hm, hr⟩ | ⟨_, _, hn⟩
    · rw [hn]
      refine ⟨⟨"longlat", true, (E.map fun kv => (⟨kv.1, kv.2⟩ : Param)).toArray⟩,
        ⟨rfl, [], by simp, Or.inl ⟨h0, rfl, rfl⟩⟩, ?_⟩
      have := inverted [] (by simp)
      rwa [List.append_nil] at this
    · rw [hn]
      refine ⟨⟨"longlat", true, ((E ++ [("pm", name)]).map fun kv => (⟨kv.1, kv.2⟩ : Param)).toArray⟩,
        ⟨rfl, [⟨"pm", name⟩], by simp, Or.inr (Or.inl ⟨name, d, rfl, hm, ?_⟩)⟩, ?_⟩
      · rw [abs_sub_comm] at hr; simpa using hr
      · simp only [param_built]
        exact inverted _ (by simp)
    · rw [hn]
      refine ⟨⟨"longlat", true, ((E ++ [("pm", proj_number (α := ℝ) (δ * (180 / Real.pi)))]).map
          fun kv => (⟨kv.1, kv.2⟩ : Param)).toArray⟩,
        ⟨rfl, [⟨"pm", _⟩], by simp, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩, ?_⟩
      simp only [param_built]
      exact inverted _ (by simp)
  simp only [num_eq, z0, decide_eq_true_eq]
  by_cases h0 : degrees = 0
  · simp only [h0, not_true_eq_false, ↓reduceIte, Option.join_none]
    exact fallback
  · simp only [h0, not_false_eq_true, ↓reduceIte, Option.join_some]
    rcases hn : well_known_pm_name (α := ℝ) (-δ) with _ | name
    · exact fallback
    · have h1 : δ ≠ 0 := fun c => h0 (zero.mpr c)
      have hz : -δ ≠ 0 := by simpa using h1
      rcases ProjProofs.ProjTextG6.pm_written (-δ) with ⟨c, _⟩ | ⟨_, n', d, hp, hm, hr⟩ | ⟨_, hfar, hp⟩
      · exact absurd c hz
      · have : n' = name := by
          have := ProjProofs.ProjTextG6.pm_name_round_trip n' d (-δ) hm hr
          rw [hn] at this; exact (Option.some.inj this).symm
        subst this
        refine ⟨⟨"longlat", false, ((E ++ [("pm", n')]).map fun kv => (⟨kv.1, kv.2⟩ : Param)).toArray⟩,
          ⟨rfl, [⟨"pm", n'⟩], by simp, Or.inr (Or.inl ⟨n', d, rfl, hm, ?_⟩)⟩, ?_⟩
        · rw [abs_sub_comm] at hr
          have : (-1 : ℝ) * (d * (Real.pi / 180)) - δ = -(d * (Real.pi / 180) - -δ) := by ring
          simp only [Bool.false_eq_true, ↓reduceIte, this, abs_neg]
          exact hr
        · simp only [param_built]; rfl
      · exfalso
        obtain ⟨d, hm, hr⟩ : ∃ d, (name, d) ∈ (PRIME_MERIDIANS (α := ℝ)).toList ∧
            |(-δ) - d * (Real.pi / 180)| < 1e-10 := by
          unfold well_known_pm_name at hn
          rw [Option.map_eq_some_iff] at hn
          obtain ⟨⟨n, d⟩, hf, rfl⟩ := hn
          refine ⟨d, Array.mem_toList_iff.2 (Array.mem_of_find?_eq_some hf), ?_⟩
          have := Array.find?_some hf
          rw [decide_eq_true_eq, num_abs, num_sub, rad] at this
          have e : (1.0e-10 : ℝ) = 1e-10 := by norm_num
          rwa [e] at this
        exact absurd hr (not_lt.mpr (hfar _ hm))

theorem ellipsoid_keys (e : Ellipsoid ℝ) :
    ∀ kv ∈ (ellipsoid_params (α := ℝ) e).toList, kv.1 ≠ "omit_fwd" ∧ kv.1 ≠ "omit_inv" := by
  unfold ellipsoid_params
  simp only [Id.run]
  repeat' split
  all_goals intro kv hk
  all_goals simp [pure] at hk
  all_goals rcases hk with rfl | rfl
  all_goals simp

/-- `Longitude rotation` between two geographic CRSs on equivalent ellipsoids: the source unit/axis block `A`
inverted, one `longlat` step that shifts longitudes by parameter 8602 (within `1e-10` rad), the target block `B`.
`A`, `B` are what `angular_unit_and_axis_swap` appends (see `ExportOffsets.angular_steps`). -/
theorem longitude_rotation_shifts (op : Transformation ℝ) (s t : GeographicCRS ℝ) (e e' : Ellipsoid ℝ)
    (hs : ellipsoid_of (α := ℝ) s = some e) (ht : ellipsoid_of (α := ℝ) t = some e')
    (eq : ellipsoids_equivalent (α := ℝ) e e' = true) (f : PipelineFormatter) (A B : Array Step)
    (hA : ∀ g : PipelineFormatter, g.omit_z_unit_depth = f.omit_z_unit_depth →
      angular_unit_and_axis_swap (α := ℝ) s.coordinate_system.axes g = .ok { g with steps := g.steps ++ A })
    (hB : ∀ g : PipelineFormatter, g.omit_z_unit_depth = f.omit_z_unit_depth →
      angular_unit_and_axis_swap (α := ℝ) t.coordinate_system.axes g = .ok { g with steps := g.steps ++ B }) :
    ∃ step, Shifts step (ellipsoid_params (α := ℝ) e).toList (si_value (α := ℝ) op 8602) ∧
      longitude_rotation (α := ℝ) op (some (.Geographic s)) (some (.Geographic t)) f =
        .ok { f with steps := ((f.steps ++ (A.map PipeInv.flip).reverse).push step) ++ B } := by
  set g : PipelineFormatter := { f with steps := f.steps ++ (A.map PipeInv.flip).reverse } with hg
  have inv : PipelineFormatter.stop_inversion (α := ℝ)
      { PipelineFormatter.start_inversion (α := ℝ) f with
        steps := (PipelineFormatter.start_inversion (α := ℝ) f).steps ++ A } = g := by
    rw [start_inversion_eq]
    exact stop_inversion_eq _ f.steps A f.inversions rfl rfl
  obtain ⟨step, hstep, hw⟩ := rotation_step e g (si_value (α := ℝ) op 8602)
    (numeric (α := ℝ) op 8602 (UnitOfMeasure.conversion_to_si (α := ℝ) (UnitOfMeasure.degree (α := ℝ))))
    (offset_radians op) (ellipsoid_keys e)
  refine ⟨step, hstep, ?_⟩
  have es : (some (Crs.Geographic s)).bind (extract_geographic (α := ℝ)) = some s := rfl
  have et : (some (Crs.Geographic t)).bind (extract_geographic (α := ℝ)) = some t := rfl
  have first := hA (PipelineFormatter.start_inversion (α := ℝ) f) rfl
  have last := hB { g with steps := g.steps.push step } rfl
  unfold longitude_rotation
  simp only [es, et, Rs.okOr, bind, Except.bind, hs, ht, eq, not_true_eq_false, ↓reduceIte, pure, Except.pure,
    GeographicCRS.coordinate_system', EllipsoidalCS.axes', first, inv]
  revert hw
  generalize numeric (α := ℝ) op 8602 (UnitOfMeasure.conversion_to_si (α := ℝ) (UnitOfMeasure.degree (α := ℝ))) = d
  intro hw
  have z0 : (0.0 : ℝ) = 0 := zero_lit
  rcases hn : (if (decide (¬ Num.eq d (0.0 : ℝ))) then
      some (well_known_pm_name (α := ℝ) (Rs.toRadians (-d))) else none).join with _ | name
  · rw [hn] at hw
    rcases hp : prime_meridian_radians_params (α := ℝ) (Rs.toRadians d) with _ | ⟨k, v⟩ <;>
    · rw [hp] at hw
      dsimp only at hw ⊢
      rw [hw, last]
      rfl
  · rw [hn] at hw
    dsimp only at hw ⊢
    rw [hw, last]
    rfl

end ProjProofs.ExportLongitude
