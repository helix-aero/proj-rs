import ProjProofs.Reals
import ProjModel.Gen.iso19111.projstring.s03
import ProjModel.Gen.iso19111.projstring.s04

/-! # Axis order after a projection, and the value of a parameter the string does not give -/

namespace ProjProofs.BuildK3

open ProjModel Gen.iso19111.projstring Gen.iso19111.model

set_option linter.unusedSimpArgs false

private theorem z0a : (0.0 : ℝ) = 0 := by norm_num
private theorem o1a : (1.0 : ℝ) = 1 := by norm_num

/-- A projected axis of `order`: its name and direction. -/
def ProjectedSlot : String → String → String → Prop
  | "1", n, d => n = "Easting" ∧ d = "east"
  | "-1", n, d => n = "Westing" ∧ d = "west"
  | "2", n, d => n = "Northing" ∧ d = "north"
  | "-2", n, d => n = "Southing" ∧ d = "south"
  | _, _, _ => False

private theorem slot_axis (s : String) (u : UnitOfMeasure ℝ) (h : s ∈ ["1", "-1", "2", "-2"]) :
    ∃ ax, axis_for_slot s u AxisKind.Projected = .ok ax ∧ ProjectedSlot s ax.name ax.direction ∧
      ax.unit = u := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, ⟨rfl, rfl⟩, rfl⟩

/-- `+proj=axisswap +order=s1,s2` after a projection: the CRS axes become those of `s1` then `s2` (a sign
reverses the direction), both in the unit the first axis had. -/
theorem projected_swap_applied (p : ProjectedCRS ℝ) (x : Axis ℝ) (step : PipeStep) (s1 s2 : String)
    (hx : p.coordinate_system.axes[0]? = some x) (hinv : step.inverted = false)
    (hsplit : Rs.split (step_value (α := ℝ) step "order") (Rs.pChar ',') = #[s1, s2])
    (h1 : s1 ∈ ["1", "-1", "2", "-2"]) (h2 : s2 ∈ ["1", "-1", "2", "-2"]) :
    ∃ q a b, apply_projected_swap (.Projected p) step = .ok (.Projected q) ∧
      q.coordinate_system.axes = #[a, b] ∧ ProjectedSlot s1 a.name a.direction ∧
      ProjectedSlot s2 b.name b.direction ∧ a.unit = x.unit ∧ b.unit = x.unit := by
  obtain ⟨a, ha, na, ua⟩ := slot_axis s1 x.unit h1
  obtain ⟨b, hb, nb, ub⟩ := slot_axis s2 x.unit h2
  have so : swap_order (α := ℝ) #[step] (some 0) = .ok (some (step_value (α := ℝ) step "order")) := by
    have i : Rs.idx #[step] (0 : ℤ) = step := rfl
    unfold swap_order
    simp [i, hinv, hsplit, bind, Except.bind, pure, Except.pure]
  have ap : axis_pair (α := ℝ) (some (step_value (α := ℝ) step "order")) x.unit AxisKind.Projected
      = .ok #[a, b] := by
    unfold axis_pair
    have sl : Rs.slice #[s1, s2] 0 2 = #[s1, s2] := rfl
    simp [hsplit, sl, ha, hb, Rs.sequence, bind, Except.bind, pure, Except.pure]
  have g : (Option.map (Axis.unit' (α := ℝ)) (Rs.getO p.coordinate_system.axes 0)).getD
      (UnitOfMeasure.metre (α := ℝ)) = x.unit := by
    have : Rs.getO p.coordinate_system.axes 0 = some x := by simpa [Rs.getO] using hx
    simp [this, Axis.unit']
  refine ⟨{ p with coordinate_system := ⟨Identified.default', #[a, b]⟩ }, a, b, ?_, rfl, na, nb, ua, ub⟩
  unfold apply_projected_swap
  simp [so, g, ap, CartesianCS.create, CartesianCS.create_allowing_mixed_units, ua, ub, Rs.idx,
    bind, Except.bind, pure, Except.pure]

/-- Krovak parameters the string does not give take the S-JTSK values, not zero. -/
theorem krovak_defaults (proj : String) (hp : proj = "krovak" ∨ proj = "mod_krovak")
    (param : Gen.iso19111.parammap.ParamMap) (t : Array (String × String))
    (hd : Gen.iso19111.projfam.default_value (α := ℝ) proj param = none) :
    (param.epsg_code = 8811 → parameter_default (α := ℝ) proj param t = 49.5) ∧
    (param.epsg_code = 8833 → parameter_default (α := ℝ) proj param t = 24.833333333333333) ∧
    (param.epsg_code = 1036 → parameter_default (α := ℝ) proj param t = 30.28813975277777776) ∧
    (param.epsg_code = 8818 → parameter_default (α := ℝ) proj param t = 78.5) ∧
    (param.epsg_code = 8819 → parameter_default (α := ℝ) proj param t = 0.9999) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> unfold parameter_default <;>
    rcases hp with rfl | rfl <;> simp [hd, h, Id.run, pure, num_ofScientific]

/-- `+omerc` without `+gamma`: the rectified grid angle is `+alpha`. -/
theorem omerc_gamma_is_alpha (param : Gen.iso19111.parammap.ParamMap) (t : Array (String × String)) (s : String)
    (alpha : ℝ) (hd : Gen.iso19111.projfam.default_value (α := ℝ) "omerc" param = none)
    (hg : param.proj_name = some "gamma") (ha : param_token (α := ℝ) t "alpha" = some s)
    (p : Rs.parseF (α := ℝ) s = .ok alpha) :
    parameter_default (α := ℝ) "omerc" param t = alpha := by
  unfold parameter_default
  simp [hd, hg, ha, p, Except.toOption, Id.run, pure]

/-- Any other missing parameter is 1 for a scale factor and 0 for an angle or a length. -/
theorem plain_default (proj : String) (param : Gen.iso19111.parammap.ParamMap) (t : Array (String × String))
    (hd : Gen.iso19111.projfam.default_value (α := ℝ) proj param = none)
    (ho : ¬ (proj = "omerc" ∧ param.proj_name = some "gamma"))
    (hk : proj ≠ "krovak" ∧ proj ≠ "mod_krovak") :
    parameter_default (α := ℝ) proj param t = if param.unit = UnitKind.Scale then 1 else 0 := by
  unfold parameter_default
  by_cases h : param.unit = UnitKind.Scale <;>
    simp [hd, ho, h, Id.run, pure, num_ofScientific, z0a, o1a] <;>
    · intro hm
      split at hm
      · exact absurd rfl hk.1
      · exact absurd rfl hk.2
      · cases hm

end ProjProofs.BuildK3
