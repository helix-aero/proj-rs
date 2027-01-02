import ProjProofs.Reals
import ProjModel.Gen.iso19111.projstring.s04

/-! # Which EPSG method a `+proj=` string is read as -/

namespace ProjProofs.BuildK3

open ProjModel Gen.iso19111.projstring Gen.iso19111.model

set_option linter.unusedSimpArgs false

private theorem z0c : (0.0 : ℝ) = 0 := by norm_num
private theorem o1c : (1.0 : ℝ) = 1 := by norm_num

variable (t : Array (String × String))

/-- `+merc` is Mercator variant B when `+lat_ts` is given, else variant A. -/
theorem merc_variant :
    forced_method_code (α := ℝ) "merc" t =
      if (param_token (α := ℝ) t "lat_ts").isSome then some 9805 else some 9804 := by
  unfold forced_method_code
  cases h : (param_token (α := ℝ) t "lat_ts").isSome <;> simp [h, Id.run, pure]

/-- `+lcc` with `+lat_0`, `+lat_1` and no `+lat_2`: the one-parallel method 9801 when the two latitudes are
equal, else variant B (1102). -/
theorem lcc_one_parallel (s0 s1 : String) (lat0 lat1 : ℝ)
    (h2 : param_token (α := ℝ) t "lat_2" = none) (h0 : param_token (α := ℝ) t "lat_0" = some s0)
    (h1 : param_token (α := ℝ) t "lat_1" = some s1)
    (p0 : Rs.parseF (α := ℝ) s0 = .ok lat0) (p1 : Rs.parseF (α := ℝ) s1 = .ok lat1) :
    forced_method_code (α := ℝ) "lcc" t = some (if lat0 = lat1 then 9801 else 1102) := by
  unfold forced_method_code
  simp [h0, h1, h2, p0, p1, Except.toOption, Id.run, pure]

/-- Any other `+lcc`: 1051 (two parallels with a scale) exactly when `+k` is a number other than 1, else
9802. -/
theorem lcc_two_parallels
    (h : ¬ (param_token (α := ℝ) t "lat_2" = none ∧ (param_token (α := ℝ) t "lat_0").isSome = true ∧
      (param_token (α := ℝ) t "lat_1").isSome = true)) :
    (forced_method_code (α := ℝ) "lcc" t = some 1051 ↔
      ∃ s k, param_token (α := ℝ) t "k" = some s ∧ Rs.parseF (α := ℝ) s = .ok k ∧ k ≠ 1) ∧
    (forced_method_code (α := ℝ) "lcc" t = some 1051 ∨ forced_method_code (α := ℝ) "lcc" t = some 9802) := by
  have c : (¬ ((param_token (α := ℝ) t "lat_2").isSome = true) ∧ (param_token (α := ℝ) t "lat_0").isSome = true) ∧
      (param_token (α := ℝ) t "lat_1").isSome = true → False := by
    rintro ⟨⟨a, b⟩, d⟩
    exact h ⟨by simpa using a, b, d⟩
  have e : forced_method_code (α := ℝ) "lcc" t =
      if ((param_token (α := ℝ) t "k").bind (fun s => (Rs.parseF (α := ℝ) s).toOption) |>.map
        (fun k => decide (¬ k = 1))).getD false = true then some 1051 else some 9802 := by
    unfold forced_method_code
    simp only [Id.run, pure, if_neg c, num_eq, num_ofScientific, o1c]
  rw [e]
  rcases hk : param_token (α := ℝ) t "k" with _ | s
  · simp
  rcases hp : Rs.parseF (α := ℝ) s with u | k
  · simp [hp, Except.toOption]
  by_cases k1 : k = 1 <;> simp [hp, k1, Except.toOption]

/-- `+omerc`: nothing is forced with `+no_rot`; `+no_uoff`/`+no_off` is Hotine variant A (9812); without them
two points force nothing and every other string is variant B (9815). -/
theorem omerc_variant :
    forced_method_code (α := ℝ) "omerc" t =
      if (param_token (α := ℝ) t "no_rot").isSome then none
      else if (param_token (α := ℝ) t "no_uoff").isSome ∨ (param_token (α := ℝ) t "no_off").isSome then some 9812
      else if (param_token (α := ℝ) t "lat_1").isSome ∧ (param_token (α := ℝ) t "lon_1").isSome ∧
          (param_token (α := ℝ) t "lat_2").isSome ∧ (param_token (α := ℝ) t "lon_2").isSome then none
      else some 9815 := by
  unfold forced_method_code
  cases h1 : (param_token (α := ℝ) t "no_rot").isSome <;>
  cases h2 : (param_token (α := ℝ) t "no_uoff").isSome <;>
  cases h3 : (param_token (α := ℝ) t "no_off").isSome <;>
  cases h4 : (param_token (α := ℝ) t "lat_1").isSome <;>
  cases h5 : (param_token (α := ℝ) t "lon_1").isSome <;>
  cases h6 : (param_token (α := ℝ) t "lat_2").isSome <;>
  cases h7 : (param_token (α := ℝ) t "lon_2").isSome <;>
  simp [h1, h2, h3, h4, h5, h6, h7, Id.run, pure]

/-- `+stere` away from a pole forces no method. -/
theorem stere_oblique (s : String) (lat : ℝ) (h0 : param_token (α := ℝ) t "lat_0" = some s)
    (p0 : Rs.parseF (α := ℝ) s = .ok lat) (hl : ¬ abs (abs lat - 90) < 1e-10) :
    forced_method_code (α := ℝ) "stere" t = none := by
  unfold forced_method_code
  have : ¬ abs (abs lat - (90.0 : ℝ)) < (1.0e-10 : ℝ) := by norm_num at hl ⊢; exact hl
  simp [h0, p0, this, Except.toOption, Id.run, pure, num_ofScientific]

/-- Polar `+stere` without `+k`: variant B (9829) with `+lat_ts`, else variant A (9810). -/
theorem stere_polar (s : String) (lat : ℝ) (h0 : param_token (α := ℝ) t "lat_0" = some s)
    (p0 : Rs.parseF (α := ℝ) s = .ok lat) (hl : abs (abs lat - 90) < 1e-10)
    (hk : param_token (α := ℝ) t "k" = none) :
    forced_method_code (α := ℝ) "stere" t =
      some (if (param_token (α := ℝ) t "lat_ts").isSome then 9829 else 9810) := by
  unfold forced_method_code
  have : abs (abs lat - (90.0 : ℝ)) < (1.0e-10 : ℝ) := by norm_num at hl ⊢; exact hl
  cases h : (param_token (α := ℝ) t "lat_ts").isSome <;>
    simp [h, h0, p0, this, hk, Except.toOption, Id.run, pure, num_ofScientific]

/-- Krovak is read with its south-west axes (`+axis=swu` without `+czech`) or its Czech ones (`+czech`
without `+axis`), and nothing else: the north-oriented default is not forced. -/
theorem krovak_axes (proj : String) (h : proj = "krovak" ∨ proj = "mod_krovak") :
    forced_method_code (α := ℝ) proj t =
      if (param_token (α := ℝ) t "axis" = some "swu" ∧ (param_token (α := ℝ) t "czech").isSome = false) ∨
          ((param_token (α := ℝ) t "czech").isSome = true ∧ param_token (α := ℝ) t "axis" = none)
      then some (if proj = "krovak" then 9819 else 1042) else none := by
  unfold forced_method_code
  rcases h with rfl | rfl <;>
  cases h1 : (param_token (α := ℝ) t "czech").isSome <;>
  rcases h2 : param_token (α := ℝ) t "axis" with _ | a <;>
  first
    | simp [h1, h2, Id.run, pure]
    | (by_cases ha : a = "swu" <;> simp [h1, h2, ha, Id.run, pure])

end ProjProofs.BuildK3
