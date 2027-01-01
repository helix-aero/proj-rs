import ProjProofs.LemmasA
import ProjModel.Gen.projections.conversions.s01

/-! # `noop`, `push`, `pop`, `set` and `unitconvert`: what they do to a point -/

namespace ProjModel.Gen.projections.conversions

open ProjModel.LotA

variable {α : Type} [Num α]

/-- `noop` gives the point back, both ways and one after the other. -/
theorem m7_noop_round (s : Noop) (c : engine.Coord α) :
    (Noop.forward s c >>= Noop.inverse s) = .ok c ∧ (Noop.inverse s c >>= Noop.forward s) = .ok c :=
  ⟨rfl, rfl⟩

/-- The way back undoes the act of the way out: what pushed pops, what popped pushes. -/
theorem m7_act_opposite (r : Role) :
    PushPop.act (α := α) r .Forward ≠ PushPop.act (α := α) r .Inverse ∧
    PushPop.act (α := α) r .Inverse = PushPop.act (α := α) (if r = .Push then .Pop else .Push) .Forward := by
  cases r <;> simp [PushPop.act]

/-- Outside a pipeline there is no stack: `push` and `pop` leave every point alone. -/
theorem m7_pushpop_alone (s : PushPop) (c : engine.Coord α) :
    (PushPop.forward s c >>= PushPop.inverse s) = .ok c ∧ PushPop.forward s c = PushPop.inverse s c :=
  ⟨rfl, rfl⟩

/-- `needs_pipeline_stack` is true exactly when an axis is selected. -/
theorem m7_needs_stack_iff (s : PushPop) :
    PushPop.needs_pipeline_stack (α := α) s = true ↔ true ∈ s.axes := by
  unfold PushPop.needs_pipeline_stack
  simp [Array.any_eq_true, Array.mem_iff_getElem]

/-- `set` twice is `set` once. -/
theorem m7_set_idempotent (s : Set α) (c : engine.Coord α) :
    Set.apply s (Set.apply s c) = Set.apply s c := by
  unfold Set.apply
  simp only [engine.Coord.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · generalize Rs.idx s.values _ = o
    cases o <;> rfl

/-- The inverse of `set` sets the same values: it does not bring the old ones back. -/
theorem m7_set_inverse (s : Set α) (c : engine.Coord α) :
    (Set.forward s c >>= Set.inverse s) = Set.forward s c ∧ Set.inverse s c = Set.forward s c :=
  ⟨by simp only [Set.forward, Set.inverse, ok_bind, m7_set_idempotent], rfl⟩

/-- `set` with four absent values keeps the point. -/
theorem m7_set_nothing (c : engine.Coord α) :
    Set.apply ({ values := #[none, none, none, none] } : Set α) c = c := rfl

/-- `set` with four values forgets the point. -/
theorem m7_set_all (a b d e : α) (c : engine.Coord α) :
    Set.apply ({ values := #[some a, some b, some d, some e] } : Set α) c = ⟨a, b, d, e⟩ := rfl

/-- Two units of the plane have the same kind only when they are the same. -/
theorem m7_kind_injective (a b : Horizontal) (h : Horizontal.kind (α := α) a = Horizontal.kind (α := α) b) :
    a = b := by
  cases a <;> cases b <;> first | rfl | cases h

/-- Before a date is read off, the time is nudged forward, by less than half an hour whatever its unit. -/
theorem m7_day_rounding (u : TimeUnit) :
    0 < TimeUnit.day_rounding (α := ℝ) u ∧ TimeUnit.day_rounding (α := ℝ) u < 1 / 48 := by
  have e : TimeUnit.day_rounding (α := ℝ) .DecimalYear = 0.5e-4 * 366.0 := rfl
  cases u
  case DecimalYear => rw [e]; norm_num
  case Mjd => rw [show TimeUnit.day_rounding (α := ℝ) .Mjd = (1.0e-6 : ℝ) from rfl]; norm_num
  case GpsWeek => rw [show TimeUnit.day_rounding (α := ℝ) .GpsWeek = (1.0e-6 : ℝ) from rfl]; norm_num
  case Yyyymmdd => rw [show TimeUnit.day_rounding (α := ℝ) .Yyyymmdd = (1.0e-6 : ℝ) from rfl]; norm_num

/-- A day of an `i32` becomes the number it is. -/
theorem m7_f64_from_day (d : Int) (h : -(2 ^ 31) ≤ d ∧ d ≤ 2 ^ 31 - 1) :
    f64_from_day (α := ℝ) d = d := by
  unfold f64_from_day
  rw [ite_eq_left h]
  rfl

/-- Without a unit of time, the scale of the plane and of the height go away on the way back. -/
theorem m7_convert_round (s : UnitConvert ℝ) (hx : s.xy_factor ≠ 0) (hz : s.z_factor ≠ 0)
    (hi : s.t_in = none) (ho : s.t_out = none) (c : engine.Coord ℝ) :
    (UnitConvert.convert s c .Forward).bind (fun d => UnitConvert.convert s d .Inverse) = .ok c := by
  obtain ⟨x, y, z, t⟩ := c
  have h1 : ∀ v f : ℝ, f ≠ 0 → v * f * (1.0 / f) = v := by
    intro v f hf; rw [lit1]; field_simp
  unfold UnitConvert.convert
  rw [hi, ho]
  change (.ok ⟨x * s.xy_factor * (1.0 / s.xy_factor), y * s.xy_factor * (1.0 / s.xy_factor),
    z * s.z_factor * (1.0 / s.z_factor), t⟩ : Except engine.TransformError (engine.Coord ℝ)) = _
  rw [h1 x _ hx, h1 y _ hx, h1 z _ hz]

/-- The keys of this file go to its five names only. -/
theorem m7_extra_keys_iff (n : String) :
    (extra_keys (α := α) n).isSome ↔ n ∈ ["unitconvert", "noop", "push", "pop", "set"] := by
  unfold extra_keys
  split <;> simp_all

end ProjModel.Gen.projections.conversions
