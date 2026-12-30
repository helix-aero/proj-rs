import ProjProofs.LemmasA
import ProjProofs.Reals
import ProjModel.Gen.engine.legacy.s02

/-! # The old way to change datum: when it applies, and what it leaves alone -/

namespace ProjModel.Gen.engine.legacy

open ProjModel.LotA

variable {α : Type} [Num α]

/-- An axis order other than `enu` is a swap; without the word, or with the word alone, there is none. -/
theorem m7_swapped_iff (p : engine.Params) :
    swapped (α := α) p = true ↔ ∃ t, engine.Params.text (α := α) p "axis" = some t ∧ t ≠ "enu" := by
  unfold swapped
  cases engine.Params.text (α := α) p "axis" <;> simp

/-- Without `towgs84` the datum is not changed, whatever the ellipsoid. -/
theorem m7_changes_datum_needs_key (p : engine.Params) (f : engine.Frame α)
    (h : engine.Params.flag (α := α) p "towgs84" = false) : changes_datum p f = false := by
  unfold changes_datum
  simp [h, Id.run, pure]

/-- Off the WGS 84 ellipsoid, any `towgs84` changes the datum, even one of zeros. -/
theorem m7_changes_datum_ellipsoid (p : engine.Params) (f : engine.Frame α)
    (h : engine.Params.flag (α := α) p "towgs84" = true) (he : wgs84_earth f.earth = false) :
    changes_datum p f = true := by
  unfold changes_datum
  simp [h, he, Id.run, pure]

/-- On the WGS 84 ellipsoid, a `towgs84` changes nothing exactly when it is read and all its numbers are zero. -/
theorem m7_changes_datum_wgs84 (p : engine.Params) (f : engine.Frame α) (v : Array α)
    (h : engine.Params.flag (α := α) p "towgs84" = true) (he : wgs84_earth f.earth = true)
    (hv : engine.datum_ops.towgs84_values ((engine.Params.text (α := α) p "towgs84").getD "") = .ok v) :
    changes_datum p f = false ↔ v.all (fun x => decide (Num.eq x (0.0 : α))) = true := by
  unfold changes_datum
  simp [h, he, hv, Id.run, pure, Except.toOption]

/-- A step made by the old machinery itself never starts it again: no endless recursion. -/
theorem m7_applies_stops (p : engine.Params) (f : engine.Frame α)
    (h : engine.Params.flag (α := α) p "break_cs2cs_recursion" = true) : applies p f = false := by
  unfold applies
  simp [h, Id.run, pure]

/-- Otherwise it applies for one of four reasons and no other. -/
theorem m7_applies_iff (p : engine.Params) (f : engine.Frame α)
    (h : engine.Params.flag (α := α) p "break_cs2cs_recursion" = false) :
    applies p f = true ↔ changes_datum p f = true ∨ engine.Params.flag (α := α) p "nadgrids" = true ∨
      engine.Params.flag (α := α) p "geoidgrids" = true ∨ swapped (α := α) p = true := by
  unfold applies
  simp [h, Id.run, pure, or_assoc]

/-- The WGS 84 ellipsoid is told by its size and shape, over the reals: 10 nm on the radius, 1e-15 on e². -/
theorem m7_wgs84_earth_iff (e : ellipsoid.Ellipsoid ℝ) :
    wgs84_earth e = true ↔ |ellipsoid.Ellipsoid.a' e - 6378137| < 1e-8 ∧
      |ellipsoid.Ellipsoid.es' e - 0.0066943799901413| < 1e-15 := by
  unfold wgs84_earth
  simp only [num_abs, Bool.and_eq_true, decide_eq_true_eq]
  norm_num

/-- The height is computed as soon as there is a geoid grid, or when the inner step does. -/
theorem m7_computes_height (l : Legacy α) :
    Legacy.computes_height l = true ↔ l.inner.computes_height = true ∨ l.vertical.isSome = true := by
  unfold Legacy.computes_height
  simp

/-- The Helmert shift alone, on Cartesian points, is used only when the step runs and takes Cartesian points. -/
theorem m7_cartesian_helmert (l : Legacy α) (h : engine.Step α) (e : Legacy.cartesian_helmert l = some h) :
    l.prepare = .Run ∧ l.in_kind = .Cartesian ∧ ∃ d, l.datum = some d ∧ d.helmert = some h := by
  unfold Legacy.cartesian_helmert at e
  rw [Option.filter_eq_some_iff] at e
  obtain ⟨e1, e2⟩ := e
  simp only [Bool.and_eq_true, decide_eq_true_eq] at e2
  rw [Option.bind_eq_some_iff] at e1
  exact ⟨e2.1, e2.2, e1⟩

/-- An axis swap is undone on the way back only by the step that made it. -/
theorem m7_axis_back (l : Legacy α) :
    (l.prepare = .Run → Legacy.axis_back l = l.axis) ∧ (l.prepare ≠ .Run → Legacy.axis_back l = none) := by
  unfold Legacy.axis_back
  constructor <;> intro h <;> cases l.axis <;> simp [h, Option.filter]

/-- Points that are not angles come back from the inner step untouched, one by one or together. -/
theorem m7_after_inner_not_angular (l : Legacy α) (h : l.in_kind ≠ .Angular) (c : engine.Coord α)
    (cs : Array (engine.Coord α)) (f : Array (Option engine.TransformError)) :
    Legacy.after_inner l c = .ok c ∧ Legacy.after_inner_batch l cs f = (cs, f) := by
  constructor
  · unfold Legacy.after_inner
    simp [h, pure, Except.pure]
  · unfold Legacy.after_inner_batch
    simp [h, pure, Id.run]

/-- A point that is not finite stays so on the way in: it is not projected as something else. -/
theorem m7_before_inner_nan (l : Legacy α) (c : engine.Coord α) (h1 : Legacy.cartesian_helmert l = none)
    (h2 : l.prepare ≠ .Skip) (h3 : l.in_kind = .Angular) (hn : Num.isNan c.x = true ∨ Num.isNan c.y = true) :
    Legacy.before_inner l c = .ok { c with x := Num.nan, y := Num.nan } := by
  unfold Legacy.before_inner
  simp [h1, h2, h3, hn, pure, Except.pure]

/-- When the inner step does not touch the stack, the way forward in a pipeline is the ordinary one. -/
theorem m7_forward_in_pipeline (l : Legacy α) (c : engine.Coord α) (s : engine.PipelineStack α)
    (h : ∀ q, l.inner.forward_in_pipeline q s = (l.inner.forward q).map fun r => (r, s)) :
    Legacy.forward_in_pipeline l c s = (Legacy.forward l c).map fun r => (r, s) := by
  unfold Legacy.forward_in_pipeline Legacy.forward
  cases Legacy.before_inner l c with
  | error e => rfl
  | ok q =>
    simp only [ok_bind, h]
    cases l.inner.forward q with
    | error e => rfl
    | ok r =>
      cases ha : l.axis with
      | none => rfl
      | some a => simp only [Except.map, ok_bind]; cases a.forward r <;> rfl

/-- The same on the way back. -/
theorem m7_inverse_in_pipeline (l : Legacy α) (c : engine.Coord α) (s : engine.PipelineStack α)
    (h : ∀ q, l.inner.inverse_in_pipeline q s = (l.inner.inverse q).map fun r => (r, s)) :
    Legacy.inverse_in_pipeline l c s = (Legacy.inverse l c).map fun r => (r, s) := by
  unfold Legacy.inverse_in_pipeline Legacy.inverse
  have k : ∀ q, (do
      let (a, b) ← l.inner.inverse_in_pipeline q s
      let t ← Legacy.after_inner l a
      return (t, b)) = ((do let t ← l.inner.inverse q; Legacy.after_inner l t) : Except _ _).map fun r => (r, s) := by
    intro q
    rw [h]
    cases l.inner.inverse q with
    | error e => rfl
    | ok r => simp only [Except.map, ok_bind]; cases Legacy.after_inner l r <;> rfl
  cases Legacy.axis_back l with
  | none => exact k c
  | some a =>
    cases ha : a.inverse c with
    | error e => simp only [ha]; rfl
    | ok r => simp only [ha, ok_bind]; exact k r

end ProjModel.Gen.engine.legacy
