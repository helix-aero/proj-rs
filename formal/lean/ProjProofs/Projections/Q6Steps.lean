import ProjProofs.Core.Infinite
import ProjProofs.LemmasC
import ProjModel.Gen.engine.framed.s02
import ProjModel.Gen.engine.legacy.s02
import ProjModel.Gen.engine.plan.s01
import ProjModel.Gen.projections.webmerc_batch.s02
import ProjModel.Gen.projections.ob_tran.s03
import ProjModel.Gen.projections.calcofi.s02
import ProjModel.Gen.projections.conversions.s01
import ProjModel.Gen.projections.interrupted.s02
import ProjModel.Gen.projections.nzmg.s02
import ProjModel.Gen.projections.spheroid.s02

/-! # The steps that wrap another step, and what they let through -/

namespace ProjModel.Gen

variable {α : Type} [Num α]

/-- Putting an origin and units around a grid step changes neither what it reads, nor what it gives, nor its ellipsoid,
nor whether it computes a height. The step comes back untouched when the frame has nothing to add, and for every name
that is not one of the seven that read no origin themselves. -/
theorem q6_framed_wrap (n : String) (s : engine.Step α) (fr : engine.Frame α) :
    let w := engine.framed.wrap n s fr
    w.input_kind = s.input_kind ∧ w.output_kind = s.output_kind ∧ w.distance_ellipsoid = s.distance_ellipsoid ∧
    w.computes_height = s.computes_height ∧ (w = s ∨ w.output_to_metre = fr.to_meter) ∧
    ((engine.framed.BARE (α := α)).contains n = false → w = s) := by
  intro w
  have h : w = s ∨ w = engine.framed.Framed.toStep ⟨s, fr⟩ ∧ (engine.framed.BARE (α := α)).contains n = true := by
    unfold w engine.framed.wrap
    dsimp only [Id.run]
    split
    · exact Or.inl rfl
    · next hc => exact Or.inr ⟨rfl, by simpa using (not_or.1 hc).2⟩
  rcases h with h | ⟨h, hb⟩
  · rw [h]; exact ⟨rfl, rfl, rfl, rfl, Or.inl rfl, fun _ => rfl⟩
  · rw [h]
    exact ⟨rfl, rfl, rfl, rfl, Or.inr rfl, fun hn => by rw [hn] at hb; cases hb⟩

/-- A frame that has an origin, a unit or a wrapping of its own is always put around the seven steps that read none. -/
theorem q6_framed_wrap_needed (n : String) (s : engine.Step ℝ) (fr : engine.Frame ℝ)
    (hn : n ∈ ["hgridshift", "vgridshift", "gridshift", "xyzgridshift", "deformation", "defmodel", "topocentric"])
    (h : fr.lam0 ≠ 0 ∨ fr.from_greenwich ≠ 0 ∨ fr.x0 ≠ 0 ∨ fr.y0 ≠ 0 ∨ fr.z0 ≠ 0 ∨ fr.to_meter ≠ 1 ∨
      fr.vto_meter ≠ 1 ∨ fr.geoc = true ∨ fr.lon_wrap ≠ none) :
    engine.framed.wrap n s fr = engine.framed.Framed.toStep ⟨s, fr⟩ := by
  unfold engine.framed.wrap
  dsimp only [Id.run]
  split
  · next hc =>
    exfalso
    rcases hc with hc | hc
    · simp only [Bool.and_eq_true, decide_eq_true_iff, num_eq, Bool.not_eq_true', Option.isNone_iff_eq_none,
        LotC.zero_lit, LotC.one_lit] at hc
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hc
      rcases h with h | h | h | h | h | h | h | h | h
      · exact h h1
      · exact h h2
      · exact h h3
      · exact h h4
      · exact h h5
      · exact h h6
      · exact h h7
      · rw [h8] at h; cases h
      · exact h h9
    · apply hc
      unfold engine.framed.BARE
      fin_cases hn <;> simp
  · rfl

/-- The step of `webmerc` that works on many points at once shows from outside what the step for one point shows: the
same answers, the same kinds, the same ellipsoid, the same unit, alone or in a pipeline. -/
theorem q6_webmerc_step (s : projections.webmerc_batch.WebMercStep α) (c : engine.Coord α) (k : engine.PipelineStack α) :
    let w := projections.webmerc_batch.WebMercStep.toStep s
    w.forward c = s.scalar.forward c ∧ w.inverse c = s.scalar.inverse c ∧
    w.forward_in_pipeline c k = s.scalar.forward_in_pipeline c k ∧
    w.inverse_in_pipeline c k = s.scalar.inverse_in_pipeline c k ∧
    w.angular_input_forward = s.scalar.angular_input_forward ∧
    w.angular_output_forward = s.scalar.angular_output_forward ∧
    w.degree_input_forward = s.scalar.degree_input_forward ∧
    w.degree_output_forward = s.scalar.degree_output_forward ∧
    w.input_kind = s.scalar.input_kind ∧ w.output_kind = s.scalar.output_kind ∧
    w.distance_ellipsoid = s.scalar.distance_ellipsoid ∧ w.output_to_metre = s.scalar.output_to_metre ∧
    w.computes_height = s.scalar.computes_height ∧ w.needs_pipeline_stack = s.scalar.needs_pipeline_stack ∧
    w.unit_projection.isSome = s.scalar.unit_projection.isSome := by
  refine ⟨rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · show projections.webmerc_batch.WebMercStep.forward_in_pipeline s c k = _
    unfold projections.webmerc_batch.WebMercStep.forward_in_pipeline
    dsimp only
    cases s.scalar.forward_in_pipeline c k <;> rfl
  · show projections.webmerc_batch.WebMercStep.inverse_in_pipeline s c k = _
    unfold projections.webmerc_batch.WebMercStep.inverse_in_pipeline
    dsimp only
    cases s.scalar.inverse_in_pipeline c k <;> rfl

/-- `ob_tran` gives plain angles exactly when its target is `longlat`: it then has no kernel, and its output has no
kind. A target that has no kernel of its own, such as a grid, makes it refuse every point; `geocent` gives the turned
angles as they are. -/
theorem q6_ob_tran_unit (o : projections.ob_tran.ObTran α) :
    (projections.ob_tran.ObTran.unit o = .ok none ↔ projections.ob_tran.ObTran.output_kind o = .Any) ∧
    ((∃ e, projections.ob_tran.ObTran.unit o = .error e) ↔
      ∃ child, o.target = .Projection child ∧ engine.Operation.unit_projection child = none) ∧
    (o.target = .Geocent → ∃ u, projections.ob_tran.ObTran.unit o = .ok (some u) ∧ u.lam0 = 0.0 ∧
      ∀ a b, u.unit_forward a b = .ok (a, b) ∧ u.unit_inverse a b = .ok (a, b)) := by
  unfold projections.ob_tran.ObTran.unit projections.ob_tran.ObTran.output_kind
  cases h : o.target with
  | Angles => simp
  | Geocent =>
    refine ⟨by simp, by simp, fun _ => ⟨_, rfl, rfl, fun a b => ⟨rfl, rfl⟩⟩⟩
  | Projection child =>
    cases hu : engine.Operation.unit_projection child with
    | none => simp [Rs.okOr, hu]
    | some u => simp [Rs.okOr, hu]

/-- An `ob_tran` whose target has no kernel answers no point backwards. -/
theorem q6_ob_tran_no_kernel (o : projections.ob_tran.ObTran α) (child : engine.Operation α)
    (h : o.target = .Projection child) (hu : engine.Operation.unit_projection child = none) (c : engine.Coord α) :
    projections.ob_tran.ObTran.inverse o c = .error .NoInverse := by
  have h1 : projections.ob_tran.ObTran.unit o = .error .NoInverse := by
    unfold projections.ob_tran.ObTran.unit
    rw [h]; dsimp only; rw [hu]; rfl
  unfold projections.ob_tran.ObTran.inverse
  rw [h1]; rfl

/-- `calcofi` has its own origin: `+lon_0`, `+x_0`, `+y_0` and `+k_0` change nothing to the line and the station, nor to
the way back. -/
theorem q6_calcofi_origin (fr : engine.Frame α) (l p x y k : α) (c : engine.Coord α) :
    let other : engine.Frame α := { fr with lam0 := l, phi0 := p, x0 := x, y0 := y, k0 := k }
    projections.calcofi.Calcofi.forward ⟨other⟩ c = projections.calcofi.Calcofi.forward ⟨fr⟩ c ∧
    projections.calcofi.Calcofi.inverse ⟨other⟩ c = projections.calcofi.Calcofi.inverse ⟨fr⟩ c ∧
    ∃ u, projections.calcofi.Calcofi.unit_projection ⟨other⟩ = some u ∧ u.forward.lam0 = 0.0 :=
  ⟨rfl, rfl, _, rfl, rfl⟩

/-- `+proj=push` and `+proj=pop` are never refused, and take the axes that `+v_1` to `+v_4` name and no other: they need
the stack of the pipeline exactly when one of the four words is there. -/
theorem q6_push_pop_create (p : engine.Params) (r : projections.conversions.Role) :
    ∃ s, projections.conversions.PushPop.create (α := α) p r = .ok s ∧ s.role = r ∧
      (projections.conversions.PushPop.needs_pipeline_stack (α := α) s = true ↔
        ∃ k ∈ ["v_1", "v_2", "v_3", "v_4"], p.flag (α := α) k = true) := by
  refine ⟨_, rfl, rfl, ?_⟩
  unfold projections.conversions.PushPop.needs_pipeline_stack
  simp

/-- A list of grids is put between quotation marks exactly when it holds a white space. -/
theorem q6_quoted (g : String) :
    (Rs.contains g (Rs.pFn Rs.isWs) = false → engine.legacy.quoted (α := α) g = g) ∧
    (Rs.contains g (Rs.pFn Rs.isWs) = true → engine.legacy.quoted (α := α) g = "\"" ++ g ++ "\"") := by
  constructor <;> intro h <;> unfold engine.legacy.quoted <;>
  · rw [show (fun x : Char => Rs.isWs x) = Rs.isWs from rfl, h]; simp

/-- An affine step is marked as leaving the axes in place, or as swapping the first two, only when its table says so. -/
theorem q6_affine_new (src : Array Int) (mul : Array α) :
    let a := engine.plan.Affine.new src mul
    a.src = src ∧ a.mul = mul ∧ (a.shape = .InPlace ↔ src = #[0, 1, 2, 3]) ∧
    (a.shape = .SwapXy ↔ src = #[1, 0, 2, 3]) := by
  intro a
  have four : ∀ (w x y z : Int), (src.size = 4 ∧ Rs.idx src 0 = w ∧ Rs.idx src 1 = x ∧ Rs.idx src 2 = y ∧
      Rs.idx src 3 = z) ↔ src = #[w, x, y, z] := by
    intro w x y z
    constructor
    · rintro ⟨hs, h0, h1, h2, h3⟩
      obtain ⟨l⟩ := src
      match l, hs with
      | [p, q, r, s], _ =>
        cases h0; cases h1; cases h2; cases h3; rfl
    · rintro rfl; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hs : a.shape = if src = #[0, 1, 2, 3] then .InPlace else if src = #[1, 0, 2, 3] then .SwapXy else .Any := by
    show (engine.plan.Affine.new src mul).shape = _
    unfold engine.plan.Affine.new
    dsimp only [Id.run]
    simp only [four]
    rfl
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rw [hs]; split
    · simp_all
    · split <;> simp_all
  · rw [hs]; split
    · simp_all
    · split <;> simp_all

/-- The transverse Mercator under an interrupted projection answers a point exactly when the projection does, and lets
the height and the time through, both ways. -/
theorem q6_exact_tmerc (s : projections.interrupted.ExactTmerc α) (c r : engine.Coord α) :
    (projections.interrupted.ExactTmerc.forward s c = .ok r ↔
      ∃ p, tmerc.Tmerc.forward_rad s.tmerc c.x c.y = .ok p ∧ r = ⟨p.east, p.north, c.z, c.t⟩) ∧
    (projections.interrupted.ExactTmerc.inverse s c = .ok r ↔
      ∃ g, tmerc.Tmerc.inverse s.tmerc ⟨c.x, c.y⟩ = .ok g ∧
        r = ⟨Rs.toRadians g.lon_deg, Rs.toRadians g.lat_deg, c.z, c.t⟩) := by
  constructor
  · unfold projections.interrupted.ExactTmerc.forward
    cases h : tmerc.Tmerc.forward_rad s.tmerc c.x c.y with
    | error e => exact ⟨fun h => (by cases h), fun ⟨p, h, _⟩ => (by cases h)⟩
    | ok p => exact ⟨fun h => (by cases h; exact ⟨p, rfl, rfl⟩), fun ⟨q, h, hr⟩ => (by cases h; rw [hr]; rfl)⟩
  · unfold projections.interrupted.ExactTmerc.inverse
    cases h : tmerc.Tmerc.inverse s.tmerc ⟨c.x, c.y⟩ with
    | error e => exact ⟨fun h => (by cases h), fun ⟨p, h, _⟩ => (by cases h)⟩
    | ok p => exact ⟨fun h => (by cases h; exact ⟨p, rfl, rfl⟩), fun ⟨q, h, hr⟩ => (by cases h; rw [hr]; rfl)⟩

end ProjModel.Gen
