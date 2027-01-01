import ProjProofs.Core.Infinite
import ProjProofs.LemmasC
import ProjModel.Gen.engine.s03
import ProjModel.Gen.projections.nzmg.s02
import ProjModel.Gen.projections.more.s02
import ProjModel.Gen.projections.sphere3.s02

/-! # `engine`: what a step says of itself, the items of a definition, the refusals of a projection -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ProjModel.S7Engine

open Gen.engine LotC

variable {α : Type} [Num α]

/-! ## Steps -/

/-- `longlat`, `cart` and the geocentric identity say nothing of the pipeline: they read no stack, are neither a push, a pop nor a signed permutation of the axes, and one unit
of their output is one metre. Of the three `longlat` alone has no form on the unit ellipsoid. -/
theorem s7_step_defaults (l : LongLat α) (c : CartStep α) (g : GeocentIdentity α) (s : Step α) (inverse : Bool) :
    s.needs_pipeline_stack' (α := α) = false ∧ s.affine' (α := α) inverse = none ∧ s.stack_op' (α := α) inverse = none ∧
      s.output_to_metre' (α := α) = 1.0 ∧ s.unit_projection' (α := α) = none ∧
      (∀ t ∈ [l.toStep (α := α), c.toStep (α := α), g.toStep (α := α)],
        t.needs_pipeline_stack = false ∧ t.affine inverse = none ∧ t.stack_op inverse = none ∧ t.output_to_metre = 1.0) ∧
      (l.toStep (α := α)).unit_projection = none ∧ (c.toStep (α := α)).unit_projection.isSome = true ∧
      (g.toStep (α := α)).unit_projection.isSome = true := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- An error in degrees is turned into metres on the ellipsoid of the definition for `longlat`, `cart` and the geocentric identity, on the axis and `e²` kept with it for a pipeline.
`nzmg` takes the axis of the International ellipsoid whatever the definition says, with the `e²` of the definition. -/
theorem s7_distance_ellipsoid (f : Frame α) (p : Pipeline α) (lam0 phi0 : α) (op : Operation α) :
    (LongLat.toStep (α := α) ⟨f⟩).distance_ellipsoid = (f.earth.a, f.earth.es) ∧
      (CartStep.toStep (α := α) ⟨f⟩).distance_ellipsoid = (f.earth.a, f.earth.es) ∧
      (GeocentIdentity.toStep (α := α) ⟨f⟩).distance_ellipsoid = (f.earth.a, f.earth.es) ∧
      (p.toStep (α := α)).distance_ellipsoid = (p.a, p.es) ∧
      (Gen.projections.nzmg.Nzmg.toStep (α := α) ⟨f, lam0, phi0⟩).distance_ellipsoid = (6378388.0, f.earth.es) ∧
      op.distance_ellipsoid (α := α) = op.step.distance_ellipsoid := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The central meridian of the geocentric identity is the one of its frame, on its own and in its form on the unit ellipsoid. -/
theorem s7_geocent_lam0 (f : Frame α) :
    GeocentIdentity.lam0 (α := α) ⟨f⟩ = f.lam0 ∧
      ∀ u, (GeocentIdentity.toStep (α := α) ⟨f⟩).unit_projection = some u → u.forward.lam0 = GeocentIdentity.lam0 (α := α) ⟨f⟩ ∧ u.frame = f := by
  refine ⟨rfl, fun u h => ?_⟩
  injection h with h
  subst h
  exact ⟨rfl, rfl⟩

/-- `nzmg` reads radians and writes metres: neither end is in degrees, and only the input is an angle. -/
theorem s7_nzmg_kinds (n : Gen.projections.nzmg.Nzmg α) :
    (n.toStep (α := α)).input_kind = .Angular ∧ (n.toStep (α := α)).output_kind = .Projected ∧
      (n.toStep (α := α)).angular_input_forward = true ∧ (n.toStep (α := α)).angular_output_forward = false ∧
      (n.toStep (α := α)).degree_input_forward = false ∧ (n.toStep (α := α)).degree_output_forward = false := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A step made around a formula refuses a point forward exactly when the frame refuses it or the formula refuses the angles the frame gives it, with the same error; a coordinate
that is not a number is never refused. Backward the formula alone refuses. Both ways an infinite coordinate is refused first. -/
theorem s7_step_refuses (step : Frame α → Kernel α → Step α)
    (hs : step = Gen.projections.more.step (α := α) ∨ step = Gen.projections.sphere3.step (α := α))
    (f : Frame α) (k : Kernel α) (c : Coord α) (e : TransformError) :
    ((step f k).forward c = .error e ↔ (Num.isNan c.x = false ∧ Num.isNan c.y = false) ∧
      (refuse_infinite c = .error e ∨ refuse_infinite c = .ok () ∧ (prepare_forward (α := α) f c.x c.y = .error e ∨
        ∃ p, prepare_forward (α := α) f c.x c.y = .ok p ∧ k.forward p.1 p.2 = .error e))) ∧
    ((step f k).inverse c = .error e ↔ (Num.isNan c.x = false ∧ Num.isNan c.y = false) ∧
      (refuse_infinite c = .error e ∨ refuse_infinite c = .ok () ∧
        k.inverse ((f.to_meter * c.x - f.x0) * f.earth.ra) ((f.to_meter * c.y - f.y0) * f.earth.ra) = .error e)) := by
  have hstep : step f k = Classic.toStep (α := α) ⟨f, k, none⟩ := by rcases hs with rfl | rfl <;> rfl
  rw [hstep]
  constructor
  · change Classic.forward (α := α) ⟨f, k, none⟩ c = .error e ↔ _
    unfold Classic.forward
    cases hx : Num.isNan c.x <;> cases hy : Num.isNan c.y <;>
      simp only [Bool.false_eq_true, or_false, or_true, or_self, ite_true, ite_false, and_self, true_and, false_and, and_false, reduceCtorEq, iff_false]
    · cases hi : refuse_infinite c with
      | error e' => simp [Bind.bind, Except.bind]
      | ok _ =>
        cases hp : prepare_forward (α := α) f c.x c.y with
        | error e' => simp [Bind.bind, Except.bind]
        | ok p =>
          cases hk : k.forward p.1 p.2 with
          | error e' => simp [Bind.bind, Except.bind, hk]
          | ok q => simp [Bind.bind, Except.bind, hk, Pure.pure, Except.pure]
    all_goals exact fun h => nomatch h
  · change Classic.inverse (α := α) ⟨f, k, none⟩ c = .error e ↔ _
    unfold Classic.inverse
    cases hx : Num.isNan c.x <;> cases hy : Num.isNan c.y <;>
      simp only [Bool.false_eq_true, or_false, or_true, or_self, ite_true, ite_false, and_self, true_and, false_and, and_false, reduceCtorEq, iff_false]
    · cases hi : refuse_infinite c with
      | error e' => simp [Bind.bind, Except.bind]
      | ok _ =>
        change (k.inverse ((f.to_meter * c.x - f.x0) * f.earth.ra) ((f.to_meter * c.y - f.y0) * f.earth.ra) >>= _) = _ ↔ _
        cases hk : k.inverse ((f.to_meter * c.x - f.x0) * f.earth.ra) ((f.to_meter * c.y - f.y0) * f.earth.ra) with
        | error e' => simp [Bind.bind, Except.bind]
        | ok q =>
          simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
          split <;> split <;> simp
    all_goals exact fun h => nomatch h

/-- The Nicolosi globular has no way back: every point given to its inverse is refused with this reason, a coordinate that is not a number or is infinite apart. -/
theorem s7_nicol_no_inverse (f : Frame α) (c : Coord α) (hx : Num.isNan c.x = false) (hy : Num.isNan c.y = false)
    (hi : refuse_infinite c = .ok ()) :
    (Gen.projections.more.step (α := α) f (Gen.projections.more.Nicol.toKernel (α := α) Gen.projections.more.Nicol.mk)).inverse c = .error .NoInverse :=
  ((s7_step_refuses (α := α) _ (.inl rfl) f _ c .NoInverse).2).2 ⟨⟨hx, hy⟩, .inr ⟨hi, rfl⟩⟩

/-! ## Items, errors, operations -/

/-- A copy of an item is the item, its mark of use included, so a definition copied item by item lists the same parameters with the same marks. A new item is not used. -/
theorem s7_items (p : Params) (key text : String) (value : Option String) (visible : Bool) :
    (∀ i : Item, i.clone (α := α) = i) ∧ (Item.new (α := α) key value text visible).is_used (α := α) = false ∧
      (Params.mk (p.items.map (Item.clone (α := α)))).listing (α := α) = p.listing (α := α) ∧
      ∀ u : ParamUse, u ∈ p.listing (α := α) ↔ ∃ i ∈ p.items, u = ⟨i.text, i.is_used (α := α)⟩ := by
  have hc : ∀ i : Item, i.clone (α := α) = i := fun _ => rfl
  refine ⟨hc, rfl, ?_, fun u => ?_⟩
  · congr 1
    show Params.mk _ = p
    rw [show Item.clone (α := α) = id from funext hc, Array.map_id]
  · unfold Params.listing
    simp only [Array.mem_map, eq_comm]

/-- A refusal keeps the code and the text it is made with, and is shown as this text alone; it stands for a missing file exactly with that code. -/
theorem s7_rejected (code other : Int) (text shown before : String) :
    (CreateError.rejected (α := α) code text = CreateError.rejected (α := α) other shown ↔ code = other ∧ text = shown) ∧
      (CreateError.rejected (α := α) code text).fmt (α := α) before = .ok (before ++ text) ∧
      ((CreateError.rejected (α := α) code text).is_missing_file (α := α) = true ↔ code = Gen.errno.PROJ_ERR_INVALID_OP_FILE_NOT_FOUND_OR_INVALID (α := α)) := by
  refine ⟨?_, rfl, ?_⟩
  · unfold CreateError.rejected
    exact ⟨fun h => by injection h with a b; exact ⟨a, b⟩, fun h => by rw [h.1, h.2]⟩
  · unfold CreateError.rejected CreateError.is_missing_file
    exact decide_eq_true_iff

/-- An operation is shown as one word, whatever it does. -/
theorem s7_operation_fmt (op other : Operation α) (before : String) :
    op.fmt (α := α) before = .ok (before ++ "Operation") ∧ op.fmt (α := α) before = other.fmt (α := α) before := ⟨rfl, rfl⟩

end ProjModel.S7Engine
