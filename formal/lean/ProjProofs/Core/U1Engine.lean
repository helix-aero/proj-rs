import ProjProofs.LemmasC
import ProjModel.Gen.bin.cs2cs

/-! # `cs2cs`: the engine, and how it is chosen -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.U1Engine

open Gen.bin.cs2cs LotC

variable {α : Type} [Num α]

/-- The angles of a point turned to radians, or nothing done on a side without a unit of angle. -/
def u1_turn (scale : Option α) (c : Gen.engine.Coord α) : Gen.engine.Coord α :=
  match scale with
  | some k => { c with x := c.x * k, y := c.y * k }
  | none => c

/-- A step that may be absent; only that it failed is kept. -/
def u1_step (step : Option (Gen.engine.Coord α → Except Gen.engine.TransformError (Gen.engine.Coord α))) (c : Gen.engine.Coord α) : Option (Gen.engine.Coord α) :=
  match step with
  | some f => (f c).toOption
  | none => some c

/-- What the source of a pair gives: the longitude, the latitude and the height that the target is given. -/
def u1_middle (pair : SidePair α) (x y z t : α) : Option (Gen.engine.Coord α) :=
  (u1_step (pair.src_geoc.map fun g => g.inverse) (u1_turn pair.src_scale ⟨x, y, z, t⟩)).bind fun c =>
    (pair.source.inverse c).toOption.map fun c => if pair.src_has_height = true then c else { c with z := z }

/-- A point through a pair of PROJ strings: its angles to radians, the geocentric step of the source when there is one, the inverse of the source, the forward of the target, the geocentric step of the target, and its angles back to their unit. It fails exactly when one of these steps does. A side without a height of its own does not change the height: it takes the one that came in. -/
theorem u1_pair_apply (pair : SidePair α) (x y z t : α) : pair.apply x y z t = Rs.okOr (
    (u1_middle pair x y z t).bind fun m => (pair.target.forward m).toOption.bind fun c =>
      (u1_step (pair.dst_geoc.map fun g => g.forward) c).map fun c =>
        let c := u1_turn (pair.dst_scale.map fun k => (1.0 : α) / k) c
        if pair.dst_has_height = true then c else { c with z := m.z }) () := by
  unfold SidePair.apply u1_middle
  obtain ⟨source, target, ss, ds, sg, dg, sh, dh⟩ := pair
  dsimp only [bind, Except.bind]
  rcases sg with _ | g <;> rcases ss with _ | k <;> dsimp only [Option.map, u1_step, u1_turn]
  all_goals
    try
      (generalize g.inverse _ = a
       rcases a with e | a
       · rfl)
    try dsimp only [Except.mapError, Except.toOption, Option.bind]
    generalize source.inverse _ = b
    rcases b with e | b
    · rfl
    cases sh <;> (
      simp only [Except.mapError, Except.toOption, Option.bind, Option.map, Bool.false_eq_true, not_true, not_false_eq_true, ite_true, ite_false]
      generalize target.forward _ = d
      rcases d with e | d
      · rfl
      rcases dg with _ | g'
      · cases ds <;> cases dh <;> rfl
      · dsimp only [Except.mapError, Except.toOption, Option.bind]
        generalize g'.forward _ = f
        rcases f with e | f
        · rfl
        · cases ds <;> cases dh <;> rfl)

/-- When neither side has a height of its own, the height comes out as it went in. -/
theorem u1_pair_height (pair : SidePair α) (x y z t : α) (h : pair.src_has_height = false) (h' : pair.dst_has_height = false) (r : Gen.engine.Coord α)
    (hr : pair.apply x y z t = .ok r) : r.z = z := by
  rw [u1_pair_apply] at hr
  cases hm : u1_middle pair x y z t with
  | none => rw [hm] at hr; cases hr
  | some m =>
    have mz : m.z = z := by
      unfold u1_middle at hm
      rw [Option.bind_eq_some_iff] at hm
      obtain ⟨c, -, hm⟩ := hm
      rw [Option.map_eq_some_iff] at hm
      obtain ⟨d, -, rfl⟩ := hm
      rw [h]; rfl
    rw [hm] at hr
    dsimp only [Option.bind] at hr
    cases hf : (pair.target.forward m).toOption with
    | none => rw [hf] at hr; cases hr
    | some c =>
      rw [hf] at hr
      dsimp only at hr
      cases hg : u1_step (pair.dst_geoc.map fun g => g.forward) c with
      | none => rw [hg] at hr; cases hr
      | some d =>
        rw [hg, h'] at hr
        cases hr
        exact mz

/-- The coordinates of a point. -/
def u1_xyz (c : Gen.engine.Coord α) : α × α × α := (c.x, c.y, c.z)

/-- The line of the first use of an operation, written at the first point only. -/
def u1_first_use (used : Bool) (log : Gen.iso19111.select.PipelineLog) (err : Gen.outside.Sink) : Gen.outside.Sink :=
  if used = true then err else match log.first_use with
    | some line => print_line (α := α) line err
    | none => err

/-- A point through the engine. The operation of the engine gives the answer, and any failure of it is a failed point. An engine that logs writes the line of its first use before the first point and never again: the flag `used` is set by it and by nothing else. An engine that only fails writes its message at each point. The axes of a facade are exchanged before and after. -/
theorem u1_engine_apply (x y z t : α) (used : Bool) (err : Gen.outside.Sink) :
    (∀ pair : SidePair α, (Engine.Pair pair).apply x y z t used err = (match pair.apply x y z t with
      | .ok c => .ok (u1_xyz c, used, err)
      | .error _ => .error ((), used, err))) ∧
    (∀ pipe : Gen.engine.CrsPipeline α, (Engine.Pipe pipe).apply x y z t used err = (match pipe.operation.forward ⟨x, y, z, t⟩ with
      | .ok c => .ok (u1_xyz c, used, err)
      | .error _ => .error ((), used, err))) ∧
    (∀ logged : LoggedPipe α, (Engine.Logged logged).apply x y z t used err = (match logged.pipe.operation.forward ⟨x, y, z, t⟩ with
      | .ok c => .ok (u1_xyz c, true, u1_first_use (α := α) used logged.log err)
      | .error _ => .error ((), true, u1_first_use (α := α) used logged.log err))) ∧
    (∀ facade : FacadeAxes α, (Engine.Facade facade).apply x y z t used err =
      (match (if facade.swap_in = true then facade.proj.convert_xyz y x z else facade.proj.convert_xyz x y z) with
      | .ok (a, b, c) => .ok (if facade.swap_out = true then (b, a, c) else (a, b, c), used, err)
      | .error _ => .error ((), used, err))) ∧
    (∀ message : String, (Engine.Failing message : Engine α).apply x y z t used err =
      .error ((), used, print_line (α := α) (Gen.iso19111.alternatives.LogLine.error (α := α) message) err)) ∧
    (∀ failing : LoggedFailing, (Engine.LoggedFailing failing : Engine α).apply x y z t used err =
      .error ((), true, print_line (α := α) (Gen.iso19111.alternatives.LogLine.error (α := α) failing.message) (u1_first_use (α := α) used failing.log err))) ∧
    (Engine.Unavailable : Engine α).apply x y z t used err = .error ((), used, err) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro pair
    unfold Engine.apply
    dsimp only [bind, Except.bind]
    cases pair.apply x y z t <;> rfl
  · intro pipe
    unfold Engine.apply
    dsimp only [bind, Except.bind]
    cases pipe.operation.forward ⟨x, y, z, t⟩ <;> rfl
  · intro logged
    unfold Engine.apply u1_first_use
    dsimp only [bind, Except.bind]
    cases used <;> cases logged.log.first_use <;> cases logged.pipe.operation.forward ⟨x, y, z, t⟩ <;> rfl
  · intro facade
    unfold Engine.apply
    dsimp only [bind, Except.bind]
    cases facade.swap_in <;> simp only [Bool.false_eq_true, ite_true, ite_false]
    · cases facade.proj.convert_xyz x y z <;> rfl
    · cases facade.proj.convert_xyz y x z <;> rfl
  · intro message; rfl
  · intro failing
    unfold Engine.apply u1_first_use
    dsimp only [bind, Except.bind]
    cases used <;> cases failing.log.first_use <;> rfl
  · rfl

/-- The lines of a log, written one after the other. -/
def u1_print (lines : Array Gen.iso19111.alternatives.LogLine) (err : Gen.outside.Sink) : Gen.outside.Sink :=
  lines.toList.foldl (fun err line => print_line (α := α) line err) err

/-- A point that several operations serve and that one of them converts: its lines are written in order, then its coordinates come out. -/
theorem u1_alternatives_apply (alternatives : Gen.iso19111.alternatives.Alternatives α) (x y z t : α) (used : Bool) (err : Gen.outside.Sink)
    (c : Gen.engine.Coord α) (lines : Array Gen.iso19111.alternatives.LogLine) (h : alternatives.forward_logged ⟨x, y, z, t⟩ #[] = .ok (c, lines)) :
    (Engine.Alternatives alternatives).apply x y z t used err = .ok (u1_xyz c, used, u1_print (α := α) lines err) := by
  unfold Engine.apply
  dsimp only [bind, Except.bind]
  rw [h]
  dsimp only [Except.map]
  rw [← Array.forIn_toList]
  unfold u1_print
  generalize lines.toList = l
  have loop : ∀ (l : List Gen.iso19111.alternatives.LogLine) (err : Gen.outside.Sink), (forIn l err fun line s =>
      (pure (ForInStep.yield (print_line (α := α) line s)) : Except (Unit × Bool × Gen.outside.Sink) (ForInStep Gen.outside.Sink))) = .ok (l.foldl (fun err line => print_line (α := α) line err) err) := by
    intro l
    induction l with
    | nil => intro err; rfl
    | cons a l ih => intro err; rw [List.forIn_cons]; exact ih _
  rw [loop]
  rfl

end ProjModel.U1Engine
