import ProjProofs.LemmasC
import ProjModel.Gen.proj_iso.s17

/-! # `proj_iso`: axis order, epoch and errors around the operation of a pair

These hold over any `Num`, floating point included. -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.proj_iso

open LotC

variable {α : Type} [Num α]

/-- Over the reals, putting a coordinate in pipeline order twice gives it back. Its height changes sign exactly for a side whose third axis points down,
and its time never moves. -/
theorem in_pipeline_order_involutive (s : Side) (c : Gen.engine.Coord ℝ) :
    s.in_pipeline_order (s.in_pipeline_order c) = c ∧
      (s.in_pipeline_order c).z = (match s.height with | .Up => c.z | .Down => -c.z) ∧ (s.in_pipeline_order c).t = c.t := by
  unfold Side.in_pipeline_order Gen.height_axis.HeightAxis.apply
  cases s.lead <;> cases s.height <;> simp [zero_lit]

/-- A definition is changed only when an axis points down: the height is turned before the first step for the source, after the last one for the target. -/
theorem with_height_axes_spec (d : String) (s t : Side) :
    (s.height = .Up → t.height = .Up → with_height_axes (α := α) d s t = d) ∧
    (¬ (s.height = .Up ∧ t.height = .Up) → with_height_axes (α := α) d s t =
      "proj=pipeline" ++ (match s.height with | .Up => "" | .Down => " step proj=axisswap order=1,2,-3") ++ " " ++
        ((Rs.stripPrefix d (Rs.pStr "proj=pipeline ")).getD ("step " ++ d)) ++
        (match t.height with | .Up => "" | .Down => " step proj=axisswap order=1,2,-3")) := by
  unfold with_height_axes
  constructor
  · intro h1 h2; rw [h1, h2]; rfl
  · intro h
    rw [ite_eq_right (by rw [Prod.mk.injEq]; exact h)]
    cases Rs.stripPrefix d (Rs.pStr "proj=pipeline ") <;> rfl

/-- A pair has times exactly when one side has an epoch. Points are moved to that epoch only when just one side has
one; with two epochs they keep their own time. Years are written at the normalised ends only for a swapped pair. -/
theorem times_new_spec (first last : Option α) (s t : Side) :
    (Times.new (α := α) (first, last) s t = none ↔ first = none ∧ last = none) ∧
    ∀ r, Times.new (first, last) s t = some r →
      (∀ a b, first = some a → last = some b → r.point = none) ∧
      (∀ a, first = some a → last = none → r.point = some a) ∧
      (∀ b, first = none → last = some b → r.point = some b) ∧
      (is_switched (α := α) s t = false → r.normalized = (none, none)) := by
  unfold Times.new
  cases first <;> cases last <;> simp +contextual [Option.or]

/-- Moving a point to the epoch of the pair changes only its time. -/
theorem at_epoch_spec (self : IsoPipeline α) (c : Gen.engine.Coord α) :
    (self.at_epoch c).x = c.x ∧ (self.at_epoch c).y = c.y ∧ (self.at_epoch c).z = c.z ∧
      (self.at_epoch c).t = (self.times.bind fun t => t.point).getD c.t := by
  unfold IsoPipeline.at_epoch
  cases self.times.bind (fun t => t.point) <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- One point of a pair goes through `run` in pipeline order: the source side is applied on the way in and the target
side on the way out, the other way round for the inverse. -/
theorem map_undated_spec (self : IsoPipeline α) (c : Gen.engine.Coord α) (way : Gen.proj.Direction)
    (log : Array Gen.iso19111.alternatives.LogLine) (r) (h : self.map_undated c way log = .ok r) :
    let ends := match way with
      | .Forward => (self.source, self.target)
      | .Inverse => (self.target, self.source)
    ∃ out, self.run (ends.1.in_pipeline_order c) way log = .ok (out, r.2) ∧ r.1 = ends.2.in_pipeline_order out := by
  intro ends
  unfold IsoPipeline.map_undated at h
  cases way <;> dsimp only at h <;> obtain ⟨⟨out, lg⟩, e, h⟩ := bind_eq_ok h <;> cases h <;> exact ⟨out, e, rfl⟩

/-- With alternatives, a failure of the choice is never turned into an answer: `run` answers only what `transform`
answered. -/
theorem run_alternatives (self : IsoPipeline α) (a) (hr : self.route = .Alternatives a) (c : Gen.engine.Coord α)
    (way : Gen.proj.Direction) (log : Array Gen.iso19111.alternatives.LogLine) (r) (h : self.run c way log = .ok r) :
    ∃ lg, a.transform_logged c way log = .ok (r.1, lg) := by
  unfold IsoPipeline.run at h
  rw [hr] at h
  dsimp only at h
  cases e : a.transform_logged c way log with
  | error x =>
    rw [e] at h
    cases x <;> cases h
  | ok v =>
    obtain ⟨o, lg⟩ := v
    rw [e] at h
    cases h
    exact ⟨lg, rfl⟩

/-- A single operation answers with its own forward or inverse. -/
theorem run_single (self : IsoPipeline α) (op) (hr : self.route = .Single op) (c : Gen.engine.Coord α)
    (way : Gen.proj.Direction) (log : Array Gen.iso19111.alternatives.LogLine) (r) (h : self.run c way log = .ok r) :
    (match way with
      | .Forward => Gen.engine.Operation.forward op c
      | .Inverse => Gen.engine.Operation.inverse op c) = .ok r.1 := by
  unfold IsoPipeline.run at h
  rw [hr] at h
  cases way
  all_goals dsimp only at h ⊢
  all_goals
    split at h
    all_goals (try split at h)
    all_goals
      obtain ⟨v, e, h⟩ := bind_eq_ok h
      cases h
      revert e
      first
        | cases Gen.engine.Operation.forward op c with
          | error x => intro e; cases e
          | ok w => intro e; cases e; rfl
        | cases Gen.engine.Operation.inverse op c with
          | error x => intro e; cases e
          | ok w => intro e; cases e; rfl

/-- For a dated pair, the answer's time is the year the normalisation writes when there is one, else the one the
operation gave from the point moved to the epoch. -/
theorem map_dated_spec (self : IsoPipeline α) (c q : Gen.engine.Coord α) (way : Gen.proj.Direction)
    (h : self.map_dated c way = .ok q) :
    ∃ out lg, self.map_undated (self.at_epoch c) way #[] = .ok (out, lg) ∧
      q = { out with t := (self.normalized_time way).getD out.t } := by
  unfold IsoPipeline.map_dated IsoPipeline.map_logged at h
  dsimp only at h
  cases e : self.map_undated (self.at_epoch c) way #[] with
  | error x =>
    rw [e] at h
    cases h
  | ok v =>
    obtain ⟨o, lg⟩ := v
    rw [e] at h
    cases h
    exact ⟨o, lg, rfl, rfl⟩

end ProjModel.Gen.proj_iso
