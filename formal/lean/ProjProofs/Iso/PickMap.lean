import ProjProofs.Iso.ChoiceEpoch
import ProjProofs.Iso.ChoiceTransform
import ProjProofs.Iso.ChoiceList

/-! # `proj_iso`: what a pair with several candidates returns to the caller of `map` -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.proj_iso

open LotC ProjModel.Gen.iso19111.alternatives

theorem at_epoch_untimed (self : IsoPipeline ℝ) (c : Gen.engine.Coord ℝ) (h : self.times = none) : self.at_epoch c = c := by
  unfold IsoPipeline.at_epoch
  rw [h]; rfl

theorem transform_of_logged (a : Alternatives ℝ) (c : Gen.engine.Coord ℝ) (way : Gen.proj.Direction)
    (log : Array LogLine) (r) (h : a.transform_logged c way log = .ok r) : a.transform c way log = .ok r := by
  unfold Alternatives.transform_logged at h
  cases e : a.transform c way log with
  | error x => simp [e, Except.map, bind, Except.bind] at h
  | ok v =>
    obtain ⟨o, l⟩ := v
    simp [e, Except.map, bind, Except.bind, pure, Except.pure] at h
    rw [← h]

/-- `map` answers, up to the time, with what `map_undated` gives for the point moved to the epoch. -/
theorem map_via_undated (self : IsoPipeline ℝ) (c q : Gen.engine.Coord ℝ) (way : Gen.proj.Direction)
    (h : self.map c way = .ok q) :
    ∃ out lg, self.map_undated (self.at_epoch c) way #[] = .ok (out, lg) ∧ q.x = out.x ∧ q.y = out.y ∧ q.z = out.z := by
  unfold IsoPipeline.map at h
  cases ht : self.times with
  | some t =>
    rw [ht] at h
    simp only [Option.isSome_some, if_true] at h
    obtain ⟨out, lg, e, rfl⟩ := map_dated_spec self c q way h
    exact ⟨out, lg, e, rfl, rfl, rfl⟩
  | none =>
    rw [ht] at h
    simp only [Option.isSome_none, Bool.false_eq_true, if_false] at h
    rw [at_epoch_untimed self c ht]
    cases e : self.map_undated c way #[] with
    | error x => rw [e] at h; cases h
    | ok v =>
      rw [e] at h
      obtain ⟨o, l⟩ := v
      cases h
      exact ⟨_, _, rfl, rfl, rfl, rfl⟩

/-- For a pair with several candidates, the coordinates `map` returns are those of the pipeline of one candidate of the
list, run on the point in pipeline order. That candidate's area of use holds that point, or it is the first candidate
that needs no grid. -/
theorem map_alternatives_area (self : IsoPipeline ℝ) (a) (hr : self.route = .Alternatives a)
    (h1 : a.forward_index = none) (h2 : a.inverse_index = none) (c q : Gen.engine.Coord ℝ) (way : Gen.proj.Direction)
    (h : self.map c way = .ok q) :
    let ends := match way with
      | .Forward => (self.source, self.target)
      | .Inverse => (self.target, self.source)
    let p := ends.1.in_pipeline_order (self.at_epoch c)
    ∃ (k : ℤ) (out : Gen.engine.Coord ℝ), 0 ≤ k ∧ k < a.items.size ∧ Ran a p way k out ∧
      (Alternatives.covers (boxOf way (Rs.idx a.items k)).1 (boxOf way (Rs.idx a.items k)).2 (a.box_point p way)
          (a.axes way) = true ∨
        ∃ (n : ℕ) (hn : n < a.items.size), k = n ∧ a.items[n].grid_free = true ∧
          ∀ j, (hj : j < n) → a.items[j].grid_free = false) ∧
      q.x = (ends.2.in_pipeline_order out).x ∧ q.y = (ends.2.in_pipeline_order out).y ∧
      q.z = (ends.2.in_pipeline_order out).z := by
  intro ends p
  obtain ⟨o, lg, e, x, y, z⟩ := map_via_undated self c q way h
  obtain ⟨out, er, ho⟩ := map_undated_spec self (self.at_epoch c) way #[] (o, lg) e
  obtain ⟨lg', et⟩ := run_alternatives self a hr p way #[] (out, lg) er
  have t := transform_of_logged a p way #[] _ et
  dsimp only at ho
  rw [ho] at x y z
  rcases transform_answer a p way #[] _ t with ⟨k, ex, inst, hk, ran, _, _⟩ | ⟨n, hn, free, first, ran, _⟩
  · obtain ⟨b0, b1, cov, _⟩ := suggest_in_list a h1 h2 _ ex inst way k hk
    exact ⟨k, out, b0, b1, ran, Or.inl cov, x, y, z⟩
  · exact ⟨n, out, by omega, by exact_mod_cast hn, ran, Or.inr ⟨n, hn, rfl, free, first⟩, x, y, z⟩

end ProjModel.Gen.proj_iso
