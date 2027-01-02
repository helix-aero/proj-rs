import ProjProofs.Iso.ChoiceTransform
import ProjProofs.Iso.ChoiceList
import ProjProofs.Iso.ChoiceLongitude

/-! # The operation used for a point holds it, or is the marked grid-free fallback -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.alternatives

open LotC

/-- The candidate `k` was taken because its area of use, read in the axes of this direction, holds the point. -/
def ByArea (self : Alternatives ℝ) (coord : Gen.engine.Coord ℝ) (way : Gen.proj.Direction) (k : ℤ) : Prop :=
  Alternatives.covers (boxOf way (Rs.idx self.items k)).1 (boxOf way (Rs.idx self.items k)).2 (self.box_point coord way)
    (self.axes way) = true

/-- The candidate `k` is the fallback: the first one of the list that needs no grid. -/
def ByFallback (self : Alternatives ℝ) (k : ℤ) : Prop :=
  ∃ (n : ℕ) (h : n < self.items.size), k = n ∧ self.items[n].grid_free = true ∧
    ∀ j, (hj : j < n) → self.items[j].grid_free = false

/-- What the log says when the fallback is taken. -/
def fallbackTail : String := " as a fallback due to lack of more appropriate operations"

/-- Every answer of `transform` comes from the pipeline of one candidate of the list, which either holds the point in
its area of use or is the grid-free fallback, and then the log says "fallback" unless it was already the current one. -/
theorem transform_area (self : Alternatives ℝ) (h1 : self.forward_index = none) (h2 : self.inverse_index = none)
    (coord : Gen.engine.Coord ℝ) (way : Gen.proj.Direction) (log : Array LogLine) (r : Gen.engine.Coord ℝ × Array LogLine)
    (h : self.transform coord way log = .ok r) :
    ∃ k : ℤ, 0 ≤ k ∧ k < self.items.size ∧ Ran self coord way k r.1 ∧
      ((ByArea self coord way k ∧ Named self k r.2 "") ∨ (ByFallback self k ∧ Named self k r.2 fallbackTail)) := by
  rcases transform_answer self coord way log r h with ⟨k, ex, inst, hk, ran, named, _⟩ | ⟨n, hn, free, first, ran, named⟩
  · obtain ⟨a, b, c, _⟩ := suggest_in_list self h1 h2 _ ex inst way k hk
    exact ⟨k, a, b, ran, Or.inl ⟨c, named⟩⟩
  · exact ⟨n, by omega, by exact_mod_cast hn, ran, Or.inr ⟨⟨n, hn, rfl, free, first⟩, named⟩⟩

/-- On a list as `new` makes it, every answer is logged under the name of the very candidate whose pipeline ran, marked
as a fallback when its area was not what chose it. -/
theorem transform_new_named (items : Array (Item ℝ)) (g : Option (Gen.network.GridContext ℝ)) (p : BestPolicy)
    (s t : SourceAxes ℝ) (f : FirstAxis) (coord : Gen.engine.Coord ℝ) (way : Gen.proj.Direction) (log : Array LogLine)
    (r : Gen.engine.Coord ℝ × Array LogLine) (h : (Alternatives.new items g p s t f).transform coord way log = .ok r) :
    ∃ k : ℤ, 0 ≤ k ∧ k < items.size ∧ Ran (Alternatives.new items g p s t f) coord way k r.1 ∧
      ((ByArea (Alternatives.new items g p s t f) coord way k ∧
          LogLine.debug (α := ℝ) ("Using coordinate operation " ++ (Rs.idx items k).name) ∈ r.2) ∨
        (ByFallback (Alternatives.new items g p s t f) k ∧
          LogLine.debug (α := ℝ) ("Using coordinate operation " ++ (Rs.idx items k).name ++ fallbackTail) ∈ r.2)) := by
  have fresh : ∀ k : ℤ, (Alternatives.new items g p s t f).current_index ≠ some k := fun k => by
    rw [(new_state items g p s t f).1]; exact nofun
  have it : (Alternatives.new items g p s t f).items = items := rfl
  obtain ⟨k, a, b, ran, c⟩ := transform_area _ rfl rfl coord way log r h
  refine ⟨k, a, b, ran, ?_⟩
  rcases c with ⟨q, n⟩ | ⟨q, n⟩
  · refine Or.inl ⟨q, ?_⟩
    have := n (fresh k)
    rwa [it, String.append_empty] at this
  · exact Or.inr ⟨q, by have := n (fresh k); rwa [it] at this⟩

/-- `(x, y)` is in the box, as it is or with a longitude brought back by `normalize_longitude` in the axis order the
candidate admits. -/
def InBox (b : Bounds ℝ) (o : DegreeOrder) (x y : ℝ) : Prop :=
  (b.min_x ≤ x ∧ x ≤ b.max_x ∧ b.min_y ≤ y ∧ y ≤ b.max_y) ∨
  (o.lon_lat = true ∧ b.min_y ≤ y ∧ y ≤ b.max_y ∧ b.min_x ≤ normalize_longitude x ∧ normalize_longitude x ≤ b.max_x) ∨
  (o.lat_lon = true ∧ b.min_x ≤ x ∧ x ≤ b.max_x ∧ b.min_y ≤ normalize_longitude y ∧ normalize_longitude y ≤ b.max_y)

theorem byArea_plain (self : Alternatives ℝ) (coord : Gen.engine.Coord ℝ) (way : Gen.proj.Direction) (k : ℤ)
    (plain : self.axes way = .Plain) :
    ByArea self coord way k ↔
      InBox (boxOf way (Rs.idx self.items k)).1 (boxOf way (Rs.idx self.items k)).2 coord.x coord.y := by
  have e : self.box_point coord way = some (coord.x, coord.y) := by unfold Alternatives.box_point; rw [plain]
  unfold ByArea InBox
  rw [e, plain, covers_plain_iff]

/-- Source read as is (geographic or projected): when no candidate's box holds the point, an answer can only be the
grid-free fallback, marked as such in the log. -/
theorem transform_outside_is_fallback (self : Alternatives ℝ) (h1 : self.forward_index = none)
    (h2 : self.inverse_index = none) (coord : Gen.engine.Coord ℝ) (way : Gen.proj.Direction) (log : Array LogLine)
    (r : Gen.engine.Coord ℝ × Array LogLine) (plain : self.axes way = .Plain)
    (outside : ∀ k : ℤ, 0 ≤ k → k < self.items.size →
      ¬ InBox (boxOf way (Rs.idx self.items k)).1 (boxOf way (Rs.idx self.items k)).2 coord.x coord.y)
    (h : self.transform coord way log = .ok r) :
    ∃ k : ℤ, ByFallback self k ∧ Ran self coord way k r.1 ∧ Named self k r.2 fallbackTail := by
  obtain ⟨k, a, b, ran, c⟩ := transform_area self h1 h2 coord way log r h
  rcases c with ⟨q, _⟩ | ⟨q, n⟩
  · exact absurd ((byArea_plain self coord way k plain).mp q) (outside k a b)
  · exact ⟨k, q, ran, n⟩

end ProjModel.Gen.iso19111.alternatives
