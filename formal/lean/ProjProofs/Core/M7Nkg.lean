import ProjProofs.LemmasA
import ProjProofs.Reals
import ProjModel.Gen.engine.nkg.s03
import ProjModel.Gen.engine.nkg.s08

/-! # The Nordic chains: the direction of each link, and what is refused -/

namespace ProjModel.Gen.engine.nkg

open ProjModel.LotA

variable {α : Type} [Num α]

theorem m7_extra_keys (n : String) : extra_keys (α := α) n = some #["code"] ↔ n = "nkg" := by
  unfold extra_keys
  split <;> simp_all

/-- Turning a direction round changes it, and doing it twice gives it back. -/
theorem m7_flip (s : Sense) : flip (α := α) s ≠ s ∧ flip (α := α) (flip (α := α) s) = s := by
  cases s <;> exact ⟨by unfold flip; decide, rfl⟩

/-- A chain walked backwards twice is the chain: every link keeps its numbers, only its direction changes. -/
theorem m7_with_sense (l : Link α) :
    Link.with_sense l .Forward = l ∧ Link.with_sense (Link.with_sense l .Reverse) .Reverse = l := by
  refine ⟨rfl, ?_⟩
  cases l with
  | Helmert s x => cases s <;> rfl
  | Proj s x => cases s <;> rfl

/-- Only the word `reverse`, in any case, turns a step round; anything else, or nothing, is forward. -/
theorem m7_sense_of (d : Option String) :
    sense_of (α := α) d = .Reverse ↔ ∃ t, d = some t ∧ Rs.eqIgnoreCase t "reverse" = true := by
  unfold sense_of
  cases d with
  | none => simp
  | some t => by_cases h : Rs.eqIgnoreCase t "reverse" = true <;> simp [h]

/-- The geocentric methods read are seven; any other code is refused instead of being given a sign at random. -/
theorem m7_geocentric_convention (m : Int) :
    (geocentric_convention (α := α) m = .ok .PositionVector ↔ m = 1031 ∨ m = 1033 ∨ m = 1053 ∨ m = 1065) ∧
    (geocentric_convention (α := α) m = .ok .CoordinateFrame ↔ m = 1032 ∨ m = 1056 ∨ m = 1066) := by
  unfold geocentric_convention
  constructor <;> split <;> simp_all

/-- A shift has rates exactly when one of its seven rates is not zero, over the reals. -/
theorem m7_rated_iff (s : Shift ℝ) :
    Shift.rated s = false ↔ s.dx = 0 ∧ s.dy = 0 ∧ s.dz = 0 ∧ s.drx = 0 ∧ s.dry = 0 ∧ s.drz = 0 ∧ s.ds = 0 := by
  unfold Shift.rated
  simp only [num_eq, lit0, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_not]
  tauto

/-- A pivot counts as given only when one of its coordinates is there and is not zero. -/
theorem m7_pivot_set_iff (px py pz : Option ℝ) :
    pivot_set px py pz = false ↔ (∀ v, px = some v → v = 0) ∧ (∀ v, py = some v → v = 0) ∧
      (∀ v, pz = some v → v = 0) := by
  unfold pivot_set
  simp only [num_eq, lit0, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_not]
  cases px <;> cases py <;> cases pz <;> simp [and_assoc]

/-- Without both the authority and the code of a unit there is no factor, and the base is not asked. -/
theorem m7_unit_factor (c : outside.Connection α) (a k : Option String) (h : a = none ∨ k = none) :
    unit_factor c a k = .ok none := by
  unfold unit_factor
  rcases h with rfl | rfl
  · rfl
  · cases a <;> rfl

/-- A real number that is not whole, or not finite, is never taken for a code. -/
theorem m7_whole_i64 (v : α) (h : Num.isFinite v = false ∨ ¬ Num.eq (v - Num.trunc v) (0.0 : α)) :
    whole_i64 v = none ∧ whole_real v = none := by
  have e : whole_i64 v = none := by
    unfold whole_i64
    rcases h with h | h <;> simp [h, Id.run, pure]
  exact ⟨e, by unfold whole_real; rw [e]; rfl⟩

/-- A definition whose text has `grids=` needs a grid, whatever the operation. -/
theorem m7_needs_grid (d : String) (h : Rs.contains (Rs.lower d) (Rs.pStr "grids=") = true) :
    needs_grid (α := α) d = true := by
  unfold needs_grid
  simp [h, Id.run, pure]

/-- A chain goes from Cartesian points to Cartesian points. -/
theorem m7_chain_kinds (c : Chain α) :
    Chain.input_kind c = .Cartesian ∧ Chain.output_kind c = .Cartesian := ⟨rfl, rfl⟩

/-- One link walked one way is the link turned round, walked the other way. -/
theorem m7_baked_turned (s : Sense) (x : Shift α) (c : engine.Coord α) :
    Baked.inverse (.Helmert s x) c = Baked.forward (.Helmert (flip (α := α) s) x) c ∧
    Baked.forward (.Helmert s x) c = Baked.inverse (.Helmert (flip (α := α) s) x) c := by
  cases s <;> exact ⟨rfl, rfl⟩

/-- A chain without a link moves nothing, in either direction. -/
theorem m7_empty_chain (a es : α) (c : engine.Coord α) :
    Chain.forward ⟨#[], a, es⟩ c = .ok c ∧ Chain.inverse ⟨#[], a, es⟩ c = .ok c := by
  constructor
  · unfold Chain.forward; simp [pure, Except.pure]
  · unfold Chain.inverse; simp [pure, Except.pure]

end ProjModel.Gen.engine.nkg
