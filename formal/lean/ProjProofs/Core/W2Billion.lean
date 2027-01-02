import ProjProofs.Core.W2Clock
import ProjModel.Gen.bin.bench_main.billion.s21

/-! # The billion points: a thousand passes over a million -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ProjModel.W2Billion

open LotC W2Clock Gen.bin.bench_main.billion

variable {α : Type} [Num α]

/-- The buffer after `n` passes: before each one the points are put back, a little more to the east each time. -/
def w2_passes (source : Array (α × α)) (pass : Array (α × α) → Array (α × α)) : Nat → Array (α × α)
  | 0 => source
  | n + 1 => pass (refill (α := α) (w2_passes source pass n) source n)

theorem w2_refill_same (buffer source : Array (α × α)) (n : Int) (h : buffer.size = source.size) : refill (α := α) buffer source n = refill (α := α) source source n := by
  obtain ⟨a1, a2⟩ := U3Bench.u3_refill buffer source n
  obtain ⟨b1, b2⟩ := U3Bench.u3_refill source source n
  apply Array.ext
  · rw [a1, b1, h]
  · intro k h1 h2
    have e1 := a2 k (by omega)
    have e2 := b2 k (by omega)
    rw [Array.getElem?_eq_getElem h1, dite_eq_left (by omega)] at e1
    rw [Array.getElem?_eq_getElem h2, dite_eq_left (by omega)] at e2
    exact Option.some.inj (e1.trans e2.symm)

/-- A pass that keeps the number of points finds only points that `refill` has just put back: what is left at the end is the last pass over them. -/
theorem w2_passes_last (source : Array (α × α)) (pass : Array (α × α) → Array (α × α)) (same : ∀ b, (pass b).size = b.size) (n : Nat) :
    w2_passes source pass (n + 1) = pass (refill (α := α) source source n) := by
  have size : ∀ n, (w2_passes source pass n).size = source.size := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [w2_passes, same, (U3Bench.u3_refill _ source n).1, ih]
  rw [w2_passes, w2_refill_same _ _ _ (size n)]

theorem w2_seconds_from (clock : Gen.outside.Clock) (source : Array (α × α)) (pass : Array (α × α) → Array (α × α)) (n : Nat)
    (h : (n : Int) = Int.tdiv (TOTAL (α := α)) (CHUNK (α := α))) :
    seconds (α := α) clock source pass = ((Gen.outside.seconds_of (α := α) (w2_lap clock 1), w2_passes source pass n), w2_after (α := α) clock 2) := by
  unfold seconds
  rw [← h]
  dsimp only [id_pure, id_run]
  have walk : ∀ f : Int → Array (α × α) → Id (ForInStep (Array (α × α))), (∀ i b, f i b = .yield (pass (refill (α := α) b source i))) →
      Id.run (forIn (Rs.rangeI 0 n) source f) = w2_passes source pass n := by
    intro f hf
    refine range_inv 0 n (by omega) _ _ (fun i s => s = w2_passes source pass i.toNat) (fun s => s = _) rfl (by simp) ?_
    rintro i s i0 i1 rfl
    refine Or.inr ⟨_, hf _ _, ?_⟩
    have e : (i + 1).toNat = i.toNat + 1 := by omega
    rw [e, w2_passes, Int.toNat_of_nonneg i0]
  refine (w2_run (walk _ fun i b => rfl)).trans ?_
  have := w2_two (α := α) clock 0
  rw [← this]
  rfl

/-- A thousand passes between two readings of the clock, and no other reading: the points are put back before each pass, and this is in the time. -/
theorem w2_seconds (clock : Gen.outside.Clock) (source : Array (α × α)) (pass : Array (α × α) → Array (α × α)) :
    seconds (α := α) clock source pass = ((Gen.outside.seconds_of (α := α) (w2_lap clock 1), w2_passes source pass 1000), w2_after (α := α) clock 2) :=
  w2_seconds_from clock source pass 1000 (by unfold TOTAL CHUNK; decide)

/-- The two times of this library: the points one at a time, then the whole array, each over a thousand passes, the second taken after the first. -/
theorem w2_proj_rs (clock : Gen.outside.Clock) :
    proj_rs (α := α) clock =
      ((Gen.outside.seconds_of (α := α) (w2_lap clock 1), Gen.outside.seconds_of (α := α) (w2_lap clock 3)), w2_after (α := α) clock 4) := by
  unfold proj_rs
  generalize source (α := α) = points
  dsimp only [id_pure, id_run]
  rw [w2_seconds]
  dsimp only
  rw [w2_seconds]
  dsimp only
  have : w2_lap (w2_after (α := α) clock 2) 1 = w2_lap clock 3 := by
    unfold w2_lap; rw [w2_readings]; congr 2; omega
  rw [this, w2_after_add]

end ProjModel.W2Billion
