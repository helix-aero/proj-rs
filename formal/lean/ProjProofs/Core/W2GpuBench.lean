import ProjProofs.Core.W2Clock
import ProjModel.Gen.bin.gpu_bench_main

/-! # The GPU bench: its points, and the times of the processor that it compares with -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ProjModel.W2GpuBench

open LotC W2Clock Gen.bin.gpu_bench_main

variable {α : Type} [Num α]

/-- The points are given back in the place they had: their images when `project_array` succeeds, themselves when it refuses. -/
theorem w2_cpu (proj : Gen.proj.Proj α) (points : Array (α × α)) (way : Gen.proj.Direction) :
    (∀ done images, proj.project_array (α := α) points (decide (way = .Inverse)) = .ok (done, images) → cpu (α := α) proj points way = images) ∧
    (∀ e, proj.project_array (α := α) points (decide (way = .Inverse)) = .error e → cpu (α := α) proj points way = points) := by
  unfold cpu
  dsimp only [id_pure, id_run]
  constructor
  · intro d i h; rw [h]
  · intro e h; rw [h]

/-- As many points as asked, the given ones in order and again from the first; none of them is given when there is no point to take, where Rust panics. -/
theorem w2_cycle (points : Array (α × α)) (count : Int) :
    (cycle (α := α) points count).size = count.toNat ∧
    ∀ k (h : k < (cycle (α := α) points count).size) (some' : 0 < points.size), (cycle (α := α) points count)[k] = points[k % points.size]'(Nat.mod_lt _ some') := by
  unfold cycle
  refine ⟨by simp [Rs.rangeI], fun k h some' => ?_⟩
  simp only [Array.getElem_map, rangeI_get, zero_add]
  have e : (Int.tmod (k : Int) (Int.ofNat points.size)).toNat = k % points.size := by
    show (Int.tmod (k : Int) (points.size : Int)).toNat = _
    rw [Int.tmod_eq_emod_of_nonneg (by omega)]
    omega
  rw [idx_eq _ _ (by rw [e]; exact Nat.mod_lt _ some')]
  simp only [e]

/-- The points of a case: those of `scatter` in its area, as they are for a forward case; for an inverse one, what the forward way makes of them. -/
theorem w2_inputs (case : Case α) (count : Int) :
    inputs (α := α) case count =
      if case.way = .Forward then scatter (α := α) count case.area
      else cpu (α := α) ((Gen.proj.Proj.new_known_crs (α := α) case.from' case.to none).toOption.getD default) (scatter (α := α) count case.area) .Forward := by
  unfold inputs
  dsimp only [id_pure, id_run]

/-- The smallest of three times. -/
def w2_best (a b c : α) : α := Num.min (Num.min (Num.min 1.7976931348623157e308 a) b) c

/-- The times of the processor, and what it makes of the points. The first points, 200000 at most, go one at a time between the readings 0 and 1 of the clock.
The array goes whole three times, then in pieces three times, one piece for each core and the last one shorter: each time counts from the points as they were,
and the smallest of the three stays. The images are those of `cpu` on all the points, then those of `cpu` on each piece, one after the other. -/
theorem w2_cpu_times (clock : Gen.outside.Clock) (proj : Gen.proj.Proj α) (points : Array (α × α)) (way : Gen.proj.Direction) :
    let lap := fun n => Gen.outside.seconds_of (α := α) (w2_lap clock n)
    let cores := (Gen.outside.cores (α := α)).getD 1
    let pieces := Rs.chunksUp points (Int.tdiv ((points.size : Int) + cores - 1) cores)
    cpu_times (α := α) clock proj points way =
      (({ scalar := ns_per_point (α := α) (lap 1) (min points.size 200000 : Nat), array := ns_per_point (α := α) (w2_best (lap 3) (lap 5) (lap 7)) points.size,
          threads := ns_per_point (α := α) (w2_best (lap 9) (lap 11) (lap 13)) points.size, thread_count := cores },
        cpu (α := α) proj points way, (pieces.toList.flatMap fun piece => (cpu (α := α) proj piece way).toList).toArray), w2_after (α := α) clock 14) ∧ 0 < cores := by
  intro lap cores pieces
  refine ⟨?_, by
    show (0 : Int) < (Rs.World.cores.map fun others => Int.ofNat others + 1).getD 1
    cases Rs.World.cores with
    | none => decide
    | some others => simp only [Option.map_some, Option.getD_some, Int.ofNat_eq_natCast]; omega⟩
  have L : ∀ n, lap (n + 1) = Gen.outside.seconds_of (α := α) ((Gen.outside.Clock.read (α := α) (w2_after (α := α) clock (n + 1))).1 - (Gen.outside.Clock.read (α := α) (w2_after (α := α) clock n)).1) :=
    fun n => by rw [w2_two (α := α) clock n]
  have few : (Rs.slice points 0 (Rs.imin (Int.ofNat points.size) 200000)).size = min points.size 200000 := by
    unfold Rs.slice Rs.imin
    simp only [Array.size_extract, Int.ofNat_eq_natCast]
    omega
  have made : ∀ (l : List (Array (α × α))) (b : Array (α × α)), Id.run (forIn l b fun piece b => (ForInStep.yield (b ++ cpu (α := α) proj piece way) : Id _)) =
      b ++ (l.flatMap fun piece => (cpu (α := α) proj piece way).toList).toArray := by
    intro l
    induction l with
    | nil => intro b; simp
    | cons p l ih =>
      intro b
      rw [List.forIn_cons]
      refine (ih _).trans ?_
      rw [← Array.toList_inj]; simp
  have made' : ∀ a : Array (Array (α × α)), (forIn a #[] fun piece b => (ForInStep.yield (b ++ cpu (α := α) proj piece way) : Id _) : Id (Array (α × α))) =
      pure (a.toList.flatMap fun piece => (cpu (α := α) proj piece way).toList).toArray := by
    intro a
    have := made a.toList #[]
    rw [Array.forIn_toList, Array.empty_append] at this
    exact this
  unfold cpu_times
  dsimp only [id_pure, id_run]
  rw [few]
  have three : Rs.rangeI 0 3 = #[0, 1, 2] := by
    rw [rangeI_cons 0 3 (by decide), rangeI_cons _ 3 (by decide), rangeI_cons _ 3 (by decide), rangeI_nil _ 3 (by decide)]; rfl
  rw [three]
  refine (w2_run rfl).trans ?_
  simp only [List.forIn_toArray, List.forIn_cons, List.forIn_nil]
  simp only [made']
  rw [L 0, L 2, L 4, L 6, L 8, L 10, L 12]
  rfl

end ProjModel.W2GpuBench
