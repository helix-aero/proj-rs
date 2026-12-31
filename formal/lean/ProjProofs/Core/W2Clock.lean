import ProjProofs.Core.U3Bench
import ProjModel.Gen.bin.bench_main.s01

/-! # The stopwatch of the bench: how often the work runs, and which readings of the clock make the time -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ProjModel.W2Clock

open LotC Gen.bin.bench_main

variable {α : Type} [Num α]

/-- The clock once it was read `n` times more. -/
def w2_after (c : Gen.outside.Clock) (n : Nat) : Gen.outside.Clock := (fun c => (Gen.outside.Clock.read (α := α) c).2)^[n] c

theorem w2_after_succ (c : Gen.outside.Clock) (n : Nat) : w2_after (α := α) c (n + 1) = (Gen.outside.Clock.read (α := α) (w2_after (α := α) c n)).2 :=
  Function.iterate_succ_apply' _ _ _

theorem w2_after_add (c : Gen.outside.Clock) (n m : Nat) : w2_after (α := α) (w2_after (α := α) c n) m = w2_after (α := α) c (n + m) := by
  unfold w2_after; rw [← Function.iterate_add_apply, Nat.add_comm]

theorem w2_readings (c : Gen.outside.Clock) (n : Nat) : (w2_after (α := α) c n).readings = c.readings + n := by
  induction n with
  | zero => simp [w2_after]
  | succ n ih => rw [w2_after_succ]; show (w2_after (α := α) c n).readings + 1 = _; rw [ih]; push_cast; ring

/-- The clock never goes back. -/
theorem w2_forward (c : Gen.outside.Clock) (n : Nat) : c.at' ≤ (w2_after (α := α) c n).at' := by
  induction n with
  | zero => simp [w2_after]
  | succ n ih =>
    rw [w2_after_succ]
    show _ ≤ (w2_after (α := α) c n).at' + Int.ofNat (Rs.World.ticks _)
    have : (0 : Int) ≤ Int.ofNat (Rs.World.ticks (w2_after (α := α) c n).readings) := Int.natCast_nonneg _
    omega

/-- The nanoseconds that pass before the reading number `n` of a clock, counted from 0. -/
def w2_lap (c : Gen.outside.Clock) (n : Nat) : Int := Int.ofNat (Rs.World.ticks (c.readings + n))

/-- Two readings one after the other differ by the lap between them. -/
theorem w2_two (c : Gen.outside.Clock) (n : Nat) :
    (Gen.outside.Clock.read (α := α) (w2_after (α := α) c (n + 1))).1 - (Gen.outside.Clock.read (α := α) (w2_after (α := α) c n)).1 = w2_lap c (n + 1) := by
  have h := w2_readings (α := α) c (n + 1)
  show (w2_after (α := α) c (n + 1)).at' + Int.ofNat (Rs.World.ticks (w2_after (α := α) c (n + 1)).readings) - _ = _
  rw [h, w2_after_succ]
  show (Gen.outside.Clock.read (α := α) (w2_after (α := α) c n)).1 + _ - (Gen.outside.Clock.read (α := α) (w2_after (α := α) c n)).1 = _
  unfold w2_lap
  omega

/-- The nanoseconds per point of the run number `r` of the trial number `t`. -/
def w2_sample (c : Gen.outside.Clock) (count : Int) (t r : Nat) : α :=
  Gen.outside.seconds_of (α := α) (w2_lap c (22 * t + 2 * r + 1)) * 1.0e9 / Num.ofInt count

/-- The median of the eleven runs of the trial number `t`. -/
def w2_trial (c : Gen.outside.Clock) (count : Int) (t : Nat) : α := (median ((Array.range 11).map (w2_sample (α := α) c count t))).1

/-- The time the bench gives: the median of the medians of three trials. -/
def w2_time (c : Gen.outside.Clock) (count : Int) : α := (median ((Array.range 3).map (w2_trial (α := α) c count))).1

theorem w2_fill {β : Type} [Inhabited β] (n : Nat) (a : Array β) (h : a.size = n) (f : Nat → β) (g : ∀ k, k < n → a[k]? = some (f k)) : a = (Array.range n).map f := by
  apply Array.ext
  · simp [h]
  · intro i h1 h2
    have := g i (by omega)
    rw [Array.getElem?_eq_getElem h1] at this
    simpa using Option.some.inj this

theorem w2_run {β γ : Type} {x : Id β} {v : β} {k : β → Id γ} (h : Id.run x = v) : (x >>= k) = k v := congrArg k h

/-- The work runs thirty six times, each run on what the run before left: three trials of a first run that no one times and eleven that are timed. The clock
is read sixty six times, just before and just after each timed run, and the answer is the median of the three medians. -/
theorem w2_time_stable {S : Type} [Inhabited S] (clock : Gen.outside.Clock) (count : Int) (state : S) (run : S → S) :
    time_stable (α := α) clock count state run = ((w2_time (α := α) clock count, run^[36] state), w2_after (α := α) clock 66) := by
  have inner : ∀ (c : Gen.outside.Clock) (t : Nat) (s0 : S) (f : Int → Gen.outside.Clock × S × Array α → Id (ForInStep (Gen.outside.Clock × S × Array α))),
      (∀ i s, 0 ≤ i → f i s = .yield ((w2_after (α := α) s.1 2), run s.2.1, Rs.setIdx s.2.2 i
        (Gen.outside.seconds_of (α := α) (w2_lap s.1 1) * 1.0e9 / Num.ofInt count))) →
      Id.run (forIn (Rs.rangeI 0 11) (w2_after (α := α) c (22 * t), s0, Array.replicate 11 (0.0 : α)) f) =
        (w2_after (α := α) c (22 * t + 22), run^[11] s0, (Array.range 11).map (w2_sample (α := α) c count t)) := by
    intro c t s0 f hf
    refine range_inv 0 11 (by omega) _ _
      (fun i s => s.1 = w2_after (α := α) c (22 * t + 2 * i.toNat) ∧ s.2.1 = run^[i.toNat] s0 ∧ s.2.2.size = 11 ∧
        ∀ k, k < i.toNat → s.2.2[k]? = some (w2_sample (α := α) c count t k))
      (fun s => s = _) ?_ ?_ ?_
    · exact ⟨rfl, rfl, by simp, fun k h => by simp at h⟩
    · rintro ⟨s1, s2, s3⟩ ⟨h1, h2, h3, h4⟩
      dsimp only at h1 h2 h3 h4
      rw [h1, h2, w2_fill 11 s3 h3 _ h4]; rfl
    · rintro i ⟨s1, s2, s3⟩ i0 i1 ⟨h1, h2, h3, h4⟩
      dsimp only at h1 h2 h3 h4
      refine Or.inr ⟨_, hf _ _ i0, ?_⟩
      have e : (i + 1).toNat = i.toNat + 1 := by omega
      dsimp only
      rw [e]
      refine ⟨by rw [h1, w2_after_add]; congr 1, by rw [h2, Function.iterate_succ_apply'], by simp [Rs.setIdx, h3], fun k h => ?_⟩
      unfold Rs.setIdx
      rw [Array.getElem?_setIfInBounds]
      by_cases q : i.toNat = k
      · subst q
        rw [ite_eq_left rfl, ite_eq_left (by omega)]
        unfold w2_sample w2_lap
        rw [h1, w2_readings]
        push_cast
        rw [add_assoc]
      · rw [ite_eq_right q]
        exact h4 k (by omega)
  unfold time_stable TRIALS REPEATS
  dsimp only [id_pure, id_run]
  rw [show Int.toNat 3 = 3 from rfl, show Int.toNat 11 = 11 from rfl]
  have last : ∀ (f : Int → Gen.outside.Clock × S × Array α → Id (ForInStep (Gen.outside.Clock × S × Array α))) (Q : Gen.outside.Clock × S × Array α → Prop),
      (∀ i s, 0 ≤ i → i < 3 → ∀ s1 s2 s3, s = (s1, s2, s3) → s1 = w2_after (α := α) clock (22 * i.toNat) →
        f i s = .yield (w2_after (α := α) clock (22 * i.toNat + 22), run^[11] (run s2), Rs.setIdx s3 i (w2_trial (α := α) clock count i.toNat))) →
      Q (w2_after (α := α) clock 66, run^[36] state, (Array.range 3).map (w2_trial (α := α) clock count)) →
      Q (Id.run (forIn (Rs.rangeI 0 3) (clock, state, Array.replicate 3 (0.0 : α)) f)) := by
    intro f Q hf hQ
    refine range_inv 0 3 (by omega) _ _
      (fun i s => s.1 = w2_after (α := α) clock (22 * i.toNat) ∧ s.2.1 = run^[12 * i.toNat] state ∧ s.2.2.size = 3 ∧
        ∀ k, k < i.toNat → s.2.2[k]? = some (w2_trial (α := α) clock count k)) Q ?_ ?_ ?_
    · exact ⟨rfl, rfl, by simp, fun k h => by simp at h⟩
    · rintro ⟨s1, s2, s3⟩ ⟨h1, h2, h3, h4⟩
      dsimp only at h1 h2 h3 h4
      rw [h1, h2, w2_fill 3 s3 h3 _ h4]
      exact hQ
    · rintro i ⟨s1, s2, s3⟩ i0 i1 ⟨h1, h2, h3, h4⟩
      dsimp only at h1 h2 h3 h4
      refine Or.inr ⟨_, hf _ _ i0 i1 _ _ _ rfl h1, ?_⟩
      have e : (i + 1).toNat = i.toNat + 1 := by omega
      dsimp only
      rw [e]
      refine ⟨by congr 1, ?_, by simp [Rs.setIdx, h3], fun k h => ?_⟩
      · rw [h2, ← Function.iterate_succ_apply, ← Function.iterate_add_apply, show 12 * (i.toNat + 1) = Nat.succ 11 + 12 * i.toNat by omega]
      · unfold Rs.setIdx
        rw [Array.getElem?_setIfInBounds]
        by_cases q : i.toNat = k
        · subst q
          rw [ite_eq_left rfl, ite_eq_left (by omega)]
        · rw [ite_eq_right q]
          exact h4 k (by omega)
  obtain ⟨v, hv⟩ : ∃ v, v = (w2_after (α := α) clock 66, run^[36] state, (Array.range 3).map (w2_trial (α := α) clock count)) := ⟨_, rfl⟩
  rw [← hv] at last
  refine ProjModel.U3Bench.u3_loop (Q := fun s => s = v) (last _ (fun s => s = v) ?_ rfl) ?_
  · rintro i _ i0 i1 s1 s2 s3 rfl rfl
    refine w2_run (inner clock i.toNat (run s2) _ ?_)
    rintro j ⟨c1, c2, c3⟩ j0
    have := w2_two (α := α) c1 0
    show ForInStep.yield (_, _, Rs.setIdx c3 j (Gen.outside.seconds_of (α := α) ((Gen.outside.Clock.read (α := α) (w2_after (α := α) c1 (0 + 1))).1 - (Gen.outside.Clock.read (α := α) (w2_after (α := α) c1 0)).1) * _ / _)) = _
    rw [this]
    rfl
  · rintro s rfl; rw [hv]; rfl

/-- Over the reals no time is under zero, for one point or more. -/
theorem w2_real_time (c : Gen.outside.Clock) (count : Int) (h : 0 < count) : 0 ≤ w2_time (α := ℝ) c count := by
  have mem : ∀ (n : Nat) (f : Nat → ℝ), 0 < n → (∀ k, 0 ≤ f k) → 0 ≤ (median ((Array.range n).map f)).1 := by
    intro n f hn hf
    obtain ⟨-, p, e⟩ := ProjModel.U3Bench.u3_median ((Array.range n).map f)
    rw [e]
    have sz : (median ((Array.range n).map f)).2.size = n := by
      have := p.length_eq; simpa using this
    have b : ((((Array.range n).map f).size : Int) / 2).toNat < (median ((Array.range n).map f)).2.size := by
      rw [sz]; simp; omega
    rw [idx_eq _ _ b]
    have q := p.mem_iff.1 (Array.mem_toList_iff.2 (Array.getElem_mem b))
    simp only [Array.mem_toList_iff, Array.mem_map] at q
    obtain ⟨k, -, q⟩ := q
    rw [← q]; exact hf k
  refine mem 3 _ (by norm_num) fun t => mem 11 _ (by norm_num) fun r => ?_
  unfold w2_sample Gen.outside.seconds_of w2_lap
  show (0 : ℝ) ≤ ((Int.ofNat _ : ℤ) : ℝ) / (1.0e9 : ℝ) * (1.0e9 : ℝ) / ((count : ℤ) : ℝ)
  have : (0 : ℝ) < (count : ℝ) := by exact_mod_cast h
  have : (0 : ℝ) ≤ ((Int.ofNat (Rs.World.ticks (c.readings + ↑(22 * t + 2 * r + 1))) : ℤ) : ℝ) := by exact Int.cast_nonneg (Int.natCast_nonneg _)
  positivity

/-- `per_point` gives the time of `time_stable` for as many points as there are, and leaves the clock sixty six readings on: the values that the work gives
are in no time. -/
theorem w2_per_point {T : Type} [Inhabited T] (clock : Gen.outside.Clock) (points : Array T) (op : T → α) :
    per_point (α := α) clock points op = (w2_time (α := α) clock points.size, w2_after (α := α) clock 66) := by
  unfold per_point
  dsimp only [id_pure, id_run]
  rw [w2_time_stable]; simp only [Int.ofNat_eq_natCast]

/-- `time_batch` runs the batch thirty six times on the same points, each time on the two outputs of the time before, and gives back the last ones. -/
theorem w2_time_batch (clock : Gen.outside.Clock) (batch : Array α → Array α → Array α × Array α → Array α × Array α) (points out : Array α × Array α) :
    time_batch (α := α) clock batch points out =
      ((w2_time (α := α) clock points.1.size, (batch points.1 points.2)^[36] out), w2_after (α := α) clock 66) := by
  unfold time_batch
  dsimp only [id_pure, id_run]
  rw [w2_time_stable]; simp only [Int.ofNat_eq_natCast]

/-- Two cases are added at the end, `name_forward` then `name_inverse`: the first over all the points, the second over the images of the points that have
one, timed after the first. -/
theorem w2_scalar_pair (clock : Gen.outside.Clock) (cases : Array (String × α)) (name : String) (points : Array (α × α))
    (forward : α × α → Option (Gen.coord.Projected α)) (inverse : Gen.coord.Projected α → Option α) :
    scalar_pair (α := α) clock cases name points forward inverse =
      (w2_after (α := α) clock 132,
        cases ++ #[(name ++ "_forward", w2_time (α := α) clock points.size),
          (name ++ "_inverse", w2_time (α := α) (w2_after (α := α) clock 66) (points.filterMap forward).size)]) := by
  unfold scalar_pair
  dsimp only [id_pure, id_run]
  rw [w2_per_point]
  dsimp only
  rw [w2_per_point, w2_after_add]
  refine Prod.ext rfl ?_
  rw [← Array.toList_inj]
  simp

end ProjModel.W2Clock
