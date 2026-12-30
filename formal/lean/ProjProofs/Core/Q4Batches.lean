import ProjProofs.LemmasC
import ProjModel.Gen.engine.s02

/-! # `engine`: many points, and one by one -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.Q4Batches

open Gen.engine LotC

variable {α : Type} [Num α]

/-- What becomes of one point `c` with the mark `m`: a point that failed before is left alone, any other gets the answer of `f` or its error. -/
def Q4One (f : Coord α → Except TransformError (Coord α)) (c : Coord α) (m : Option TransformError) (c' : Coord α) (m' : Option TransformError) : Prop :=
  match m with
  | some e => c' = c ∧ m' = some e
  | none => match f c with
    | .ok out => c' = out ∧ m' = none
    | .error e => c' = c ∧ m' = some e

theorem q4_loop (f : Coord α → Except TransformError (Coord α)) (cs : Array (Coord α)) (ms : Array (Option TransformError)) (h : cs.size = ms.size)
    (g : Int → Array (Coord α) × Array (Option TransformError) → Id (ForInStep (Array (Coord α) × Array (Option TransformError))))
    (hg : ∀ i s, g i s = if (Rs.idx s.2 i).isNone = true then (match f (Rs.idx s.1 i) with
      | .ok out => pure (.yield (Rs.setIdx s.1 i out, s.2)) | .error e => pure (.yield (s.1, Rs.setIdx s.2 i (some e)))) else pure (.yield s)) :
    let r := Id.run (forIn (Rs.rangeI 0 (Int.ofNat cs.size)) (cs, ms) g)
    r.1.size = cs.size ∧ r.2.size = cs.size ∧ ∀ i : ℕ, i < cs.size → Q4One f (Rs.idx cs i) (Rs.idx ms i) (Rs.idx r.1 i) (Rs.idx r.2 i) := by
  refine range_inv 0 (Int.ofNat cs.size) (Int.natCast_nonneg _) (cs, ms) g (fun k s => s.1.size = cs.size ∧ s.2.size = cs.size ∧ ∀ i : ℕ, i < cs.size →
      ((i : Int) < k → Q4One f (Rs.idx cs i) (Rs.idx ms i) (Rs.idx s.1 i) (Rs.idx s.2 i)) ∧ (k ≤ i → Rs.idx s.1 i = Rs.idx cs i ∧ Rs.idx s.2 i = Rs.idx ms i))
    (fun r => r.1.size = cs.size ∧ r.2.size = cs.size ∧ ∀ i : ℕ, i < cs.size → Q4One f (Rs.idx cs i) (Rs.idx ms i) (Rs.idx r.1 i) (Rs.idx r.2 i))
    ⟨rfl, h.symm, fun i _ => ⟨fun q => by omega, fun _ => ⟨rfl, rfl⟩⟩⟩ (fun s hs => ⟨hs.1, hs.2.1, fun i hi => (hs.2.2 i hi).1 (Int.ofNat_lt.2 hi)⟩) ?_
  rintro k ⟨c, m⟩ hk hn ⟨h1, h2, h3⟩
  right
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  have hn : n < cs.size := by have : (n : Int) < (cs.size : Int) := hn; omega
  dsimp only at h1 h2 h3
  obtain ⟨-, h4⟩ := h3 n hn
  obtain ⟨e1, e2⟩ := h4 (le_refl _)
  rw [hg]
  dsimp only
  have other : ∀ (c' : Array (Coord α)) (m' : Array (Option TransformError)), c'.size = cs.size → m'.size = cs.size →
      (∀ i : ℕ, i ≠ n → Rs.idx c' i = Rs.idx c i ∧ Rs.idx m' i = Rs.idx m i) → Q4One f (Rs.idx cs n) (Rs.idx ms n) (Rs.idx c' n) (Rs.idx m' n) →
      (c'.size = cs.size ∧ m'.size = cs.size ∧ ∀ i : ℕ, i < cs.size →
      ((i : Int) < (n : Int) + 1 → Q4One f (Rs.idx cs i) (Rs.idx ms i) (Rs.idx c' i) (Rs.idx m' i)) ∧ ((n : Int) + 1 ≤ i → Rs.idx c' i = Rs.idx cs i ∧ Rs.idx m' i = Rs.idx ms i)) := by
    intro c' m' s1 s2 same here
    refine ⟨s1, s2, fun i hi => ⟨fun q => ?_, fun q => ?_⟩⟩
    · by_cases hin : i = n
      · subst hin; exact here
      · obtain ⟨a, b⟩ := same i hin
        rw [a, b]; exact (h3 i hi).1 (by omega)
    · obtain ⟨a, b⟩ := same i (by omega)
      rw [a, b]; exact (h3 i hi).2 (by omega)
  split
  · next hm =>
    have hm : Rs.idx ms n = none := by rw [← e2]; simpa using hm
    split
    · next out ho =>
      refine ⟨_, rfl, other _ _ (by simp [h1]) h2 (fun i hi => ⟨?_, rfl⟩) ?_⟩
      · rw [idx_setIdx _ _ _ _ (by omega) (by omega) (by simp; omega), ite_eq_right (by omega)]
      · rw [idx_setIdx _ _ _ _ (by omega) (by omega) (by simp; omega), ite_eq_left rfl]
        rw [e1] at ho
        unfold Q4One; rw [hm, e2, hm]; simp [ho]
    · next e ho =>
      refine ⟨_, rfl, other _ _ h1 (by simp [h2]) (fun i hi => ⟨rfl, ?_⟩) ?_⟩
      · rw [idx_setIdx _ _ _ _ (by omega) (by omega) (by simp; omega), ite_eq_right (by omega)]
      · rw [idx_setIdx _ _ _ _ (by omega) (by omega) (by simp; omega), ite_eq_left rfl]
        rw [e1] at ho
        unfold Q4One; rw [hm]; simp [ho, e1]
  · next hm =>
    refine ⟨_, rfl, other _ _ h1 h2 (fun i _ => ⟨rfl, rfl⟩) ?_⟩
    rw [e1, e2]
    rw [e2] at hm
    unfold Q4One
    cases hq : Rs.idx ms n with
    | none => rw [hq] at hm; exact absurd rfl hm
    | some e => exact ⟨rfl, rfl⟩

/-- A step that has no vectors of its own: an ordinary projection, the automatic transverse Mercator, a longitude and latitude, or a geocentric identity. -/
inductive Q4Plain : Step α → Prop
  | classic (f k) : Q4Plain (classic_step f k)
  | auto (f e a l x y r) : Q4Plain (native_auto f e a l x y r)
  | longlat (s : LongLat α) : Q4Plain s.toStep
  | geocent (s : GeocentIdentity α) : Q4Plain s.toStep

/-- Many points through an operation without vectors are the same points one by one, both ways: a point that failed before is not touched, and any
other gets the answer or the error it would get alone. -/
theorem q4_operation_batches (op : Operation α) (hp : Q4Plain op.step) (cs : Array (Coord α)) (ms : Array (Option TransformError)) (h : cs.size = ms.size) :
    (∀ i : ℕ, i < cs.size → Q4One op.forward (Rs.idx cs i) (Rs.idx ms i) (Rs.idx (op.forward_batch cs ms).1 i) (Rs.idx (op.forward_batch cs ms).2 i)) ∧
      (∀ i : ℕ, i < cs.size → Q4One op.inverse (Rs.idx cs i) (Rs.idx ms i) (Rs.idx (op.inverse_batch cs ms).1 i) (Rs.idx (op.inverse_batch cs ms).2 i)) := by
  have mn : Rs.imin (Int.ofNat cs.size) (Int.ofNat ms.size) = Int.ofNat cs.size := by rw [h]; unfold Rs.imin; simp
  have fw : ∀ s : Step α, ∀ i : ℕ, i < cs.size → Q4One s.forward (Rs.idx cs i) (Rs.idx ms i) (Rs.idx (s.forward_batch' cs ms).1 i) (Rs.idx (s.forward_batch' cs ms).2 i) := by
    intro s i hi
    unfold Step.forward_batch'
    dsimp only
    rw [mn]
    refine (q4_loop s.forward cs ms h _ ?_).2.2 i hi
    intro i t
    split <;> [skip; rfl]
    cases s.forward (Rs.idx t.1 i) <;> rfl
  have iv : ∀ s : Step α, ∀ i : ℕ, i < cs.size → Q4One s.inverse (Rs.idx cs i) (Rs.idx ms i) (Rs.idx (s.inverse_batch' cs ms).1 i) (Rs.idx (s.inverse_batch' cs ms).2 i) := by
    intro s i hi
    unfold Step.inverse_batch'
    dsimp only
    rw [mn]
    refine (q4_loop s.inverse cs ms h _ ?_).2.2 i hi
    intro i t
    split <;> [skip; rfl]
    cases s.inverse (Rs.idx t.1 i) <;> rfl
  obtain ⟨step, name, ctx, ps⟩ := op
  cases hp <;> exact ⟨fw _, iv _⟩

end ProjModel.Q4Batches
