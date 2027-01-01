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

/-- The points that an operation refuses before its step: one that failed before keeps its error. -/
theorem q4_no_places (op : Operation α) (cs : Array (Coord α)) (ms : Array (Option TransformError)) (h : cs.size = ms.size) :
    (op.refuse_no_places cs ms).size = ms.size ∧ ∀ i : ℕ, i < ms.size → Rs.idx (op.refuse_no_places cs ms) i =
      if (Rs.idx ms i).isNone = true then Rs.errOf (op.refuse_no_place (Rs.idx cs i)) else Rs.idx ms i := by
  have mn : Rs.imin (Int.ofNat cs.size) (Int.ofNat ms.size) = Int.ofNat ms.size := by rw [h]; unfold Rs.imin; simp
  unfold Operation.refuse_no_places
  dsimp only
  rw [mn]
  refine range_inv 0 (Int.ofNat ms.size) (Int.natCast_nonneg _) ms _ (fun k s => s.size = ms.size ∧ ∀ i : ℕ, i < ms.size →
      Rs.idx s i = if (i : Int) < k ∧ (Rs.idx ms i).isNone = true then Rs.errOf (op.refuse_no_place (Rs.idx cs i)) else Rs.idx ms i)
    (fun r => r.size = ms.size ∧ ∀ i : ℕ, i < ms.size → Rs.idx r i =
      if (Rs.idx ms i).isNone = true then Rs.errOf (op.refuse_no_place (Rs.idx cs i)) else Rs.idx ms i)
    ⟨rfl, fun i _ => by rw [ite_eq_right (by omega)]⟩
    (fun s hs => ⟨hs.1, fun i hi => by rw [hs.2 i hi]; simp only [show (i : Int) < Int.ofNat ms.size from Int.ofNat_lt.2 hi, true_and]⟩) ?_
  rintro k m hk hn ⟨h1, h2⟩
  right
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  have hn : n < ms.size := by have : (n : Int) < (ms.size : Int) := hn; omega
  have e := h2 n hn
  rw [ite_eq_right (by omega)] at e
  have off : ∀ i : ℕ, i ≠ n → (((i : Int) < (n : Int) + 1) ↔ (i : Int) < n) := fun i hi => by omega
  split
  · next q =>
    refine ⟨_, rfl, by simp [h1], fun i hi => ?_⟩
    by_cases hin : i = n
    · subst hin
      rw [idx_setIdx _ _ _ _ (by omega) (by omega) (by omega), ite_eq_left rfl, ite_eq_left ⟨by omega, by rw [← e]; exact q⟩]
    · rw [idx_setIdx _ _ _ _ (by omega) (by omega) (by omega), ite_eq_right (by omega), h2 i hi]
      simp only [off i hin]
  · next q =>
    refine ⟨_, rfl, h1, fun i hi => ?_⟩
    by_cases hin : i = n
    · subst hin
      rw [e, ite_eq_right (fun w => q (by rw [e]; exact w.2))]
    · rw [h2 i hi]
      simp only [off i hin]

/-- A point through the step after the refusal is the point through the operation. -/
theorem q4_one_then (op : Operation α) (f : Coord α → Except TransformError (Coord α)) (c c' : Coord α) (m m' : Option TransformError)
    (h : Q4One f c (if m.isNone = true then Rs.errOf (op.refuse_no_place c) else m) c' m') :
    Q4One (fun c => op.refuse_no_place c >>= fun _ => f c) c m c' m' := by
  cases m with
  | some e => unfold Q4One at h ⊢; simpa using h
  | none =>
    unfold Q4One at h ⊢
    cases hp : op.refuse_no_place c with
    | error e => simpa [hp, Rs.errOf, bind, Except.bind] using h
    | ok u => simpa [hp, Rs.errOf, bind, Except.bind] using h

/-- `r` is what becomes of the points `cs` with the marks `ms`: as many points and marks, each as `Q4One` says. -/
def Q4Each (f : Coord α → Except TransformError (Coord α)) (cs : Array (Coord α)) (ms : Array (Option TransformError))
    (r : Array (Coord α) × Array (Option TransformError)) : Prop :=
  r.1.size = cs.size ∧ r.2.size = cs.size ∧ ∀ i : ℕ, i < cs.size → Q4One f (Rs.idx cs i) (Rs.idx ms i) (Rs.idx r.1 i) (Rs.idx r.2 i)

/-- Many points through an operation without vectors are the same points one by one, both ways: a point that failed before is not touched, and any
other gets the answer or the error it would get alone. -/
theorem q4_operation_batches (op : Operation α) (hp : Q4Plain op.step) (cs : Array (Coord α)) (ms : Array (Option TransformError)) (h : cs.size = ms.size) :
    Q4Each op.forward cs ms (op.forward_batch cs ms) ∧ Q4Each op.inverse cs ms (op.inverse_batch cs ms) := by
  obtain ⟨hs, hi⟩ := q4_no_places op cs ms h
  have fw : ∀ (s : Step α) (ms : Array (Option TransformError)), cs.size = ms.size → Q4Each s.forward cs ms (s.forward_batch' cs ms) := by
    intro s ms h
    have mn : Rs.imin (Int.ofNat cs.size) (Int.ofNat ms.size) = Int.ofNat cs.size := by rw [h]; unfold Rs.imin; simp
    unfold Step.forward_batch'
    dsimp only
    rw [mn]
    refine q4_loop s.forward cs ms h _ ?_
    intro i t
    split <;> [skip; rfl]
    cases s.forward (Rs.idx t.1 i) <;> rfl
  have iv : ∀ (s : Step α) (ms : Array (Option TransformError)), cs.size = ms.size → Q4Each s.inverse cs ms (s.inverse_batch' cs ms) := by
    intro s ms h
    have mn : Rs.imin (Int.ofNat cs.size) (Int.ofNat ms.size) = Int.ofNat cs.size := by rw [h]; unfold Rs.imin; simp
    unfold Step.inverse_batch'
    dsimp only
    rw [mn]
    refine q4_loop s.inverse cs ms h _ ?_
    intro i t
    split <;> [skip; rfl]
    cases s.inverse (Rs.idx t.1 i) <;> rfl
  have plain : ∀ s : Step α, Q4Plain s → ∀ ms : Array (Option TransformError), cs.size = ms.size →
      Q4Each s.forward cs ms (s.forward_batch cs ms) ∧ Q4Each s.inverse cs ms (s.inverse_batch cs ms) := by
    intro s hp ms h
    cases hp <;> exact ⟨fw _ ms h, iv _ ms h⟩
  obtain ⟨a, b⟩ := plain op.step hp (op.refuse_no_places cs ms) (by rw [hs]; exact h)
  refine ⟨⟨a.1, a.2.1, fun i hn => ?_⟩, ⟨b.1, b.2.1, fun i hn => ?_⟩⟩
  · have a := a.2.2 i hn
    rw [hi i (by omega)] at a
    exact q4_one_then op op.step.forward _ _ _ _ a
  · have b := b.2.2 i hn
    rw [hi i (by omega)] at b
    exact q4_one_then op op.step.inverse _ _ _ _ b

end ProjModel.Q4Batches
