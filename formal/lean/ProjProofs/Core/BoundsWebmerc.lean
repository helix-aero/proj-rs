import ProjProofs.LemmasC
import ProjModel.Gen.projections.webmerc_batch.s02
import ProjModel.Gen.projections.webmerc_batch.s03

/-! # The vector Web Mercator chunk: points that failed, before or in its preparation, keep their coordinates -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.all false

namespace ProjModel.Gen.projections.webmerc_batch

open LotC
open ProjModel.Gen.engine (Coord TransformError prepare_forward)

theorem BoundsWM.range_bind {σ γ : Type} {Q : γ → Prop} {n : ℤ} {s : σ} {f : ℤ → σ → Id (ForInStep σ)}
    {k : σ → Id γ} (P : ℤ → σ → Prop) (hn : 0 ≤ n) (h0 : P 0 s) (hk : ∀ r, P n r → Q (k r))
    (step : ∀ i s, 0 ≤ i → i < n → P i s → ∃ s', f i s = .yield s' ∧ P (i + 1) s') :
    Q (forIn (Rs.rangeI 0 n) s f >>= k) :=
  range_inv 0 n hn s f P (fun r => Q (k r)) h0 hk (fun i s a b c => Or.inr (step i s a b c))

theorem BoundsWM.forIn_id_inv {β σ γ : Type} {Q : γ → Prop} (l : List β) (s : σ) (f : β → σ → Id (ForInStep σ))
    (P : σ → Prop) (k : σ → Id γ) (h0 : P s) (hk : ∀ r, P r → Q (k r))
    (step : ∀ a s, a ∈ l → P s → (∃ s', f a s = .done s' ∧ P s') ∨ (∃ s', f a s = .yield s' ∧ P s')) :
    Q (forIn l s f >>= k) := by
  have key : ∀ (l : List β) (s : σ), P s → (∀ a s, a ∈ l → P s →
      (∃ s', f a s = .done s' ∧ P s') ∨ (∃ s', f a s = .yield s' ∧ P s')) → P (forIn (m := Id) l s f) := by
    intro l
    induction l with
    | nil => intro s h _; exact h
    | cons a l ih =>
      intro s h st
      rw [List.forIn_cons]
      rcases st a s (by simp) h with ⟨s', e, p⟩ | ⟨s', e, p⟩
      · rw [e]; exact p
      · rw [e]; exact ih s' p (fun b t m => st b t (by simp [m]))
  exact hk _ (key l s h0 step)

/-- The failure slot of point `j` once the chunk has prepared its points. -/
noncomputable def BoundsWM.prepared (w : WebMercStep ℝ) (c : Coord ℝ) (f : Option TransformError) : Option TransformError :=
  match f with
  | some e => some e
  | none =>
    match prepare_forward w.frame c.x c.y with
    | .ok _ => none
    | .error e => some e

/-- On columns of equal length the chunk keeps the lengths; a point already failed, or refused by
`prepare_forward`, keeps its coordinates and ends with that failure, whatever the vector kernel answers. -/
theorem BoundsWM.forward_chunk_failures (w : WebMercStep ℝ) (cs : Array (Coord ℝ))
    (fs : Array (Option TransformError)) (hl : cs.size = fs.size) :
    let out := WebMercStep.forward_chunk w cs fs
    out.1.size = cs.size ∧ out.2.size = fs.size ∧ ∀ j : ℤ, 0 ≤ j → j < cs.size →
      (BoundsWM.prepared w (Rs.idx cs j) (Rs.idx fs j)).isSome = true →
        Rs.idx out.1 j = Rs.idx cs j ∧ Rs.idx out.2 j = BoundsWM.prepared w (Rs.idx cs j) (Rs.idx fs j) := by
  have m : Rs.imin (Int.ofNat cs.size) (Int.ofNat fs.size) = cs.size := by
    rw [← hl]; simp [Rs.imin]
  have nan : ∀ x : ℝ, Num.isNan x = false := fun _ => rfl
  unfold WebMercStep.forward_chunk
  simp only [id_run, m, nan, Bool.false_eq_true, or_self, if_false]
  refine BoundsWM.range_bind (n := cs.size) (Q := fun out : Array (Coord ℝ) × Array (Option TransformError) =>
      out.1.size = cs.size ∧ out.2.size = fs.size ∧ ∀ j : ℤ, 0 ≤ j → j < cs.size →
        (BoundsWM.prepared w (Rs.idx cs j) (Rs.idx fs j)).isSome = true →
          Rs.idx out.1 j = Rs.idx cs j ∧ Rs.idx out.2 j = BoundsWM.prepared w (Rs.idx cs j) (Rs.idx fs j))
    (fun k (s : Array (Option TransformError) × Array ℝ × Array ℝ × Array Bool) => s.1.size = fs.size ∧
      ∀ j : ℤ, 0 ≤ j → j < cs.size →
        Rs.idx s.1 j = if j < k then BoundsWM.prepared w (Rs.idx cs j) (Rs.idx fs j) else Rs.idx fs j)
    (Int.natCast_nonneg _) ?_ ?_ ?_
  · exact ⟨rfl, fun j j0 _ => by rw [if_neg (by omega)]⟩
  · rintro ⟨f1, lam, phi, us⟩ ⟨hs, h⟩
    dsimp only at hs h
    have m2 : Rs.imin (Int.ofNat cs.size) (Int.ofNat f1.size) = cs.size := by
      rw [hs, ← hl]; simp [Rs.imin]
    simp only [m2]
    refine BoundsWM.range_bind (n := cs.size) (Q := fun out : Array (Coord ℝ) × Array (Option TransformError) =>
        out.1.size = cs.size ∧ out.2.size = fs.size ∧ ∀ j : ℤ, 0 ≤ j → j < cs.size →
          (BoundsWM.prepared w (Rs.idx cs j) (Rs.idx fs j)).isSome = true →
            Rs.idx out.1 j = Rs.idx cs j ∧ Rs.idx out.2 j = BoundsWM.prepared w (Rs.idx cs j) (Rs.idx fs j))
      (fun k (s : Array (Coord ℝ) × Array (Option TransformError)) => s.1.size = cs.size ∧ s.2.size = fs.size ∧
        ∀ j : ℤ, 0 ≤ j → j < cs.size → (Rs.idx f1 j).isSome = true →
          Rs.idx s.1 j = Rs.idx cs j ∧ Rs.idx s.2 j = Rs.idx f1 j)
      (Int.natCast_nonneg _) ?_ ?_ ?_
    · exact ⟨rfl, hs, fun j _ _ _ => ⟨rfl, rfl⟩⟩
    · rintro ⟨c2, f2⟩ ⟨a, b, c⟩
      refine ⟨a, b, fun j j0 j1 q => ?_⟩
      have e : Rs.idx f1 j = BoundsWM.prepared w (Rs.idx cs j) (Rs.idx fs j) := by
        rw [h j j0 j1, if_pos j1]
      rw [← e] at q ⊢
      exact c j j0 j1 q
    · rintro i ⟨c2, f2⟩ i0 i1 ⟨a, b, c⟩
      dsimp only at a b c
      have ci : i.toNat < c2.size := by omega
      have fi : i.toNat < f2.size := by omega
      by_cases s : (Rs.idx f2 i).isSome = true
      · exact ⟨(c2, f2), by rw [if_pos s]; rfl, a, b, c⟩
      · have ne : ∀ j : ℤ, 0 ≤ j → j < cs.size → (Rs.idx f1 j).isSome = true → i ≠ j := by
          intro j j0 j1 q e
          subst e
          rw [(c i j0 j1 q).2] at s
          exact s q
        have keepC : ∀ v, Rs.setIdx c2 i v = Rs.setIdx c2 i v ∧ ∀ j : ℤ, 0 ≤ j → j < cs.size →
            (Rs.idx f1 j).isSome = true →
              Rs.idx (Rs.setIdx c2 i v) j = Rs.idx cs j ∧ Rs.idx f2 j = Rs.idx f1 j := by
          intro v
          refine ⟨rfl, fun j j0 j1 q => ?_⟩
          rw [idx_setIdx c2 i j _ i0 j0 ci, if_neg (ne j j0 j1 q)]
          exact c j j0 j1 q
        have keepF : ∀ v, ∀ j : ℤ, 0 ≤ j → j < cs.size → (Rs.idx f1 j).isSome = true →
            Rs.idx c2 j = Rs.idx cs j ∧ Rs.idx (Rs.setIdx f2 i v) j = Rs.idx f1 j := by
          intro v j j0 j1 q
          rw [idx_setIdx f2 i j _ i0 j0 fi, if_neg (ne j j0 j1 q)]
          exact c j j0 j1 q
        rw [if_neg s]
        split
        · split
          · exact ⟨_, rfl, by simpa using a, b, (keepC _).2⟩
          · exact ⟨_, rfl, a, by simpa using b, keepF _⟩
        · exact ⟨_, rfl, by simpa using a, b, (keepC _).2⟩
  · rintro i ⟨f1, lam, phi, us⟩ i0 i1 ⟨hs, h⟩
    dsimp only at hs h
    have fi : i.toNat < f1.size := by omega
    have ei : Rs.idx f1 i = Rs.idx fs i := by rw [h i i0 i1, if_neg (lt_irrefl _)]
    have same : ∀ j : ℤ, 0 ≤ j → j < cs.size → j ≠ i →
        Rs.idx f1 j = if j < i + 1 then BoundsWM.prepared w (Rs.idx cs j) (Rs.idx fs j) else Rs.idx fs j := by
      intro j j0 j1 ne
      rw [h j j0 j1]
      have : (j < i + 1) = (j < i) := propext (by omega)
      simp only [this]
    have kept : Rs.idx fs i = BoundsWM.prepared w (Rs.idx cs i) (Rs.idx fs i) →
        ∀ j : ℤ, 0 ≤ j → j < cs.size →
          Rs.idx f1 j = if j < i + 1 then BoundsWM.prepared w (Rs.idx cs j) (Rs.idx fs j) else Rs.idx fs j := by
      intro q j j0 j1
      by_cases e : j = i
      · rw [e, ei, if_pos (by omega), ← q]
      · exact same j j0 j1 e
    by_cases a : (Rs.idx f1 i).isSome = true
    · have q : Rs.idx fs i = BoundsWM.prepared w (Rs.idx cs i) (Rs.idx fs i) := by
        rw [ei] at a
        obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp a
        rw [he]; rfl
      exact ⟨(f1, lam, phi, us), by rw [if_pos a]; rfl, hs, kept q⟩
    · have fn : Rs.idx fs i = none := by rw [← ei]; simpa using a
      cases r : prepare_forward w.frame (Rs.idx cs i).x (Rs.idx cs i).y with
      | ok lp =>
        obtain ⟨l, p⟩ := lp
        have q : Rs.idx fs i = BoundsWM.prepared w (Rs.idx cs i) (Rs.idx fs i) := by
          unfold BoundsWM.prepared
          rw [fn]; simp only [r]
        exact ⟨(f1, Rs.setIdx lam i l, Rs.setIdx phi i p, us), by rw [if_neg a]; rfl, hs, kept q⟩
      | error er =>
        refine ⟨(Rs.setIdx f1 i (some er), lam, phi, us), by rw [if_neg a]; rfl, by simpa using hs,
          fun j j0 j1 => ?_⟩
        dsimp only
        rw [idx_setIdx f1 i j _ i0 j0 fi]
        by_cases e : i = j
        · subst e
          rw [if_pos rfl, if_pos (by omega)]
          unfold BoundsWM.prepared
          rw [fn]; simp only [r]
        · rw [if_neg e]
          exact same j j0 j1 (Ne.symm e)

/-- The inverse chunk keeps the lengths and never touches a point already failed. -/
theorem BoundsWM.inverse_chunk_failures (w : WebMercStep ℝ) (cs : Array (Coord ℝ))
    (fs : Array (Option TransformError)) (hl : cs.size = fs.size) :
    let out := WebMercStep.inverse_chunk w cs fs
    out.1.size = cs.size ∧ out.2.size = fs.size ∧ ∀ j : ℤ, 0 ≤ j → j < cs.size →
      (Rs.idx fs j).isSome = true → Rs.idx out.1 j = Rs.idx cs j ∧ Rs.idx out.2 j = Rs.idx fs j := by
  have m : Rs.imin (Int.ofNat cs.size) (Int.ofNat fs.size) = cs.size := by
    rw [← hl]; simp [Rs.imin]
  unfold WebMercStep.inverse_chunk
  simp only [id_run, m]
  rw [← Array.forIn_toList]
  refine BoundsWM.forIn_id_inv (Q := fun out : Array (Coord ℝ) × Array (Option TransformError) =>
      out.1.size = cs.size ∧ out.2.size = fs.size ∧ ∀ j : ℤ, 0 ≤ j → j < cs.size →
        (Rs.idx fs j).isSome = true → Rs.idx out.1 j = Rs.idx cs j ∧ Rs.idx out.2 j = Rs.idx fs j)
    _ _ _ (fun _ => True) _ trivial ?_ (fun i s _ _ => Or.inr ⟨_, rfl, trivial⟩)
  rintro ⟨xs, ys⟩ -
  refine BoundsWM.range_bind (n := cs.size) (Q := fun out : Array (Coord ℝ) × Array (Option TransformError) =>
      out.1.size = cs.size ∧ out.2.size = fs.size ∧ ∀ j : ℤ, 0 ≤ j → j < cs.size →
        (Rs.idx fs j).isSome = true → Rs.idx out.1 j = Rs.idx cs j ∧ Rs.idx out.2 j = Rs.idx fs j)
    (fun k (s : Array (Coord ℝ) × Array (Option TransformError)) => s.1.size = cs.size ∧ s.2.size = fs.size ∧
      ∀ j : ℤ, 0 ≤ j → j < cs.size → (Rs.idx fs j).isSome = true →
        Rs.idx s.1 j = Rs.idx cs j ∧ Rs.idx s.2 j = Rs.idx fs j)
    (Int.natCast_nonneg _) ?_ ?_ ?_
  · exact ⟨rfl, rfl, fun j _ _ _ => ⟨rfl, rfl⟩⟩
  · rintro ⟨c2, f2⟩ h
    exact h
  · rintro i ⟨c2, f2⟩ i0 i1 ⟨a, b, c⟩
    dsimp only at a b c
    have ci : i.toNat < c2.size := by omega
    have fi : i.toNat < f2.size := by omega
    by_cases s : (Rs.idx f2 i).isSome = true
    · exact ⟨(c2, f2), by rw [if_pos s]; rfl, a, b, c⟩
    · have ne : ∀ j : ℤ, 0 ≤ j → j < cs.size → (Rs.idx fs j).isSome = true → i ≠ j := by
        intro j j0 j1 q e
        subst e
        rw [(c i j0 j1 q).2] at s
        exact s q
      have keepC : ∀ v, ∀ j : ℤ, 0 ≤ j → j < cs.size → (Rs.idx fs j).isSome = true →
          Rs.idx (Rs.setIdx c2 i v) j = Rs.idx cs j ∧ Rs.idx f2 j = Rs.idx fs j := by
        intro v j j0 j1 q
        rw [idx_setIdx c2 i j _ i0 j0 ci, if_neg (ne j j0 j1 q)]
        exact c j j0 j1 q
      have keepF : ∀ v, ∀ j : ℤ, 0 ≤ j → j < cs.size → (Rs.idx fs j).isSome = true →
          Rs.idx c2 j = Rs.idx cs j ∧ Rs.idx (Rs.setIdx f2 i v) j = Rs.idx fs j := by
        intro v j j0 j1 q
        rw [idx_setIdx f2 i j _ i0 j0 fi, if_neg (ne j j0 j1 q)]
        exact c j j0 j1 q
      rw [if_neg s]
      split
      · split
        · exact ⟨(Rs.setIdx c2 i _, f2), rfl, by simpa using a, b, keepC _⟩
        · exact ⟨(c2, Rs.setIdx f2 i _), rfl, a, by simpa using b, keepF _⟩
      · split <;> exact ⟨(Rs.setIdx c2 i _, f2), rfl, by simpa using a, b, keepC _⟩

end ProjModel.Gen.projections.webmerc_batch
