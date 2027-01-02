import ProjProofs.LemmasC
import ProjModel.Gen.engine.s02

/-! # `proj_trans_array`: every point is run, and the error says whether one reason explains all failures -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.all false

namespace ProjModel.Gen.engine

open LotC
open ProjModel.Gen.gie_api (BatchError)

noncomputable section

/-- The single call in the direction of the batch. -/
def BoundsA.one (op : Operation ℝ) (d : Gen.proj.Direction) (c : Coord ℝ) : Except TransformError (Coord ℝ) :=
  match d with
  | .Forward => op.forward c
  | .Inverse => op.inverse c

/-- `HUGE_VAL` on the four components. -/
def BoundsA.huge : Coord ℝ := { x := Num.infinity, y := Num.infinity, z := Num.infinity, t := Num.infinity }

/-- What a place of the array holds after the call. -/
def BoundsA.answer (op : Operation ℝ) (d : Gen.proj.Direction) (c : Coord ℝ) : Coord ℝ :=
  match BoundsA.one op d c with
  | .ok v => v
  | .error _ => BoundsA.huge

/-- The whole behaviour: success exactly when every point succeeds, then every point is replaced by its image;
`Uniform e` when there is a failure and all failures are `e`; `Mixed` when two failures differ. -/
theorem BoundsA.transform_array_spec (op : Operation ℝ) (d : Gen.proj.Direction) (ps : Array (Coord ℝ)) :
    (∃ out, Operation.transform_array op d ps = .ok out ∧ out.size = ps.size ∧
        ∀ j : Int, 0 ≤ j → j < ps.size → BoundsA.one op d (Rs.idx ps j) = .ok (Rs.idx out j)) ∨
    (∃ e, Operation.transform_array op d ps = .error (.Uniform e) ∧
        (∃ j : Int, 0 ≤ j ∧ j < ps.size ∧ BoundsA.one op d (Rs.idx ps j) = .error e) ∧
        ∀ j : Int, 0 ≤ j → j < ps.size → ∀ e', BoundsA.one op d (Rs.idx ps j) = .error e' → e' = e) ∨
    (Operation.transform_array op d ps = .error .Mixed ∧
        ∃ j k : Int, 0 ≤ j ∧ j < ps.size ∧ 0 ≤ k ∧ k < ps.size ∧ ∃ e e', e ≠ e' ∧
          BoundsA.one op d (Rs.idx ps j) = .error e ∧ BoundsA.one op d (Rs.idx ps k) = .error e') := by
  let Inv : Int → (Array (Coord ℝ) × Option TransformError × Bool) → Prop := fun k s =>
    s.1.size = ps.size ∧
    (∀ j : Int, 0 ≤ j → j < ps.size →
      Rs.idx s.1 j = if j < k then BoundsA.answer op d (Rs.idx ps j) else Rs.idx ps j) ∧
    (s.2.1 = none → s.2.2 = true ∧ ∀ j : Int, 0 ≤ j → j < k → j < ps.size → ∃ v, BoundsA.one op d (Rs.idx ps j) = .ok v) ∧
    (∀ e, s.2.1 = some e →
      (∃ j : Int, 0 ≤ j ∧ j < ps.size ∧ BoundsA.one op d (Rs.idx ps j) = .error e) ∧
      (s.2.2 = true → ∀ j : Int, 0 ≤ j → j < k → j < ps.size →
        ∀ e', BoundsA.one op d (Rs.idx ps j) = .error e' → e' = e) ∧
      (s.2.2 = false → ∃ j : Int, 0 ≤ j ∧ j < ps.size ∧ ∃ e', e' ≠ e ∧ BoundsA.one op d (Rs.idx ps j) = .error e'))
  unfold Operation.transform_array
  simp only []
  generalize hf : (fun (t : Int) (s : Array (Coord ℝ) × Option TransformError × Bool) => _) = f
  have step : ∀ i s, (0 : Int) ≤ i → i < Int.ofNat ps.size → Inv i s → ∃ s', f i s = .ok (.yield s') ∧ Inv (i + 1) s' := by
    rintro i ⟨cs, first, u⟩ i0 i1 ⟨hs, hv, hn, hsm⟩
    dsimp only at hs hv hn hsm
    have i1' : i < (ps.size : Int) := i1
    have ci : i.toNat < cs.size := by omega
    have ei : Rs.idx cs i = Rs.idx ps i := by rw [hv i i0 i1', if_neg (lt_irrefl _)]
    have upd : ∀ j : Int, 0 ≤ j → j < ps.size →
        Rs.idx (Rs.setIdx cs i (BoundsA.answer op d (Rs.idx ps i))) j
          = if j < i + 1 then BoundsA.answer op d (Rs.idx ps j) else Rs.idx ps j := by
      intro j j0 j1
      rw [idx_setIdx cs i j _ i0 j0 ci]
      by_cases e : i = j
      · subst e; rw [if_pos rfl, if_pos (by omega)]
      · rw [if_neg e, hv j j0 j1]
        have : (j < i + 1) = (j < i) := propext (by omega)
        simp only [this]
    cases r : BoundsA.one op d (Rs.idx ps i) with
    | ok v =>
      have a : BoundsA.answer op d (Rs.idx ps i) = v := by unfold BoundsA.answer; rw [r]
      refine ⟨(Rs.setIdx cs i v, first, u), ?_, by simpa using hs, a ▸ upd, ?_, ?_⟩
      · subst hf
        dsimp only
        cases d <;> simp only [BoundsA.one] at r <;> simp only [ei, r] <;> rfl
      · intro c
        obtain ⟨hu, h⟩ := hn c
        refine ⟨hu, fun j j0 j1 j2 => ?_⟩
        by_cases e : j = i
        · subst e; exact ⟨v, r⟩
        · exact h j j0 (by omega) j2
      · intro e c
        obtain ⟨w, t, fl⟩ := hsm e c
        refine ⟨w, fun hu j j0 j1 j2 e' he => ?_, fl⟩
        by_cases q : j = i
        · subst q; rw [r] at he; cases he
        · exact t hu j j0 (by omega) j2 e' he
    | error er =>
      have a : BoundsA.answer op d (Rs.idx ps i) = BoundsA.huge := by unfold BoundsA.answer; rw [r]
      cases first with
      | none =>
        obtain ⟨hu, h⟩ := hn rfl
        refine ⟨(Rs.setIdx cs i BoundsA.huge, some er, u), ?_, by simpa using hs, a ▸ upd, fun c => (nomatch c), ?_⟩
        · subst hf
          dsimp only
          cases d <;> simp only [BoundsA.one] at r <;> simp only [ei, r] <;> rfl
        · intro e c
          cases c
          refine ⟨⟨i, i0, i1', r⟩, fun _ j j0 j1 j2 e' he => ?_, fun c => absurd (hu.symm.trans c) (by decide)⟩
          by_cases q : j = i
          · subst q; rw [r] at he; cases he; rfl
          · obtain ⟨v, hv'⟩ := h j j0 (by omega) j2
            rw [hv'] at he; cases he
      | some seen =>
        obtain ⟨w, t, fl⟩ := hsm seen rfl
        by_cases ne : seen ≠ er
        · refine ⟨(Rs.setIdx cs i BoundsA.huge, some seen, false), ?_, by simpa using hs, a ▸ upd,
            fun c => (nomatch c), ?_⟩
          · subst hf
            dsimp only
            cases d <;> simp only [BoundsA.one] at r <;> simp only [ei, r] <;> rw [if_pos ne] <;> rfl
          · intro e c
            cases c
            exact ⟨w, fun c => (nomatch c), fun _ => ⟨i, i0, i1', er, Ne.symm ne, r⟩⟩
        · have q : seen = er := not_not.mp ne
          refine ⟨(Rs.setIdx cs i BoundsA.huge, some seen, u), ?_, by simpa using hs, a ▸ upd,
            fun c => (nomatch c), ?_⟩
          · subst hf
            dsimp only
            cases d <;> simp only [BoundsA.one] at r <;> simp only [ei, r] <;> rw [if_neg ne] <;> rfl
          · intro e c
            cases c
            refine ⟨w, fun hu j j0 j1 j2 e' he => ?_, fl⟩
            by_cases p : j = i
            · subst p; rw [r] at he; cases he; exact q.symm
            · exact t hu j j0 (by omega) j2 e' he
  have init : Inv 0 (ps, none, true) :=
    ⟨rfl, fun j j0 _ => by rw [if_neg (by omega)], fun _ => ⟨rfl, fun j j0 j1 => by omega⟩, fun e c => (nomatch c)⟩
  obtain ⟨⟨out, first, u⟩, hr, hs, hv, hn, hsm⟩ :=
    range_ok 0 (Int.ofNat ps.size) (Int.natCast_nonneg _) (ps, none, true) f Inv init step
  dsimp only at hs hv hn hsm
  rw [hr]
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  cases first with
  | none =>
    obtain ⟨_, h⟩ := hn rfl
    refine Or.inl ⟨out, rfl, hs, fun j j0 j1 => ?_⟩
    obtain ⟨v, hv'⟩ := h j j0 j1 j1
    rw [hv j j0 j1, if_pos (show j < Int.ofNat ps.size from j1), hv']
    unfold BoundsA.answer
    rw [hv']
  | some e =>
    obtain ⟨w, t, fl⟩ := hsm e rfl
    cases u with
    | true => exact Or.inr (Or.inl ⟨e, rfl, w, fun j j0 j1 e' he => t rfl j j0 j1 j1 e' he⟩)
    | false =>
      obtain ⟨k, k0, k1, e', ne, he⟩ := fl rfl
      obtain ⟨j, j0, j1, hj⟩ := w
      exact Or.inr (Or.inr ⟨rfl, j, k, j0, j1, k0, k1, e, e', Ne.symm ne, hj, he⟩)

end

end ProjModel.Gen.engine
