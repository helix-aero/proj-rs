import ProjProofs.LemmasC
import ProjModel.Gen.engine.legacy.s02
import ProjModel.Gen.engine.classic_batch.s01

/-! # `+towgs84`, `+nadgrids`, `+geoidgrids` and `+axis` on many points at once -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.engine.legacy

open LotC

private abbrev Q6P := Coord ℝ × Option TransformError
private abbrev Q6Batch := Array (Coord ℝ) → Array (Option TransformError) → Array (Coord ℝ) × Array (Option TransformError)

/-- What a batch makes of one row, beside the step for one point: a row that had failed keeps its failure, an accepted
one holds the answer of the step, and a refused one takes the error of the step (its coordinates are then of no use). -/
def Q6Row (g : Coord ℝ → Except TransformError (Coord ℝ)) (q r : Coord ℝ × Option TransformError) : Prop :=
  (∀ e, q.2 = some e → r.2 = some e) ∧
  (q.2 = none → (∀ o, g q.1 = .ok o → r = (o, none)) ∧ ∀ e, g q.1 = .error e → r.2 = some e)

/-- `r` is what the rows of `c` and `f` become when each of them goes through `g` alone. -/
def Q6At (g : Coord ℝ → Except TransformError (Coord ℝ)) (c : Array (Coord ℝ)) (f : Array (Option TransformError))
    (r : Array (Coord ℝ) × Array (Option TransformError)) : Prop :=
  r.1.size = c.size ∧ r.2.size = c.size ∧
    ∀ k : ℕ, k < c.size → Q6Row g (Rs.idx c k, Rs.idx f k) (Rs.idx r.1 k, Rs.idx r.2 k)

/-- `B` does `g` on every row, and keeps the lengths. -/
def Q6Rows (g : Coord ℝ → Except TransformError (Coord ℝ))
    (B : Array (Coord ℝ) → Array (Option TransformError) → Array (Coord ℝ) × Array (Option TransformError)) : Prop :=
  ∀ c f, f.size = c.size → Q6At g c f (B c f)

/-- Both ways of a step do in a batch what they do alone. -/
def Q6Good (s : Step ℝ) : Prop := Q6Rows s.forward s.forward_batch ∧ Q6Rows s.inverse s.inverse_batch

private theorem q6_id (g : Coord ℝ → Except TransformError (Coord ℝ)) (h : ∀ c, g c = .ok c) :
    Q6Rows g (fun c f => (c, f)) := by
  intro c f hs
  refine ⟨rfl, hs, fun k _ => ⟨fun e h => h, fun hn => ⟨fun o ho => ?_, fun e he => ?_⟩⟩⟩
  · rw [h] at ho; cases ho; exact Prod.ext rfl hn
  · rw [h] at he; cases he

private theorem q6_at_comp {g1 g2 : Coord ℝ → Except TransformError (Coord ℝ)} {B2 : Q6Batch}
    {c : Array (Coord ℝ)} {f : Array (Option TransformError)} {r : Array (Coord ℝ) × Array (Option TransformError)}
    (h1 : Q6At g1 c f r) (h2 : Q6Rows g2 B2) : Q6At (fun c => g1 c >>= g2) c f (B2 r.1 r.2) := by
  obtain ⟨a1, a2, a3⟩ := h1
  obtain ⟨b1, b2, b3⟩ := h2 r.1 r.2 (a2.trans a1.symm)
  refine ⟨b1.trans a1, b2.trans a1, fun k hk => ?_⟩
  have r1 := a3 k hk
  have r2 := b3 k (by rw [a1]; exact hk)
  refine ⟨fun e he => r2.1 e (r1.1 e he), fun hn => ⟨fun o ho => ?_, fun e he => ?_⟩⟩
  · cases hg : g1 (Rs.idx c k) with
    | error e => simp only [hg] at ho; cases ho
    | ok m =>
      simp only [hg] at ho
      have q1 := (r1.2 hn).1 m hg
      have q2 := r2.2 (by rw [q1])
      rw [q1] at q2
      exact q2.1 o ho
  · cases hg : g1 (Rs.idx c k) with
    | error e' =>
      simp only [hg] at he; cases he
      exact r2.1 _ ((r1.2 hn).2 _ hg)
    | ok m =>
      simp only [hg] at he
      have q1 := (r1.2 hn).1 m hg
      have q2 := r2.2 (by rw [q1])
      rw [q1] at q2
      exact q2.2 e he

private theorem q6_comp {g1 g2 : Coord ℝ → Except TransformError (Coord ℝ)} {B1 B2 : Q6Batch}
    (h1 : Q6Rows g1 B1) (h2 : Q6Rows g2 B2) :
    Q6Rows (fun c => g1 c >>= g2) (fun c f => B2 (B1 c f).1 (B1 c f).2) :=
  fun c f hs => q6_at_comp (h1 c f hs) h2

private theorem q6_idx_set {β : Type} [Inhabited β] (a : Array β) (i k : ℕ) (v : β) (hk : k < a.size) :
    Rs.idx (Rs.setIdx a i v) k = if i = k then v else Rs.idx a k := by
  simp only [Rs.idx, Rs.setIdx, Int.toNat_natCast, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases e : i = k
  · subst e; simp [hk]
  · simp [e]

private theorem q6_loop (g : Coord ℝ → Except TransformError (Coord ℝ)) (c : Array (Coord ℝ))
    (f : Array (Option TransformError)) (h : f.size = c.size)
    (body : ℤ → Array (Coord ℝ) × Array (Option TransformError) →
      Id (ForInStep (Array (Coord ℝ) × Array (Option TransformError))))
    (hb : ∀ (i : ℕ) (s : Array (Coord ℝ) × Array (Option TransformError)), i < s.1.size → s.1.size = s.2.size →
      ∃ s', body i s = .yield s' ∧ s'.1.size = s.1.size ∧ s'.2.size = s.2.size ∧
        Q6Row g (Rs.idx s.1 i, Rs.idx s.2 i) (Rs.idx s'.1 i, Rs.idx s'.2 i) ∧
        ∀ k : ℕ, k < s.1.size → i ≠ k → (Rs.idx s'.1 k, Rs.idx s'.2 k) = (Rs.idx s.1 k, Rs.idx s.2 k)) :
    (fun r : Array (Coord ℝ) × Array (Option TransformError) => r.1.size = c.size ∧ r.2.size = c.size ∧
      ∀ k : ℕ, k < c.size → Q6Row g (Rs.idx c k, Rs.idx f k) (Rs.idx r.1 k, Rs.idx r.2 k))
    (Id.run (forIn (Rs.rangeI 0 c.size) (c, f) body)) := by
  refine range_inv 0 c.size (by positivity) _ _
    (fun i (s : Array (Coord ℝ) × Array (Option TransformError)) => s.1.size = c.size ∧ s.2.size = c.size ∧
      ∀ k : ℕ, k < c.size → ((k : ℤ) < i → Q6Row g (Rs.idx c k, Rs.idx f k) (Rs.idx s.1 k, Rs.idx s.2 k)) ∧
        (i ≤ (k : ℤ) → (Rs.idx s.1 k, Rs.idx s.2 k) = (Rs.idx c k, Rs.idx f k)))
    (fun r => r.1.size = c.size ∧ r.2.size = c.size ∧
      ∀ k : ℕ, k < c.size → Q6Row g (Rs.idx c k, Rs.idx f k) (Rs.idx r.1 k, Rs.idx r.2 k)) ?_ ?_ ?_
  · exact ⟨rfl, h, fun k hk => ⟨fun h => by omega, fun _ => rfl⟩⟩
  · rintro s ⟨a1, a2, a3⟩
    exact ⟨a1, a2, fun k hk => (a3 k hk).1 (by omega)⟩
  · rintro i s hi0 hi1 ⟨a1, a2, a3⟩
    right
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
    have hn : n < s.1.size := by omega
    obtain ⟨s', e, b1, b2, b3, b4⟩ := hb n s hn (by omega)
    refine ⟨s', e, b1.trans a1, b2.trans a2, fun k hk => ?_⟩
    by_cases ek : n = k
    · subst ek
      refine ⟨fun _ => ?_, fun h => by omega⟩
      rw [← (a3 n hk).2 le_rfl]; exact b3
    · rw [b4 k (by omega) ek]
      exact ⟨fun h => (a3 k hk).1 (by omega), fun h => (a3 k hk).2 (by omega)⟩

private theorem q6_loop_then (g : Coord ℝ → Except TransformError (Coord ℝ)) {G : Coord ℝ → Except TransformError (Coord ℝ)}
    (c : Array (Coord ℝ)) (f : Array (Option TransformError)) (h : f.size = c.size)
    (body : ℤ → Array (Coord ℝ) × Array (Option TransformError) →
      Id (ForInStep (Array (Coord ℝ) × Array (Option TransformError))))
    (tail : Array (Coord ℝ) × Array (Option TransformError) → Id (Array (Coord ℝ) × Array (Option TransformError)))
    (hb : ∀ (i : ℕ) (s : Array (Coord ℝ) × Array (Option TransformError)), i < s.1.size → s.1.size = s.2.size →
      ∃ s', body i s = .yield s' ∧ s'.1.size = s.1.size ∧ s'.2.size = s.2.size ∧
        Q6Row g (Rs.idx s.1 i, Rs.idx s.2 i) (Rs.idx s'.1 i, Rs.idx s'.2 i) ∧
        ∀ k : ℕ, k < s.1.size → i ≠ k → (Rs.idx s'.1 k, Rs.idx s'.2 k) = (Rs.idx s.1 k, Rs.idx s.2 k))
    (ht : ∀ r, Q6At g c f r → Q6At G c f (tail r)) :
    Q6At G c f (Id.run (forIn (Rs.rangeI 0 c.size) (c, f) body >>= tail)) := by
  rw [id_bind]
  exact ht _ (q6_loop g c f h body hb)

private theorem q6_one_by_one (g : Coord ℝ → Except TransformError (Coord ℝ)) :
    Q6Rows g (fun c f => one_by_one c f g) := by
  intro c f h
  have hm : Rs.imin (Int.ofNat c.size) (Int.ofNat f.size) = (c.size : ℤ) := by simp [h, Rs.imin]
  unfold one_by_one
  simp only [id_bind, hm]
  refine q6_loop g c f h _ ?_
  rintro i ⟨u, v⟩ hi hs
  dsimp only at hi hs ⊢
  have hv : i < v.size := by omega
  by_cases hn : (Rs.idx v i).isNone = true
  · have hn' : Rs.idx v i = none := by simpa using hn
    cases hg : g (Rs.idx u i) with
    | ok o =>
      refine ⟨(Rs.setIdx u i o, v), by simp only [hn, ite_true]; rfl, setIdx_size _ _ _, rfl, ?_, fun k hk hne => ?_⟩
      · dsimp only
        rw [q6_idx_set u i i o hi, ite_eq_left rfl, hn']
        exact ⟨fun e h => (by cases h), fun _ => ⟨fun o' ho => (by rw [hg] at ho; cases ho; rfl),
          fun e he => (by rw [hg] at he; cases he)⟩⟩
      · dsimp only
        rw [q6_idx_set u i k o hk, ite_eq_right hne]
    | error err =>
      refine ⟨(u, Rs.setIdx v i (some err)), by simp only [hn, ite_true]; rfl, rfl, setIdx_size _ _ _, ?_,
        fun k hk hne => ?_⟩
      · dsimp only
        rw [q6_idx_set v i i _ hv, ite_eq_left rfl, hn']
        exact ⟨fun e h => (by cases h), fun _ => ⟨fun o' ho => (by rw [hg] at ho; cases ho),
          fun e he => (by rw [hg] at he; cases he; rfl)⟩⟩
      · dsimp only
        rw [q6_idx_set v i k _ (by omega), ite_eq_right hne]
  · refine ⟨(u, v), by simp only [hn, ite_false]; rfl, rfl, rfl, ?_, fun k hk hne => rfl⟩
    dsimp only
    exact ⟨fun e h => h, fun h => absurd (by rw [show Rs.idx v i = none from h]; rfl) hn⟩

/-- The preparation of the angles, for one point. -/
private noncomputable def q6Prepare (fr : Frame ℝ) (c : Coord ℝ) : Except TransformError (Coord ℝ) :=
  prepare_forward fr c.x c.y >>= fun r => .ok { c with x := r.1, y := r.2 }

private theorem q6_before (l : Legacy ℝ) (c : Coord ℝ) : Legacy.before_inner l c =
    match Legacy.cartesian_helmert l with
    | some h => h.inverse c
    | none => if l.prepare = .Skip ∨ l.in_kind ≠ .Angular then .ok c else
      (q6Prepare l.entry c >>= Legacy.datum_forward l) >>= fun d => match l.vertical with
        | some v => v.forward d
        | none => .ok d := by
  unfold Legacy.before_inner
  cases Legacy.cartesian_helmert l with
  | some h => cases h.inverse c <;> rfl
  | none =>
    dsimp only
    split
    · rfl
    · simp only [num_isNan, Bool.false_eq_true, or_self, ite_false, q6Prepare]
      cases prepare_forward l.entry c.x c.y with
      | error e => rfl
      | ok r =>
        dsimp only [bind, Except.bind]
        cases Legacy.datum_forward l { c with x := r.1, y := r.2 } with
        | error e => rfl
        | ok d =>
          cases l.vertical with
          | none => rfl
          | some v => dsimp only; cases v.forward d <;> rfl

private theorem q6_datum_forward (l : Legacy ℝ) (hh : ∀ s, l.horizontal = some s → Q6Good s)
    (hd : ∀ d, l.datum = some d → Q6Good d.wgs84 ∧ Q6Good d.local' ∧ ∀ h, d.helmert = some h → Q6Good h) :
    Q6Rows (Legacy.datum_forward l) (fun c f => match l.horizontal with
      | some h => h.inverse_batch c f
      | none => match l.datum with
        | none => (c, f)
        | some d =>
          let a := d.wgs84.forward_batch c f
          let b := match d.helmert with
            | some h => h.inverse_batch a.1 a.2
            | none => a
          d.local'.inverse_batch b.1 b.2) := by
  unfold Legacy.datum_forward
  cases h1 : l.horizontal with
  | some h =>
    intro c f hs
    have := (hh h h1).2 c f hs
    exact this
  | none =>
    cases h2 : l.datum with
    | none => exact q6_id _ fun c => rfl
    | some d =>
      obtain ⟨g1, g2, g3⟩ := hd d h2
      obtain ⟨w, loc, hel⟩ := d
      cases hel with
      | none => simpa only [bind_pure] using q6_comp g1.1 g2.2
      | some h => simpa only [bind_pure, bind_assoc] using q6_comp (q6_comp g1.1 (g3 h rfl).2) g2.2

private theorem q6_datum_inverse (l : Legacy ℝ) (hh : ∀ s, l.horizontal = some s → Q6Good s)
    (hd : ∀ d, l.datum = some d → Q6Good d.wgs84 ∧ Q6Good d.local' ∧ ∀ h, d.helmert = some h → Q6Good h) :
    Q6Rows (Legacy.datum_inverse l) (fun c f => match l.horizontal with
      | some h => h.forward_batch c f
      | none => match l.datum with
        | none => (c, f)
        | some d =>
          let a := d.local'.forward_batch c f
          let b := match d.helmert with
            | some h => h.forward_batch a.1 a.2
            | none => a
          d.wgs84.inverse_batch b.1 b.2) := by
  unfold Legacy.datum_inverse
  cases h1 : l.horizontal with
  | some h =>
    intro c f hs
    have := (hh h h1).1 c f hs
    exact this
  | none =>
    cases h2 : l.datum with
    | none => exact q6_id _ fun c => rfl
    | some d =>
      obtain ⟨g1, g2, g3⟩ := hd d h2
      obtain ⟨w, loc, hel⟩ := d
      cases hel with
      | none => simpa only [bind_pure] using q6_comp g2.1 g1.2
      | some h => simpa only [bind_pure, bind_assoc] using q6_comp (q6_comp g2.1 (g3 h rfl).1) g1.2

/-- The angles that `+towgs84`, `+nadgrids` and `+geoidgrids` prepare for the projection are the same for a point alone
and in a batch, and the same points are refused, for the same reason. -/
theorem q6_before_inner_batch (l : Legacy ℝ) (hh : ∀ s, l.horizontal = some s → Q6Good s)
    (hd : ∀ d, l.datum = some d → Q6Good d.wgs84 ∧ Q6Good d.local' ∧ ∀ h, d.helmert = some h → Q6Good h)
    (hv : ∀ s, l.vertical = some s → Q6Good s) :
    Q6Rows (Legacy.before_inner l) (Legacy.before_inner_batch l) := by
  have e1 : Legacy.before_inner l = _ := funext (q6_before l)
  rw [e1]
  unfold Legacy.before_inner_batch
  cases hc : Legacy.cartesian_helmert l with
  | some h =>
    have gh : Q6Good h := by
      unfold Legacy.cartesian_helmert at hc
      rw [Option.filter_eq_some_iff] at hc
      obtain ⟨hc, -⟩ := hc
      obtain ⟨d, h1, h2⟩ := Option.bind_eq_some_iff.1 hc
      exact (hd d h1).2.2 h h2
    exact gh.2
  | none =>
    dsimp only
    by_cases hs : l.prepare = .Skip ∨ l.in_kind ≠ .Angular
    · simp only [hs, ite_true]
      exact q6_id _ fun c => rfl
    · simp only [hs, ite_false]
      have D := q6_datum_forward l hh hd
      have V : Q6Rows (fun d => match l.vertical with | some v => v.forward d | none => Except.ok d)
          (fun c f => match l.vertical with | some v => v.forward_batch c f | none => (c, f)) := by
        cases h : l.vertical with
        | none => exact q6_id _ fun c => rfl
        | some v => exact (hv v h).1
      intro c f hz
      have hm : Rs.imin (Int.ofNat c.size) (Int.ofNat f.size) = (c.size : ℤ) := by simp [hz, Rs.imin]
      beta_reduce
      rw [hm]
      refine q6_loop_then (q6Prepare l.entry) c f hz _ _ ?_ fun r hr => ?_
      · rintro i ⟨u, v⟩ hi hs
        dsimp only at hi hs ⊢
        have hv : i < v.size := by omega
        simp only [num_isNan, Bool.false_eq_true, or_false]
        by_cases hn : (Rs.idx v i).isSome = true
        · refine ⟨(u, v), by simp only [hn, ite_true]; rfl, rfl, rfl, ⟨fun e h => h, fun h => ?_⟩, fun k _ _ => rfl⟩
          rw [show Rs.idx v i = none from h] at hn; cases hn
        · have hn' : Rs.idx v i = none := by simpa using hn
          simp only [hn, ite_false]
          cases hg : prepare_forward l.entry (Rs.idx u i).x (Rs.idx u i).y with
          | error e =>
            have ge : q6Prepare l.entry (Rs.idx u i) = .error e := by unfold q6Prepare; rw [hg]; rfl
            refine ⟨(u, Rs.setIdx v i (some e)), rfl, rfl, setIdx_size _ _ _, ?_, fun k hk hne => ?_⟩
            · dsimp only
              rw [q6_idx_set v i i _ hv, ite_eq_left rfl, hn']
              exact ⟨fun e h => (by cases h), fun _ => ⟨fun o ho => (by rw [ge] at ho; cases ho),
                fun e he => (by rw [ge] at he; cases he; rfl)⟩⟩
            · dsimp only
              rw [q6_idx_set v i k _ (by omega), ite_eq_right hne]
          | ok q =>
            have go : q6Prepare l.entry (Rs.idx u i) = .ok { Rs.idx u i with x := q.1, y := q.2 } := by
              unfold q6Prepare; rw [hg]; rfl
            refine ⟨_, rfl, ?_, rfl, ?_, fun k hk hne => ?_⟩
            · dsimp only; rw [setIdx_size, setIdx_size]
            · dsimp only
              rw [q6_idx_set _ i i _ (by rw [setIdx_size]; exact hi), ite_eq_left rfl,
                q6_idx_set u i i _ hi, ite_eq_left rfl, hn']
              exact ⟨fun e h => (by cases h), fun _ => ⟨fun o ho => (by rw [go] at ho; cases ho; rfl),
                fun e he => (by rw [go] at he; cases he)⟩⟩
            · dsimp only
              rw [q6_idx_set _ i k _ (by rw [setIdx_size]; exact hk), ite_eq_right hne, q6_idx_set u i k _ hk,
                ite_eq_right hne]
      · have K := q6_at_comp (q6_at_comp hr D) V
        revert K
        cases l.horizontal with
        | some h => cases l.vertical <;> exact fun K => K
        | none =>
          cases l.datum with
          | none => cases l.vertical <;> exact fun K => K
          | some d =>
            obtain ⟨w, loc, hel⟩ := d
            cases hel <;> cases l.vertical <;> exact fun K => K

/-- The geocentric latitude that `+geoc` asks for on the way back. -/
private noncomputable def q6Geoc (fr : Frame ℝ) (c : Coord ℝ) : Except TransformError (Coord ℝ) :=
  .ok (if fr.geoc = true then { c with y := geographic_to_geocentric c.y fr.factor_one_es } else c)

private theorem q6_after (l : Legacy ℝ) (c : Coord ℝ) : Legacy.after_inner l c =
    if l.in_kind ≠ .Angular then .ok c else
      ((match l.vertical with | some v => v.inverse c | none => .ok c) >>= Legacy.datum_inverse l) >>= q6Geoc l.entry := by
  unfold Legacy.after_inner
  dsimp only
  split
  · rfl
  · have T : ∀ d, (do
        let t'4 ← Legacy.datum_inverse l d
        if l.entry.geoc = true then
            pure { t'4 with y := geographic_to_geocentric t'4.y l.entry.factor_one_es }
          else pure t'4 : Except TransformError (Coord ℝ)) = Legacy.datum_inverse l d >>= q6Geoc l.entry := by
      intro d
      unfold q6Geoc
      cases Legacy.datum_inverse l d with
      | error e => rfl
      | ok w =>
        dsimp only [bind, Except.bind]
        split <;> rfl
    cases l.vertical with
    | none => exact T c
    | some v =>
      dsimp only
      cases h : v.inverse c with
      | error e => rfl
      | ok w => exact T w

private theorem q6_geoc_loop (k : ℝ) (c : Array (Coord ℝ)) (f : Array (Option TransformError)) (h : f.size = c.size)
    (g : Coord ℝ → Except TransformError (Coord ℝ))
    (hg : ∀ d, g d = .ok { d with y := geographic_to_geocentric d.y k }) :
    Q6At g c f (Id.run (forIn (Rs.rangeI 0 (Int.ofNat c.size)) c fun i s =>
      (ForInStep.yield (Rs.setIdx s i { Rs.idx s i with y := geographic_to_geocentric (Rs.idx s i).y k }) :
        Id (ForInStep (Array (Coord ℝ))))), f) := by
  have L := range_inv 0 (Int.ofNat c.size) (by simp) c (fun i s =>
      (ForInStep.yield (Rs.setIdx s i { Rs.idx s i with y := geographic_to_geocentric (Rs.idx s i).y k }) :
        Id (ForInStep (Array (Coord ℝ)))))
    (fun i s => s.size = c.size ∧ ∀ j : ℕ, j < c.size →
      ((j : ℤ) < i → Rs.idx s j = { Rs.idx c j with y := geographic_to_geocentric (Rs.idx c j).y k }) ∧
      (i ≤ (j : ℤ) → Rs.idx s j = Rs.idx c j))
    (fun s => s.size = c.size ∧ ∀ j : ℕ, j < c.size →
      Rs.idx s j = { Rs.idx c j with y := geographic_to_geocentric (Rs.idx c j).y k })
    ⟨rfl, fun j _ => ⟨fun h => by omega, fun _ => rfl⟩⟩
    (fun s hs => ⟨hs.1, fun j hj => (hs.2 j hj).1 (by simpa using hj)⟩)
    (by
      rintro i s i0 i1 ⟨h1, h2⟩
      refine Or.inr ⟨_, rfl, by rw [setIdx_size]; exact h1, fun j hj => ?_⟩
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le i0
      rw [q6_idx_set s n j _ (by omega)]
      by_cases e : n = j
      · subst e
        rw [ite_eq_left rfl, (h2 n hj).2 le_rfl]
        exact ⟨fun _ => rfl, fun h => by omega⟩
      · rw [ite_eq_right e]
        exact ⟨fun h => (h2 j hj).1 (by omega), fun h => (h2 j hj).2 (by omega)⟩)
  refine ⟨L.1, h, fun j hj => ⟨fun e he => he, fun hn => ⟨fun o ho => ?_, fun e he => ?_⟩⟩⟩
  · rw [hg] at ho; cases ho
    exact Prod.ext (L.2 j hj) hn
  · rw [hg] at he; cases he

/-- On the way back too: the geoid, the datum and the geocentric latitude are taken off a point alone and off a batch
in the same way, and the same points are refused, for the same reason. -/
theorem q6_after_inner_batch (l : Legacy ℝ) (hh : ∀ s, l.horizontal = some s → Q6Good s)
    (hd : ∀ d, l.datum = some d → Q6Good d.wgs84 ∧ Q6Good d.local' ∧ ∀ h, d.helmert = some h → Q6Good h)
    (hv : ∀ s, l.vertical = some s → Q6Good s) :
    Q6Rows (Legacy.after_inner l) (Legacy.after_inner_batch l) := by
  have e1 : Legacy.after_inner l = _ := funext (q6_after l)
  rw [e1]
  unfold Legacy.after_inner_batch
  by_cases hs : l.in_kind ≠ .Angular
  · simp only [ne_eq, hs, not_false_eq_true, ite_true]
    exact q6_id _ fun c => rfl
  · simp only [hs, ite_false]
    have D := q6_datum_inverse l hh hd
    have V : Q6Rows (fun d => match l.vertical with | some v => v.inverse d | none => Except.ok d)
        (fun c f => match l.vertical with | some v => v.inverse_batch c f | none => (c, f)) := by
      cases h : l.vertical with
      | none => exact q6_id _ fun c => rfl
      | some v => exact (hv v h).2
    have G : Q6Rows (q6Geoc l.entry) (fun c f => if l.entry.geoc = true then
        (Id.run (forIn (Rs.rangeI 0 (Int.ofNat c.size)) c fun i s => (ForInStep.yield (Rs.setIdx s i
          { Rs.idx s i with y := geographic_to_geocentric (Rs.idx s i).y l.entry.factor_one_es }) :
            Id (ForInStep (Array (Coord ℝ))))), f) else (c, f)) := by
      intro c f hz
      split
      · next hg => exact q6_geoc_loop l.entry.factor_one_es c f hz _ fun d => by unfold q6Geoc; rw [ite_eq_left hg]
      · next hg => exact q6_id _ (fun d => by unfold q6Geoc; rw [ite_eq_right hg]) c f hz
    intro c f hz
    have K := q6_comp (q6_comp V D) G c f hz
    revert K
    by_cases hg : l.entry.geoc = true
    · simp only [hg, ite_true]
      cases l.horizontal with
      | some h => cases l.vertical <;> exact fun K => K
      | none =>
        cases l.datum with
        | none => cases l.vertical <;> exact fun K => K
        | some d =>
          obtain ⟨w, loc, hel⟩ := d
          cases hel <;> cases l.vertical <;> exact fun K => K
    · simp only [hg, ite_false]
      cases l.horizontal with
      | some h => cases l.vertical <;> exact fun K => K
      | none =>
        cases l.datum with
        | none => cases l.vertical <;> exact fun K => K
        | some d =>
          obtain ⟨w, loc, hel⟩ := d
          cases hel <;> cases l.vertical <;> exact fun K => K

/-- An operation with `+towgs84`, `+nadgrids`, `+geoidgrids` or `+axis` gives in a batch, both ways, what it gives for
each point alone: the accepted points have the same answer, the refused ones the same reason, and one refused point
changes nothing for the others. The parts are asked to do so themselves, which every step without a batch of its own
does. (Over the reals: a point that is not a number is not covered.) -/
theorem q6_legacy_batch (l : Legacy ℝ) (hi : Q6Good l.inner) (hh : ∀ s, l.horizontal = some s → Q6Good s)
    (hd : ∀ d, l.datum = some d → Q6Good d.wgs84 ∧ Q6Good d.local' ∧ ∀ h, d.helmert = some h → Q6Good h)
    (hv : ∀ s, l.vertical = some s → Q6Good s) (ha : ∀ s, l.axis = some s → Q6Good s) :
    Q6Rows (Legacy.forward l) (Legacy.forward_batch l) ∧ Q6Rows (Legacy.inverse l) (Legacy.inverse_batch l) := by
  have F := q6_before_inner_batch l hh hd hv
  have B := q6_after_inner_batch l hh hd hv
  constructor
  · unfold Legacy.forward_batch
    dsimp only
    by_cases hn : l.inner.needs_pipeline_stack = true
    · simp only [hn, ite_true]
      exact q6_one_by_one _
    · simp only [hn, Bool.false_eq_true, ite_false]
      have K := q6_comp F hi.1
      unfold Legacy.forward
      cases h : l.axis with
      | none =>
        simp only [bind_pure]
        exact K
      | some a =>
        have K2 := q6_comp K (ha a h).1
        simp only [bind_assoc] at K2
        exact K2
  · unfold Legacy.inverse_batch
    dsimp only
    by_cases hn : l.inner.needs_pipeline_stack = true
    · simp only [hn, ite_true]
      exact q6_one_by_one _
    · simp only [hn, Bool.false_eq_true, ite_false]
      unfold Legacy.inverse
      cases h : Legacy.axis_back l with
      | none =>
        have K := q6_comp hi.2 B
        exact K
      | some a =>
        have ga : Q6Good a := by
          unfold Legacy.axis_back at h
          rw [Option.filter_eq_some_iff] at h
          exact ha a h.1
        have K2 := q6_comp ga.2 (q6_comp hi.2 B)
        exact K2

/-- A step without a batch of its own meets what `q6_legacy_batch` asks of the parts, and so do the kernels without a
vector path: their rows are done one by one. -/
theorem q6_one_by_one_rows (s : Step ℝ) (h1 : s.forward_batch = Step.forward_batch' s)
    (h2 : s.inverse_batch = Step.inverse_batch' s) (g : Coord ℝ → Except TransformError (Coord ℝ)) :
    Q6Good s ∧ Q6Rows g (fun c f => classic_batch.one_by_one c f g) := by
  refine ⟨⟨?_, ?_⟩, q6_one_by_one g⟩
  · rw [h1]; exact q6_one_by_one s.forward
  · rw [h2]; exact q6_one_by_one s.inverse

end ProjModel.Gen.engine.legacy
