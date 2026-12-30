import ProjProofs.Core.Q4Batches
import ProjModel.Gen.proj.s18

/-! # `Proj`: one point, and an array of points -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.T6Convert

open Gen.engine Gen.proj LotC

variable {α : Type} [Num α]

section loops
variable {ε σ γ β : Type}

theorem t6_list_bind (l : List β) (init : σ) (f : β → σ → Except ε (ForInStep σ)) (K : σ → Except ε γ) (P : ℕ → σ → Prop) (Q : Except ε γ → Prop)
    (h0 : P 0 init) (hQ : ∀ s, P l.length s → Q (K s))
    (step : ∀ i (h : i < l.length) s, P i s → (∃ e, f l[i] s = .error e ∧ Q (.error e)) ∨ (∃ s', f l[i] s = .ok (.yield s') ∧ P (i + 1) s')) :
    Q (forIn l init f >>= K) := by
  induction l generalizing init P with
  | nil => exact hQ _ h0
  | cons a l ih =>
    rw [List.forIn_cons]
    rcases step 0 (by simp) init h0 with ⟨e, h, hq⟩ | ⟨s', h, hp⟩
    · simp only [List.getElem_cons_zero] at h; rw [h]; exact hq
    · simp only [List.getElem_cons_zero] at h; rw [h]
      refine ih s' (fun i s => P (i + 1) s) hp (fun s hs => hQ s (by simpa using hs)) ?_
      intro i hi s hs
      have := step (i + 1) (by simpa using hi) s hs
      rwa [List.getElem_cons_succ] at this

theorem t6_array_bind (l : Array β) (init : σ) (f : β → σ → Except ε (ForInStep σ)) (K : σ → Except ε γ) (P : ℕ → σ → Prop) (Q : Except ε γ → Prop)
    (h0 : P 0 init) (hQ : ∀ s, P l.size s → Q (K s))
    (step : ∀ (i : ℕ) p, l[i]? = some p → ∀ s, P i s → (∃ e, f p s = .error e ∧ Q (.error e)) ∨ (∃ s', f p s = .ok (.yield s') ∧ P (i + 1) s')) :
    Q (forIn l init f >>= K) := by
  rw [← Array.forIn_toList]
  refine t6_list_bind _ init f K P Q h0 (fun s hs => hQ s (by simpa using hs)) ?_
  intro i h s hs
  exact step i _ (by rw [Array.getElem?_eq_getElem (by simpa using h)]; simp) s hs

theorem t6_range_bind (hi : ℕ) (init : σ) (f : ℤ → σ → Except ε (ForInStep σ)) (K : σ → Except ε γ) (P : ℕ → σ → Prop) (Q : Except ε γ → Prop)
    (h0 : P 0 init) (hQ : ∀ s, P hi s → Q (K s))
    (step : ∀ i : ℕ, i < hi → ∀ s, P i s → (∃ e, f i s = .error e ∧ Q (.error e)) ∨ (∃ s', f i s = .ok (.yield s') ∧ P (i + 1) s')) :
    Q (forIn (Rs.rangeI 0 hi) init f >>= K) := by
  rw [← Array.forIn_toList]
  refine t6_list_bind _ init f K P Q h0 (fun s hs => hQ s (by simpa using hs)) ?_
  intro i h s hs
  have h' : i < hi := by simpa using h
  have e : (Rs.rangeI 0 (hi : ℤ)).toList[i] = (i : ℤ) := by simp
  rw [e]
  exact step i h' s hs
end loops

/-- What `f` does place by place: either every place gives a value and the result holds them in order, twice, or the result is the error of the first place that fails. -/
def T6Slots {ε β γ : Type} (f : β → Except ε γ) (a : Array β) (r : Except ε (Array γ × Array γ)) : Prop :=
  match r with
  | .ok x => x.2 = x.1 ∧ x.1.size = a.size ∧ ∀ (i : ℕ) (p : β), a[i]? = some p → ∃ q, f p = .ok q ∧ x.1[i]? = some q
  | .error e => ∃ (i : ℕ) (p : β), a[i]? = some p ∧ f p = .error e ∧ ∀ j < i, ∀ q, a[j]? = some q → ∃ v, f q = .ok v

/-- One point through the transform, both ways, with its error as `convert` words it. -/
def T6One (self : Proj α) (way : Direction) (p : α × α) : Except ProjError (α × α) := self.map_point p.1 p.2 way .Conversion

/-- The operation of the transform on one point, its error not yet worded. A CRS alone has none. -/
def T6Raw (self : Proj α) (way : Direction) (c : Coord α) : Except TransformError (Coord α) :=
  match self.body, way with
  | .Native op, .Forward => op.forward c
  | .Native op, .Inverse => op.inverse c
  | .Iso pipeline, way => pipeline.map c way
  | .Single, _ => .error default

/-- One point: a CRS alone refuses it as `NotATransform`; otherwise the operation, or the pipeline, is applied to the point at height 0 and time 0, its `x` and `y` are the answer, and its error is worded as a projection or a conversion. `convert` is this forward, `project` this in the direction asked. -/
theorem t6_map_point (self : Proj α) (x y : α) (way : Direction) (report : Report) (p : α × α) (inverse : Bool) :
    (self.body = .Single → self.map_point x y way report = .error .NotATransform) ∧
    (self.body ≠ .Single → self.map_point x y way report =
      match T6Raw self way (Coord.xy x y) with
      | .ok c => .ok (c.x, c.y)
      | .error e => .error (Proj.facade_error (α := α) e report)) ∧
    self.convert p = self.map_point p.1 p.2 .Forward .Conversion ∧
    self.project p inverse = self.map_point p.1 p.2 (if inverse then .Inverse else .Forward) .Projection := by
  refine ⟨fun h => ?_, fun h => ?_, ?_, ?_⟩
  · unfold Proj.map_point Proj.map_f64 Proj.map_xyz Proj.map_xyzt
    rw [h]; rfl
  · unfold Proj.map_point Proj.map_f64 Proj.map_xyz Proj.map_xyzt T6Raw Coord.xy
    cases hb : self.body with
    | Single => exact absurd hb h
    | Native op =>
      cases way
      · simp only [pure_bind, bind, Except.bind, pure, Except.pure]
        cases op.forward _ <;> rfl
      · simp only [pure_bind, bind, Except.bind, pure, Except.pure]
        cases op.inverse _ <;> rfl
    | Iso pipeline =>
      simp only [pure_bind, bind, Except.bind, pure, Except.pure]
      cases pipeline.map _ way <;> rfl
  · unfold Proj.convert
    cases self.map_point p.1 p.2 .Forward .Conversion <;> rfl
  · unfold Proj.project
    cases inverse
    · show _ = self.map_point p.1 p.2 .Forward .Projection
      simp only [Bool.false_eq_true, ite_false]
      cases self.map_point p.1 p.2 .Forward .Projection <;> rfl
    · simp only [ite_true]
      cases self.map_point p.1 p.2 .Inverse .Projection <;> rfl

theorem t6_idx_get {β : Type} [Inhabited β] (a : Array β) (i : ℕ) (h : i < a.size) : a[i]? = some (Rs.idx a i) := by
  simp [Rs.idx, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h]

theorem t6_idx_of {β : Type} [Inhabited β] (a : Array β) (i : ℕ) (p : β) (h : a[i]? = some p) : Rs.idx a i = p := by
  simp [Rs.idx, Array.getD_eq_getD_getElem?, h]

theorem t6_set_get {β : Type} (a : Array β) (i j : ℕ) (v : β) (h : i < a.size) : (Rs.setIdx a i v)[j]? = if i = j then some v else a[j]? := by
  simp only [Rs.setIdx, Int.toNat_natCast, Array.getElem?_setIfInBounds]
  split <;> simp_all

theorem t6_set_size {β : Type} (a : Array β) (i : ℤ) (v : β) : (Rs.setIdx a i v).size = a.size := by simp [Rs.setIdx]

theorem t6_one (self : Proj α) (way : Direction) (p : α × α) (h : self.body ≠ .Single) :
    T6One self way p = match T6Raw self way (Coord.xy p.1 p.2) with
      | .ok c => .ok (c.x, c.y)
      | .error e => .error (Proj.facade_error (α := α) e .Conversion) :=
  (t6_map_point self p.1 p.2 way .Conversion p true).2.1 h

theorem t6_one_ok (self : Proj α) (way : Direction) (p : α × α) (h : self.body ≠ .Single) (c : Coord α) (hc : T6Raw self way (Coord.xy p.1 p.2) = .ok c) :
    T6One self way p = .ok (c.x, c.y) := by rw [t6_one self way p h, hc]

theorem t6_one_error (self : Proj α) (way : Direction) (p : α × α) (h : self.body ≠ .Single) (e : TransformError) (hc : T6Raw self way (Coord.xy p.1 p.2) = .error e) :
    T6One self way p = .error (Proj.facade_error (α := α) e .Conversion) := by rw [t6_one self way p h, hc]

/-- Up to eight points, one by one: each slot gets what the transform gives for its point alone, or the answer is the error of the first point that fails. A CRS alone refuses the first point. -/
theorem t6_fill_small (self : Proj α) (points : Array (α × α)) (way : Direction) (h : points.size ≤ 8) :
    T6Slots (T6One self way) points (self.fill_small points way) := by
  have single : self.body = .Single → ∀ p, T6One self way p = .error .NotATransform := fun hb p => (t6_map_point self p.1 p.2 way .Conversion p true).1 hb
  have one_ok := t6_one_ok self way
  have one_error := t6_one_error self way
  unfold Proj.fill_small
  dsimp only
  have e1 : Rs.imin (Int.ofNat (Array.replicate (Int.toNat (SMALL_BATCH (α := α))) (Coord.xy (0.0 : α) 0.0)).size) (Int.ofNat points.size) = ((points.size : ℕ) : ℤ) := by
    unfold Rs.imin SMALL_BATCH; simp; omega
  rw [e1]
  obtain ⟨body, a2, a3, a4, a5, a6, a7, a8, a9⟩ := self
  refine t6_range_bind points.size _ _ _ (fun k s => s.size = 8 ∧ ∀ j < k, ∀ q, points[j]? = some q → ∃ v, T6Raw ⟨body, a2, a3, a4, a5, a6, a7, a8, a9⟩ way (Coord.xy q.1 q.2) = .ok v ∧ s[j]? = some v ∧ body ≠ .Single)
    (T6Slots (T6One ⟨body, a2, a3, a4, a5, a6, a7, a8, a9⟩ way) points) ⟨by simp [SMALL_BATCH], fun j hj => by omega⟩ ?_ ?_
  · rintro done ⟨hs, hd⟩
    have e2 : Rs.imin (Int.ofNat points.size) (Int.ofNat done.size) = ((points.size : ℕ) : ℤ) := by unfold Rs.imin; simp; omega
    rw [e2]
    refine t6_range_bind points.size _ _ _ (fun k (s : Array (α × α) × Option ProjError) => s.2 = none ∧ s.1.size = points.size ∧ ∀ j < k, ∀ v, done[j]? = some v → s.1[j]? = some (v.x, v.y))
      (T6Slots (T6One ⟨body, a2, a3, a4, a5, a6, a7, a8, a9⟩ way) points) ?_ ?_ ?_
    · exact ⟨rfl, rfl, fun j hj => by omega⟩
    · rintro ⟨q, n⟩ ⟨h1, h2, h3⟩
      dsimp only at h1 h2 h3
      subst h1
      refine ⟨rfl, h2, fun i p hp => ?_⟩
      have hi : i < points.size := by by_contra c; rw [Array.getElem?_eq_none (by omega)] at hp; cases hp
      obtain ⟨v, v1, v2, v3⟩ := hd i hi p hp
      exact ⟨_, one_ok p v3 v v1, h3 i hi v v2⟩
    · rintro i hi ⟨q, n⟩ ⟨h1, h2, h3⟩
      right
      refine ⟨_, rfl, h1, by simpa [Rs.setIdx] using h2, fun j hj v hv => ?_⟩
      dsimp only at h2 h3 ⊢
      rw [t6_set_get _ _ _ _ (by omega)]
      by_cases c : i = j
      · subst c; rw [ite_eq_left rfl, t6_idx_of _ _ _ hv]
      · rw [ite_eq_right c]; exact h3 j (by omega) v hv
  · rintro i hi s ⟨h1, h2⟩
    have hp := t6_idx_get points i hi
    generalize Rs.idx points i = p at hp ⊢
    have close : ∀ (raw : Except TransformError (Coord α)) (f : Except ProjError (ForInStep (Array (Coord α)))), body ≠ .Single →
        T6Raw ⟨body, a2, a3, a4, a5, a6, a7, a8, a9⟩ way (Coord.xy p.1 p.2) = raw →
        f = (match raw with | .ok v => .ok (.yield (Rs.setIdx s i v)) | .error e => .error (Proj.facade_error (α := α) e .Conversion)) →
        (∃ e, f = .error e ∧ T6Slots (T6One ⟨body, a2, a3, a4, a5, a6, a7, a8, a9⟩ way) points (.error e)) ∨
        (∃ s', f = .ok (.yield s') ∧ (s'.size = 8 ∧ ∀ j < i + 1, ∀ q, points[j]? = some q → ∃ v, T6Raw ⟨body, a2, a3, a4, a5, a6, a7, a8, a9⟩ way (Coord.xy q.1 q.2) = .ok v ∧ s'[j]? = some v ∧ body ≠ .Single)) := by
      intro raw f nb hr hf
      cases raw with
      | error e =>
        refine .inl ⟨_, hf, i, p, hp, one_error p nb e hr, fun j hj q hq => ?_⟩
        obtain ⟨v, v1, -, v3⟩ := h2 j hj q hq
        exact ⟨_, one_ok q v3 v v1⟩
      | ok v =>
        refine .inr ⟨_, hf, by rw [t6_set_size]; exact h1, fun j hj q hq => ?_⟩
        by_cases c : i = j
        · subst c
          rw [hp] at hq; cases hq
          exact ⟨v, hr, by rw [t6_set_get _ _ _ _ (by omega), ite_eq_left rfl], nb⟩
        · obtain ⟨w, w1, w2, w3⟩ := h2 j (by omega) q hq
          exact ⟨w, w1, by rw [t6_set_get _ _ _ _ (by omega), ite_eq_right c]; exact w2, w3⟩
    cases body with
    | Single =>
      left
      refine ⟨_, rfl, i, p, hp, single rfl p, fun j hj q hq => ?_⟩
      obtain ⟨v, -, -, v3⟩ := h2 j hj q hq
      exact absurd rfl v3
    | Native op =>
      cases way
      · refine close (op.forward (Coord.xy p.1 p.2)) _ (by simp) rfl ?_
        dsimp only [bind, Except.bind, pure, Except.pure]
        cases op.forward (Coord.xy p.1 p.2) <;> rfl
      · refine close (op.inverse (Coord.xy p.1 p.2)) _ (by simp) rfl ?_
        dsimp only [bind, Except.bind, pure, Except.pure]
        cases op.inverse (Coord.xy p.1 p.2) <;> rfl
    | Iso pipeline =>
      refine close (pipeline.map (Coord.xy p.1 p.2) way) _ (by simp) (by cases way <;> rfl) ?_
      dsimp only [bind, Except.bind, pure, Except.pure]
      cases pipeline.map (Coord.xy p.1 p.2) way <;> rfl

/-- The batch the transform has for a block of points and their marks. -/
def T6Batch (self : Proj α) (way : Direction) (cs : Array (Coord α)) (ms : Array (Option TransformError)) : Array (Coord α) × Array (Option TransformError) :=
  match self.body, way with
  | .Native op, .Forward => op.forward_batch cs ms
  | .Native op, .Inverse => op.inverse_batch cs ms
  | .Iso pipeline, way => pipeline.map_batch cs way ms
  | .Single, _ => (cs, ms)

/-- `r` holds what `f` gives row by row: its answer and no mark, or the mark of its error. -/
def T6Rows (f : Coord α → Except TransformError (Coord α)) (cs : Array (Coord α)) (r : Array (Coord α) × Array (Option TransformError)) : Prop :=
  r.1.size = cs.size ∧ r.2.size = cs.size ∧ ∀ (i : ℕ) (c : Coord α), cs[i]? = some c →
    (∀ v, f c = .ok v → r.1[i]? = some v ∧ r.2[i]? = some none) ∧ (∀ e, f c = .error e → r.2[i]? = some (some e))

/-- The batch of the transform does, on each point of a fresh block, what the transform does on the point alone: its answer and no mark, or the mark of its error. -/
def T6BatchSame (self : Proj α) (way : Direction) : Prop :=
  ∀ cs : Array (Coord α), T6Rows (T6Raw self way) cs (T6Batch self way cs (Array.replicate cs.size none))

theorem t6_first_some {ε : Type} (l : List (Option ε)) :
    (∀ e, (l.filterMap fun x => x)[0]? = some e → ∃ i : ℕ, l[i]? = some (some e) ∧ ∀ j < i, l[j]? = some none) ∧
    ((l.filterMap fun x => x)[0]? = none → ∀ j < l.length, l[j]? = some none) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases a with
    | some b =>
      refine ⟨fun e h => ⟨0, ?_, by omega⟩, fun h => ?_⟩
      · simpa using h
      · simp at h
    | none =>
      simp only [List.filterMap_cons]
      refine ⟨fun e h => ?_, fun h j hj => ?_⟩
      · obtain ⟨i, h1, h2⟩ := ih.1 e h
        refine ⟨i + 1, by simpa using h1, fun j hj => ?_⟩
        rcases j with _ | j
        · rfl
        · simpa using h2 j (by omega)
      · rcases j with _ | j
        · rfl
        · simpa using ih.2 h j (by simpa using hj)

theorem t6_blit {β : Type} (a : Array β) (lo hi j : ℕ) (v : β) (h1 : hi ≤ a.size) (h2 : lo + j < hi) :
    Rs.blit a lo (Rs.setIdx (Rs.slice a lo hi) j v) = Rs.setIdx a ((lo + j : ℕ) : ℤ) v := by
  have s1 : (a.extract 0 lo).size = lo := by simp; omega
  have s0 : (a.extract lo hi).size = hi - lo := by simp; omega
  have s2 : ((a.extract lo hi).setIfInBounds j v).size = hi - lo := by simp; omega
  apply Array.ext_getElem?
  intro m
  show ((a.extract 0 lo ++ (a.extract lo hi).setIfInBounds j v) ++ a.extract (lo + ((a.extract lo hi).setIfInBounds j v).size) a.size)[m]? = (a.setIfInBounds (lo + j) v)[m]?
  rw [s2, Array.getElem?_append, Array.size_append, s1, s2, Array.getElem?_append, s1, Array.getElem?_setIfInBounds, Array.getElem?_setIfInBounds, s0,
    show lo + (hi - lo) = hi by omega]
  rcases lt_or_ge m lo with c | c
  · rw [ite_eq_left (by omega : m < hi), ite_eq_left c, ite_eq_right (by omega : ¬ lo + j = m), Array.getElem?_extract, ite_eq_left (by omega), Nat.zero_add]
  · rcases lt_or_ge m hi with d | d
    · rw [ite_eq_left d, ite_eq_right (by omega : ¬ m < lo)]
      by_cases q : j = m - lo
      · rw [ite_eq_left q, ite_eq_left (by omega : lo + j = m), ite_eq_left (by omega : j < hi - lo), ite_eq_left (by omega : lo + j < a.size)]
      · rw [ite_eq_right q, ite_eq_right (by omega : ¬ lo + j = m), Array.getElem?_extract, ite_eq_left (by omega), show lo + (m - lo) = m by omega]
    · rw [ite_eq_right (by omega : ¬ m < hi), ite_eq_right (by omega : ¬ lo + j = m), Array.getElem?_extract]
      split
      · congr 1; omega
      · rw [Array.getElem?_eq_none (by omega)]

/-- Any number of points. Under eight they are done one by one; from eight on, in blocks of 1024 through the batch of the transform, supposed to do on each point what the transform does on it alone (`T6BatchSame`). Then the slots get, in order, what each point gives alone, or the answer is the error of the first point that fails, the same as point by point. -/
theorem t6_fill_array (self : Proj α) (points : Array (α × α)) (way : Direction) (h : points.size < 8 ∨ T6BatchSame self way) :
    T6Slots (T6One self way) points (self.fill_array points way) := by
  unfold Proj.fill_array
  by_cases h0 : points.size = 0
  · have : points = #[] := Array.eq_empty_of_size_eq_zero h0
    subst this
    exact ⟨rfl, rfl, fun i p hp => by simp at hp⟩
  have h0' : ¬ points.isEmpty = true := by simp; intro c; exact h0 (by simp [c])
  dsimp only
  rw [ite_eq_right h0']
  by_cases hb : self.body = .Single
  · rw [hb]
    exact ⟨0, _, t6_idx_get points 0 (by omega), (t6_map_point self _ _ way .Conversion (points[0]'(by omega)) true).1 hb, fun j hj => by omega⟩
  split
  · next hc => cases q : self.body <;> simp_all
  refine t6_array_bind _ _ _ _ (fun _ _ => True) (T6Slots (T6One self way) points) trivial ?_ (fun i p h s _ => .inr ⟨_, rfl, trivial⟩)
  rintro ⟨⟩ -
  by_cases h8 : points.size < 8
  · rw [ite_eq_left (show Int.ofNat points.size < SMALL_BATCH (α := α) by unfold SMALL_BATCH; simp; omega)]
    have := t6_fill_small self points way (by omega)
    revert this
    cases hr : self.fill_small points way with
    | error e => exact id
    | ok r => rintro ⟨a, b, c⟩; exact ⟨a, b, c⟩
  · rw [ite_eq_right (show ¬ Int.ofNat points.size < SMALL_BATCH (α := α) by unfold SMALL_BATCH; simp; omega)]
    have hs : T6BatchSame self way := h.resolve_left h8
    have en : (Int.ofNat points.size + FILL_CHUNK (α := α) - 1) / FILL_CHUNK (α := α) = (((points.size + 1023) / 1024 : ℕ) : ℤ) := by
      unfold FILL_CHUNK; simp; omega
    rw [en]
    have one_ok := fun p => t6_one_ok self way p hb
    have one_error := fun p => t6_one_error self way p hb
    refine t6_range_bind _ _ _ _ (fun k (s : Array (α × α) × Array (Coord α) × Array (Option TransformError) × Option ProjError) =>
        s.2.2.2 = none ∧ s.1.size = points.size ∧ ∀ (j : ℕ) (p : α × α), points[j]? = some p →
          (j < k * 1024 → ∃ q, T6One self way p = .ok q ∧ s.1[j]? = some q) ∧ (k * 1024 ≤ j → s.1[j]? = some p))
      (T6Slots (T6One self way) points) ⟨rfl, rfl, fun j p hp => ⟨fun q => by omega, fun _ => hp⟩⟩ ?_ ?_
    · rintro ⟨pts, b, m, nar⟩ ⟨n1, n2, n3⟩
      dsimp only at n1 n2 n3
      subst n1
      refine ⟨rfl, n2, fun i p hp => ?_⟩
      have hi : i < points.size := by by_contra c; rw [Array.getElem?_eq_none (by omega)] at hp; cases hp
      exact (n3 i p hp).1 (by omega)
    · rintro k hk ⟨pts, b, m, nar⟩ ⟨n1, n2, n3⟩
      dsimp only at n1 n2 n3
      subst n1
      obtain ⟨lo, elo⟩ : ∃ lo, lo = k * 1024 := ⟨_, rfl⟩
      obtain ⟨hi, ehi⟩ : ∃ hi, hi = min ((k + 1) * 1024) points.size := ⟨_, rfl⟩
      have e1 : (k : ℤ) * FILL_CHUNK (α := α) = (lo : ℤ) := by unfold FILL_CHUNK; omega
      have e2 : Rs.imin (((k : ℤ) + 1) * FILL_CHUNK (α := α)) (Int.ofNat pts.size) = (hi : ℤ) := by
        unfold FILL_CHUNK Rs.imin; rw [n2, ehi]; simp
      have hlo : lo < hi := by omega
      have hhi : hi ≤ pts.size := by omega
      dsimp only
      simp only [e1, e2]
      refine t6_array_bind _ _ _ _ (fun i (cc : Array (Coord α)) => cc.size = i ∧ ∀ (j : ℕ) (p : α × α), j < i → (Rs.slice pts lo hi)[j]? = some p → cc[j]? = some (Coord.xy p.1 p.2))
        (fun r => (∃ e, r = .error e ∧ T6Slots (T6One self way) points (.error e)) ∨ ∃ s' : Array (α × α) × Array (Coord α) × Array (Option TransformError) × Option ProjError, r = .ok (ForInStep.yield s') ∧
          s'.2.2.2 = none ∧ s'.1.size = points.size ∧ ∀ (j : ℕ) (p : α × α), points[j]? = some p →
          (j < (k + 1) * 1024 → ∃ q, T6One self way p = .ok q ∧ s'.1[j]? = some q) ∧ ((k + 1) * 1024 ≤ j → s'.1[j]? = some p)) ⟨by simp, fun j p hj => by omega⟩ ?_ ?_
      · rintro blk ⟨b1, b2⟩
        have zs : (Rs.slice pts lo hi).size = hi - lo := by simp [Rs.slice]; omega
        rw [zs] at b1 b2
        have sl : ∀ (j : ℕ) (p : α × α), lo + j < hi → points[lo + j]? = some p → blk[j]? = some (Coord.xy p.1 p.2) := by
          intro j p hj hp
          refine b2 j p (by omega) ?_
          have := (n3 (lo + j) p hp).2 (by omega)
          simp only [Rs.slice, Int.toNat_natCast, Array.getElem?_extract]
          rw [ite_eq_left (by omega)]; exact this
        have fresh : Rs.slice (#[] : Array (Option TransformError)) 0 (Int.ofNat blk.size) ++ Array.replicate ((Int.ofNat blk.size).toNat - (#[] : Array (Option TransformError)).size) none = Array.replicate blk.size none := by
          simp [Rs.slice]
        have hR := hs blk
        have full : ∀ x : Array (Option TransformError), Rs.slice x 0 (Int.ofNat x.size) = x := by intro x; simp [Rs.slice]
        simp only [fresh, full]
        obtain ⟨body, a2, a3, a4, a5, a6, a7, a8, a9⟩ := self
        dsimp only at hb ⊢
        have tail : ∀ (r : Array (Coord α) × Array (Option TransformError)) (f1 : Except ProjError (ForInStep (Array (α × α) × Array (Coord α) × Array (Option TransformError) × Option ProjError))),
            T6Rows (T6Raw ⟨body, a2, a3, a4, a5, a6, a7, a8, a9⟩ way) blk r →
            ((∃ e, (r.2.filterMap fun x => x)[0]? = some e ∧ f1 = .error (Proj.facade_error (α := α) e .Conversion)) ∨
              ((r.2.filterMap fun x => x)[0]? = none ∧ ∃ m', f1 = (forIn (Rs.rangeI 0 ((hi - lo : ℕ) : ℤ)) (pts, (none : Option ProjError)) (fun t (s : Array (α × α) × Option ProjError) =>
                (Except.ok (ForInStep.yield (Rs.blit s.1 lo (Rs.setIdx (Rs.slice s.1 lo hi) t ((Rs.idx r.1 t).x, (Rs.idx r.1 t).y)), s.2)) : Except ProjError _)) >>=
                fun s => .ok (.yield (s.1, r.1, m', s.2))))) →
            (∃ e, f1 = .error e ∧ T6Slots (T6One ⟨body, a2, a3, a4, a5, a6, a7, a8, a9⟩ way) points (.error e)) ∨ ∃ s' : Array (α × α) × Array (Coord α) × Array (Option TransformError) × Option ProjError, f1 = .ok (ForInStep.yield s') ∧
              s'.2.2.2 = none ∧ s'.1.size = points.size ∧ ∀ (j : ℕ) (p : α × α), points[j]? = some p →
              (j < (k + 1) * 1024 → ∃ q, T6One ⟨body, a2, a3, a4, a5, a6, a7, a8, a9⟩ way p = .ok q ∧ s'.1[j]? = some q) ∧ ((k + 1) * 1024 ≤ j → s'.1[j]? = some p) := by
          rintro r f1 ⟨r1, r2, r3⟩ hf
          have good : ∀ (j : ℕ) (p : α × α), lo + j < hi → points[lo + j]? = some p → r.2[j]? = some none →
              ∃ v, T6Raw ⟨body, a2, a3, a4, a5, a6, a7, a8, a9⟩ way (Coord.xy p.1 p.2) = .ok v ∧ r.1[j]? = some v := by
            intro j p hj hp hm
            have := r3 j _ (sl j p hj hp)
            cases hv : T6Raw ⟨body, a2, a3, a4, a5, a6, a7, a8, a9⟩ way (Coord.xy p.1 p.2) with
            | ok v => exact ⟨v, rfl, (this.1 v hv).1⟩
            | error e => rw [this.2 e hv] at hm; cases hm
          rcases hf with ⟨e, he, rfl⟩ | ⟨he, m', rfl⟩
          · left
            refine ⟨_, rfl, ?_⟩
            have fl := t6_first_some r.2.toList
            obtain ⟨i, i1, i2⟩ := fl.1 e (by rw [← he]; simp [← Array.getElem?_toList])
            have hi' : i < hi - lo := by
              by_contra c
              rw [List.getElem?_eq_none (by simp; omega)] at i1; cases i1
            obtain ⟨p, hp⟩ : ∃ p, points[lo + i]? = some p := ⟨_, Array.getElem?_eq_getElem (by omega)⟩
            refine ⟨lo + i, p, hp, ?_, ?_⟩
            · cases hv : T6Raw ⟨body, a2, a3, a4, a5, a6, a7, a8, a9⟩ way (Coord.xy p.1 p.2) with
              | ok v =>
                have := ((r3 i _ (sl i p (by omega) hp)).1 v hv).2
                rw [Array.getElem?_toList, this] at i1; cases i1
              | error e' =>
                have := (r3 i _ (sl i p (by omega) hp)).2 e' hv
                rw [Array.getElem?_toList, this] at i1; cases i1
                exact one_error p _ hv
            · intro j hj q hq
              by_cases c : j < lo
              · obtain ⟨v, hv, -⟩ := (n3 j q hq).1 (by omega)
                exact ⟨v, hv⟩
              · obtain ⟨j', rfl⟩ : ∃ j', j = lo + j' := ⟨j - lo, by omega⟩
                have := i2 j' (by omega)
                rw [Array.getElem?_toList] at this
                obtain ⟨v, hv, -⟩ := good j' q (by omega) hq this
                exact ⟨_, one_ok q v hv⟩
          · right
            have none_all : ∀ j < hi - lo, r.2[j]? = some none := by
              intro j hj
              have := (t6_first_some r.2.toList).2 (by rw [← he]; simp [← Array.getElem?_toList]) j (by simp; omega)
              rwa [Array.getElem?_toList] at this
            refine t6_range_bind _ _ _ _ (fun i (s : Array (α × α) × Option ProjError) => s.2 = none ∧ s.1.size = points.size ∧ ∀ (j : ℕ) (p : α × α), points[j]? = some p →
                (j < lo + i → ∃ q, T6One ⟨body, a2, a3, a4, a5, a6, a7, a8, a9⟩ way p = .ok q ∧ s.1[j]? = some q) ∧ (lo + i ≤ j → s.1[j]? = some p))
              (fun f1 => ∃ s' : Array (α × α) × Array (Coord α) × Array (Option TransformError) × Option ProjError, f1 = .ok (ForInStep.yield s') ∧
              s'.2.2.2 = none ∧ s'.1.size = points.size ∧ ∀ (j : ℕ) (p : α × α), points[j]? = some p →
              (j < (k + 1) * 1024 → ∃ q, T6One ⟨body, a2, a3, a4, a5, a6, a7, a8, a9⟩ way p = .ok q ∧ s'.1[j]? = some q) ∧ ((k + 1) * 1024 ≤ j → s'.1[j]? = some p)) ?_ ?_ ?_
            · exact ⟨rfl, n2, fun j p hp => ⟨fun q => (n3 j p hp).1 (by omega), fun q => (n3 j p hp).2 (by omega)⟩⟩
            · rintro ⟨q, n⟩ ⟨h1, h2, h3⟩
              refine ⟨_, rfl, h1, h2, fun j p hp => ?_⟩
              have hj : j < points.size := by by_contra c; rw [Array.getElem?_eq_none (by omega)] at hp; cases hp
              exact ⟨fun c => (h3 j p hp).1 (by omega), fun c => (h3 j p hp).2 (by omega)⟩
            · rintro i hi' ⟨q, n⟩ ⟨h1, h2, h3⟩
              dsimp only at h1 h2 h3
              refine .inr ⟨_, rfl, h1, ?_⟩
              dsimp only
              rw [t6_blit q lo hi i _ (by omega) (by omega)]
              refine ⟨by rw [t6_set_size]; exact h2, fun j p hp => ?_⟩
              rw [t6_set_get _ _ _ _ (by omega)]
              refine ⟨fun c => ?_, fun c => ?_⟩
              · by_cases d : lo + i = j
                · subst d
                  obtain ⟨v, v1, v2⟩ := good i p (by omega) hp (none_all i hi')
                  rw [ite_eq_left rfl, t6_idx_of _ _ _ v2]
                  exact ⟨_, one_ok p v v1, rfl⟩
                · rw [ite_eq_right d]; exact (h3 j p hp).1 (by omega)
              · rw [ite_eq_right (by omega)]; exact (h3 j p hp).2 (by omega)
        have cnt : ∀ r : Array (Coord α) × Array (Option TransformError), T6Rows (T6Raw ⟨body, a2, a3, a4, a5, a6, a7, a8, a9⟩ way) blk r →
            Rs.imin (Int.ofNat (Rs.slice pts lo hi).size) (Int.ofNat r.1.size) = ((hi - lo : ℕ) : ℤ) := by
          rintro r ⟨r1, -, -⟩
          rw [zs, r1, b1]; simp [Rs.imin]
        cases body with
        | Single => exact absurd rfl hb
        | Native op =>
          cases way
          · have hR : T6Rows _ blk (op.forward_batch blk (Array.replicate blk.size none)) := hR
            refine tail _ _ hR ?_
            dsimp only
            rw [cnt _ hR]
            cases hg : Rs.getO (Array.filterMap (fun x => x) (op.forward_batch blk (Array.replicate blk.size none)).2) 0 with
            | some e => exact .inl ⟨e, hg, rfl⟩
            | none => exact .inr ⟨hg, _, rfl⟩
          · have hR : T6Rows _ blk (op.inverse_batch blk (Array.replicate blk.size none)) := hR
            refine tail _ _ hR ?_
            dsimp only
            rw [cnt _ hR]
            cases hg : Rs.getO (Array.filterMap (fun x => x) (op.inverse_batch blk (Array.replicate blk.size none)).2) 0 with
            | some e => exact .inl ⟨e, hg, rfl⟩
            | none => exact .inr ⟨hg, _, rfl⟩
        | Iso pipeline =>
          have hR : T6Rows (T6Raw ⟨.Iso pipeline, a2, a3, a4, a5, a6, a7, a8, a9⟩ way) blk (pipeline.map_batch blk way (Array.replicate blk.size none)) := by cases way <;> exact hR
          refine tail _ _ hR ?_
          dsimp only
          rw [cnt _ hR]
          cases hg : Rs.getO (Array.filterMap (fun x => x) (pipeline.map_batch blk way (Array.replicate blk.size none)).2) 0 with
          | some e => exact .inl ⟨e, hg, rfl⟩
          | none => exact .inr ⟨hg, _, rfl⟩
      · rintro i p hp cc ⟨c1, c2⟩
        refine .inr ⟨_, rfl, by simp [c1], fun j q hj hq => ?_⟩
        rw [Array.getElem?_push]
        by_cases c : j = i
        · subst c; rw [ite_eq_left c1.symm]; rw [hp] at hq; cases hq; rfl
        · rw [ite_eq_right (by omega)]; exact c2 j q (by omega) hq

/-- `convert_array` gives slot by slot what `convert` gives for the point of the slot, or the error of the first point `convert` refuses: always under eight points, and from eight on when the batch of the transform does what the transform does on a point alone. -/
theorem t6_convert_array (self : Proj α) (points : Array (α × α)) (h : points.size < 8 ∨ T6BatchSame self .Forward) :
    T6Slots self.convert points (self.convert_array points) := by
  have := t6_fill_array self points .Forward h
  have e : T6One self .Forward = self.convert := funext fun p => ((t6_map_point self p.1 p.2 .Forward .Conversion p true).2.2.1).symm
  rw [e] at this
  unfold Proj.convert_array
  dsimp only
  revert this
  cases self.fill_array points .Forward with
  | error e => exact id
  | ok r => rintro ⟨a, b, c⟩; exact ⟨a, b, c⟩

/-- `project_array` is the same in the direction asked, its errors being worded as those of a conversion. -/
theorem t6_project_array (self : Proj α) (points : Array (α × α)) (inverse : Bool) (h : points.size < 8 ∨ T6BatchSame self (if inverse then .Inverse else .Forward)) :
    T6Slots (T6One self (if inverse then .Inverse else .Forward)) points (self.project_array points inverse) := by
  unfold Proj.project_array
  dsimp only
  cases inverse
  all_goals
    have := t6_fill_array self points _ h
    revert this
    simp only [ite_true, ite_false, Bool.false_eq_true]
  · cases self.fill_array points .Forward with
    | error e => exact id
    | ok r => rintro ⟨a, b, c⟩; exact ⟨a, b, c⟩
  · cases self.fill_array points .Inverse with
    | error e => exact id
    | ok r => rintro ⟨a, b, c⟩; exact ⟨a, b, c⟩

theorem t6_rows_of (f : Coord α → Except TransformError (Coord α)) (cs : Array (Coord α)) (r : Array (Coord α) × Array (Option TransformError))
    (h : r.1.size = cs.size ∧ r.2.size = cs.size ∧ ∀ i : ℕ, i < cs.size → Q4Batches.Q4One f (Rs.idx cs i) (Rs.idx (Array.replicate cs.size (none : Option TransformError)) i) (Rs.idx r.1 i) (Rs.idx r.2 i)) :
    T6Rows f cs r := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun i c hc => ?_⟩
  have hi : i < cs.size := by by_contra q; rw [Array.getElem?_eq_none (by omega)] at hc; cases hc
  have := h3 i hi
  rw [t6_idx_of _ _ _ hc, t6_idx_of _ i none (by simp [hi])] at this
  rw [t6_idx_get r.1 i (by omega), t6_idx_get r.2 i (by omega)]
  unfold Q4Batches.Q4One at this
  dsimp only at this
  constructor
  · intro v hv
    rw [hv] at this
    rw [this.1, this.2]; exact ⟨rfl, rfl⟩
  · intro e he
    rw [he] at this
    rw [this.2]

/-- The batch does what the transform does on a point alone for an operation without vectors of its own: an ordinary projection, the automatic transverse Mercator, longitude and latitude, a geocentric identity. -/
theorem t6_plain_batch (self : Proj α) (op : Operation α) (hb : self.body = .Native op) (hp : Q4Batches.Q4Plain op.step) (way : Direction) : T6BatchSame self way := by
  intro cs
  have mn : Rs.imin (Int.ofNat cs.size) (Int.ofNat (Array.replicate cs.size (none : Option TransformError)).size) = Int.ofNat cs.size := by unfold Rs.imin; simp
  have fw : ∀ s : Step α, T6Rows s.forward cs (s.forward_batch' cs (Array.replicate cs.size none)) := by
    intro s
    apply t6_rows_of
    unfold Step.forward_batch'
    dsimp only
    rw [mn]
    refine Q4Batches.q4_loop s.forward cs _ (by simp) _ ?_
    intro i t
    split <;> [skip; rfl]
    cases s.forward (Rs.idx t.1 i) <;> rfl
  have iv : ∀ s : Step α, T6Rows s.inverse cs (s.inverse_batch' cs (Array.replicate cs.size none)) := by
    intro s
    apply t6_rows_of
    unfold Step.inverse_batch'
    dsimp only
    rw [mn]
    refine Q4Batches.q4_loop s.inverse cs _ (by simp) _ ?_
    intro i t
    split <;> [skip; rfl]
    cases s.inverse (Rs.idx t.1 i) <;> rfl
  obtain ⟨body, a2, a3, a4, a5, a6, a7, a8, a9⟩ := self
  dsimp only at hb
  subst hb
  obtain ⟨step, name, ctx, ps⟩ := op
  cases way
  · cases hp <;> exact fw _
  · cases hp <;> exact iv _

/-- For such an operation, whatever the number of points, `convert_array` gives slot by slot what `convert` gives, or the error of the first point refused. -/
theorem t6_convert_array_plain (self : Proj α) (op : Operation α) (hb : self.body = .Native op) (hp : Q4Batches.Q4Plain op.step) (points : Array (α × α)) :
    T6Slots self.convert points (self.convert_array points) :=
  t6_convert_array self points (.inr (t6_plain_batch self op hb hp .Forward))

/-- The bounds in the plane are those of the box at height 0: the errors are kept, and the answer is the low corner then the high corner, `x` before `y`. `transform_bounds` is the forward direction. -/
theorem t6_transform_bounds (self : Proj α) (direction : Direction) (left bottom right top : α) (densify : Int) :
    self.transform_bounds_in direction left bottom right top densify =
      (match self.bounds direction #[left, bottom, 0.0] #[right, top, 0.0] densify .Two with
      | .ok (lo, hi) => .ok #[Rs.idx lo 0, Rs.idx lo 1, Rs.idx hi 0, Rs.idx hi 1]
      | .error e => .error e) ∧
    self.transform_bounds left bottom right top densify = self.transform_bounds_in .Forward left bottom right top densify := by
  refine ⟨?_, rfl⟩
  unfold Proj.transform_bounds_in
  dsimp only [bind, Except.bind, pure, Except.pure]
  cases self.bounds direction #[left, bottom, 0.0] #[right, top, 0.0] densify .Two <;> rfl

/-- The text of `{:?}` of a transform shows the five fields of `proj_info`, a text between quotes, and never fails. -/
theorem t6_proj_fmt (self : Proj α) (f : String) :
    self.fmt f = .ok (f ++ ("Proj { id: " ++ (match self.proj_info.id' with | some v => "Some(" ++ Rs.quoted v ++ ")" | none => "None") ++
      ", description: " ++ (match self.proj_info.description with | some v => "Some(" ++ Rs.quoted v ++ ")" | none => "None") ++
      ", definition: " ++ (match self.proj_info.definition with | some v => "Some(" ++ Rs.quoted v ++ ")" | none => "None") ++
      ", has_inverse: " ++ toString self.proj_info.has_inverse ++ ", accuracy: " ++ Rs.debugF self.proj_info.accuracy ++ " }")) := by
  unfold Proj.fmt
  generalize self.proj_info = info
  rfl

end ProjModel.T6Convert
