import ProjProofs.LemmasC
import ProjProofs.Core.M6ProjsyncIndex

/-! # `projsync`: the index of the files, read

The reader of `files.geojson` and the area of a file made of several polygons. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace ProjModel.N6Sync

open Gen.projsync LotC

/-! ## Several polygons, over the reals -/

/-- The box `m` holds the box `b`, as it is or, when it starts on the antimeridian, moved by one turn. -/
def Holds (m b : Array ℝ) : Prop :=
  ∃ w s e n w' s' e' n' : ℝ, m = #[w, s, e, n] ∧ b = #[w', s', e', n'] ∧ s ≤ s' ∧ n' ≤ n ∧
    ((w ≤ w' ∧ e' ≤ e) ∨ (w' = -180 ∧ w ≤ 180 ∧ e' + 360 ≤ e))

theorem four (a : Array ℝ) (h : a.size = 4) : ∃ w s e n : ℝ, a = #[w, s, e, n] := by
  obtain ⟨l⟩ := a
  match l, h with
  | [w, s, e, n], _ => exact ⟨w, s, e, n, rfl⟩

theorem min_real (a b : ℝ) : Num.min a b = min a b := rfl
theorem max_real (a b : ℝ) : Num.max a b = max a b := rfl

/-- One box more. -/
noncomputable def merge (s b : Array ℝ) : Array ℝ :=
  let s0 := Rs.setIdx s 0 (Num.min (Rs.idx s 0) (Rs.idx b 0))
  let s1 := Rs.setIdx s0 1 (Num.min (Rs.idx s0 1) (Rs.idx b 1))
  let s2 := Rs.setIdx s1 2 (Num.max (Rs.idx s1 2) (Rs.idx b 2))
  Rs.setIdx s2 3 (Num.max (Rs.idx s2 3) (Rs.idx b 3))

theorem merge_four (w s e n w' s' e' n' : ℝ) :
    merge #[w, s, e, n] #[w', s', e', n'] = #[min w w', min s s', max e e', max n n'] := rfl

theorem holds_merge {m x b : Array ℝ} (hm : m.size = 4) (hx : x.size = 4) (h : Holds m b ∨ Holds x b) : Holds (merge m x) b := by
  obtain ⟨w1, s1, e1, n1, rfl⟩ := four m hm
  obtain ⟨w2, s2, e2, n2, rfl⟩ := four x hx
  rw [merge_four]
  rcases h with ⟨w, s, e, n, w', s', e', n', h1, h2, h3, h4, h5⟩ | ⟨w, s, e, n, w', s', e', n', h1, h2, h3, h4, h5⟩ <;>
    (cases h1
     refine ⟨_, _, _, _, w', s', e', n', rfl, h2, ?_, ?_, ?_⟩
     · first | exact (min_le_left _ _).trans h3 | exact (min_le_right _ _).trans h3
     · first | exact h4.trans (le_max_left _ _) | exact h4.trans (le_max_right _ _)
     · rcases h5 with ⟨h5, h6⟩ | ⟨h5, h6, h7⟩
       · left; constructor
         · first | exact (min_le_left _ _).trans h5 | exact (min_le_right _ _).trans h5
         · first | exact h6.trans (le_max_left _ _) | exact h6.trans (le_max_right _ _)
       · right; refine ⟨h5, ?_, ?_⟩
         · first | exact (min_le_left _ _).trans h6 | exact (min_le_right _ _).trans h6
         · first | exact h7.trans (le_max_left _ _) | exact h7.trans (le_max_right _ _))

/-- The boxes put together. -/
theorem merged (turn : Prop) [Decidable turn] (boxes : Array (Array ℝ)) (hb : ∀ b ∈ boxes, b.size = 4) (r : Array ℝ)
    (hr : (forIn boxes (#[] : Array ℝ) (fun bbox s =>
      if turn ∧ Num.eq (Rs.idx bbox 0) (-180.0) then
        if s.isEmpty = true then ForInStep.yield (Rs.setIdx (Rs.setIdx bbox 0 180.0) 2 (Rs.idx (Rs.setIdx bbox 0 180.0) 2 + 360.0))
        else ForInStep.yield (merge s (Rs.setIdx (Rs.setIdx bbox 0 180.0) 2 (Rs.idx (Rs.setIdx bbox 0 180.0) 2 + 360.0)))
      else if s.isEmpty = true then ForInStep.yield bbox else ForInStep.yield (merge s bbox)) : Id (Array ℝ)) = r) :
    (∀ b ∈ boxes, Holds r b) ∧ (r ≠ #[] → r.size = 4 ∧ boxes ≠ #[]) := by
  rw [← hr]
  refine array_inv boxes _ _ (fun n (s : Array ℝ) => (n = 0 ∧ s = #[]) ∨ (0 < n ∧ s.size = 4 ∧ ∀ j (hj : j < n) (hj' : j < boxes.size), Holds s boxes[j]))
    (fun s => (∀ b ∈ boxes, Holds s b) ∧ (s ≠ #[] → s.size = 4 ∧ boxes ≠ #[])) (.inl ⟨rfl, rfl⟩) ?_ ?_
  · rintro s (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
    · have : boxes = #[] := Array.eq_empty_of_size_eq_zero h1
      exact ⟨fun b hb => by rw [this] at hb; simp at hb, fun h => absurd h2 h⟩
    · refine ⟨fun b hb => ?_, fun _ => ⟨h2, fun e => by rw [e] at h1; simp at h1⟩⟩
      obtain ⟨j, hj, e⟩ := Array.getElem_of_mem hb
      rw [← e]; exact h3 j hj hj
  · intro i hi s hs
    right
    obtain ⟨w, s0, e, n, hx⟩ := four boxes[i] (hb _ (Array.getElem_mem hi))
    have mv : ∃ x : Array ℝ, x.size = 4 ∧ Holds x boxes[i] ∧
        (if turn ∧ Num.eq (Rs.idx boxes[i] 0) (-180.0) then
          if s.isEmpty = true then ForInStep.yield (Rs.setIdx (Rs.setIdx boxes[i] 0 180.0) 2 (Rs.idx (Rs.setIdx boxes[i] 0 180.0) 2 + 360.0))
          else ForInStep.yield (merge s (Rs.setIdx (Rs.setIdx boxes[i] 0 180.0) 2 (Rs.idx (Rs.setIdx boxes[i] 0 180.0) 2 + 360.0)))
        else if s.isEmpty = true then ForInStep.yield boxes[i] else ForInStep.yield (merge s boxes[i])) =
        (if s.isEmpty = true then ForInStep.yield x else ForInStep.yield (merge s x) : ForInStep (Array ℝ)) := by
      rw [hx]
      by_cases c : turn ∧ Num.eq (Rs.idx #[w, s0, e, n] 0) (-180.0)
      · rw [if_pos c]
        have c2 : w = -180.0 := c.2
        refine ⟨#[180.0, s0, e + 360.0, n], rfl, ⟨_, _, _, _, w, s0, e, n, rfl, rfl, le_refl _, le_refl _, .inr ⟨?_, ?_, ?_⟩⟩, rfl⟩
        · rw [c2]; norm_num
        · norm_num
        · norm_num
      · rw [if_neg c]
        exact ⟨#[w, s0, e, n], rfl, ⟨_, _, _, _, w, s0, e, n, rfl, rfl, le_refl _, le_refl _, .inl ⟨le_refl _, le_refl _⟩⟩, rfl⟩
    obtain ⟨x, x1, x2, x3⟩ := mv
    rw [x3]
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · subst h2
      refine ⟨x, rfl, .inr ⟨by omega, x1, fun j hj hj' => ?_⟩⟩
      have : j = i := by omega
      subst this; exact x2
    · rw [if_neg (by intro k; rw [Array.isEmpty_iff] at k; rw [k] at h2; simp at h2)]
      refine ⟨merge s x, rfl, .inr ⟨by omega, ?_, fun j hj hj' => ?_⟩⟩
      · simp [merge, h2]
      · by_cases c : j < i
        · exact holds_merge h2 x1 (.inl (h3 j c hj'))
        · have : j = i := by omega
          subst this; exact holds_merge h2 x1 (.inr x2)

/-- The box of a file made of several polygons holds the box of each of them, on this side of the antimeridian or moved by
one turn when it starts on it; there is no box when no polygon has one. -/
theorem n6_multipolygon_bounds (ps : Array (Json ℝ)) :
    (∀ p ∈ ps, (get_bbox p).size = 4 → (∃ a, p = .Array a) → Holds (multipolygon_bounds ps) (get_bbox p)) ∧
      (multipolygon_bounds ps ≠ #[] → (multipolygon_bounds ps).size = 4 ∧ ∃ p ∈ ps, (get_bbox p).size = 4) := by
  unfold multipolygon_bounds
  simp only [id_run, id_pure, id_bind]
  generalize ht : (forIn ps ((false, false, #[]) : Bool × Bool × Array (Array ℝ)) _ : Id (Bool × Bool × Array (Array ℝ))) = t
  have key : (∀ b ∈ t.2.2, b.size = 4 ∧ ∃ p ∈ ps, get_bbox p = b) ∧ ∀ p ∈ ps, (get_bbox p).size = 4 → (∃ a, p = .Array a) → get_bbox p ∈ t.2.2 := by
    rw [← ht]
    refine array_inv ps _ _ (fun n (s : Bool × Bool × Array (Array ℝ)) => (∀ b ∈ s.2.2, b.size = 4 ∧ ∃ p ∈ ps, get_bbox p = b) ∧
        ∀ j (_ : j < n) (hj : j < ps.size), (get_bbox ps[j]).size = 4 → (∃ a, ps[j] = .Array a) → get_bbox ps[j] ∈ s.2.2)
      (fun (s : Bool × Bool × Array (Array ℝ)) => (∀ b ∈ s.2.2, b.size = 4 ∧ ∃ p ∈ ps, get_bbox p = b) ∧ ∀ p ∈ ps, (get_bbox p).size = 4 → (∃ a, p = .Array a) → get_bbox p ∈ s.2.2)
      ⟨fun b hb => by simp at hb, fun j hj => by omega⟩ ?_ ?_
    · rintro s ⟨h1, h2⟩
      refine ⟨h1, fun p hp => ?_⟩
      obtain ⟨j, hj, e⟩ := Array.getElem_of_mem hp
      rw [← e]; exact h2 j hj hj
    · rintro i hi s ⟨h1, h2⟩
      right
      have no : (¬ ((get_bbox ps[i]).size = 4 ∧ ∃ a, ps[i] = .Array a)) → ∀ j (_ : j < i + 1) (hj : j < ps.size), (get_bbox ps[j]).size = 4 → (∃ a, ps[j] = .Array a) → get_bbox ps[j] ∈ s.2.2 := by
        intro c j j1 j2 j3 j4
        by_cases e : j < i
        · exact h2 j e j2 j3 j4
        · have : j = i := by omega
          subst this; exact absurd ⟨j3, j4⟩ c
      have yes : (get_bbox ps[i]).size = 4 → (∀ b ∈ s.2.2.push (get_bbox ps[i]), b.size = 4 ∧ ∃ p ∈ ps, get_bbox p = b) ∧
          ∀ j (_ : j < i + 1) (hj : j < ps.size), (get_bbox ps[j]).size = 4 → (∃ a, ps[j] = .Array a) → get_bbox ps[j] ∈ s.2.2.push (get_bbox ps[i]) := by
        intro c
        refine ⟨fun b hb => ?_, fun j j1 j2 j3 j4 => ?_⟩
        · rcases Array.mem_push.1 hb with hb | hb
          · exact h1 b hb
          · subst hb; exact ⟨c, _, Array.getElem_mem hi, rfl⟩
        · by_cases e : j < i
          · exact Array.mem_push.2 (.inl (h2 j e j2 j3 j4))
          · have : j = i := by omega
            subst this; exact Array.mem_push.2 (.inr rfl)
      split
      · rw [if_neg (by simp)]
        by_cases hm : (get_bbox ps[i]).size = 4
        · have hm' : Int.ofNat (get_bbox ps[i]).size = 4 := by rw [hm]; rfl
          rw [if_pos hm']
          split
          · exact ⟨_, rfl, yes hm⟩
          · split <;> exact ⟨_, rfl, yes hm⟩
        · have hm' : ¬ Int.ofNat (get_bbox ps[i]).size = 4 := fun k => hm (Int.ofNat.inj k)
          rw [if_neg hm']
          exact ⟨_, rfl, h1, no (fun k => hm k.1)⟩
      · next hn =>
        rw [if_pos (by simp)]
        refine ⟨_, rfl, h1, no ?_⟩
        rintro ⟨_, a, ha⟩
        exact hn a ha
  clear ht
  generalize hr : (forIn t.2.2 (#[] : Array ℝ) _ : Id (Array ℝ)) = r
  have m := merged (t.1 = true ∧ t.2.1 = true) t.2.2 (fun b hb => (key.1 b hb).1) r hr
  refine ⟨fun p hp h4 ha => m.1 _ (key.2 p hp h4 ha), fun h => ⟨(m.2 h).1, ?_⟩⟩
  have hne := (m.2 h).2
  have : 0 < t.2.2.size := by
    by_contra k; exact hne (Array.eq_empty_of_size_eq_zero (by omega))
  obtain ⟨h4, p, hp, e⟩ := key.1 _ (Array.getElem_mem this)
  exact ⟨p, hp, by rw [e]; exact h4⟩

/-! ## The reader -/

section reader
variable {α : Type} [Num α]

/-- The same text, read further. -/
def Moved (r r' : Reader) : Prop := r'.text = r.text ∧ r'.bytes = r.bytes ∧ r.position ≤ r'.position

/-- Blanks are passed over: the reader stops on something else or at the end, and every byte passed is a blank. -/
theorem n6_skip_space (r : Reader) (h0 : 0 ≤ r.position) (hs : r.bytes.size < Rs.loopFuel) :
    Moved r (r.skip_space (α := α)) ∧
      (∀ b, Rs.getO r.bytes (r.skip_space (α := α)).position = some b → b ≠ 32 ∧ b ≠ 9 ∧ b ≠ 10 ∧ b ≠ 13) ∧
      ∀ i, r.position ≤ i → i < (r.skip_space (α := α)).position → ∃ b, Rs.getO r.bytes i = some b ∧ (b = 32 ∨ b = 9 ∨ b = 10 ∨ b = 13) := by
  unfold Reader.skip_space
  simp only [id_run, id_pure, id_bind]
  refine while_inv Rs.loopFuel r _ (fun s => Moved r s ∧ ∀ i, r.position ≤ i → i < s.position → ∃ b, Rs.getO r.bytes i = some b ∧ (b = 32 ∨ b = 9 ∨ b = 10 ∨ b = 13))
    (fun s => Moved r s ∧ (∀ b, Rs.getO r.bytes s.position = some b → b ≠ 32 ∧ b ≠ 9 ∧ b ≠ 10 ∧ b ≠ 13) ∧
      ∀ i, r.position ≤ i → i < s.position → ∃ b, Rs.getO r.bytes i = some b ∧ (b = 32 ∨ b = 9 ∨ b = 10 ∨ b = 13))
    (fun s => (r.bytes.size - s.position).toNat) ⟨⟨rfl, rfl, le_refl _⟩, fun i h1 h2 => absurd h1 (by omega)⟩ (by omega) ?_
  rintro i s ⟨⟨a1, a2, a3⟩, a4⟩
  cases hg : Rs.getO r.bytes s.position with
  | none =>
    left; rw [a2, hg]
    exact ⟨s, rfl, ⟨a1, a2, a3⟩, (fun b hb => by rw [hg] at hb; cases hb), a4⟩
  | some b =>
    rw [a2, hg]
    by_cases c : b = 32 ∨ b = 9 ∨ b = 10 ∨ b = 13
    · right
      have hlt : s.position.toNat < r.bytes.size := by
        unfold Rs.getO at hg
        by_contra k
        rw [Array.getElem?_eq_none (by omega)] at hg; cases hg
      refine ⟨{ s with position := s.position + 1 }, by simp [c, a2], ⟨⟨a1, a2, by show _ ≤ s.position + 1; omega⟩, fun j j1 j2 => ?_⟩, ?_⟩
      · have j2 : j < s.position + 1 := j2
        by_cases e : j = s.position
        · subst e; exact ⟨b, hg, c⟩
        · exact a4 j j1 (by omega)
      · show ((r.bytes.size : Int) - (s.position + 1)).toNat < _
        omega
    · left
      refine ⟨s, by simp [c], ⟨a1, a2, a3⟩, fun b' hb => ?_, a4⟩
      rw [hg] at hb; cases hb
      simp only [not_or] at c; exact c

/-- What every step that succeeds keeps is true after the loop. -/
theorem fuel_inv_e {ε β σ : Type} (l : List β) (f : β → σ → Except ε (ForInStep σ)) (P : σ → Prop)
    (step : ∀ i s t, P s → f i s = .ok t → P (match t with | .done s' => s' | .yield s' => s')) :
    ∀ s r, P s → forIn l s f = .ok r → P r := by
  induction l with
  | nil => intro s r h e; cases e; exact h
  | cons a l ih =>
    intro s r h e
    rw [List.forIn_cons] at e
    obtain ⟨t, h1, e⟩ := bind_eq_ok e
    have := step a s t h h1
    cases t with
    | done s' => cases e; exact this
    | yield s' => exact ih s' r this e

theorem range_fuel_e {ε σ : Type} (n : Nat) (init r : σ) (f : Nat → σ → Except ε (ForInStep σ)) (P : σ → Prop) (h0 : P init)
    (step : ∀ i s t, P s → f i s = .ok t → P (match t with | .done s' => s' | .yield s' => s')) (hr : forIn [0:n] init f = .ok r) : P r := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hr
  exact fuel_inv_e _ f P step init r h0 hr

theorem refused {ε β γ : Type} {c : Prop} [Decidable c] {e : ε} {f : β → Except ε γ} {g : Except ε γ} {p : γ}
    (h : (if c then (throw e : Except ε β) >>= f else g) = .ok p) : g = .ok p := by
  by_cases hc : c
  · rw [if_pos hc] at h; cases h
  · rw [if_neg hc] at h; exact h

/-- An escape `\\u` moves the reader by 4 digits, or by 10 bytes for a pair of surrogates; the text stays. -/
theorem n6_unicode_escape (r r' : Reader) (c : Char) (h : r.unicode_escape (α := α) = .ok (c, r')) :
    r'.text = r.text ∧ r'.bytes = r.bytes ∧ (r'.position = r.position + 4 ∨ r'.position = r.position + 10) := by
  unfold Reader.unicode_escape at h
  have hx : ∀ (p q : Reader) (v : Int), p.hex4 (α := α) = .ok (v, q) → q.text = p.text ∧ q.bytes = p.bytes ∧ q.position = p.position + 4 := by
    intro p q v k
    have := M6ProjsyncIndex.m6_hex4 p q v k
    refine ⟨?_, this.2.2, this.1⟩
    unfold Reader.hex4 at k
    obtain ⟨d, _, k⟩ := bind_eq_ok k
    obtain ⟨t, _, k⟩ := bind_eq_ok k
    obtain ⟨n, _, k⟩ := bind_eq_ok k
    cases k; rfl
  obtain ⟨⟨v, q⟩, h1, h⟩ := bind_eq_ok h
  have k1 := hx _ _ _ h1
  dsimp only at h
  split at h
  · replace h := refused h
    obtain ⟨⟨v2, q2⟩, h2, h⟩ := bind_eq_ok h
    have k2 := hx _ _ _ h2
    dsimp only at h k2
    replace h := refused h
    obtain ⟨c', _, h⟩ := bind_eq_ok h
    cases h
    exact ⟨k2.1.trans k1.1, k2.2.1.trans k1.2.1, .inr (by rw [k2.2.2, k1.2.2]; ring)⟩
  · obtain ⟨c', _, h⟩ := bind_eq_ok h
    cases h
    exact ⟨k1.1, k1.2.1, .inl k1.2.2⟩

/-- What is true of the state of the loop of a string. -/
def Reading (r : Reader) (t : Option (String × Reader) × Reader × String) : Prop :=
  t.2.1.text = r.text ∧ t.2.1.bytes = r.bytes ∧ r.position + 1 ≤ t.2.1.position ∧
    ∀ x, t.1 = some x → x.2.text = r.text ∧ x.2.bytes = r.bytes ∧ r.position + 2 ≤ x.2.position ∧ Rs.getO r.bytes (x.2.position - 1) = some 34

theorem reading_on (r p : Reader) (o : String) (h1 : p.text = r.text) (h2 : p.bytes = r.bytes) (h3 : r.position + 1 ≤ p.position) :
    Reading r (none, p, o) := ⟨h1, h2, h3, fun _ h => by cases h⟩

/-- A string read ends on its closing quote, inside the same text. -/
theorem n6_reader_string (r r' : Reader) (s : String) (h : r.string (α := α) = .ok (s, r')) :
    Moved r r' ∧ r.position + 2 ≤ r'.position ∧ Rs.getO r.bytes (r'.position - 1) = some 34 := by
  unfold Reader.string at h
  dsimp only at h
  obtain ⟨t, ht, h⟩ := bind_eq_ok h
  have key : Reading r t := by
    have h0 : Reading r (none, { r with position := r.position + 1 }, "") := reading_on r _ _ rfl rfl (le_refl _)
    refine range_fuel_e _ _ t _ (Reading r) h0 ?_ ht
    rintro i s t ⟨a1, a2, a3, _⟩ k
    split at k
    · next byte hb =>
      split at k
      · cases k
        refine ⟨a1, a2, by show _ ≤ s.2.1.position + 1; omega, fun x hx => ?_⟩
        cases hx
        refine ⟨a1, a2, by show _ ≤ s.2.1.position + 1; omega, ?_⟩
        show Rs.getO r.bytes (s.2.1.position + 1 - 1) = _
        rw [← a2, show s.2.1.position + 1 - 1 = s.2.1.position by ring]; exact hb
      · obtain ⟨esc, _, k⟩ := bind_eq_ok k
        have on : ∀ o, Reading r (none, { s.2.1 with position := s.2.1.position + 1 + 1 }, o) := fun o =>
          reading_on r _ o a1 a2 (by show _ ≤ s.2.1.position + 1 + 1; omega)
        split at k
        all_goals first
          | (cases k; done)
          | (cases k; exact on _)
          | (obtain ⟨⟨ch, q⟩, hu, k⟩ := bind_eq_ok k
             cases k
             have u := n6_unicode_escape _ _ _ hu
             refine reading_on r q _ (u.1.trans a1) (u.2.1.trans a2) ?_
             have u2 := u.2.2
             dsimp only at u2
             omega)
      · split at k
        · cases k
        · obtain ⟨ch, _, k⟩ := bind_eq_ok k
          cases k
          refine reading_on r _ _ a1 a2 ?_
          show _ ≤ s.2.1.position + Int.ofNat _
          have := Int.natCast_nonneg ch.utf8Size
          simp only [Int.ofNat_eq_natCast]; omega
    · cases k
  split at h
  · next x hx =>
    cases h
    have := key.2.2.2 _ hx
    exact ⟨⟨this.1, this.2.1, by have := this.2.2.1; dsimp only at this; omega⟩, this.2.2.1, this.2.2.2⟩
  · cases h

/-- The loop over the digits only moves forward. -/
theorem digits_on (n : Nat) (p q : Reader) (h : forIn [0:n] p (fun _ (s : Reader) =>
      if ¬((Option.map (fun byte => Rs.isDigit byte) (s.peek (α := α))).getD false) = true then (pure (ForInStep.done s) : Except String _)
      else pure (ForInStep.yield { s with position := s.position + 1 })) = .ok q) : Moved p q := by
  refine range_fuel_e n p q _ (Moved p) ⟨rfl, rfl, le_refl _⟩ ?_ h
  rintro i s t ⟨a1, a2, a3⟩ k
  split at k
  · cases k; exact ⟨a1, a2, a3⟩
  · cases k; exact ⟨a1, a2, by show _ ≤ s.position + 1; omega⟩

end reader

end ProjModel.N6Sync
