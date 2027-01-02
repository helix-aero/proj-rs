import ProjProofs.LemmasC
import ProjModel.Gen.projsync

/-! # `projsync`: the numbers of the index

Over any `Num`. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace ProjModel.N6Number

open Gen.projsync LotC

variable {α : Type} [Num α]

/-- The same text, read further. -/
def Moved (r r' : Reader) : Prop := r'.text = r.text ∧ r'.bytes = r.bytes ∧ r.position ≤ r'.position

theorem Moved.trans {a b c : Reader} (h : Moved a b) (k : Moved b c) : Moved a c := ⟨k.1.trans h.1, k.2.1.trans h.2.1, h.2.2.trans k.2.2⟩
theorem moved_one (r : Reader) : Moved r { r with position := r.position + 1 } := ⟨rfl, rfl, by show _ ≤ r.position + 1; omega⟩
theorem Moved.rfl {a : Reader} : Moved a a := ⟨Eq.refl _, Eq.refl _, le_refl _⟩

/-- A loop whose steps only move forward moves forward. -/
theorem loop_moved {β ε : Type} (l : List β) (f : β → Reader → Except ε (ForInStep Reader))
    (step : ∀ i s t, f i s = .ok t → Moved s (match t with | .done s' => s' | .yield s' => s')) :
    ∀ s r, forIn l s f = .ok r → Moved s r := by
  induction l with
  | nil => intro s r e; cases e; exact Moved.rfl
  | cons a l ih =>
    intro s r e
    rw [List.forIn_cons] at e
    obtain ⟨t, h1, e⟩ := bind_eq_ok e
    have := step a s t h1
    cases t with
    | done s' => cases e; exact this
    | yield s' => exact this.trans (ih s' r e)

theorem digits_moved {n : Nat} {p q : Reader} (h : forIn [0:n] p (fun _ (s : Reader) =>
      if ¬((Option.map (fun byte => Rs.isDigit byte) (s.peek (α := α))).getD false) = true then (pure (ForInStep.done s) : Except String _)
      else pure (ForInStep.yield { s with position := s.position + 1 })) = .ok q) : Moved p q := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  refine loop_moved _ _ ?_ p q h
  intro i s t k
  split at k
  · cases k; exact Moved.rfl
  · cases k; exact moved_one s

theorem of_mapError {ε ε' β : Type} {f : ε → ε'} {x : Except ε β} {a : β} (h : Except.mapError f x = .ok a) : x = .ok a := by
  cases x with
  | ok b => cases h; rfl
  | error e => cases h

/-- What is said of a number read. -/
def Goal (r r' : Reader) (j : Json α) : Prop :=
  Moved r r' ∧ r.position < r'.position ∧ ∃ v u, j = .Number v u ∧ (Rs.parseF (Rs.sliceStr r.text r.position r'.position) : Except Unit α) = .ok v ∧
        (u = none ∨ u = (Rs.parseInt 0 (2 ^ 64 - 1) (Rs.sliceStr r.text r.position r'.position)).toOption)

/-- A number read is the one written between the two places of the reader, which moves forward in the same text; it is
kept as a whole number too only when the same piece of text is one that fits in 64 bits. -/
theorem n6_reader_number (r r' : Reader) (j : Json α) (h : r.number (α := α) = .ok (j, r')) :
    Moved r r' ∧ r.position < r'.position ∧ ∃ v u, j = .Number v u ∧ (Rs.parseF (Rs.sliceStr r.text r.position r'.position) : Except Unit α) = .ok v ∧
      (u = none ∨ u = (Rs.parseInt 0 (2 ^ 64 - 1) (Rs.sliceStr r.text r.position r'.position)).toOption) := by
  show Goal r r' j
  have fin : ∀ (q : Reader) (b : Bool), Moved r q → r.position < q.position →
      ((Except.mapError (fun (_ : Unit) => q.error (α := α) "invalid number") (Rs.parseF (Rs.sliceStr q.text r.position q.position) : Except Unit α)) >>= fun v =>
        (pure (Json.Number v (if b = true then (Rs.parseInt 0 (2 ^ 64 - 1) (Rs.sliceStr q.text r.position q.position)).toOption else none), q) : Except String _)) = .ok (j, r') →
      Goal r r' j := by
    intro q b h1 h2 h
    obtain ⟨v, h3, h⟩ := bind_eq_ok h
    cases h
    rw [h1.1] at h3 ⊢
    refine ⟨h1, h2, v, _, rfl, of_mapError h3, ?_⟩
    cases b
    · exact .inl rfl
    · exact .inr rfl
  unfold Reader.number at h
  extract_lets s0 start yes j3 no j2 j1 j0 s1 at h
  have q3 : ∀ q b, Moved r q → r.position < q.position → j3 () q b = .ok (j, r') → Goal r r' j := fun q b h1 h2 h => fin q b h1 h2 h
  clear_value j3
  have q2 : ∀ q, Moved r q → r.position < q.position → j2 () q = .ok (j, r') → Goal r r' j := by
    intro q h1 h2 h
    unfold j2 at h
    beta_reduce at h
    obtain ⟨t, ht, h⟩ := bind_eq_ok h
    have m := digits_moved ht
    exact q3 _ _ (h1.trans m) (lt_of_lt_of_le h2 m.2.2) h
  clear_value j2
  have q1 : ∀ q b, Moved r q → r.position < q.position → j1 () q b = .ok (j, r') → Goal r r' j := by
    intro q b h1 h2 h
    unfold j1 at h
    beta_reduce at h
    have m := moved_one q
    have m' := m.trans (moved_one _)
    by_cases c : (match q.peek (α := α) with | some 101 => true | some 69 => true | _ => false) = true
    · replace h := (if_pos c).symm.trans h
      extract_lets q' q'' at h
      by_cases c' : (match q'.peek (α := α) with | some 43 => true | some 45 => true | _ => false) = true
      · replace h := (if_pos c').symm.trans h
        exact q2 _ (h1.trans m') (lt_of_lt_of_le h2 m'.2.2) h
      · replace h := (if_neg c').symm.trans h
        exact q2 _ (h1.trans m) (lt_of_lt_of_le h2 m.2.2) h
    · replace h := (if_neg c).symm.trans h
      exact q3 _ _ h1 h2 h
  clear_value j1
  have q0 : ∀ q, Moved r q → j0 () q = .ok (j, r') → Goal r r' j := by
    intro q h1 h
    unfold j0 at h
    beta_reduce at h
    extract_lets ds at h
    obtain ⟨t, ht, h⟩ := bind_eq_ok h
    have m := digits_moved ht
    extract_lets t' q' jx at h
    have hx : r.position < t.position → jx () = .ok (j, r') → Goal r r' j := by
      intro h2 h
      unfold jx at h
      beta_reduce at h
      split at h
      · obtain ⟨u, hu, h⟩ := bind_eq_ok h
        have m' := (moved_one t).trans (digits_moved hu)
        exact q1 _ _ ((h1.trans m).trans m') (lt_of_lt_of_le h2 m'.2.2) h
      · exact q1 _ _ (h1.trans m) h2 h
    clear_value jx
    split at h
    · cases h
    · next c =>
      refine hx ?_ h
      have a := m.2.2
      have b := h1.2.2
      have c : ¬ t.position = q.position := c
      omega
  clear_value j0
  split at h
  · exact q0 _ (moved_one r) h
  · exact q0 _ Moved.rfl h

/-- The number at the front of a version is a whole number of 64 bits for any text; a text without one gives 0. -/
theorem n6_atoi (t : String) : -(2 ^ 63) ≤ atoi (α := α) t ∧ atoi (α := α) t ≤ 2 ^ 63 := by
  have rg : ∀ s v, Rs.parseInt (-(2 ^ 63)) (2 ^ 63 - 1) s = .ok v → -(2 ^ 63) ≤ v ∧ v ≤ 2 ^ 63 - 1 := by
    intro s v h
    unfold Rs.parseInt at h
    dsimp only at h
    split at h
    · split at h
      · next c => cases h; exact c
      · cases h
    · cases h
  unfold atoi
  dsimp only
  generalize String.ofList _ = w
  have two : ∀ (sg : Int), (sg = 1 ∨ sg = -1) → -(2 ^ 63) ≤ (Option.map (fun v => sg * v) (Rs.parseInt (-(2 ^ 63)) (2 ^ 63 - 1) w).toOption).getD 0 ∧
      (Option.map (fun v => sg * v) (Rs.parseInt (-(2 ^ 63)) (2 ^ 63 - 1) w).toOption).getD 0 ≤ 2 ^ 63 := by
    intro sg hs
    cases e : Rs.parseInt (-(2 ^ 63)) (2 ^ 63 - 1) w with
    | error x => simp [Except.toOption]
    | ok v =>
      have := rg w v e
      show -(2 ^ 63) ≤ sg * v ∧ sg * v ≤ 2 ^ 63
      rcases hs with rfl | rfl <;> omega
  apply two
  split <;> simp

end ProjModel.N6Number
