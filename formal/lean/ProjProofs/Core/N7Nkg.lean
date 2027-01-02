import ProjProofs.LemmasC
import ProjModel.Gen.engine.nkg.s08

/-! # `nkg`: what is read of the base -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace ProjModel.Gen.engine.nkg

open LotC

theorem n7_loop_e {β σ ε : Type} (l : List β) (f : β → σ → Except ε (ForInStep σ)) (P Q : σ → Prop)
    (hf : ∀ a s t, P s → f a s = .ok t → (match t with | .yield s' => P s' | .done s' => Q s')) :
    ∀ s r, P s → forIn l s f = .ok r → P r ∨ Q r := by
  induction l with
  | nil => intro s r h e; cases e; exact Or.inl h
  | cons a l ih =>
    intro s r h e
    rw [List.forIn_cons] at e
    obtain ⟨t, e1, e2⟩ := bind_eq_ok e
    have h1 := hf a s t h e1
    cases t with
    | done s' => cases e2; exact Or.inr h1
    | yield s' => exact ih s' r h1 e2

/-- What is known of an answer: the list of the operations being read is given back as it was, and a chain that is ready has a link. -/
def N7Fine (stack : Array (String × String)) (x : Except Gen.outside.SqlError (Found ℝ × Array (String × String))) : Prop :=
  ∀ f st, x = .ok (f, st) → st = stack ∧ ∀ links, f = .Ready links → links ≠ #[]

/-- A row is in a table exactly when the base gives one. -/
theorem n7_table_has (c : Gen.outside.Connection ℝ) (sql auth code : String) (b : Bool) (h : table_has c sql auth code = .ok b) :
    b = true ↔ (Gen.outside.Connection.query_row c sql #[.Text (Rs.bytes auth), .Text (Rs.bytes code)] (fun _ => .ok ()) : Except Gen.outside.SqlError Unit) = .ok () := by
  unfold table_has at h
  split at h
  · rename_i e; cases h; simp [e]
  · rename_i e; cases h; simp [e]
  · cases h

/-- A whole number read from a cell is a number of 64 bits when the cell holds a text or a real; NULL is absent, never zero, and a real
that is not whole is refused. -/
theorem n7_cell_i64 (row : Gen.outside.Row ℝ) (i : ℤ) (o : Option ℤ) (h : cell_i64 row i = .ok o) :
    ∃ v, Gen.outside.Row.get_ref row i = .ok v ∧ match v with
      | .Null => o = none
      | .Integer n => o = some n
      | .Text b => ∃ s n, Rs.fromUtf8 b = .ok s ∧ Rs.parseInt (-(2 ^ 63)) (2 ^ 63 - 1) s = .ok n ∧ o = some n
      | .Real x => ∃ n, whole_i64 x = some n ∧ o = some n
      | .Blob _ => False := by
  unfold cell_i64 at h
  obtain ⟨v, h1, h⟩ := bind_eq_ok h
  refine ⟨v, h1, ?_⟩
  cases v with
  | Null => cases h; rfl
  | Integer n => cases h; rfl
  | Text b =>
    simp only at h ⊢
    cases e : Rs.fromUtf8 b with
    | error x => rw [e] at h; cases h
    | ok s =>
      rw [e] at h
      simp only [Except.mapError, except_bind_ok] at h
      cases e2 : Rs.parseInt (-(2 ^ 63)) (2 ^ 63 - 1) s with
      | error x => rw [e2] at h; cases h
      | ok n => rw [e2] at h; cases h; exact ⟨s, n, rfl, e2, rfl⟩
  | Real x =>
    simp only at h ⊢
    cases e : whole_i64 x with
    | none => rw [e] at h; cases h
    | some n => rw [e] at h; cases h; exact ⟨n, rfl, rfl⟩
  | Blob _ => cases h

/-- A Helmert read of the base is absent, refused with its reason, or ready as one forward link: never a chain, never a grid. -/
theorem n7_read_helmert (c : Gen.outside.Connection ℝ) (auth code : String) (t : Targets ℝ) (f : Found ℝ) (h : read_helmert c auth code t = .ok f) :
    f = .Missing ∨ (∃ s, f = .Unsupported s) ∨ ∃ shift, f = .Ready #[.Helmert .Forward shift] := by
  unfold read_helmert at h
  simp only [except_throw, except_pure] at h
  split at h
  · split at h
    · cases h; exact Or.inr (Or.inl ⟨_, rfl⟩)
    split at h
    · split at h
      · iterate 7 obtain ⟨_, -, h⟩ := bind_eq_ok h
        split at h
        · cases h; exact Or.inr (Or.inr ⟨_, rfl⟩)
        · cases h; exact Or.inr (Or.inl ⟨_, rfl⟩)
      · cases h; exact Or.inr (Or.inl ⟨_, rfl⟩)
    · cases h; exact Or.inr (Or.inl ⟨_, rfl⟩)
  · cases h; exact Or.inl rfl
  · cases h

/-- An operation of the table of the others is ready only when it is a definition of PROJ whose grids are all there; one whose grid is
missing says so. -/
theorem n7_read_other (c : Gen.outside.Connection ℝ) (auth code : String) (f : Found ℝ) (h : read_other c auth code = .ok f) :
    f = .Grid ∨ (∃ s, f = .Unsupported s) ∨ ∃ text, grids_available (α := ℝ) text = true ∧ f = .Ready #[.Proj .Forward text] := by
  unfold read_other at h
  obtain ⟨⟨a, b, m, g⟩, -, h⟩ := bind_eq_ok h
  simp only [except_pure] at h
  cases m with
  | none => cases h; split <;> simp
  | some m =>
    simp only at h
    split_ifs at h with c1 c2 c3 <;> cases h
    · exact Or.inr (Or.inr ⟨m, by simpa using c2, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨_, rfl⟩)

theorem n7_describe_concat_once (rec' : Unit → describe.Cycle ℝ) (hr : ∀ c a k st, N7Fine st ((rec' ()).engine_nkg_describe c a k st))
    (c : Gen.outside.Connection ℝ) (auth code : String) (stack : Array (String × String)) : N7Fine stack (describe_concat.once rec' c auth code stack) := by
  intro f st h
  unfold describe_concat.once at h
  obtain ⟨statement, -, ha⟩ := bind_eq_ok h
  clear h
  obtain ⟨rows, -, hb⟩ := bind_eq_ok ha
  clear ha
  obtain ⟨r, h1, h⟩ := bind_eq_ok hb
  clear hb
  rw [← Array.forIn_toList] at h1
  have key := n7_loop_e rows.toList _ (fun (s : Option (Found ℝ × Array (String × String)) × Array (String × String) × Array (Link ℝ) × Option String × Bool) =>
      s.1 = none ∧ s.2.1 = stack ∧ (s.2.2.2.1 = none → s.2.2.2.2 = true → s.2.2.1 ≠ #[]))
    (fun s => ∃ x, s.1 = some x ∧ x.2 = stack ∧ ∀ links, x.1 ≠ .Ready links) ?_ _ _ ⟨rfl, rfl, fun _ k => by cases k⟩ h1
  · obtain ⟨o, st', links, uns, saw⟩ := r
    simp only at key h
    rcases key with ⟨rfl, rfl, k⟩ | ⟨x, rfl, k1, k2⟩
    · simp only at h
      split at h
      · cases h; exact ⟨rfl, fun _ e => by cases e⟩
      · rename_i sw
        cases uns with
        | some reason => cases h; exact ⟨rfl, fun _ e => by cases e⟩
        | none =>
          cases h
          exact ⟨rfl, fun l e => by cases e; exact k rfl (by simpa using sw)⟩
    · cases h; exact ⟨k1, fun l e => absurd e (k2 l)⟩
  · clear h h1
    rintro row ⟨o, st', links, uns, saw⟩ t ⟨k1, k2, k3⟩ e
    simp only at k1 k2 k3 e
    obtain ⟨⟨a, b, d⟩, -, e⟩ := bind_eq_ok e
    simp only at e
    split at e
    · obtain ⟨⟨g, st2⟩, e1, e⟩ := bind_eq_ok e
      obtain ⟨g1, g2⟩ := hr _ _ _ _ _ _ e1
      subst g1 k2
      cases g with
      | Grid => cases e; exact ⟨_, rfl, rfl, fun _ n => by cases n⟩
      | Missing => cases e; exact ⟨_, rfl, rfl, fun _ n => by cases n⟩
      | Unsupported reason => cases e; exact ⟨rfl, rfl, fun n => by cases n⟩
      | Ready more =>
        simp only at e
        split_ifs at e with u
        · cases e
          refine ⟨rfl, rfl, fun _ _ n => g2 more rfl ?_⟩
          simpa using (Array.append_eq_empty_iff.mp n).2
        · cases e
          exact ⟨rfl, rfl, fun n => by simp only at n; rw [n] at u; exact absurd rfl u⟩
    · cases e; exact ⟨_, rfl, k2, fun _ n => by cases n⟩

theorem n7_describe_one_once (rec' : Unit → describe.Cycle ℝ) (hr : ∀ c a k st, N7Fine st ((rec' ()).engine_nkg_describe_concat c a k st))
    (c : Gen.outside.Connection ℝ) (auth code : String) (stack : Array (String × String)) : N7Fine stack (describe_one.once rec' c auth code stack) := by
  intro f st h
  unfold describe_one.once at h
  obtain ⟨t1, -, h⟩ := bind_eq_ok h
  split_ifs at h
  · cases e : (rec' ()).engine_nkg_describe_concat c auth code stack with
    | error x => simp only [e] at h; cases h
    | ok x =>
      obtain ⟨g, st'⟩ := x
      simp only [e] at h
      cases h
      exact hr _ _ _ _ _ _ e
  obtain ⟨t2, -, h⟩ := bind_eq_ok h
  split_ifs at h
  · obtain ⟨tg, -, h⟩ := bind_eq_ok h
    obtain ⟨g, h2, h⟩ := bind_eq_ok h
    cases h
    refine ⟨rfl, fun l e => ?_⟩
    rcases n7_read_helmert _ _ _ _ _ h2 with k | ⟨_, k⟩ | ⟨_, k⟩ <;> rw [k] at e <;> cases e
    simp
  obtain ⟨t3, -, h⟩ := bind_eq_ok h
  split_ifs at h
  · obtain ⟨g, h2, h⟩ := bind_eq_ok h
    cases h
    refine ⟨rfl, fun l e => ?_⟩
    rcases n7_read_other _ _ _ _ h2 with k | ⟨_, k⟩ | ⟨_, _, k⟩ <;> rw [k] at e <;> cases e
    simp
  obtain ⟨t4, -, h⟩ := bind_eq_ok h
  split_ifs at h <;> (cases h; exact ⟨rfl, fun _ e => by cases e⟩)

theorem n7_describe_once (rec' : Unit → describe.Cycle ℝ) (hr : ∀ c a k st, N7Fine st ((rec' ()).engine_nkg_describe_one c a k st))
    (c : Gen.outside.Connection ℝ) (auth code : String) (stack : Array (String × String)) : N7Fine stack (describe.once rec' c auth code stack) := by
  intro f st h
  unfold describe.once at h
  simp only at h
  split at h
  · cases h; exact ⟨rfl, fun _ e => by cases e⟩
  · obtain ⟨⟨g, st'⟩, h1, h⟩ := bind_eq_ok h
    obtain ⟨k1, k2⟩ := hr _ _ _ _ _ _ h1
    cases h
    exact ⟨by rw [k1]; simp, k2⟩

theorem n7_describe_deep (n : ℕ) (c : Gen.outside.Connection ℝ) (auth code : String) (stack : Array (String × String)) :
    N7Fine stack ((describe.deep n ()).engine_nkg_describe c auth code stack) ∧
      N7Fine stack ((describe.deep n ()).engine_nkg_describe_concat c auth code stack) ∧
      N7Fine stack ((describe.deep n ()).engine_nkg_describe_one c auth code stack) := by
  induction n generalizing c auth code stack with
  | zero => exact ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
  | succ n ih =>
    exact ⟨n7_describe_once _ (fun c a k st => (ih c a k st).2.2) c auth code stack,
      n7_describe_concat_once _ (fun c a k st => (ih c a k st).1) c auth code stack,
      n7_describe_one_once _ (fun c a k st => (ih c a k st).2.1) c auth code stack⟩

/-- Whatever the base holds, reading an NKG operation gives back the list of the operations being read as it was, even when it stops early:
the guard against an operation that contains itself is never left wrong. A chain that is ready has at least one link. -/
theorem n7_describe (c : Gen.outside.Connection ℝ) (auth code : String) (stack st : Array (String × String)) (f : Found ℝ) :
    (describe c auth code stack = .ok (f, st) → st = stack ∧ ∀ links, f = .Ready links → links ≠ #[]) ∧
      (describe_concat c auth code stack = .ok (f, st) → st = stack ∧ ∀ links, f = .Ready links → links ≠ #[]) ∧
      (describe_one c auth code stack = .ok (f, st) → st = stack ∧ ∀ links, f = .Ready links → links ≠ #[]) :=
  ⟨fun h => n7_describe_once _ (fun c a k st => (n7_describe_deep _ c a k st).2.2) c auth code stack f st h,
    fun h => n7_describe_concat_once _ (fun c a k st => (n7_describe_deep _ c a k st).1) c auth code stack f st h,
    fun h => n7_describe_one_once _ (fun c a k st => (n7_describe_deep _ c a k st).2.1) c auth code stack f st h⟩

/-- An operation that is being read already is refused when it comes again. -/
theorem n7_describe_again (c : Gen.outside.Connection ℝ) (auth code : String) (stack : Array (String × String)) (h : (auth, code) ∈ stack) :
    describe c auth code stack = .ok (.Unsupported "authority string", stack) := by
  unfold describe describe.once
  have : (stack.any fun x => decide (x.1 = auth) && decide (x.2 = code)) = true := by
    rw [Array.any_eq_true']
    exact ⟨_, h, by simp⟩
  simp only []
  rw [if_pos this]
  rfl

end ProjModel.Gen.engine.nkg
