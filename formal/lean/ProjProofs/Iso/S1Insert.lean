import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.insert

/-! # What the writer of SQL statements makes of a code, a number and an object -/

set_option linter.unusedVariables false

namespace ProjModel.S1Insert

open ProjModel Gen.iso19111 Gen.iso19111.insert Gen.iso19111.factory

variable {α : Type} [Num α]

def s1_from : ℤ → ℕ → List ℤ
  | _, 0 => []
  | a, k + 1 => a :: s1_from (a + 1) k

theorem s1_from_range (k : ℕ) : ∀ a : ℤ, Rs.rangeI a (a + k) = (s1_from a k).toArray := by
  induction k with
  | zero => intro a; exact LotC.rangeI_nil _ _ (by simp)
  | succ k ih =>
    intro a
    rw [LotC.rangeI_cons _ _ (by push_cast; omega), show a + ((k + 1 : ℕ) : ℤ) = a + 1 + k from by push_cast; ring, ih]
    simp [s1_from]

/-- The query for the n-th code answered, and found at least one row. -/
def S1Taken {ε ρ : Type} (q : ℤ → Except ε (Array ρ)) (m : ℤ) : Prop := ∃ rows, q m = .ok rows ∧ rows ≠ #[]

def s1_round {ε ρ : Type} (q : ℤ → Except ε (Array ρ)) (name : ℤ → String) (n : ℤ) (_ : Option String × Unit) :
    Except ε (ForInStep (Option String × Unit)) := do
  let rows ← q n
  let taken : Bool := !rows.isEmpty
  if ¬ taken = true then pure (.done (some (name n), ())) else pure (.yield (none, ()))

theorem s1_search {ε ρ : Type} (q : ℤ → Except ε (Array ρ)) (name : ℤ → String) (k : ℕ) :
    ∀ a : ℤ,
    (∃ n, a ≤ n ∧ n < a + k ∧ q n = .ok #[] ∧ (∀ m, a ≤ m → m < n → S1Taken q m) ∧
      forIn (s1_from a k) (none, ()) (s1_round q name) = .ok (some (name n), ())) ∨
    (∃ n e, a ≤ n ∧ n < a + k ∧ q n = .error e ∧ (∀ m, a ≤ m → m < n → S1Taken q m) ∧
      forIn (s1_from a k) (none, ()) (s1_round q name) = .error e) ∨
    ((∀ m, a ≤ m → m < a + k → S1Taken q m) ∧ forIn (s1_from a k) (none, ()) (s1_round q name) = .ok (none, ())) := by
  induction k with
  | zero => intro a; exact Or.inr (Or.inr ⟨fun m h1 h2 => by simp at h2; omega, rfl⟩)
  | succ k ih =>
    intro a
    have run : forIn (s1_from a (k + 1)) (none, ()) (s1_round q name) = (do
        match ← s1_round q name a (none, ()) with
        | .done b => pure b
        | .yield b => forIn (s1_from (a + 1) k) b (s1_round q name)) := by
      rw [show s1_from a (k + 1) = a :: s1_from (a + 1) k from rfl, List.forIn_cons]
      cases s1_round q name a (none, ()) with
      | error e => rfl
      | ok b => cases b <;> rfl
    cases hq : q a with
    | error e =>
      refine Or.inr (Or.inl ⟨a, e, le_refl _, by push_cast; omega, hq, fun m h1 h2 => by omega, ?_⟩)
      rw [run]; unfold s1_round; rw [hq]; rfl
    | ok rows =>
      by_cases hr : rows = #[]
      · subst hr
        refine Or.inl ⟨a, le_refl _, by push_cast; omega, hq, fun m h1 h2 => by omega, ?_⟩
        rw [run]; unfold s1_round; rw [hq]; rfl
      · have hr' : rows.isEmpty = false := by simpa using hr
        have run : forIn (s1_from a (k + 1)) (none, ()) (s1_round q name)
            = forIn (s1_from (a + 1) k) (none, ()) (s1_round q name) := by
          rw [run]
          have : s1_round q name a (none, ()) = .ok (.yield (none, ())) := by
            unfold s1_round; rw [hq, LotC.except_bind_ok]; simp [hr', LotC.except_pure]
          rw [this]; rfl
        have low : ∀ n, (∀ m, a + 1 ≤ m → m < n → S1Taken q m) → ∀ m, a ≤ m → m < n → S1Taken q m := by
          intro n h m h1 h2
          rcases eq_or_lt_of_le h1 with rfl | h1
          · exact ⟨rows, hq, hr⟩
          · exact h m (by omega) h2
        rw [run]
        rcases ih (a + 1) with ⟨n, h1, h2, h3, h4, h5⟩ | ⟨n, e, h1, h2, h3, h4, h5⟩ | ⟨h, h5⟩
        · exact Or.inl ⟨n, by omega, by push_cast; omega, h3, low n h4, h5⟩
        · exact Or.inr (Or.inl ⟨n, e, by omega, by push_cast; omega, h3, low n h4, h5⟩)
        · exact Or.inr (Or.inr ⟨by push_cast; exact fun m h1 h2 => low _ h m h1 (by omega), h5⟩)

/-- The n-th code that is tried: the prototype, then the prototype with `_2`, `_3`... -/
def s1_code (prototype : String) (n : ℤ) : String := if n = 1 then prototype else prototype ++ "_" ++ toString n

/-- What the database answers when it is asked for the rows of a table with this authority and this code. -/
def s1_rows (db : DatabaseContext α) (table auth code : String) :=
  DatabaseContext.text_rows (α := α) db ("SELECT 1 FROM " ++ table ++ " WHERE auth_name = ? AND code = ?") #[auth, code]

/-- The code given to a new row is the first of nine that no row of the table has: the prototype, then `_2` to `_9`. Every
answer is one of these three: that code; the error of the first query that fails before one is found; the refusal, when
the nine are taken. -/
theorem s1_free_code (w : Writer α) (table auth prototype : String) :
    let q := fun n : ℤ => s1_rows w.db table auth (s1_code prototype n)
    (∃ n, 1 ≤ n ∧ n ≤ 9 ∧ q n = .ok #[] ∧ (∀ m, 1 ≤ m → m < n → S1Taken q m) ∧
      Writer.free_code w table auth prototype = .ok (s1_code prototype n)) ∨
    (∃ n e, 1 ≤ n ∧ n ≤ 9 ∧ q n = .error e ∧ (∀ m, 1 ≤ m → m < n → S1Taken q m) ∧
      Writer.free_code w table auth prototype = .error e) ∨
    ((∀ m, 1 ≤ m → m ≤ 9 → S1Taken q m) ∧
      Writer.free_code w table auth prototype = .error (.Format ("Cannot insert " ++ table ++ ": too many similar codes"))) := by
  intro q
  have run : Writer.free_code w table auth prototype = (do
      let r ← forIn (s1_from 1 9) (none, ()) (s1_round q (s1_code prototype))
      match r.1 with
      | some r => pure r
      | none => throw (.Format ("Cannot insert " ++ table ++ ": too many similar codes"))) := by
    unfold Writer.free_code find_free_code
    rw [show Rs.rangeI 1 10 = (s1_from 1 9).toArray from s1_from_range 9 1]
    rw [← Array.forIn_toList]
    refine congrArg₂ _ (congrArg _ ?_) ?_
    · funext n s
      rfl
    · funext r
      obtain ⟨_ | c, _⟩ := r <;> rfl
  rcases s1_search q (s1_code prototype) 9 1 with ⟨n, h1, h2, h3, h4, h5⟩ | ⟨n, e, h1, h2, h3, h4, h5⟩ | ⟨h, h5⟩
  · exact Or.inl ⟨n, h1, by omega, h3, h4, by rw [run, h5]; rfl⟩
  · exact Or.inr (Or.inl ⟨n, e, h1, by omega, h3, h4, by rw [run, h5]; rfl⟩)
  · exact Or.inr (Or.inr ⟨fun m a b => h m a (by omega), by rw [run, h5]; rfl⟩)

theorem s1_locate (p : Rs.Pattern) (l : List Char) : ∀ n : ℕ, (Rs.locate p l n).isSome = (Rs.locate p l 0).isSome := by
  induction l with
  | nil => intro n; unfold Rs.locate; cases p [] <;> rfl
  | cons c l ih =>
    intro n
    unfold Rs.locate
    cases p (c :: l) with
    | some k => rfl
    | none => exact (ih (n + 1)).trans (ih (0 + 1)).symm

theorem s1_contains_minus (s : String) : Rs.contains ("-" ++ s) (Rs.pStr "9999999999") = Rs.contains s (Rs.pStr "9999999999") := by
  unfold Rs.contains
  rw [show ("-" ++ s).toList = '-' :: s.toList from by simp]
  conv_lhs => unfold Rs.locate
  have : Rs.pStr "9999999999" ('-' :: s.toList) = none := by
    unfold Rs.pStr
    rw [show "9999999999".toList = ['9', '9', '9', '9', '9', '9', '9', '9', '9', '9'] from by decide]
    rfl
  rw [this]
  exact s1_locate _ _ _

/-- A number is written with 15 significant digits, or with 14 when the 15 hold ten nines in a row; and a number with a minus sign (a negative
zero too) is written as its opposite with `-` before it. Which digits these are is not in the model. -/
theorem s1_number (v w : α) (a : Num.abs v = Num.abs w) (hv : Num.isSignNegative v = true) (hw : Num.isSignNegative w = false) :
    (Rs.contains (wkt.format_g v 15) (Rs.pStr "9999999999") = true → number v = wkt.format_g v 14) ∧
    (Rs.contains (wkt.format_g v 15) (Rs.pStr "9999999999") = false → number v = wkt.format_g v 15) ∧
    number v = "-" ++ number w := by
  have minus (p : ℤ) : wkt.format_g (α := α) v p = "-" ++ wkt.format_g (α := α) w p := by
    unfold wkt.format_g
    simp only [a, hv, hw, Id.run, pure, ite_true, Bool.false_eq_true, ite_false]
  refine ⟨fun h => ite_eq_left h, fun h => ite_eq_right (by rw [h]; decide), ?_⟩
  unfold number
  dsimp only
  rw [minus 15, minus 14, s1_contains_minus]
  split <;> rfl

/-- The identifiers of an object that can be written are its own, all and in their order; an extent, a unit, a CRS and an operation give none. -/
theorem s1_identifiers_of (e : model.Ellipsoid α) (m : model.PrimeMeridian α) (g : model.GeodeticReferenceFrame α)
    (v : model.VerticalReferenceFrame α) (n : model.EngineeringDatum α) (d : model.DatumEnsemble α) (x : model.ObjectDomain α)
    (u : model.UnitOfMeasure α) (c : model.Crs α) (o : model.CoordinateOperation α) :
    identifiers_of (.Ellipsoid e) = e.identified.identifiers ∧ identifiers_of (.PrimeMeridian m) = m.identified.identifiers ∧
    identifiers_of (.Datum (.Geodetic g)) = g.identified.identifiers ∧ identifiers_of (.Datum (.Vertical v)) = v.identified.identifiers ∧
    identifiers_of (.Datum (.Engineering n)) = n.identified.identifiers ∧ identifiers_of (.DatumEnsemble d) = d.identified.identifiers ∧
    identifiers_of (.Extent x) = #[] ∧ identifiers_of (.Unit u) = #[] ∧ identifiers_of (.Crs c) = #[] ∧ identifiers_of (.Operation o) = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The kind under which an object is searched, for every object: only four kinds have their own answer, and everything else, an engineering datum,
a CRS and an operation too, is searched as a geodetic datum. -/
theorem s1_object_type (o : AuthorityObject α) :
    (object_type o = .Ellipsoid ↔ ∃ e, o = .Ellipsoid e) ∧ (object_type o = .PrimeMeridian ↔ ∃ m, o = .PrimeMeridian m) ∧
    (object_type o = .DatumEnsemble ↔ ∃ e, o = .DatumEnsemble e) ∧ (object_type o = .VerticalReferenceFrame ↔ ∃ v, o = .Datum (.Vertical v)) ∧
    (object_type o = .GeodeticReferenceFrame ↔ (∃ g, o = .Datum (.Geodetic g)) ∨ (∃ n, o = .Datum (.Engineering n)) ∨
      (∃ x, o = .Extent x) ∨ (∃ u, o = .Unit u) ∨ (∃ c, o = .Crs c) ∨ ∃ p, o = .Operation p) := by
  rcases o with x | u | m | e | (g | v | n) | d | c | p <;> simp [object_type]

/-- The refusal names what was refused: two different things never give the same message. -/
theorem s1_unsupported (a b : String) :
    unsupported (α := α) a = .Format ("cannot insert " ++ a ++ " into a database") ∧ (unsupported (α := α) a = unsupported (α := α) b ↔ a = b) := by
  refine ⟨rfl, ⟨fun h => ?_, fun h => h ▸ rfl⟩⟩
  unfold unsupported at h
  injection h with h
  have h := congrArg String.toList h
  exact String.toList_inj.mp (by simpa using h)

end ProjModel.S1Insert
