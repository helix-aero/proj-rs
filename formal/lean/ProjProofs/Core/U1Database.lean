import ProjProofs.LemmasC
import ProjModel.Gen.bin.cs2cs

/-! # `cs2cs`: what it reads in the database -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.U1Database

open Gen.bin.cs2cs Gen.outside LotC

variable {α : Type} [Num α]

/-- The first row of the answer to a question, when there is one. -/
def u1_first (db : Connection α) (sql : String) (params : Array (ValueRef α)) : Option (Row α) :=
  (db.ask sql params).toOption.bind fun rows => rows[0]?

/-- The two parameters `registry` and `code`, as texts. -/
def u1_key (auth code : String) : Array (ValueRef α) := #[.Text (Rs.bytes auth), .Text (Rs.bytes code)]

theorem u1_query_row {T : Type} [Inhabited T] (db : Connection α) (sql : String) (params : Array (ValueRef α)) (read : Row α → Except SqlError T) :
    (db.query_row sql params read).toOption = (u1_first db sql params).bind fun row => (read row).toOption := by
  unfold Connection.query_row u1_first
  dsimp only [bind, Except.bind]
  cases db.ask sql params with
  | error e => rfl
  | ok rows =>
    show (match rows[0]? with | some row => read row | none => throw SqlError.QueryReturnedNoRows).toOption = rows[0]?.bind _
    cases rows[0]? <;> rfl

/-- Over the reals: a number of a code column is read exactly when it is a whole number; the value is that number, moved to the nearest end of the 64-bit integers when it is outside them. -/
theorem u1_float_to_i64 (x : ℝ) : (∀ n : ℤ, x = n → float_to_i64 x = .ok (max (-2 ^ 63) (min (2 ^ 63 - 1) n))) ∧
    ((¬ ∃ n : ℤ, x = n) → float_to_i64 x = .error (.InvalidColumnType 0 "" .Integer)) := by
  constructor
  · rintro n rfl
    have t : Num.trunc (n : ℝ) = n := by show Real'.trunc (n : ℝ) = n; simp [Real'.trunc]
    have c : ¬ ((¬ (Num.isFinite (n : ℝ) = true)) ∨ ¬ Num.eq ((n : ℝ) - Num.trunc (n : ℝ)) (0.0 : ℝ)) := by
      rw [t]; simp [zero_lit]
    unfold float_to_i64
    rw [ite_eq_right c]
    show Except.ok (Rs.satInt _ _ (n : ℝ)) = _
    congr 1
    simp only [Rs.satInt, num_toInt, Int.floor_intCast, Int.ceil_intCast, ite_self]
    split_ifs <;> omega
  · intro h
    have c : ((¬ (Num.isFinite x = true)) ∨ ¬ Num.eq (x - Num.trunc x) (0.0 : ℝ)) := by
      right
      intro e
      have e : x - Real'.trunc x = 0 := by
        have e' : x - Real'.trunc x = (0.0 : ℝ) := e
        rw [e', zero_lit]
      unfold Real'.trunc at e
      split_ifs at e
      · exact h ⟨_, sub_eq_zero.1 e⟩
      · exact h ⟨_, sub_eq_zero.1 e⟩
    unfold float_to_i64
    rw [ite_eq_left c]
    rfl

/-- A code read as a number: an integer cell is itself, a real cell goes through `float_to_i64`, a text cell must be a 64-bit integer in digits; an empty cell, bytes and a missing column are refused. -/
theorem u1_cell_i64 (row : Row α) (i : ℕ) : cell_i64 row i = (match row.cells[i]? with
    | none => .error .InvalidQuery
    | some (.Integer n) => .ok n
    | some (.Real x) => float_to_i64 x
    | some (.Text bytes) => (match Rs.parseInt (-(2 ^ 63)) (2 ^ 63 - 1) (Rs.fromUtf8Lossy bytes) with
      | .ok n => .ok n
      | .error _ => .error (.ToSqlConversionFailure ""))
    | some _ => .error (.InvalidColumnType i "" .Integer)) := by
  unfold cell_i64 Row.get_ref Rs.getO
  rw [Int.toNat_natCast]
  cases row.cells[i]? with
  | none => rfl
  | some c =>
    cases c with
    | Text bytes =>
      show Except.mapError _ (Rs.parseInt (-(2 ^ 63)) (2 ^ 63 - 1) (Rs.fromUtf8Lossy bytes)) = _
      dsimp only
      cases Rs.parseInt (-(2 ^ 63)) (2 ^ 63 - 1) (Rs.fromUtf8Lossy bytes) <;> rfl
    | _ => rfl

/-- A code read as a text: a text cell is kept as it is, an integer is written in digits, a real one too when it is whole; an empty cell, bytes and a missing column are refused. -/
theorem u1_cell_code (row : Row α) (i : ℕ) : cell_code row i = (match row.cells[i]? with
    | none => .error .InvalidQuery
    | some (.Integer n) => .ok (toString n)
    | some (.Real x) => (match float_to_i64 x with | .ok n => .ok (toString n) | .error e => .error e)
    | some (.Text bytes) => .ok (Rs.fromUtf8Lossy bytes)
    | some _ => .error (.InvalidColumnType i "" .Text)) := by
  unfold cell_code Row.get_ref Rs.getO
  rw [Int.toNat_natCast]
  cases row.cells[i]? with
  | none => rfl
  | some c =>
    cases c with
    | Real x =>
      dsimp only [Rs.okOr, bind, Except.bind]
      cases float_to_i64 x <;> rfl
    | _ => rfl

/-- The box of an extent: the first row of this registry and this code, its cells 0 to 3 being the west, the south, the east and the north; nothing when there is no row or when a cell is no number. -/
theorem u1_extent_code (db : Connection α) (auth : String) (code : Int) (area : Gen.proj.Area α) :
    extent_code db auth code = some area ↔ ∃ row, u1_first db "SELECT west_lon, south_lat, east_lon, north_lat\n         FROM extent WHERE auth_name = ?1 AND code = ?2" #[.Text (Rs.bytes auth), .Integer code] = some row ∧
      row.get_real 0 = .ok area.west ∧ row.get_real 1 = .ok area.south ∧ row.get_real 2 = .ok area.east ∧ row.get_real 3 = .ok area.north := by
  unfold extent_code
  rw [u1_query_row, Option.bind_eq_some_iff]
  refine exists_congr fun row => and_congr_right fun _ => ?_
  dsimp only [bind, Except.bind]
  cases row.get_real 0 with
  | error e => simp [Except.toOption]
  | ok w => cases row.get_real 1 with
    | error e => simp [Except.toOption]
    | ok s => cases row.get_real 2 with
      | error e => simp [Except.toOption]
      | ok e => cases row.get_real 3 with
        | error e => simp [Except.toOption]
        | ok n =>
          obtain ⟨n', s', e', w'⟩ := area
          simp [Except.toOption, Gen.proj.Area.new, pure, Except.pure]
          tauto

/-- What one row of the extents of a name gives: its label `registry:code : description` and its box. -/
def u1_extent_row (row : Row α) : Option (String × Gen.proj.Area α) := do
  let auth ← (row.get_text 0).toOption
  let code ← (cell_i64 row 1).toOption
  let description ← (row.get_text 2).toOption
  let west ← (row.get_real 3).toOption
  let south ← (row.get_real 4).toOption
  let east ← (row.get_real 5).toOption
  let north ← (row.get_real 6).toOption
  return (auth ++ ":" ++ toString code ++ " : " ++ description, ⟨north, south, east, west⟩)

/-- The extents of a name: every row the database answers and that can be read gives one, in the order of the rows; a question that fails gives none. -/
theorem u1_extent_name (db : Connection α) (name : String) :
    extent_name db name = (match db.ask "SELECT auth_name, code, description, west_lon, south_lat, east_lon, north_lat\n         FROM extent WHERE name = ?1 AND deprecated = 0 ORDER BY code" #[.Text (Rs.bytes name)] with
      | .ok rows => rows.filterMap u1_extent_row
      | .error _ => #[]) := by
  unfold extent_name Connection.prepare Statement.query_map
  dsimp only [bind, Except.bind]
  cases db.ask "SELECT auth_name, code, description, west_lon, south_lat, east_lon, north_lat\n         FROM extent WHERE name = ?1 AND deprecated = 0 ORDER BY code" #[.Text (Rs.bytes name)] with
  | error e => rfl
  | ok rows =>
    show Array.filterMap _ (rows.map _) = _
    rw [Array.filterMap_map]
    congr 1
    funext row
    unfold u1_extent_row
    simp only [Function.comp]
    cases row.get_text 0 with
    | error e => rfl
    | ok a => cases cell_i64 row 1 with
      | error e => rfl
      | ok b => cases row.get_text 2 with
        | error e => rfl
        | ok c => cases row.get_real 3 with
          | error e => rfl
          | ok d => cases row.get_real 4 with
            | error e => rfl
            | ok e => cases row.get_real 5 with
              | error e => rfl
              | ok f => cases row.get_real 6 <;> rfl

/-- The box of `registry:code`: asked only for a text with no space, a colon, and a 64-bit integer after the first colon. -/
def u1_area_code (db : Connection α) (area : String) : Option (Gen.proj.Area α) :=
  if Rs.contains area (Rs.pChar ' ') then none else
    (Rs.splitOnce area (Rs.pChar ':')).bind fun p => (Rs.parseInt (-(2 ^ 63)) (2 ^ 63 - 1) p.2).toOption.bind fun code => extent_code db p.1 code

theorem u1_label_loop (l : List (String × Gen.proj.Area α)) (s : String) :
    (Id.run (forIn l s fun (x : String × Gen.proj.Area α) (r : String) => (pure (ForInStep.yield (r.push '\n' ++ "  " ++ x.1)) : Id (ForInStep String)))) =
      s ++ String.join (l.map fun x => "\n  " ++ x.1) := by
  induction l generalizing s with
  | nil => simp
  | cons x l ih =>
    rw [List.forIn_cons]
    show Id.run (forIn l (s.push '\n' ++ "  " ++ x.1) _) = _
    rw [ih, List.map_cons, String.join_cons]
    apply String.toList_inj.1
    simp

theorem u1_label_loop_e (l : List (String × Gen.proj.Area α)) (s : String) :
    (forIn l s fun (x : String × Gen.proj.Area α) (r : String) => (pure (ForInStep.yield (r.push '\n' ++ "  " ++ x.1)) : Except AppError (ForInStep String))) =
      .ok (s ++ String.join (l.map fun x => "\n  " ++ x.1)) := by
  rw [← u1_label_loop]
  induction l generalizing s with
  | nil => rfl
  | cons x l ih => rw [List.forIn_cons, List.forIn_cons]; exact ih _

local macro "u1_tail" d:term:max n:term:max : tactic => `(tactic| (
  generalize extent_name $d $n = rows
  obtain ⟨l⟩ := rows
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
  · rfl
  · rfl
  · have z : (Array.mk (a :: b :: l)).size = l.length + 2 := by simp
    dsimp only
    split
    · next h => rw [z] at h; simp at h; omega
    · next h => rw [z] at h; simp at h; omega
    · rw [← Array.forIn_toList]
      dsimp only
      rw [u1_label_loop_e]; rfl))

/-- `--area`: a code of the database gives its box; any other text must be the name of exactly one extent, whose box is the answer. No database, no extent and several extents are the three refusals, with code 1; the last message lists every candidate, in order. -/
theorem u1_area_bbox (self : Catalog α) (area : String) : self.area_bbox area = (match self.db with
    | none => .error ⟨1, "ERROR: Cannot create database connection: proj.db", true⟩
    | some db => match u1_area_code db area with
      | some box => .ok box
      | none => match (extent_name db area).toList with
        | [] => .error ⟨1, "No area of use matching provided name", true⟩
        | [one] => .ok one.2
        | rows => .error ⟨1, "Several candidates area of use matching provided name :" ++ String.join (rows.map fun row => "\n  " ++ row.1), true⟩) := by
  unfold Catalog.area_bbox
  dsimp only [bind, Except.bind]
  cases self.db with
  | none => rfl
  | some db =>
    dsimp only [Rs.okOr]
    unfold u1_area_code
    by_cases h : Rs.contains area (Rs.pChar ' ') = true
    · rw [ite_eq_right (not_not_intro h), ite_eq_left h]
      dsimp only [Option.bind]; u1_tail db area
    · rw [ite_eq_left h, ite_eq_right h]
      cases Rs.splitOnce area (Rs.pChar ':') with
      | none => (dsimp only [Option.bind, Except.toOption]; u1_tail db area)
      | some p =>
        obtain ⟨auth, code⟩ := p
        dsimp only [Option.bind]
        cases Rs.parseInt (-(2 ^ 63)) (2 ^ 63 - 1) code with
        | error e => (dsimp only [Option.bind, Except.toOption]; u1_tail db area)
        | ok n =>
          dsimp only [Except.toOption]
          cases extent_code db auth n with
          | none => (dsimp only [Option.bind, Except.toOption]; u1_tail db area)
          | some a => rfl

end ProjModel.U1Database
