import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.factory.s06

/-! # `iso19111::factory`: the queries by kind, the layout and the structure of a database, for any answer of the database -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.R1Registry

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.factory

variable {α : Type} [Num α]

private theorem r1map_error {ε ε' β : Type} {f : ε → ε'} {x : Except ε β} {v : β} (h : Except.mapError f x = .ok v) : x = .ok v := by
  cases x <;> cases h; rfl

/-- The version of a layout is read from any database without a guess: for each row the engine gives, in its order, one pair with the two texts of the
row. A row whose key or value is not a text, or a query that fails, is an error. -/
theorem r1_layout_rows (conn : Gen.outside.Connection α) (schema : String) (out : Array (String × String)) (h : layout_rows conn schema = .ok out) :
    ∃ sql raw, conn.ask sql #[] = .ok raw ∧ (raw.size < Rs.loopFuel → List.Forall₂ (fun (w : Gen.outside.Row α) (p : String × String) =>
      w.get_text 0 = .ok p.1 ∧ w.get_text 1 = .ok p.2) raw.toList out.toList) := by
  unfold layout_rows at h
  obtain ⟨st, h0, h⟩ := LotC.bind_eq_ok h
  obtain ⟨q, h1, h⟩ := LotC.bind_eq_ok h
  have h0 := r1map_error h0
  have h1 := r1map_error h1
  cases h0
  obtain ⟨raw, h2, h1⟩ := LotC.bind_eq_ok h1
  cases h1
  refine ⟨_, raw, h2, fun small => ?_⟩
  obtain ⟨s, h3, h⟩ := LotC.bind_eq_ok h
  cases h
  clear h2
  generalize Rs.loopFuel = n at h3 small
  refine LotC.while_inv_e n _ s _ (fun s : Gen.outside.Rows α × Array (String × String) => ∃ l, raw.toList = l ++ s.1.left.toList
      ∧ List.Forall₂ (fun (w : Gen.outside.Row α) (p : String × String) => w.get_text 0 = .ok p.1 ∧ w.get_text 1 = .ok p.2) l s.2.toList)
    (fun s => List.Forall₂ (fun (w : Gen.outside.Row α) (p : String × String) => w.get_text 0 = .ok p.1 ∧ w.get_text 1 = .ok p.2) raw.toList s.2.toList)
    (fun s => s.1.left.size) ⟨[], rfl, List.Forall₂.nil⟩ small ?_ h3
  intro i s t ⟨l, e, c⟩ ht
  dsimp only [Gen.outside.Rows.next] at ht
  obtain ⟨o, ho, ht⟩ := LotC.bind_eq_ok (show (Except.mapError _ (Except.map _ (Except.ok (Rs.getO s.1.left 0, ({ left := Rs.slice s.1.left 1 (Int.ofNat s.1.left.size) } : Gen.outside.Rows α)))) >>= _) = _ from ht)
  cases ho
  dsimp only at ht
  have tl : (Rs.slice s.1.left 1 (Int.ofNat s.1.left.size)).toList = s.1.left.toList.drop 1 := by
    simp [Rs.slice, List.extract_eq_take_drop]
  split at ht
  · rename_i row hrow
    have hrow : s.1.left.toList[0]? = some row := by simpa [Rs.getO] using hrow
    obtain ⟨k, hk, ht⟩ := LotC.bind_eq_ok ht
    obtain ⟨v, hv, ht⟩ := LotC.bind_eq_ok ht
    cases ht
    have hk := r1map_error hk
    have hv := r1map_error hv
    obtain ⟨hd, tail, hl⟩ : ∃ a r, s.1.left.toList = a :: r := by
      cases z : s.1.left.toList with
      | nil => rw [z] at hrow; cases hrow
      | cons a r => exact ⟨a, r, rfl⟩
    rw [hl] at hrow
    cases hrow
    refine ⟨⟨l ++ [row], ?_, ?_⟩, ?_⟩
    · dsimp only
      rw [tl, e, hl]; simp
    · dsimp only
      rw [Array.toList_push]
      exact List.rel_append c (List.Forall₂.cons ⟨hk, hv⟩ List.Forall₂.nil)
    · dsimp only
      rw [← Array.length_toList, tl, ← Array.length_toList, hl]; simp
  · rename_i no
    cases ht
    have z : s.1.left.toList = [] := by
      cases l : s.1.left.toList with
      | nil => rfl
      | cons x l' => exact absurd (show Rs.getO s.1.left 0 = some x by simp [Rs.getO, ← Array.getElem?_toList, l]) (no x)
    dsimp only
    rw [e, z, List.append_nil]; exact c

/-- The texts of the first column of a query to the schema. -/
def R1Schema (db : DatabaseContext α) (kind : String) (texts : Array String) : Prop :=
  ∃ rows, db.query ("SELECT sql||';' FROM " ++ db.attachment.main_schema (α := α) ++ "sqlite_master WHERE type = " ++ kind ++ " ORDER BY rowid") #[] = .ok rows
    ∧ texts = rows.map fun row => (Rs.idx row 0).text

/-- The structure of a database is written in an order that can be run again: its tables, then its views, then its triggers, and only at the end
the two lines of the layout version, which are there exactly when the major version is known. The triggers come from the program itself
only when the database has none and is the embedded one, that leaves them out. -/
theorem r1_database_structure (db : DatabaseContext α) (out : Array String) (h : db.database_structure = .ok out) :
    ∃ tables views triggers kept version major, out = tables ++ views ++ triggers ++ kept ++ version
      ∧ R1Schema db "'table' AND name NOT LIKE 'sqlite_stat%'" tables ∧ R1Schema db "'view'" views ∧ R1Schema db "'trigger'" triggers
      ∧ (kept = #[] ∨ triggers = #[] ∧ db.is_stripped_embedded_image = .ok true ∧ Gen.projdb.trigger_statements (α := α) = .ok kept)
      ∧ db.layout_version "DATABASE.LAYOUT.VERSION.MAJOR" = .ok major
      ∧ ((major ≤ 0 ∧ version = #[]) ∨ (0 < major ∧ ∃ minor, db.layout_version "DATABASE.LAYOUT.VERSION.MINOR" = .ok minor
        ∧ version = #["INSERT INTO metadata VALUES('DATABASE.LAYOUT.VERSION.MAJOR'," ++ toString major ++ ");",
            "INSERT INTO metadata VALUES('DATABASE.LAYOUT.VERSION.MINOR'," ++ toString minor ++ ");"])) := by
  unfold DatabaseContext.database_structure at h
  obtain ⟨s, h1, h⟩ := LotC.bind_eq_ok h
  obtain ⟨major, hm, h⟩ := LotC.bind_eq_ok h
  have key : ∃ tables views triggers kept, s = tables ++ views ++ triggers ++ kept
      ∧ R1Schema db "'table' AND name NOT LIKE 'sqlite_stat%'" tables ∧ R1Schema db "'view'" views ∧ R1Schema db "'trigger'" triggers
      ∧ (kept = #[] ∨ triggers = #[] ∧ db.is_stripped_embedded_image = .ok true ∧ Gen.projdb.trigger_statements (α := α) = .ok kept) := by
    rw [← Array.forIn_toList] at h1
    simp only [List.forIn_cons, List.forIn_nil] at h1
    obtain ⟨t1, a1, h1⟩ := LotC.bind_eq_ok h1
    obtain ⟨tables, q1, a1⟩ := LotC.bind_eq_ok a1
    have n1 : decide ("'table' AND name NOT LIKE 'sqlite_stat%'" = "'trigger'") = false := by decide
    have n2 : decide ("'view'" = "'trigger'") = false := by decide
    have n3 : decide ("'trigger'" = "'trigger'") = true := by decide
    simp only [n1, Bool.false_and, Bool.false_eq_true, ite_false] at a1
    cases a1
    obtain ⟨t2, a2, h1⟩ := LotC.bind_eq_ok h1
    obtain ⟨views, q2, a2⟩ := LotC.bind_eq_ok a2
    simp only [n2, Bool.false_and, Bool.false_eq_true, ite_false] at a2
    cases a2
    obtain ⟨t3, a3, h1⟩ := LotC.bind_eq_ok h1
    obtain ⟨triggers, q3, a3⟩ := LotC.bind_eq_ok a3
    have fin : ∀ x : Array String, t3 = .yield (#[] ++ (tables.map fun row => (Rs.idx row 0).text) ++ (views.map fun row => (Rs.idx row 0).text) ++ (triggers.map fun row => (Rs.idx row 0).text) ++ x)
        → s = (tables.map fun row => (Rs.idx row 0).text) ++ (views.map fun row => (Rs.idx row 0).text) ++ (triggers.map fun row => (Rs.idx row 0).text) ++ x := by
      intro x e
      rw [e] at h1
      cases h1
      simp
    split at a3
    · rename_i none
      have none : triggers = #[] := by
        have := of_decide_eq_true none
        exact Array.size_eq_zero_iff.mp (Int.ofNat.inj this)
      obtain ⟨b, hb, a3⟩ := LotC.bind_eq_ok a3
      split at a3
      · rename_i yes
        obtain ⟨kept, hk, a3⟩ := LotC.bind_eq_ok a3
        cases a3
        exact ⟨_, _, _, kept, fin _ rfl, ⟨_, q1, rfl⟩, ⟨_, q2, rfl⟩, ⟨_, q3, rfl⟩, Or.inr ⟨by rw [none]; simp, by rw [hb, yes], r1map_error hk⟩⟩
      · cases a3
        exact ⟨_, _, _, #[], fin _ (by simp), ⟨_, q1, rfl⟩, ⟨_, q2, rfl⟩, ⟨_, q3, rfl⟩, Or.inl rfl⟩
    · cases a3
      exact ⟨_, _, _, #[], fin _ (by simp), ⟨_, q1, rfl⟩, ⟨_, q2, rfl⟩, ⟨_, q3, rfl⟩, Or.inl rfl⟩
  obtain ⟨tables, views, triggers, kept, e, q1, q2, q3, k⟩ := key
  dsimp only at h
  split at h
  · rename_i pos
    obtain ⟨minor, hn, h⟩ := LotC.bind_eq_ok h
    cases h
    exact ⟨tables, views, triggers, kept, _, major, by rw [e]; apply Array.ext'; simp, q1, q2, q3, k, hm, Or.inr ⟨pos, minor, hn, rfl⟩⟩
  · rename_i neg
    cases h
    exact ⟨tables, views, triggers, kept, #[], major, by rw [e]; simp, q1, q2, q3, k, hm, Or.inl ⟨by omega, rfl⟩⟩

end ProjModel.R1Registry
