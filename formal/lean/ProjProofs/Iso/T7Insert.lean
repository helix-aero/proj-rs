import Mathlib.Tactic
import ProjModel.Gen.iso19111.insert

/-! # `iso19111::insert`: a session of insertions, and the rows of a projected CRS -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace ProjModel.T7Insert

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.insert

variable {α : Type} [Num α]

private theorem t7i_bind {ε β γ : Type} {x : Except ε β} {k : β → Except ε γ} {r : γ} : (x >>= k) = .ok r ↔ ∃ a, x = .ok a ∧ k a = .ok r := by
  cases x with
  | error e => exact ⟨fun h => (nomatch h), fun ⟨_, h, _⟩ => (nomatch h)⟩
  | ok a => exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨_, h, h'⟩ => (by cases h; exact h')⟩

/-- A session of insertions opens exactly when none is open on the context and its connection, the own one or another one of the same database, takes the savepoint; the session then holds
this context, marked as in a session. While it is open a second one is refused, and when it ends the context is the one there was before it. -/
theorem t7_insert_session (db : factory.DatabaseContext α) :
    (∀ s, InsertSession.start db = .ok s ↔ db.insert_session = false ∧ (∃ rows, (db.conn.own.getD Gen.outside.embedded).ask "SAVEPOINT proj_insert_session" #[] = .ok rows) ∧
        s = ⟨{ db with insert_session := true }⟩) ∧
      (db.insert_session = true → InsertSession.start db =
        .error (.Invalid "startInsertStatementsSession() cannot be invoked until stopInsertStatementsSession() is.")) ∧
      (∀ s, InsertSession.start db = .ok s → (∀ t, InsertSession.start s.db ≠ .ok t) ∧ s.drop.db = db) ∧
      ∀ s : InsertSession α, s.drop = ⟨{ s.db with insert_session := false }⟩ := by
  have refused (db : factory.DatabaseContext α) (h : db.insert_session = true) : InsertSession.start db =
      .error (.Invalid "startInsertStatementsSession() cannot be invoked until stopInsertStatementsSession() is.") := by
    unfold InsertSession.start
    rw [if_pos (show db.insert_session_flag = true from h)]
    rfl
  have run (sql : String) : db.execute_batch sql = Except.mapError (fun e => .Sql ("Cannot execute " ++ sql ++ ": " ++ e.to_string (α := α)))
      ((db.conn.own.getD Gen.outside.embedded).execute_batch sql) := by
    obtain ⟨⟨own, shared, search⟩, attachment, session⟩ := db
    cases own <;> rfl
  have opens (s : InsertSession α) : InsertSession.start db = .ok s ↔ db.insert_session = false ∧
      (∃ rows, (db.conn.own.getD Gen.outside.embedded).ask "SAVEPOINT proj_insert_session" #[] = .ok rows) ∧ s = ⟨{ db with insert_session := true }⟩ := by
    cases h : db.insert_session with
    | true => rw [refused db h]; simp
    | false =>
      unfold InsertSession.start
      rw [if_neg (show ¬ db.insert_session_flag = true by rw [show db.insert_session_flag = db.insert_session from rfl, h]; simp)]
      rw [show "SAVEPOINT " ++ SESSION_SAVEPOINT (α := α) = "SAVEPOINT proj_insert_session" from rfl, run]
      unfold Gen.outside.Connection.execute_batch Gen.outside.Connection.execute
      cases (db.conn.own.getD Gen.outside.embedded).ask "SAVEPOINT proj_insert_session" #[] with
      | error e => exact ⟨fun h => (nomatch h), fun ⟨_, ⟨_, h⟩, _⟩ => (nomatch h)⟩
      | ok rows => exact ⟨fun h => ⟨rfl, ⟨rows, rfl⟩, (by cases h; rfl)⟩, fun ⟨_, _, h⟩ => (by rw [h]; rfl)⟩
  refine ⟨opens, refused db, fun s h => ?_, fun s => rfl⟩
  obtain ⟨h1, _, rfl⟩ := (opens s).1 h
  refine ⟨fun t e => ?_, ?_⟩
  · rw [refused _ rfl] at e; cases e
  · show ({ db with insert_session := false } : factory.DatabaseContext α) = db
    rw [← h1]

/-- The code under which a geodetic CRS is already in the database: the first identifier of the first candidate that is surely this CRS and has one, over the authorities of the writer. -/
def t7Base (w : Writer α) (base : GeodeticCRS α) (auth : String) : Option (String × String) :=
  (w.authorities auth).toList.findSome? fun authority => (base.identify_with (some (factory.AuthorityFactory.create w.db authority))).toList.findSome? fun found =>
    if found.2 = 100 then (Rs.getO found.1.identifiers 0).map fun id => (id.code_space' (α := α), id.code' (α := α)) else none

/-- What a projected CRS adds to the statements of the writer, whatever the database holds. The writing succeeds exactly when each step does, in this order: its base is the one already in
the database, or else is written first, under GEODETIC_CRS_ and the code; the code of its conversion is chosen and the conversion written; its coordinate system is written or found; the
row of the CRS is added, with the codes of these three; and its usages are written last. -/
theorem t7_projected (w v : Writer α) (crs : ProjectedCRS α) (auth code : String) :
    w.projected crs auth code = .ok v ↔ ∃ (base : String × String) (w1 : Writer α) (conversion : String) (w2 : Writer α) (cs : String × String) (w3 w4 : Writer α),
      (t7Base w crs.base_crs auth = some base ∧ w1 = w ∨
        t7Base w crs.base_crs auth = none ∧ base = (auth, "GEODETIC_CRS_" ++ code) ∧ w.crs (.Geodetic crs.base_crs) auth ("GEODETIC_CRS_" ++ code) = .ok w1) ∧
      w1.part_code (.Operation (.Conversion crs.deriving_conversion)) auth (fun _ => "CONVERSION_" ++ code) = .ok conversion ∧
      w1.conversion crs.deriving_conversion crs.domains auth conversion = .ok w2 ∧
      w2.coordinate_system (.Cartesian crs.coordinate_system') "PROJECTED_CRS" auth code = .ok (cs, w3) ∧
      w3.push ("INSERT INTO projected_crs VALUES('" ++ quote (α := α) auth ++ "','" ++ quote (α := α) code ++ "','" ++ quote (α := α) crs.name ++ "','','" ++
        quote (α := α) cs.1 ++ "','" ++ quote (α := α) cs.2 ++ "','" ++ quote (α := α) base.1 ++ "','" ++ quote (α := α) base.2 ++ "','" ++ quote (α := α) auth ++ "','" ++
        quote (α := α) conversion ++ "',NULL,0);") = .ok w4 ∧
      w4.usages crs.domains "projected_crs" auth code = .ok v := by
  have inner (l : List (Crs α × ℤ)) : forIn (m := Except FactoryError) l (none : Option (String × String)) (fun x s =>
      if x.2 ≠ 100 then pure (ForInStep.yield s) else match Rs.getO x.1.identifiers 0 with
        | some id => pure (ForInStep.done (some (id.code_space' (α := α), id.code' (α := α))))
        | _ => pure (ForInStep.yield s)) = .ok (l.findSome? fun found =>
          if found.2 = 100 then (Rs.getO found.1.identifiers 0).map fun id => (id.code_space' (α := α), id.code' (α := α)) else none) := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.forIn_cons, List.findSome?_cons]
      by_cases h : x.2 = 100
      · rw [if_neg (by simpa using h), if_pos h]
        cases Rs.getO x.1.identifiers 0 with
        | none => exact ih
        | some id => rfl
      · rw [if_pos h, if_neg h]
        exact ih
  have geodetic (r r' : Unit → Writer.compound_crs.Cycle α) (g : GeodeticCRS α) (c : String) : Writer.crs.once r w (.Geodetic g) auth c = Writer.crs.once r' w (.Geodetic g) auth c := rfl
  have crs_eq (g : GeodeticCRS α) (c : String) : (Writer.compound_crs.deep (α := α) Rs.loopFuel ()).iso19111_insert_Writer_crs w (.Geodetic g) auth c = w.crs (.Geodetic g) auth c := by
    show (Writer.compound_crs.deep (α := α) (999999 + 1) ()).iso19111_insert_Writer_crs w (.Geodetic g) auth c = _
    unfold Writer.crs
    exact geodetic (Writer.compound_crs.deep (α := α) 999999) _ g c
  unfold Writer.projected Writer.projected.once
  dsimp only
  have kept (l : List String) (p : String × String) : forIn (m := Except FactoryError) l (some p) (fun authority (s : Option (String × String)) =>
      if s.isSome = true then pure (ForInStep.done s)
      else do
        let s ← forIn (crs.base_crs.identify_with (some (factory.AuthorityFactory.create w.db authority))) s (fun (x : Crs α × ℤ) s =>
          if x.2 ≠ 100 then pure (ForInStep.yield s) else match Rs.getO x.1.identifiers 0 with
            | some id => pure (ForInStep.done (some (id.code_space' (α := α), id.code' (α := α))))
            | _ => pure (ForInStep.yield s))
        pure (ForInStep.yield s)) = .ok (some p) := by
    cases l <;> rfl
  have outer (l : List String) : forIn (m := Except FactoryError) l (none : Option (String × String)) (fun authority (s : Option (String × String)) =>
      if s.isSome = true then pure (ForInStep.done s)
      else do
        let s ← forIn (crs.base_crs.identify_with (some (factory.AuthorityFactory.create w.db authority))) s (fun (x : Crs α × ℤ) s =>
          if x.2 ≠ 100 then pure (ForInStep.yield s) else match Rs.getO x.1.identifiers 0 with
            | some id => pure (ForInStep.done (some (id.code_space' (α := α), id.code' (α := α))))
            | _ => pure (ForInStep.yield s))
        pure (ForInStep.yield s)) = .ok (l.findSome? fun authority =>
      (crs.base_crs.identify_with (some (factory.AuthorityFactory.create w.db authority))).toList.findSome? fun found =>
        if found.2 = 100 then (Rs.getO found.1.identifiers 0).map fun id => (id.code_space' (α := α), id.code' (α := α)) else none) := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.forIn_cons, List.findSome?_cons, if_neg (by simp), ← Array.forIn_toList, inner]
      cases ((crs.base_crs.identify_with (some (factory.AuthorityFactory.create w.db x))).toList.findSome? fun found =>
        if found.2 = 100 then (Rs.getO found.1.identifiers 0).map fun id => (id.code_space' (α := α), id.code' (α := α)) else none) with
      | none => exact ih
      | some p => exact kept l p
  have rest (w1 : Writer α) (base : String × String) : (do
      let conversion ← w1.part_code (.Operation (.Conversion crs.deriving_conversion)) auth (fun _ => "CONVERSION_" ++ code)
      let w2 ← w1.conversion crs.deriving_conversion crs.domains auth conversion
      let cs ← w2.coordinate_system (.Cartesian crs.coordinate_system') "PROJECTED_CRS" auth code
      let w4 ← cs.2.push ("INSERT INTO projected_crs VALUES('" ++ quote (α := α) auth ++ "','" ++ quote (α := α) code ++ "','" ++ quote (α := α) crs.name ++ "','','" ++
          quote (α := α) cs.1.1 ++ "','" ++ quote (α := α) cs.1.2 ++ "','" ++ quote (α := α) base.1 ++ "','" ++ quote (α := α) base.2 ++ "','" ++ quote (α := α) auth ++ "','" ++
          quote (α := α) conversion ++ "',NULL,0);")
      match w4.usages crs.domains "projected_crs" auth code with
      | .ok u => do
        Except.map (fun _ => ()) (w4.usages crs.domains "projected_crs" auth code)
        pure u
      | .error _ => do
        Except.map (fun _ => ()) (w4.usages crs.domains "projected_crs" auth code)
        pure w4) = .ok v ↔ ∃ (conversion : String) (w2 : Writer α) (cs : String × String) (w3 w4 : Writer α),
      w1.part_code (.Operation (.Conversion crs.deriving_conversion)) auth (fun _ => "CONVERSION_" ++ code) = .ok conversion ∧
      w1.conversion crs.deriving_conversion crs.domains auth conversion = .ok w2 ∧
      w2.coordinate_system (.Cartesian crs.coordinate_system') "PROJECTED_CRS" auth code = .ok (cs, w3) ∧
      w3.push ("INSERT INTO projected_crs VALUES('" ++ quote (α := α) auth ++ "','" ++ quote (α := α) code ++ "','" ++ quote (α := α) crs.name ++ "','','" ++
          quote (α := α) cs.1 ++ "','" ++ quote (α := α) cs.2 ++ "','" ++ quote (α := α) base.1 ++ "','" ++ quote (α := α) base.2 ++ "','" ++ quote (α := α) auth ++ "','" ++
          quote (α := α) conversion ++ "',NULL,0);") = .ok w4 ∧
      w4.usages crs.domains "projected_crs" auth code = .ok v := by
    have last (w4 : Writer α) : (match w4.usages crs.domains "projected_crs" auth code with
      | .ok u => do
        Except.map (fun _ => ()) (w4.usages crs.domains "projected_crs" auth code)
        pure u
      | .error _ => do
        Except.map (fun _ => ()) (w4.usages crs.domains "projected_crs" auth code)
        pure w4) = w4.usages crs.domains "projected_crs" auth code := by
      cases w4.usages crs.domains "projected_crs" auth code <;> rfl
    simp only [last, t7i_bind]
    constructor
    · rintro ⟨conversion, h1, w2, h2, ⟨cs, w3⟩, h3, w4, h4, h5⟩
      exact ⟨conversion, w2, cs, w3, w4, h1, h2, h3, h4, h5⟩
    · rintro ⟨conversion, w2, cs, w3, w4, h1, h2, h3, h4, h5⟩
      exact ⟨conversion, h1, w2, h2, (cs, w3), h3, w4, h4, h5⟩
  rw [← Array.forIn_toList]
  refine (iff_of_eq (congrArg (fun x => (x >>= _) = Except.ok v) (outer _))).trans ?_
  show ((match t7Base w crs.base_crs auth with
    | some known => _
    | none => _) : Except FactoryError (Writer α)) = .ok v ↔ _
  cases known : t7Base w crs.base_crs auth with
  | some p =>
    refine (rest w p).trans ⟨?_, ?_⟩
    · rintro ⟨conversion, w2, cs, w3, w4, h⟩
      exact ⟨p, w, conversion, w2, cs, w3, w4, .inl ⟨rfl, rfl⟩, h⟩
    · rintro ⟨p, w1, conversion, w2, cs, w3, w4, ⟨h0, rfl⟩ | ⟨h0, _⟩, h⟩
      · cases h0; exact ⟨conversion, w2, cs, w3, w4, h⟩
      · cases h0
  | none =>
    refine t7i_bind.trans ?_
    rw [crs_eq]
    constructor
    · rintro ⟨w1, h1, h⟩
      obtain ⟨conversion, w2, cs, w3, w4, h⟩ := (rest w1 (auth, "GEODETIC_CRS_" ++ code)).1 h
      exact ⟨_, w1, conversion, w2, cs, w3, w4, .inr ⟨rfl, rfl, h1⟩, h⟩
    · rintro ⟨p, w1, conversion, w2, cs, w3, w4, ⟨h0, _⟩ | ⟨_, rfl, h1⟩, h⟩
      · cases h0
      · exact ⟨w1, h1, (rest w1 (auth, "GEODETIC_CRS_" ++ code)).2 ⟨conversion, w2, cs, w3, w4, h⟩⟩

end ProjModel.T7Insert
