import ProjProofs.Core.N3Info
import ProjModel.Gen.projsync

/-! # The parameters of a text, and the index of the grids -/

set_option linter.unusedSectionVars false

namespace ProjModel.U8Info

open ProjModel LotC Gen.proj_info

variable {α : Type} [Num α]

/-- The words of a text without their `+`: a text is among them exactly when it is a word of the text without its `+`, if it has one, and is not
`type=crs`; none is lost, for their number and the one of the words that say `type=crs` make the number of all the words; and they keep their order. -/
theorem u8_bare_tokens (text : String) :
    let bare := fun w : String => (Rs.stripPrefix w (Rs.pChar '+')).getD w
    (∀ x, x ∈ bare_tokens (α := α) text ↔ x ≠ "type=crs" ∧ ∃ w ∈ Rs.words text, bare w = x) ∧
    (bare_tokens (α := α) text).size + ((Rs.words text).filter fun w => decide (bare w = "type=crs")).size = (Rs.words text).size ∧
    (bare_tokens (α := α) text).toList.Sublist ((Rs.words text).toList.map bare) := by
  intro bare
  have e : bare_tokens (α := α) text = ((Rs.words text).map bare).filter fun item => decide (item ≠ "type=crs") := rfl
  rw [e]
  refine ⟨fun x => ?_, ?_, ?_⟩
  · rw [Array.mem_filter, Array.mem_map]
    simp only [decide_eq_true_eq]
    exact and_comm
  · have count : ∀ l : List String, ((l.map bare).filter fun item => decide (item ≠ "type=crs")).length +
        (l.filter fun w => decide (bare w = "type=crs")).length = l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih =>
        rw [List.map_cons, List.length_cons, ← ih]
        by_cases h : bare a = "type=crs"
        · rw [List.filter_cons_of_neg (by simpa using h), List.filter_cons_of_pos (by simpa using h), List.length_cons]; rfl
        · rw [List.filter_cons_of_pos (by simpa using h), List.filter_cons_of_neg (by simpa using h), List.length_cons]; omega
    have k := count (Rs.words text).toList
    rw [← Array.toList_map, ← Array.toList_filter, ← Array.toList_filter] at k
    exact k
  · rw [Array.toList_filter, Array.toList_map]
    exact List.filter_sublist

/-- The datum a list of parameters asks for: the text after the first `datum=`. -/
def u8_datum (items : Array String) : Option String := items.findSome? fun item => Rs.stripPrefix item (Rs.pStr "datum=")

private theorem u8_ellipsoids : ∀ d ∈ PROJ_DATUMS (α := α), (Gen.ellipsoid.PJ_ELLPS (α := α)).any (fun e => decide (e.1 = d.2.2)) = true := by
  intro d h
  simp only [PROJ_DATUMS, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Gen.ellipsoid.PJ_ELLPS]

/-- When a text is refused, and what every other one becomes. It is refused, always as a wrong definition, exactly when its first `datum=` names none
of the ten datums of the table. Else its words come first, in their order; then, for a datum, its ellipsoid and its parameters; then `ellps=GRS80`
exactly when all this neither says `no_defs` nor tells the shape of the Earth. -/
theorem u8_raw_parameters (text : String) :
    (∀ e, raw_parameters (α := α) text = .error e ↔
      e = .Definition ∧ ∃ name, u8_datum (bare_tokens (α := α) text) = some name ∧ ∀ d ∈ PROJ_DATUMS (α := α), d.1 ≠ name) ∧
    (∀ t, raw_parameters (α := α) text = .ok t ↔ ∃ items : Array String,
      ((u8_datum (bare_tokens (α := α) text) = none ∧ items = bare_tokens (α := α) text) ∨
        ∃ d, (PROJ_DATUMS (α := α)).find? (fun d => decide (some d.1 = u8_datum (bare_tokens (α := α) text))) = some d ∧
          items = bare_tokens (α := α) text ++ #["ellps=" ++ d.2.2, d.2.1]) ∧
      t = Rs.join (if has_no_defs (α := α) items = true ∨ has_shape (α := α) items = true then items else items.push "ellps=GRS80") " ") := by
  unfold raw_parameters
  generalize bare_tokens (α := α) text = items
  have datum : apply_datum (α := α) items = match u8_datum items with
      | none => .ok items
      | some name => match (PROJ_DATUMS (α := α)).find? (fun d => decide (d.1 = name)) with
        | none => .error .Definition
        | some d => .ok (items ++ #["ellps=" ++ d.2.2, d.2.1]) := by
    unfold apply_datum u8_datum
    simp only [Option.map_id_fun', id_eq]
    cases items.findSome? (fun item => Rs.stripPrefix item (Rs.pStr "datum=")) with
    | none => rfl
    | some name =>
      dsimp only
      cases f : (PROJ_DATUMS (α := α)).find? (fun d => decide (d.1 = name)) with
      | none =>
        rfl
      | some d =>
        have k := u8_ellipsoids (α := α) d (Array.mem_of_find?_eq_some f)
        simp only [Rs.okOr, except_bind_ok]
        refine (ite_eq_right (not_not.2 k)).trans ?_
        exact congrArg Except.ok (Array.toList_inj.1 (by simp))
  have tail : ∀ r : Array String, (if (¬ has_no_defs (α := α) r = true) ∧ (¬ has_shape (α := α) r = true) then
      (.ok (Rs.join (r.push "ellps=GRS80") " ") : Except Gen.proj.ProjError String) else .ok (Rs.join r " ")) =
      .ok (Rs.join (if has_no_defs (α := α) r = true ∨ has_shape (α := α) r = true then r else r.push "ellps=GRS80") " ") := by
    intro r
    by_cases a : has_no_defs (α := α) r = true <;> by_cases b : has_shape (α := α) r = true <;> simp [a, b]
  have raw : raw_tokens (α := α) items = apply_datum (α := α) items >>= fun r =>
      .ok (Rs.join (if has_no_defs (α := α) r = true ∨ has_shape (α := α) r = true then r else r.push "ellps=GRS80") " ") := by
    unfold raw_tokens
    dsimp only
    cases apply_datum (α := α) items with
    | error e => rfl
    | ok r => exact tail r
  rw [raw, datum]
  have lift : ∀ name, (PROJ_DATUMS (α := α)).find? (fun d => decide (some d.1 = some name)) =
      (PROJ_DATUMS (α := α)).find? (fun d => decide (d.1 = name)) := by
    intro name; congr 1; funext d; simp
  constructor
  · intro e
    cases u8_datum items with
    | none => simp [except_bind_ok]
    | some name =>
      dsimp only
      cases f : (PROJ_DATUMS (α := α)).find? (fun d => decide (d.1 = name)) with
      | none =>
        have all := Array.find?_eq_none.1 f
        refine ⟨fun h => ⟨(Except.error.inj h).symm, name, rfl, fun d hd => by simpa using all d hd⟩, fun h => ?_⟩
        rw [h.1]; rfl
      | some d =>
        refine iff_of_false (by simp [except_bind_ok]) ?_
        rintro ⟨_, n, h1, h2⟩
        cases h1
        exact h2 d (Array.mem_of_find?_eq_some f) (by simpa using Array.find?_some f)
  · intro t
    cases u8_datum items with
    | none =>
      simp only [except_bind_ok, Except.ok.injEq]
      constructor
      · intro h; exact ⟨items, Or.inl ⟨trivial, rfl⟩, h.symm⟩
      · rintro ⟨r, ⟨_, rfl⟩ | ⟨d, h, _⟩, h'⟩
        · exact h'.symm
        · have := Array.find?_some h; simp at this
    | some name =>
      dsimp only
      rw [lift]
      cases f : (PROJ_DATUMS (α := α)).find? (fun d => decide (d.1 = name)) with
      | none =>
        refine iff_of_false (fun h => by cases h) ?_
        rintro ⟨r, ⟨h, _⟩ | ⟨d, h, _⟩, _⟩ <;> cases h
      | some d =>
        simp only [except_bind_ok, Except.ok.injEq]
        constructor
        · intro h; exact ⟨_, Or.inr ⟨d, rfl, rfl⟩, h.symm⟩
        · rintro ⟨r, ⟨h, _⟩ | ⟨d', h, rfl⟩, h'⟩
          · cases h
          · cases h; exact h'.symm

/-- The values the member `features` of an index holds, an array or an object. -/
def u8_features : Gen.projsync.Json α → Array (Gen.projsync.Json α)
  | .Array items => items
  | .Object members => members.map (·.2)
  | _ => #[]

/-- An index is read exactly when its text is JSON, the root an object and `features` one of its members. Then an entry is in it exactly when a
feature gives it, so that no feature with a name is lost and nothing else is added; there are at most as many entries as features. -/
theorem u8_index_parse (text : String) (index : Gen.projsync.Index α) (h : Gen.projsync.Index.parse (α := α) text = .ok index) :
    ∃ members features, Gen.projsync.Json.parse (α := α) text = .ok (.Object members) ∧ Gen.projsync.member members "features" = some features ∧
      (∀ entry, entry ∈ index.entries ↔ ∃ f ∈ u8_features features, Gen.projsync.entry_of f = some entry) ∧
      index.entries.size ≤ (u8_features features).size := by
  unfold Gen.projsync.Index.parse at h
  obtain ⟨root, h1, h⟩ := bind_eq_ok h
  have h1 : Gen.projsync.Json.parse (α := α) text = .ok root := by
    revert h1
    cases Gen.projsync.Json.parse (α := α) text with
    | error e => intro k; cases k
    | ok r => intro k; cases k; rfl
  cases root with
  | Object members =>
    dsimp only at h
    cases f : Gen.projsync.member members "features" with
    | none => rw [f] at h; cases h
    | some features =>
      rw [f] at h
      have h := Except.ok.inj h
      have e : index.entries = (u8_features features).filterMap Gen.projsync.entry_of := by
        rw [← h]
        cases features <;> rfl
      refine ⟨members, features, h1, f, fun entry => ?_, ?_⟩
      · rw [e, Array.mem_filterMap]
      · rw [e]; exact Array.size_filterMap_le ..
  | _ => cases h

/-- An index is refused exactly when its text is no JSON, or the root is no object, or has no member `features`. -/
theorem u8_index_refused (text : String) :
    (∃ e, Gen.projsync.Index.parse (α := α) text = .error e) ↔
      ∀ members features, Gen.projsync.Json.parse (α := α) text = .ok (.Object members) → Gen.projsync.member members "features" ≠ some features := by
  constructor
  · rintro ⟨e, h⟩ members features h1 h2
    unfold Gen.projsync.Index.parse at h
    rw [h1] at h
    dsimp only [Except.mapError, bind, Except.bind] at h
    rw [h2] at h
    cases h
  · intro h
    cases k : Gen.projsync.Index.parse (α := α) text with
    | error e => exact ⟨e, rfl⟩
    | ok index =>
      obtain ⟨m, f, h1, h2, _⟩ := u8_index_parse text index k
      exact absurd h2 (h m f h1)

end ProjModel.U8Info
