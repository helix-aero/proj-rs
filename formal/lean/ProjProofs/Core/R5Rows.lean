import ProjProofs.LemmasC
import ProjModel.Gen.crs.s07

/-! # Rows of the base that become transformations; a text that calls a dictionary -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.R5Rows

open LotC Gen.crs

variable {α : Type} [Num α]

private theorem r5_kept {β γ ε : Type} (l : List β) (g : β → Except ε (Option γ)) (body : β → Array γ → Except ε (ForInStep (Array γ)))
    (hb : ∀ b s, body b s = g b >>= fun r => match r with | some x => .ok (.yield (s.push x)) | none => .ok (.yield s)) (init out : Array γ)
    (h : forIn l init body = .ok out) : ∃ rs : List (Option γ), List.Forall₂ (fun b r => g b = .ok r) l rs ∧ out.toList = init.toList ++ rs.filterMap id := by
  induction l generalizing init with
  | nil => cases h; exact ⟨[], .nil, by simp⟩
  | cons b l ih =>
    rw [List.forIn_cons, hb] at h
    cases hg : g b with
    | error e => rw [hg] at h; cases h
    | ok r =>
      rw [hg] at h
      cases r with
      | none =>
        obtain ⟨rs, h1, h2⟩ := ih init h
        exact ⟨none :: rs, .cons hg h1, by simpa using h2⟩
      | some x =>
        obtain ⟨rs, h1, h2⟩ := ih (init.push x) h
        exact ⟨some x :: rs, .cons hg h1, by simpa using h2⟩

/-- The transformations offered between two sets of datums are the rows the base answers, in their order, less those that are left aside: each row is asked once, every row that can be used is
there, and a row that cannot be read refuses the whole. -/
theorem r5_helmert_candidates (c : Gen.outside.Connection α) (source target : Array (String × String)) (allowed : Array String) (l : Array (HelmertCandidate α))
    (h : helmert_candidates (α := α) c source target allowed = .ok l) :
    ∃ sql statement binds mapped raws factors, ∃ answers : List (Option (HelmertCandidate α)), c.prepare (α := α) sql = .ok statement ∧
      statement.query_map (α := α) binds (read_helmert_raw (α := α)) = .ok mapped ∧ Rs.sequence mapped = .ok raws ∧ unit_factors (α := α) c = .ok factors ∧
      List.Forall₂ (fun raw r => helmert_candidate (α := α) c raw source factors allowed = .ok r) raws.toList answers ∧ l.toList = answers.filterMap id := by
  unfold helmert_candidates at h
  simp only [ite_true] at h
  obtain ⟨st, h1, h⟩ := bind_eq_ok h
  obtain ⟨mapped, h2, h⟩ := bind_eq_ok h
  obtain ⟨raws, h3, h⟩ := bind_eq_ok h
  obtain ⟨factors, h4, h⟩ := bind_eq_ok h
  obtain ⟨out, h5, h⟩ := bind_eq_ok h
  cases h
  rw [← Array.forIn_toList] at h5
  obtain ⟨rs, h6, h7⟩ := r5_kept raws.toList (fun raw => helmert_candidate (α := α) c raw source factors allowed) _ (fun b s => by
    cases helmert_candidate (α := α) c b source factors allowed with
    | error e => rfl
    | ok r => cases r <;> rfl) _ _ h5
  exact ⟨_, st, _, mapped, raws, factors, rs, h1, h2, h3, h4, h6, by simpa using h7⟩

/-- The transformations that would need a grid, or a method that is not built, are counted from the rows the base answers, in their order: one for each row whose authority is allowed, with the
accuracy it writes, and none for the others. A table whose name is not a plain word is never asked. -/
theorem r5_accuracy_rows (c : Gen.outside.Connection α) (source target : Array (String × String)) (allowed : Array String) (table short : String) (l : Array (Blocker α))
    (h : accuracy_rows (α := α) c source target allowed table short = .ok l) :
    safe_ident (α := α) table = true ∧ safe_ident (α := α) short = true ∧ ∃ sql statement binds read, ∃ rows : Array (Except Gen.outside.SqlError (String × α)),
      ∃ values : List (String × α), c.prepare (α := α) sql = .ok statement ∧ statement.query_map (α := α) binds read = .ok rows ∧ rows.toList = values.map .ok ∧
      l.toList = (values.filter fun v => (authority_kept (α := α) v.1 allowed).isSome).map fun v => { grid := true, accuracy := v.2 } := by
  unfold accuracy_rows at h
  by_cases s : (¬ (safe_ident (α := α) table = true)) ∨ (¬ (safe_ident (α := α) short = true))
  · rw [ite_eq_left s] at h; cases h
  · rw [ite_eq_right s] at h
    rw [not_or, not_not, not_not] at s
    refine ⟨s.1, s.2, ?_⟩
    dsimp only at h
    obtain ⟨st, h1, h⟩ := bind_eq_ok h
    obtain ⟨rows, h2, h⟩ := bind_eq_ok h
    obtain ⟨out, h5, h⟩ := bind_eq_ok h
    cases h
    rw [← Array.forIn_toList] at h5
    obtain ⟨rs, h6, h7⟩ := r5_kept rows.toList (fun row => row >>= fun v => .ok (if (authority_kept (α := α) v.1 allowed).isNone = true then none else
      some ({ grid := true, accuracy := v.2 } : Blocker α))) _ (fun b s => by
        cases b with
        | error e => rfl
        | ok v =>
          simp only [except_bind_ok]
          split <;> rfl) _ _ h5
    have key : ∀ (rows : List (Except Gen.outside.SqlError (String × α))) (rs : List (Option (Blocker α))),
        List.Forall₂ (fun (row : Except Gen.outside.SqlError (String × α)) r => (row >>= fun v => .ok (if (authority_kept (α := α) v.1 allowed).isNone = true then none else
          some ({ grid := true, accuracy := v.2 } : Blocker α))) = .ok r) rows rs →
        ∃ values : List (String × α), rows = values.map .ok ∧
          rs.filterMap id = (values.filter fun v => (authority_kept (α := α) v.1 allowed).isSome).map fun v => { grid := true, accuracy := v.2 } := by
      intro rows rs h
      induction h with
      | nil => exact ⟨[], rfl, rfl⟩
      | @cons row r rows rs hr _ ih =>
        obtain ⟨vs, e1, e2⟩ := ih
        cases row with
        | error e => cases hr
        | ok v =>
          have hr := Except.ok.inj hr
          refine ⟨v :: vs, by rw [e1]; rfl, ?_⟩
          cases ha : authority_kept (α := α) v.1 allowed with
          | none =>
            rw [ha] at hr
            subst hr
            simp only [Option.isNone_none, ite_true, List.filterMap_cons, id_eq, List.filter_cons, ha, Option.isSome_none, Bool.false_eq_true, ite_false]
            exact e2
          | some k =>
            rw [ha] at hr
            subst hr
            simp only [Option.isNone_some, ite_false, List.filterMap_cons, id_eq, List.filter_cons, ha, Option.isSome_some, ite_true, List.map_cons, Bool.false_eq_true]
            exact congrArg _ e2
    obtain ⟨vs, e1, e2⟩ := key _ _ h6
    exact ⟨_, st, _, _, rows, vs, h1, h2, e1, by rw [h7, e2]; rfl⟩

/-- What a dictionary gives for `file:section` holds no other call to a dictionary: no word of it is `init=...`, so the expansion ends; and it was read in a file that was found under this
name. -/
theorem r5_dictionary_section (spec : String) (l : Array String) (h : dictionary_section (α := α) spec = .ok l) :
    (∀ w ∈ l, Rs.startsWith (bare (α := α) w) (Rs.pStr "init=") = false) ∧
      ∃ file part path bytes text, Rs.splitOnce spec (Rs.pChar ':') = some (file, part) ∧ Gen.network.find_file (α := α) file = some path ∧
        Gen.network.read_file (α := α) path = .ok bytes ∧ init_section_from_text (α := α) (Rs.fromUtf8Lossy bytes) part = .ok text ∧ ∀ w ∈ l, w ∈ Rs.words text := by
  have okOr : ∀ {ε β : Type} {x : Option β} {e : ε} {b : β}, Rs.okOr x e = .ok b → x = some b := by
    intro ε β x e b h
    cases x with
    | none => cases h
    | some _ => cases h; rfl
  unfold dictionary_section at h
  obtain ⟨⟨file, part⟩, h1, h⟩ := bind_eq_ok h
  obtain ⟨path, h2, h⟩ := bind_eq_ok h
  obtain ⟨bytes, h3, h⟩ := bind_eq_ok h
  obtain ⟨text, h4, h⟩ := bind_eq_ok h
  cases h
  have m : ∀ w ∈ ((Rs.words text).filter (fun (word : String) => !(Rs.startsWith (bare (α := α) word) (Rs.pStr "init=")))).map (fun (x : String) => x),
      w ∈ Rs.words text ∧ Rs.startsWith (bare (α := α) w) (Rs.pStr "init=") = false := by
    intro w hw
    simpa [Array.mem_filter] using hw
  refine ⟨fun w hw => (m w hw).2, file, part, path, bytes, text, okOr h1, okOr h2, ?_, h4, fun w hw => (m w hw).1⟩
  revert h3
  cases Gen.network.read_file (α := α) path with
  | error _ => intro h; cases h
  | ok _ => intro h; cases h; rfl

end ProjModel.R5Rows
