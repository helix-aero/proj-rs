import ProjModel.Gen.crs.s15
import Mathlib.Tactic

/-! # `iso19111::json`: what a JSON text gives, and a `+init=` with more parameters -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace ProjModel.R2Json

open ProjModel Gen.iso19111 Gen.iso19111.json

variable {α : Type} [Num α]

/-- The functions of the same recursive group, one level down. -/
local notation "sub" => Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel ()

/-- The object of the user for an object of PROJJSON; none for an axis alone. -/
def r2_kind : json_read.JsonObject α → Option (UserObject α)
  | .Ellipsoid e => some (.Ellipsoid e)
  | .PrimeMeridian m => some (.PrimeMeridian m)
  | .GeodeticReferenceFrame d => some (.GeodeticDatum d)
  | .VerticalReferenceFrame d => some (.VerticalDatum d)
  | .DatumEnsemble e => some (.Ensemble e)
  | .Conversion c => some (.Operation (.Conversion c))
  | .Transformation t => some (.Operation (.Transformation t))
  | .Concatenated c => some (.Operation (.Concatenated c))
  | .Crs c => some (.Crs c)
  | .Axis _ => none

/-- A JSON text gives the object that the PROJJSON reader finds, of the same kind, whatever the other readers say; only without one do
they count: first the reader of user objects, then the lenient reader of projected CRSs, and a failure is that of the former. -/
theorem r2_import_json_object (text : String) (db : factory.DatabaseContext α) :
    import_json_object text db =
      match ((sub).part2.iso19111_json_read_create_object_from_json text (some db)).toOption.bind r2_kind with
      | some o => .ok o
      | none => match (sub).part1.iso19111_json_import_user_object text db, lenient_projected_json text db with
        | .ok o, _ => .ok o
        | .error _, .ok c => .ok (.Crs c)
        | .error e, .error _ => .error e := by
  unfold import_json_object import_json_object.once
  generalize (sub).part2.iso19111_json_read_create_object_from_json text (some db) = read
  generalize (sub).part1.iso19111_json_import_user_object text db = user
  generalize lenient_projected_json text db = lenient
  cases read with
  | error e => cases user <;> cases lenient <;> rfl
  | ok o => cases o <;> first | rfl | (cases user <;> cases lenient <;> rfl)

/-- A word without its leading plus. -/
def r2_bare (w : String) : String := (Rs.stripPrefix w (Rs.pChar '+')).getD w

/-- The words kept beside `+init=`: the title is given apart. -/
def r2_kept (w : String) : Bool := !(Rs.startsWith w (Rs.pStr "init=") || Rs.startsWith w (Rs.pStr "title="))

/-- The PROJ words of `+init=... +more`: the title, then the words added by the user, each with one plus. -/
def r2_added (title : Option String) (words : List String) : List String :=
  (title.map fun t => "+title=" ++ t).toList ++ ((words.map r2_bare).filter r2_kept).map fun w => "+" ++ w

private theorem r2_intercalate (sep x : List Char) (l : List (List Char)) (h : l ≠ []) :
    sep.intercalate (l ++ [x]) = sep.intercalate l ++ sep ++ x := by
  induction l with
  | nil => exact absurd rfl h
  | cons a l ih =>
    cases l with
    | nil => simp [List.intercalate]
    | cons b l =>
      have := ih (by simp)
      simp only [List.intercalate, List.cons_append, List.intersperse, List.flatten_cons] at this ⊢
      rw [this]
      simp

private theorem r2_join (l : List String) (x : String) (h : l ≠ []) :
    String.intercalate " " (l ++ [x]) = String.intercalate " " l ++ " " ++ x := by
  apply String.toList_inj.1
  simp only [String.toList_intercalate, String.toList_append, List.map_append, List.map_cons, List.map_nil]
  exact r2_intercalate _ _ _ (by simpa using h)

private theorem r2_loop {ι σ ε : Type} (l : List ι) (f : ι → σ → Except ε (ForInStep σ)) (I : List ι → σ → Prop) (d : List ι) (s : σ)
    (h0 : I d s) (step : ∀ i d s, I d s → ∃ t, f i s = .ok (ForInStep.yield t) ∧ I (d ++ [i]) t) :
    ∃ t, forIn l s f = .ok t ∧ I (d ++ l) t := by
  induction l generalizing s d with
  | nil => exact ⟨s, rfl, by simpa using h0⟩
  | cons i l ih =>
    obtain ⟨t, e, ht⟩ := step i d s h0
    obtain ⟨u, e', hu⟩ := ih (d ++ [i]) t ht
    refine ⟨u, ?_, by simpa using hu⟩
    rw [List.forIn_cons, e]
    exact e'

private theorem r2_run {ι σ ε δ : Type} {l : List ι} {f : ι → σ → Except ε (ForInStep σ)} {s : σ} {g : σ → Except ε δ} {r : Except ε δ}
    (I : List ι → σ → Prop) (h0 : I [] s) (step : ∀ i d s, I d s → ∃ t, f i s = .ok (ForInStep.yield t) ∧ I (d ++ [i]) t)
    (last : ∀ s, I l s → g s = r) : (forIn l s f >>= g) = r := by
  obtain ⟨t, e, h⟩ := r2_loop l f I [] s h0 step
  rw [e]
  exact last t h

private theorem r2_first (a b : String) (c : Char) (l : List Char) (h : a.toList = c :: l) : (a ++ b).isEmpty = false := by
  rw [Bool.eq_false_iff]
  intro e
  have := congrArg String.toList (String.isEmpty_iff.1 e)
  rw [String.toList_append, h] at this
  simp at this

/-- `+init=` with more parameters is read as one PROJ string: the title, the words added by the user with one plus each, without
`init=` and `title=`, then the string of the CRS; the first of two equal keys being read, the user wins. -/
theorem r2_crs_from_init_with_parameters (text : String) (title : Option String) (crs : model.Crs α) (db : factory.DatabaseContext α) :
    crs_from_init_with_parameters text title crs db =
      crs.export_to_proj_string.bind fun s => (sub).part2.iso19111_projstring_create_crs_from_proj_string_with_database
        (String.intercalate " " (r2_added title (Rs.words text).toList) ++ " " ++ s) db := by
  unfold crs_from_init_with_parameters crs_from_init_with_parameters.once
  generalize (sub).part2.iso19111_projstring_create_crs_from_proj_string_with_database = read
  dsimp only
  rw [← Array.forIn_toList]
  have one : ∀ (l : List String) (w : String), (∀ x ∈ l, x.isEmpty = false) → ∃ u : String,
      u = (if (String.intercalate " " l).isEmpty = true then String.intercalate " " l else (String.intercalate " " l).push ' ') ∧
      (u.push '+') ++ w = String.intercalate " " (l ++ ["+" ++ w]) := by
    intro l w hl
    refine ⟨_, rfl, ?_⟩
    apply String.toList_inj.1
    by_cases e : l = []
    · subst e; simp
    · have hne : (String.intercalate " " l).isEmpty = false := by
        cases l with
        | nil => exact absurd rfl e
        | cons a l =>
          have ha := hl a (by simp)
          rw [Bool.eq_false_iff] at ha ⊢
          intro h
          apply ha
          have := congrArg String.toList (String.isEmpty_iff.1 h)
          rw [String.toList_intercalate] at this
          have : a.toList = [] := by
            cases l <;> simp_all
          exact String.isEmpty_iff.2 (String.toList_inj.1 (by simpa using this))
      rw [r2_join _ _ e, hne]
      simp
  have full : ∀ d, ∀ x ∈ r2_added title d, x.isEmpty = false := by
    intro d x hx
    unfold r2_added at hx
    rcases List.mem_append.1 hx with hx | hx
    · cases title with
      | none => simp at hx
      | some t =>
        simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hx
        rw [hx]
        exact r2_first _ _ '+' "title=".toList (by rfl)
    · obtain ⟨w, _, rfl⟩ := List.mem_map.1 hx
      exact r2_first _ _ '+' [] (by rfl)
  refine r2_run (fun d s => s = String.intercalate " " (r2_added title d)) ?_ ?_ ?_
  · cases title <;> simp [r2_added]
  · intro w d s hs
    have grow : r2_added title (d ++ [w]) = if r2_kept (r2_bare w) = true then r2_added title d ++ ["+" ++ r2_bare w] else r2_added title d := by
      unfold r2_added
      by_cases hk : r2_kept (r2_bare w) = true <;> simp [hk]
    rw [show (Rs.stripPrefix w (Rs.pChar '+')).getD w = r2_bare w from rfl]
    split
    · rename_i hc
      refine ⟨_, rfl, ?_⟩
      have hk : r2_kept (r2_bare w) = false := by simpa [r2_kept] using fun h => hc.resolve_left (by simpa using h)
      rw [grow, hk]
      exact hs
    · rename_i hc
      have hk : r2_kept (r2_bare w) = true := by simpa [r2_kept, not_or] using hc
      obtain ⟨u, hu, hj⟩ := one _ (r2_bare w) (full d)
      rw [grow, ite_eq_left hk, ← hj, hu, ← hs]
      by_cases he : s.isEmpty = true
      · rw [ite_eq_right (fun h => h he), ite_eq_left he]; exact ⟨_, rfl, rfl⟩
      · rw [ite_eq_left he, ite_eq_right he]; exact ⟨_, rfl, rfl⟩
  · intro t ht
    subst ht
    cases crs.export_to_proj_string with
    | error e => rfl
    | ok s =>
      show read _ db = read _ db
      congr 1

end ProjModel.R2Json
