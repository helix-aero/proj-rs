import ProjProofs.LemmasC
import ProjModel.Gen.bin.cs2cs

/-! # `cs2cs`: which engine serves a pair -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.U1Build

open Gen.bin.cs2cs Gen.iso19111.select LotC

variable {α : Type} [Num α]

/-- The text of a refusal of the ISO code. -/
def u1_text (e : Gen.iso19111.model.FactoryError) : String := (e.fmt (α := α) "").toOption.getD ""

/-- The area of interest of a pair: none without a box; the extent of the name when it is one; else the box, refused when it is no box. -/
def u1_area (area : Option (Gen.proj.Area α)) (name : Option String) : Except InitError (Option (Gen.iso19111.model.ObjectDomain α)) :=
  match area with
  | none => .ok none
  | some a => match name.bind (area_of_interest_from_name (α := α)) with
    | some domain => .ok (some domain)
    | none => match Gen.iso19111.model.BoundingBox.create a.west a.south a.east a.north with
      | .ok box => .ok (some (Gen.iso19111.model.ObjectDomain.from_bounding_box box))
      | .error e => .error (.Cause (u1_text (α := α) e))

/-- The path without the ISO selection, `iso` being what the selection said: two PROJ strings make a pair of operations; anything else goes to `Proj`, with the axes of each side that says its latitude or its northing first. Any refusal is a cause, and nothing is written. -/
def u1_other_path (source target : String) (area : Option (Gen.proj.Area α)) (iso : IsoStatus) (err : Gen.outside.Sink) : Except (InitError × Gen.outside.Sink) (BuiltEngine α × Gen.outside.Sink) :=
  let s := canonical_side (α := α) source
  let t := canonical_side (α := α) target
  if projish (α := α) s = true ∧ projish (α := α) t = true then
    match SidePair.open' (α := α) s t with
    | .ok pair => .ok (⟨.Pair pair, .SidePair, iso⟩, err)
    | .error e => .error (.Cause e, err)
  else match Gen.proj.Proj.new_known_crs (α := α) s t area with
    | .ok proj => .ok (⟨.Facade ⟨proj, ((Catalog.open' (α := α)).layout s).lat_first, ((Catalog.open' (α := α)).layout t).lat_first⟩, .Facade, iso⟩, err)
    | .error e => .error (.Cause ((Gen.proj.ProjCreateError.fmt (α := α) e "").toOption.getD ""), err)

/-- The lines of a log, written one after the other. -/
def u1_print (lines : Array Gen.iso19111.alternatives.LogLine) (err : Gen.outside.Sink) : Gen.outside.Sink :=
  lines.toList.foldl (fun err line => print_line (α := α) line err) err

local macro "u1_other" a:term:max source:term:max target:term:max area:term:max : tactic => `(tactic| (
  unfold u1_other_path
  dsimp only
  generalize canonical_side (α := $a) $source = s
  generalize canonical_side (α := $a) $target = t
  generalize Catalog.layout (α := $a) _ s = ls
  generalize Catalog.layout (α := $a) _ t = lt
  by_cases h : projish (α := $a) s = true ∧ projish (α := $a) t = true
  · rw [ite_eq_left h, ite_eq_left h]
    cases SidePair.open' (α := $a) s t <;> rfl
  · rw [ite_eq_right h, ite_eq_right h]
    cases Gen.proj.Proj.new_known_crs (α := $a) s t $area <;> rfl))

local macro "u1_serve" a:term:max source:term:max target:term:max area:term:max loop:term:max filter:term:max : tactic => `(tactic| (
  by_cases hs : iso_serves_pair (α := $a) $source $target = true
  · rw [ite_eq_left hs, ite_eq_left hs]
    generalize iso_selection (α := $a) _ _ _ _ = sel
    rcases sel with e | (best | alternatives)
    · dsimp only
      by_cases hf : CandidateFilter.beq $filter (CandidateFilter.NONE (α := $a)) = false
      · rw [ite_eq_left hf, ite_eq_left hf]
        generalize select_pipeline_filtered (α := $a) _ _ _ _ _ _ = r
        rcases r with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
      · rw [ite_eq_right hf, ite_eq_right hf]
        generalize select_pipeline (α := $a) _ _ _ _ _ = r
        rcases r with ⟨(text | text), _⟩ | ⟨_, _⟩
        · dsimp only [Except.map, Except.mapError]
          simp only [Bool.false_eq_true, ite_false]
          u1_other $a $source $target $area
        · rfl
        · rfl
    · dsimp only
      generalize single_engine (α := $a) _ _ = r
      cases r <;> rfl
    · dsimp only
      rw [← Array.forIn_toList, ($loop)]; rfl
  · rw [ite_eq_right hs, ite_eq_right hs]
    u1_other $a $source $target $area))

/-- How the engine of a pair is found. A box that is no box is refused first. When the ISO code can serve both texts, its selection is asked: several operations make an engine that chooses at each point, one operation is opened, and its refusal ends the search. When the selection fails, the older one is asked: with a filter its answer, good or bad, is the last one; without a filter only a refusal for a grid ends the search, any other failure is kept in `iso` and leaves the place to the path of the PROJ strings and of `Proj`, which also serves the texts that the ISO code cannot. -/
theorem u1_build_engine (pair : Pair α) (area : Option (Gen.proj.Area α)) (name : Option String) (only_best : Option Bool) (filter : CandidateFilter α) (authority : Option String) (err : Gen.outside.Sink) :
    build_engine pair area name only_best filter authority err = (match u1_area area name with
    | .error e => .error (e, err)
    | .ok domain =>
      if iso_serves_pair (α := α) pair.source pair.target = true then
        match iso_selection (init_side_as_code (α := α) pair.source) (init_side_as_code (α := α) pair.target) pair.promotion ⟨policy_of (α := α) only_best, filter, authority.getD "", domain, pair.epochs⟩ with
        | .ok (.Several alternatives) => .ok (⟨.Alternatives alternatives, .Iso, .NotTried⟩, u1_print (α := α) alternatives.creation_log err)
        | .ok (.Single best) => (match single_engine best only_best with
          | .ok engine => .ok (⟨engine, .Iso, .NotTried⟩, err)
          | .error e => .error (e, err))
        | .error e =>
          if CandidateFilter.beq filter (CandidateFilter.NONE (α := α)) = false then
            match select_pipeline_filtered (init_side_as_code (α := α) pair.source) (init_side_as_code (α := α) pair.target) only_best filter (authority.getD "") err with
            | .ok (engine, err) => .ok (⟨engine, .Iso, .Failed (u1_text (α := α) e)⟩, err)
            | .error e => .error e
          else match select_pipeline (α := α) (init_side_as_code (α := α) pair.source) (init_side_as_code (α := α) pair.target) only_best (authority.getD "") err with
            | .ok (engine, err) => .ok (⟨engine, .Iso, .Failed (u1_text (α := α) e)⟩, err)
            | .error (.Grid text, err) => .error (.Grid text, err)
            | .error (.Cause text, err) => u1_other_path pair.source pair.target area (.Failed text) err
      else u1_other_path pair.source pair.target area .NotTried err) := by
  obtain ⟨source, target, promotion, epochs⟩ := pair
  unfold build_engine
  dsimp only [bind, Except.bind]
  have loop : ∀ (l : List Gen.iso19111.alternatives.LogLine) (err : Gen.outside.Sink), (forIn l err fun line s =>
      (pure (ForInStep.yield (print_line (α := α) line s)) : Except (InitError × Gen.outside.Sink) (ForInStep Gen.outside.Sink))) = .ok (l.foldl (fun err line => print_line (α := α) line err) err) := by
    intro l
    induction l with
    | nil => intro err; rfl
    | cons a l ih => intro err; rw [List.forIn_cons]; exact ih _
  unfold u1_area
  cases area with
  | none => dsimp only; u1_serve α source target (none : Option (Gen.proj.Area α)) loop filter
  | some a =>
    dsimp only
    cases name.bind (area_of_interest_from_name (α := α)) with
    | some domain => dsimp only; u1_serve α source target (some a) loop filter
    | none =>
      dsimp only
      cases Gen.iso19111.model.BoundingBox.create a.west a.south a.east a.north with
      | error e => rfl
      | ok box => dsimp only; u1_serve α source target (some a) loop filter

end ProjModel.U1Build
