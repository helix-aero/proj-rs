import ProjProofs.Reals
import ProjModel.Gen.bin.cs2cs

/-! # cs2cs: how the engine and the two sides are chosen, and what is refused -/

namespace ProjModel.U2Engines

open ProjModel Gen.bin.cs2cs Gen.outside Gen.iso19111.select

variable {α : Type} [Num α]

/-- The text of an error of a pipeline. -/
def u2_create_text (α : Type) [Num α] (e : Gen.engine.CreateError) : String :=
  (Gen.engine.CreateError.fmt (α := α) e "").toOption.getD ""

/-- The text of an error of the database. -/
def u2_factory_text (α : Type) [Num α] (e : Gen.iso19111.model.FactoryError) : String :=
  (Gen.iso19111.model.FactoryError.fmt (α := α) e "").toOption.getD ""

theorem u2_single_engine (best : BestOperation α) (only_best : Option Bool) :
    single_engine (α := α) best only_best = match best with
      | .Pipeline definition lat _ _ _ => match Gen.engine.Operation.create (α := α) definition with
        | .ok operation => .ok (.Pipe { operation := operation, lat_or_northing_first := lat })
        | .error e => .error (.Cause (u2_create_text α e))
      | .MissingGrid message => match only_best with
        | some true => .error (refused (α := α) message)
        | some false => .ok (.Failing message)
        | none => .ok .Unavailable
      | .Refused message => .error (refused (α := α) message) := by
  unfold single_engine
  cases best with
  | Pipeline d l _ _ _ =>
    simp only [bind, Except.bind, pure, Except.pure]
    cases Gen.engine.Operation.create (α := α) d <;> rfl
  | MissingGrid m => rcases only_best with _ | _ | _ <;> rfl
  | Refused m => rfl

/-- What is done with a selected operation when nothing more is refused. -/
def u2_built (α : Type) [Num α] (best : BestOperation α) (log : PipelineLog) (err : Sink) :
    Except (InitError × Sink) (Engine α × Sink) := match best with
  | .Pipeline definition lat _ _ _ => match Gen.engine.Operation.create (α := α) definition with
    | .ok operation => .ok (logged_pipe (α := α) { operation := operation, lat_or_northing_first := lat } log err)
    | .error e => .error (.Cause (u2_create_text α e), err)
  | .MissingGrid message => .ok (logged_failing (α := α) message log err)
  | .Refused message => .error (refused (α := α) message, err)

theorem u2_select_pipeline (source target : String) (only_best : Option Bool) (authority : String) (err : Sink) :
    select_pipeline (α := α) source target only_best authority err =
      match best_pipeline_logged_with_authority (α := α) source target (only_best_mode (α := α) only_best)
          (CandidateFilter.NONE (α := α)) authority with
      | .ok (best, log) => u2_built α best log err
      | .error e => .error (.Cause (u2_factory_text α e), err) := by
  unfold select_pipeline u2_built
  simp only [bind, Except.bind, pure, Except.pure]
  cases best_pipeline_logged_with_authority (α := α) source target (only_best_mode (α := α) only_best)
    (CandidateFilter.NONE (α := α)) authority with
  | error e => rfl
  | ok r =>
    obtain ⟨best, log⟩ := r
    cases best with
    | Pipeline d l _ _ _ =>
      simp only [Except.mapError]
      cases Gen.engine.Operation.create (α := α) d <;> rfl
    | MissingGrid m => rfl
    | Refused m => rfl

theorem u2_select_pipeline_filtered (source target : String) (only_best : Option Bool) (filter : CandidateFilter α)
    (authority : String) (err : Sink) :
    select_pipeline_filtered (α := α) source target only_best filter authority err =
      match best_pipeline_logged_with_authority (α := α) source target (only_best_mode (α := α) only_best) filter authority with
      | .ok (.MissingGrid message, log) =>
        if filter.ballpark = .Forbidden ∧ only_best = some true then .error (refused (α := α) message, err)
        else u2_built α (.MissingGrid message) log err
      | .ok (best, log) => u2_built α best log err
      | .error _ => .error (.Cause "(null)", err) := by
  unfold select_pipeline_filtered u2_built
  simp only [bind, Except.bind, pure, Except.pure]
  cases best_pipeline_logged_with_authority (α := α) source target (only_best_mode (α := α) only_best) filter authority with
  | error e => rfl
  | ok r =>
    obtain ⟨best, log⟩ := r
    cases best with
    | Pipeline d l _ _ _ =>
      simp only [Except.mapError]
      cases Gen.engine.Operation.create (α := α) d <;> rfl
    | MissingGrid m =>
      simp only [Except.mapError]
      split_ifs <;> rfl
    | Refused m => rfl

theorem u2_open_side (definition : String) :
    open_side (α := α) definition =
      let geographic := (match explicit_proj (α := α) definition with
        | some n => decide (n ∈ ["latlong", "longlat", "latlon", "lonlat"])
        | none => false)
      let geoc := geographic && has_flag (α := α) definition "geoc"
      let cleaned := if geoc = true then strip_flag (α := α) definition "geoc" else definition
      match Gen.engine.Operation.create (α := α) cleaned with
      | .error e => .error (u2_create_text α e)
      | .ok operation =>
        let scale := if geographic = true ∨ (Gen.engine.Operation.angular_input (α := α) operation false = true ∧
            Gen.engine.Operation.angular_output (α := α) operation false = true) then
          some (if grad_units (α := α) cleaned = true then Num.pi / 200.0 else Num.pi / 180.0) else none
        if geoc = true then
          match Gen.engine.Operation.create (α := α) (geoc_definition (α := α) cleaned) with
          | .error e => .error (u2_create_text α e)
          | .ok g => .ok (operation, scale, some g)
        else .ok (operation, scale, none) := by
  have hg : open_side.match_1 (fun _ => Bool) (explicit_proj (α := α) definition) (fun _ => true) (fun _ => true)
      (fun _ => true) (fun _ => true) (fun _ => false) =
      (match explicit_proj (α := α) definition with
        | some n => decide (n ∈ ["latlong", "longlat", "latlon", "lonlat"])
        | none => false) := by
    cases explicit_proj (α := α) definition with
    | none => rfl
    | some n =>
      simp only
      split <;> simp_all
  unfold open_side
  simp only [bind, Except.bind, pure, Except.pure]
  rw [hg]
  generalize (match explicit_proj (α := α) definition with
        | some n => decide (n ∈ ["latlong", "longlat", "latlon", "lonlat"])
        | none => false) = geographic
  generalize has_flag (α := α) definition "geoc" = flag
  generalize (if (geographic && flag) = true then strip_flag (α := α) definition "geoc" else definition) = cleaned
  cases Gen.engine.Operation.create (α := α) cleaned with
  | error e => rfl
  | ok op =>
    simp only [Except.mapError, Bool.or_eq_true, Bool.and_eq_true]
    split_ifs <;> (try cases Gen.engine.Operation.create (α := α) (geoc_definition (α := α) cleaned)) <;> simp_all <;> rfl

theorem u2_iso_selection (source target : String) (promotion : Promotion) (request : SelectionRequest α) :
    iso_selection (α := α) source target promotion request =
      match Gen.iso19111.factory.DatabaseContext.create (α := α) with
      | .error e => .error e
      | .ok db =>
        let up := fun crs => if promotion = .To3d then Gen.iso19111.model.Crs.promote_to_3d (α := α) crs (some db) else crs
        match Gen.iso19111.json.create_from_user_input_with_init_rules (α := α) source db .Proj4 with
        | .error e => .error e
        | .ok a => match Gen.iso19111.json.create_from_user_input_with_init_rules (α := α) target db .Proj4 with
          | .error e => .error e
          | .ok b => select_alternatives_for_crs (α := α) db (up a) (up b) (source, target) request := by
  unfold iso_selection
  simp only [bind, Except.bind, pure, Except.pure]
  cases Gen.iso19111.factory.DatabaseContext.create (α := α) with
  | error e => rfl
  | ok db =>
    simp only
    cases Gen.iso19111.json.create_from_user_input_with_init_rules (α := α) source db .Proj4 with
    | error e => rfl
    | ok a =>
      simp only
      cases Gen.iso19111.json.create_from_user_input_with_init_rules (α := α) target db .Proj4 with
      | error e => rfl
      | ok b => cases promotion <;> rfl

theorem u2_promoted_text (crs : Gen.iso19111.model.Crs α) (db : Gen.iso19111.factory.DatabaseContext α) :
    promoted_text (α := α) crs db =
      (Gen.iso19111.model.Crs.identifiers (α := α) (Gen.iso19111.model.Crs.promote_to_3d (α := α) crs (some db)))[0]?.map
        fun i => Gen.iso19111.model.Identifier.code_space' (α := α) i ++ ":" ++ Gen.iso19111.model.Identifier.code' (α := α) i := by
  unfold promoted_text
  have e : ∀ {β : Type} (a : Array β), Rs.getO a 0 = a[0]? := fun _ => rfl
  simp only [e]
  cases (Gen.iso19111.model.Crs.identifiers (α := α) (Gen.iso19111.model.Crs.promote_to_3d (α := α) crs (some db)))[0]? <;> rfl

/-- `text`, which gives `crs`, is the name of a system of the database that has two dimensions where `other` has three. -/
def u2_flat (α : Type) [Num α] (text : String) (crs other : Gen.iso19111.model.Crs α) : Prop :=
  is_3d_crs (α := α) other = true ∧ is_3d_crs (α := α) crs = false ∧ Gen.iso19111.model.Crs.identifiers (α := α) crs ≠ #[] ∧
    Gen.iso19111.equiv.equivalent_name (α := α) text (Gen.iso19111.model.Crs.name (α := α) crs) = true

open Classical in
theorem u2_promoted_by_name (source target : String) :
    promoted_by_name (α := α) source target =
      match Gen.iso19111.factory.DatabaseContext.create (α := α) with
      | .error _ => (source, target)
      | .ok db =>
        match Gen.iso19111.json.create_from_user_input (α := α) source db, Gen.iso19111.json.create_from_user_input (α := α) target db with
        | .ok src, .ok dst =>
          if u2_flat α source src dst then ((promoted_text (α := α) src db).getD source, target)
          else if u2_flat α target dst src then (source, (promoted_text (α := α) dst db).getD target)
          else (source, target)
        | _, _ => (source, target) := by
  unfold promoted_by_name
  simp only [Id.run]
  cases Gen.iso19111.factory.DatabaseContext.create (α := α) with
  | error e => rfl
  | ok db =>
    simp only
    cases Gen.iso19111.json.create_from_user_input (α := α) source db with
    | error e => rfl
    | ok src =>
      cases Gen.iso19111.json.create_from_user_input (α := α) target db with
      | error e => rfl
      | ok dst =>
        have h : ∀ (text : String) (crs other : Gen.iso19111.model.Crs α), (((is_3d_crs (α := α) other = true ∧
            ¬ is_3d_crs (α := α) crs = true) ∧ ¬ (Gen.iso19111.model.Crs.identifiers (α := α) crs).isEmpty = true) ∧
            Gen.iso19111.equiv.equivalent_name (α := α) text (Gen.iso19111.model.Crs.name (α := α) crs) = true) ↔
            u2_flat α text crs other := by
          intro text crs other
          unfold u2_flat
          rw [Array.isEmpty_iff, Bool.not_eq_true, and_assoc, and_assoc]
        simp only [h]
        by_cases h1 : u2_flat α source src dst
        · simp only [h1, ite_true]
          cases promoted_text (α := α) src db <;> rfl
        · by_cases h2 : u2_flat α target dst src
          · simp only [h1, h2, ite_true, ite_false]
            cases promoted_text (α := α) dst db <;> rfl
          · simp only [h1, h2, ite_false]; rfl

theorem u2_resolve_pair (opts : Options α) (catalog : Catalog α) (err : Sink) :
    let source := (Options.sides (α := α) opts).1
    let target := (Options.sides (α := α) opts).2
    let a := created (α := α) source err
    let b := created (α := α) target a.2
    let refuse := fun (text : String) (e : Sink) => (.error ({ code := 3, message := text, plain := false }, e) :
      Except (AppError × Sink) ((String × String × Side α × Side α) × Sink))
    let layout := Catalog.layout (α := α) catalog
    resolve_pair (α := α) opts catalog err =
      if source = "" ∧ target = "" then refuse "missing source and target coordinate systems" err else
      match a.1, b.1 with
      | .NotACrs, _ => refuse "cannot instantiate source coordinate system" b.2
      | _, .NotACrs => refuse "cannot instantiate target coordinate system" b.2
      | .Crs, .Crs => .ok ((source, target, layout source, layout target), b.2)
      | .Missing, .Missing => refuse "missing target CRS and source CRS is not a projected CRS" b.2
      | .Crs, .Missing =>
        match (layout source).layout, Catalog.geographic_base (α := α) catalog source with
        | .Projected, some base => .ok ((source, base, layout source, layout base), b.2)
        | _, _ => refuse "missing target CRS and source CRS is not a projected CRS" b.2
      | .Missing, .Crs =>
        match (layout target).layout, Catalog.geographic_base (α := α) catalog target with
        | .Projected, some base => .ok ((base, target, layout base, layout target), b.2)
        | _, _ => refuse "missing source CRS and target CRS is not a projected CRS" b.2 := by
  intro source target a b refuse layout
  unfold resolve_pair
  simp only [bind, Except.bind, pure, Except.pure, String.isEmpty_iff]
  by_cases h0 : source = "" ∧ target = ""
  · rw [ite_eq_left h0]
    simp only [source, target] at h0
    rw [ite_eq_left h0]; rfl
  · rw [ite_eq_right h0]
    simp only [source, target] at h0
    rw [ite_eq_right h0]
    simp only [← Array.forIn_toList, List.forIn_cons, List.forIn_nil]
    cases ha : a.1 <;> cases hb : b.1 <;> simp only [a, b, source, target] at ha hb <;>
      simp only [ha, hb, bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ite_true, ite_false, or_true, or_false] <;> try rfl
    · cases h1 : (Catalog.layout (α := α) catalog (Options.sides (α := α) opts).1).layout <;>
        cases h2 : Catalog.geographic_base (α := α) catalog (Options.sides (α := α) opts).1 <;>
        simp [h1, h2, layout, source, Layout.beq, Rs.okOr, Except.mapError] <;> rfl
    · cases h1 : (Catalog.layout (α := α) catalog (Options.sides (α := α) opts).2).layout <;>
        cases h2 : Catalog.geographic_base (α := α) catalog (Options.sides (α := α) opts).2 <;>
        simp [h1, h2, layout, target, Layout.beq, Rs.okOr, Except.mapError] <;> rfl

end ProjModel.U2Engines
