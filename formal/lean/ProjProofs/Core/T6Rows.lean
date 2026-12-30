import ProjProofs.LemmasC
import ProjModel.Gen.crs.s18
import ProjModel.Gen.engine.s02
import ProjModel.Gen.gie

/-! # Rows of `proj.db`, and what `gie` makes of a pair of CRS -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.T6Rows

open LotC

variable {α : Type} [Num α]

/-- The slot `k` of a conversion: nothing without a parameter code or without a value. -/
def T6Cell (row : Gen.outside.Row α) (k : ℤ) : Except Gen.outside.SqlError (Option (ℤ × α × Option String × Option String)) := do
  match ← Gen.crs.column_i64_opt row (1 + k * 4) with
  | none => return none
  | some code =>
    match ← Gen.crs.column_f64_opt row (1 + k * 4 + 1) with
    | none => return none
    | some value =>
      let a ← Gen.crs.column_text_opt row (1 + k * 4 + 2)
      let b ← Gen.crs.column_text_opt row (1 + k * 4 + 3)
      return some (code, value, a, b)

theorem t6_skip_loop {ι ε β : Type} (cell : ι → Except ε (Option β)) (f : ι → Array β → Except ε (ForInStep (Array β)))
    (hf : ∀ i s, f i s = match cell i with | .ok (some x) => .ok (.yield (s.push x)) | .ok none => .ok (.yield s) | .error e => .error e) (l : List ι) (init : Array β) :
    forIn l init f = (l.mapM cell).map fun cs => init ++ (cs.filterMap fun x => x).toArray := by
  induction l generalizing init with
  | nil => simp [Except.map, pure, Except.pure]
  | cons a l ih =>
    rw [List.forIn_cons, hf, List.mapM_cons]
    cases cell a with
    | error e => rfl
    | ok x =>
      cases x with
      | none =>
        dsimp only [bind, Except.bind]
        rw [ih]
        cases l.mapM cell <;> simp [Except.map, pure, Except.pure]
      | some y =>
        dsimp only [bind, Except.bind]
        rw [ih]
        cases l.mapM cell <;> simp [Except.map, pure, Except.pure]

/-- A row of a conversion is read as the method, then the seven slots in order, those without a code or without a value left out; the first column that cannot be read refuses the row. -/
theorem t6_conversion_cells (row : Gen.outside.Row α) :
    Gen.crs.conversion_cells row = (do
      let method ← Gen.crs.column_i64 row 0
      let cells ← [0, 1, 2, 3, 4, 5, 6].mapM (T6Cell row)
      return (method, (cells.filterMap fun x => x).toArray)) := by
  have r7 : (Rs.rangeI 0 7).toList = [0, 1, 2, 3, 4, 5, 6] := by simp [Rs.rangeI, Array.range_succ]
  unfold Gen.crs.conversion_cells
  cases Gen.crs.column_i64 row 0 with
  | error e => rfl
  | ok m =>
    dsimp only [bind, Except.bind]
    rw [← Array.forIn_toList, r7, t6_skip_loop (T6Cell row)]
    · cases [0, 1, 2, 3, 4, 5, 6].mapM (T6Cell row) <;> simp [Except.map, pure, Except.pure]
    · intro i s
      unfold T6Cell
      dsimp only [bind, Except.bind, pure, Except.pure]
      cases Gen.crs.column_i64_opt row (1 + i * 4) with
      | error e => rfl
      | ok a =>
        cases a with
        | none => rfl
        | some a =>
          dsimp only
          cases Gen.crs.column_f64_opt row (1 + i * 4 + 1) with
          | error e => rfl
          | ok b =>
            cases b with
            | none => rfl
            | some b =>
              dsimp only
              cases Gen.crs.column_text_opt row (1 + i * 4 + 2) with
              | error e => rfl
              | ok c =>
                dsimp only
                cases Gen.crs.column_text_opt row (1 + i * 4 + 3) <;> rfl

/-- The query of `unit_of`. -/
def T6UnitRows (c : Gen.outside.Connection α) (auth code : String) : Except Gen.outside.SqlError (Array (Gen.outside.Row α)) :=
  c.ask "SELECT type, conv_factor, name FROM unit_of_measure WHERE auth_name = ?1 AND code = ?2" #[.Text (Rs.bytes auth), .Text (Rs.bytes code)]

/-- A unit is found exactly when the query for this authority and this code has a first row whose three columns can be read, and it is that row; without a row the refusal is `QueryReturnedNoRows`. -/
theorem t6_unit_of (c : Gen.outside.Connection α) (auth code : String) :
    (∀ kind factor name, Gen.crs.unit_of c auth code = .ok (kind, factor, name) ↔
      ∃ rows row, T6UnitRows c auth code = .ok rows ∧ rows[0]? = some row ∧ Gen.crs.column_text row 0 = .ok kind ∧
        Gen.crs.column_f64_opt row 1 = .ok factor ∧ Gen.crs.column_text row 2 = .ok name) ∧
    (T6UnitRows c auth code = .ok #[] → Gen.crs.unit_of c auth code = .error .QueryReturnedNoRows) ∧
    (∀ e, T6UnitRows c auth code = .error e → Gen.crs.unit_of c auth code = .error e) := by
  have key : Gen.crs.unit_of c auth code = match T6UnitRows c auth code with
      | .error e => .error e
      | .ok rows => match rows[0]? with
        | none => .error .QueryReturnedNoRows
        | some row => do return (← Gen.crs.column_text row 0, ← Gen.crs.column_f64_opt row 1, ← Gen.crs.column_text row 2) := by
    unfold Gen.crs.unit_of Gen.outside.Connection.query_row T6UnitRows
    cases c.ask _ _ with
    | error e => rfl
    | ok rows =>
      show (match Rs.getO rows 0 with | some row => _ | none => _) = _
      unfold Rs.getO
      rw [Int.toNat_zero]
      dsimp only
      cases rows[0]? <;> rfl
  rw [key]
  refine ⟨fun kind factor name => ?_, fun h => by rw [h]; rfl, fun e h => by rw [h]⟩
  cases T6UnitRows c auth code with
  | error e => simp
  | ok rows =>
    dsimp only
    cases hr : rows[0]? with
    | none => simp [hr]
    | some row =>
      dsimp only [bind, Except.bind, pure, Except.pure]
      constructor
      · intro h
        refine ⟨rows, row, rfl, hr, ?_⟩
        revert h
        cases Gen.crs.column_text row 0 with
        | error e => intro h; cases h
        | ok a =>
          dsimp only
          cases Gen.crs.column_f64_opt row 1 with
          | error e => intro h; cases h
          | ok b =>
            dsimp only
            cases Gen.crs.column_text row 2 with
            | error e => intro h; cases h
            | ok d => intro h; cases h; exact ⟨rfl, rfl, rfl⟩
      · rintro ⟨rows', row', h1, h2, h3, h4, h5⟩
        cases h1
        rw [hr] at h2; cases h2
        rw [h3, h4, h5]

/-- A pair of texts is refused with `authority string` exactly when one of them, without its blanks, is no `EPSG` code. Otherwise the operations are chosen between the two codes, written `EPSG:` and the number, with a warning when the best one cannot be used and no filter; any refusal there is worded `crs`. -/
theorem t6_epsg_selection (source target : String) :
    (Gen.crs.authority_code (α := α) (Rs.trim source) = none ∨ Gen.crs.authority_code (α := α) (Rs.trim target) = none →
      Gen.crs.epsg_selection (α := α) source target = .error (.Unsupported "authority string")) ∧
    (∀ a b, Gen.crs.authority_code (α := α) (Rs.trim source) = some a → Gen.crs.authority_code (α := α) (Rs.trim target) = some b →
      Gen.crs.epsg_selection (α := α) source target =
        match Gen.iso19111.select.select_alternatives ("EPSG:" ++ toString a) ("EPSG:" ++ toString b) .Warn (Gen.iso19111.select.CandidateFilter.NONE (α := α)) with
        | .ok selection => .ok selection
        | .error _ => .error (.Unsupported "crs")) := by
  unfold Gen.crs.epsg_selection
  dsimp only [bind, Except.bind]
  constructor
  · intro h
    cases ha : Gen.crs.authority_code (α := α) (Rs.trim source) with
    | none => rfl
    | some a =>
      rcases h with h | h
      · rw [h] at ha; cases ha
      · rw [h]; rfl
  · intro a b ha hb
    rw [ha, hb]
    show Except.mapError _ (Gen.iso19111.select.select_alternatives ("EPSG:" ++ toString a) ("EPSG:" ++ toString b) .Warn (Gen.iso19111.select.CandidateFilter.NONE (α := α))) = _
    cases Gen.iso19111.select.select_alternatives ("EPSG:" ++ toString a) ("EPSG:" ++ toString b) .Warn (Gen.iso19111.select.CandidateFilter.NONE (α := α)) <;> rfl

/-- What a test file gets for a pair of CRS: the operation written by the pipeline when there is one alone, the candidates when there are several, a refusal `grid` when the one operation lacks a grid or is refused, and the refusals of the choice as they are. An answer holds one of the two, never both. -/
theorem t6_crs_transform (source target : String) :
    Gen.gie.crs_transform (α := α) source target = (match Gen.crs.epsg_selection (α := α) source target with
      | .error e => .error e
      | .ok (.Single (.Pipeline definition lat _ _ _)) => match Gen.engine.Operation.create (α := α) definition with
        | .ok operation => .ok ⟨some operation, none, lat⟩
        | .error e => .error e
      | .ok (.Single (.MissingGrid _)) => .error (.Unsupported "grid")
      | .ok (.Single (.Refused _)) => .error (.Unsupported "grid")
      | .ok (.Several candidates) => .ok ⟨none, some candidates, candidates.lat_or_northing_first⟩) ∧
    ∀ t, Gen.gie.crs_transform (α := α) source target = .ok t → t.operation.isSome = !t.candidates.isSome := by
  have key : Gen.gie.crs_transform (α := α) source target = (match Gen.crs.epsg_selection (α := α) source target with
      | .error e => .error e
      | .ok (.Single (.Pipeline definition lat _ _ _)) => match Gen.engine.Operation.create (α := α) definition with
        | .ok operation => .ok ⟨some operation, none, lat⟩
        | .error e => .error e
      | .ok (.Single (.MissingGrid _)) => .error (.Unsupported "grid")
      | .ok (.Single (.Refused _)) => .error (.Unsupported "grid")
      | .ok (.Several candidates) => .ok ⟨none, some candidates, candidates.lat_or_northing_first⟩) := by
    unfold Gen.gie.crs_transform
    dsimp only [bind, Except.bind]
    cases Gen.crs.epsg_selection (α := α) source target with
    | error e => rfl
    | ok s =>
      cases s with
      | Several c => rfl
      | Single o =>
        cases o with
        | Pipeline d l a b c => dsimp only; cases Gen.engine.Operation.create (α := α) d <;> rfl
        | MissingGrid g => rfl
        | Refused g => rfl
  refine ⟨key, fun t h => ?_⟩
  rw [key] at h
  split at h
  · cases h
  · split at h <;> cases h; rfl
  · cases h
  · cases h
  · cases h; rfl

theorem t6_any_loop {β : Type} (p : β → Bool) (f : β → Option Bool × Unit → Id (ForInStep (Option Bool × Unit)))
    (hf : ∀ d s, f d s = if p d = true then ForInStep.done (some true, ()) else ForInStep.yield (none, ())) (l : List β) :
    forIn (m := Id) l (none, ()) f = if l.any p = true then (some true, ()) else (none, ()) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons, hf, List.any_cons]
    cases p a with
    | true => rfl
    | false => rw [Bool.false_or, ← ih]; rfl

/-- A grid is there exactly when it has a name and the network is on, or the file is in one of the directories, under its path or under its last part, or is there as named. -/
theorem t6_grid_present (name : String) (config : Gen.gie.Config) :
    Gen.gie.grid_present (α := α) name config = true ↔ (Rs.trim name).isEmpty = false ∧ (config.network = true ∨
      (∃ d ∈ config.grid_dirs, Gen.outside.is_file (α := α) (Rs.pathJoin d (Rs.trim name)) = true ∨
        ∃ bare, Rs.fileName (Rs.trim name) = some bare ∧ Gen.outside.is_file (α := α) (Rs.pathJoin d bare) = true) ∨
      Gen.outside.is_file (α := α) (Rs.trim name) = true) := by
  unfold Gen.gie.grid_present
  generalize Rs.trim name = n
  dsimp only
  by_cases h1 : n.isEmpty = true
  · rw [ite_eq_left h1]; simp [h1]
  rw [ite_eq_right h1]
  by_cases h2 : config.network = true
  · rw [ite_eq_left h2]; simp [h1, h2]
  rw [ite_eq_right h2]
  have loop := t6_any_loop (fun d => Gen.outside.is_file (α := α) (Rs.pathJoin d n) || (match Rs.fileName n with | some bare => Gen.outside.is_file (α := α) (Rs.pathJoin d bare) | none => false))
    (fun directory __s => if Gen.outside.is_file (α := α) (Rs.pathJoin directory n) = true then pure (ForInStep.done (some true, ()))
      else match Rs.fileName n with
        | some bare => if Gen.outside.is_file (α := α) (Rs.pathJoin directory bare) = true then pure (ForInStep.done (some true, ())) else pure (ForInStep.yield (none, ()))
        | _ => pure (ForInStep.yield (none, ()))) (by
      intro d s
      cases Gen.outside.is_file (α := α) (Rs.pathJoin d n) with
      | true => simp
      | false =>
        cases Rs.fileName n with
        | none => simp
        | some bare => simp only [Bool.false_eq_true, ite_false, Bool.false_or]; rfl) config.grid_dirs.toList
  rw [← Array.forIn_toList]
  have fin : ∀ x : Id (Option Bool × Unit), x = (if (config.grid_dirs.toList.any fun d => Gen.outside.is_file (α := α) (Rs.pathJoin d n) || (match Rs.fileName n with | some bare => Gen.outside.is_file (α := α) (Rs.pathJoin d bare) | none => false)) = true then (some true, ()) else (none, ())) →
      (Id.run (do
        let r ← x
        match r.1 with
        | some r => pure r
        | none => pure (Gen.outside.is_file (α := α) n)) = true ↔ (n.isEmpty = false ∧ (config.network = true ∨ (∃ d ∈ config.grid_dirs, Gen.outside.is_file (α := α) (Rs.pathJoin d n) = true ∨
        ∃ bare, Rs.fileName n = some bare ∧ Gen.outside.is_file (α := α) (Rs.pathJoin d bare) = true) ∨ Gen.outside.is_file (α := α) n = true))) := by
    intro x hx
    rw [hx]
    have e : (config.grid_dirs.toList.any fun d => Gen.outside.is_file (α := α) (Rs.pathJoin d n) || (match Rs.fileName n with | some bare => Gen.outside.is_file (α := α) (Rs.pathJoin d bare) | none => false)) = true ↔
        ∃ d ∈ config.grid_dirs, Gen.outside.is_file (α := α) (Rs.pathJoin d n) = true ∨ ∃ bare, Rs.fileName n = some bare ∧ Gen.outside.is_file (α := α) (Rs.pathJoin d bare) = true := by
      rw [List.any_eq_true]
      simp only [Array.mem_toList_iff, Bool.or_eq_true]
      cases Rs.fileName n <;> simp
    show _ ↔ (n.isEmpty = false ∧ (config.network = true ∨ (∃ d ∈ config.grid_dirs, Gen.outside.is_file (α := α) (Rs.pathJoin d n) = true ∨
        ∃ bare, Rs.fileName n = some bare ∧ Gen.outside.is_file (α := α) (Rs.pathJoin d bare) = true) ∨ Gen.outside.is_file (α := α) n = true))
    rw [← e]
    generalize (config.grid_dirs.toList.any fun d => Gen.outside.is_file (α := α) (Rs.pathJoin d n) || (match Rs.fileName n with | some bare => Gen.outside.is_file (α := α) (Rs.pathJoin d bare) | none => false)) = b
    cases b
    · show Gen.outside.is_file (α := α) n = true ↔ _
      simp [h1, h2]
    · show true = true ↔ _
      simp [h1]
  refine Iff.trans ?_ (fin _ loop)
  generalize (forIn (m := Id) config.grid_dirs.toList _ _) = y
  obtain ⟨_ | b, u⟩ := y <;> exact Iff.rfl

/-- One complete trip after another: there and back, `n` times. -/
def T6Trips (step back : Gen.engine.Coord α → Except Gen.engine.TransformError (Gen.engine.Coord α)) : ℕ → Gen.engine.Coord α → Except Gen.engine.TransformError (Gen.engine.Coord α)
  | 0, c => .ok c
  | n + 1, c => match step c with
    | .error e => .error e
    | .ok d => match back d with
      | .error e => .error e
      | .ok r => T6Trips step back n r

theorem t6_trips (step back : Gen.engine.Coord α → Except Gen.engine.TransformError (Gen.engine.Coord α))
    (f : ℤ → Gen.engine.Coord α → Except Gen.engine.TransformError (ForInStep (Gen.engine.Coord α)))
    (hf : ∀ i c, f i c = match back c with | .error e => .error e | .ok d => match step d with | .error e => .error e | .ok r => .ok (.yield r)) (l : List ℤ) (c : Gen.engine.Coord α) :
    (match step c with | .error e => .error e | .ok d => match forIn l d f with | .error e => .error e | .ok r => back r) = T6Trips step back (l.length + 1) c := by
  induction l generalizing c with
  | nil =>
    simp only [T6Trips, List.length_nil, List.forIn_nil, pure, Except.pure]
    cases step c with
    | error e => rfl
    | ok d => dsimp only; cases back d <;> rfl
  | cons a l ih =>
    rw [List.length_cons, T6Trips]
    cases step c with
    | error e => rfl
    | ok d =>
      dsimp only
      rw [List.forIn_cons, hf]
      cases back d with
      | error e => rfl
      | ok r =>
        dsimp only
        rw [← ih r]
        cases step r <;> rfl

theorem t6_trip_end (step back : Gen.engine.Coord α → Except Gen.engine.TransformError (Gen.engine.Coord α)) (P : Gen.engine.Coord α → Prop) [DecidablePred P] (D : Gen.engine.Coord α → α)
    (f : ℤ → Gen.engine.Coord α → Except Gen.engine.TransformError (ForInStep (Gen.engine.Coord α)))
    (hf : ∀ i c, f i c = match back c with | .error e => .error e | .ok d => match step d with | .error e => .error e | .ok r => .ok (.yield r)) (m : ℕ) (c : Gen.engine.Coord α) :
    (do
      let d ← step c
      let r ← forIn (Rs.rangeI 0 (((m + 1 : ℕ) : ℤ) - 1)) d f
      let t ← back r
      if P t then pure (t, (0.0 : α)) else pure (t, D t)) =
    (match T6Trips step back (m + 1) c with
      | .error e => Except.error e
      | .ok t => .ok (t, if P t then 0.0 else D t)) := by
  have h := t6_trips step back f hf (Rs.rangeI 0 (((m + 1 : ℕ) : ℤ) - 1)).toList c
  rw [show (Rs.rangeI 0 (((m + 1 : ℕ) : ℤ) - 1)).toList.length = m by simp] at h
  rw [← h]
  dsimp only [bind, Except.bind, pure, Except.pure]
  cases step c with
  | error e => rfl
  | ok d =>
    dsimp only
    rw [← Array.forIn_toList]
    cases forIn (Rs.rangeI 0 (((m + 1 : ℕ) : ℤ) - 1)).toList d f with
    | error e => rfl
    | ok r =>
      dsimp only
      cases back r with
      | error e => rfl
      | ok t => dsimp only; split <;> rfl

/-- `n` round trips are `n` times there and back, one after the other from the point given, and the first refusal on the way is the answer. The distance is the one between the point and where it comes back, on the ellipsoid when the side of the point is in angles, else in space; a point not a number that comes back with nothing but `NaN` is at distance 0. -/
theorem t6_roundtrip (op : Gen.engine.Operation α) (way : Gen.proj.Direction) (n : ℕ) (hn : 1 ≤ n) (c : Gen.engine.Coord α) :
    op.roundtrip way n c =
      match T6Trips (if way = .Inverse then op.inverse else op.forward) (if way = .Inverse then op.forward else op.inverse) n c with
      | .error e => .error e
      | .ok t => .ok (t,
          if ((Num.isNan c.x || Num.isNan c.y) || Num.isNan c.z) = true ∧ (((Num.isNan t.x && Num.isNan t.y) && Num.isNan t.z) && Num.isNan t.t) = true then 0.0
          else if op.angular_input (decide (way = .Inverse)) = true then Gen.engine.lpz_dist op.distance_ellipsoid.1 op.distance_ellipsoid.2 c t
          else Gen.engine.xyz_dist c t) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold Gen.engine.Operation.roundtrip
  cases way
  · exact t6_trip_end op.forward op.inverse (fun t => ((Num.isNan c.x || Num.isNan c.y) || Num.isNan c.z) = true ∧ (((Num.isNan t.x && Num.isNan t.y) && Num.isNan t.z) && Num.isNan t.t) = true)
      (fun t => if op.angular_input false = true then Gen.engine.lpz_dist op.distance_ellipsoid.1 op.distance_ellipsoid.2 c t else Gen.engine.xyz_dist c t) _
      (fun i c => by
        show (do let a ← op.inverse c; let b ← op.forward a; pure (ForInStep.yield b)) = _
        dsimp only [bind, Except.bind]
        cases op.inverse c with
        | error e => rfl
        | ok d => dsimp only; cases op.forward d <;> rfl) m c
  · exact t6_trip_end op.inverse op.forward (fun t => ((Num.isNan c.x || Num.isNan c.y) || Num.isNan c.z) = true ∧ (((Num.isNan t.x && Num.isNan t.y) && Num.isNan t.z) && Num.isNan t.t) = true)
      (fun t => if op.angular_input true = true then Gen.engine.lpz_dist op.distance_ellipsoid.1 op.distance_ellipsoid.2 c t else Gen.engine.xyz_dist c t) _
      (fun i c => by
        show (do let a ← op.forward c; let b ← op.inverse a; pure (ForInStep.yield b)) = _
        dsimp only [bind, Except.bind]
        cases op.forward c with
        | error e => rfl
        | ok d => dsimp only; cases op.inverse d <;> rfl) m c

/-- Without a pair of candidates the operation of a test file is the one it wrote, or `NoInverse` when it wrote none. With candidates, the point is sent through them first. Its refusal is the answer: `OutsideDomain` when a grid lacks or no operation fits, `NetworkUnavailable` without a network, the error of the operation otherwise. When it passes, the operation is that of the candidate in use after the point, or `OutsideDomain` when this one has none. -/
theorem t6_operation_of (s : Gen.gie.OpState α) :
    (s.candidates = none → Gen.gie.operation_of s = match s.operation with | some op => .ok op | none => .error .NoInverse) ∧
    ∀ c, s.candidates = some c → Gen.gie.operation_of s =
      match (c.transform_from s.accepted (if s.inverse = true then .Inverse else .Forward) #[]).1 with
      | (.error (.MissingGrid _), _) => .error .OutsideDomain
      | (.error .NoOperation, _) => .error .OutsideDomain
      | (.error .Network, _) => .error .NetworkUnavailable
      | (.error (.Fallback error), _) => .error error
      | (.ok _, after) => match after.current_item.bind fun item => item.pipeline none with
        | some op => .ok op
        | none => .error .OutsideDomain := by
  unfold Gen.gie.operation_of
  constructor
  · intro h
    rw [h]
    dsimp only
    cases s.operation <;> rfl
  · intro c h
    rw [h]
    dsimp only
    generalize c.transform_from s.accepted (if s.inverse = true then .Inverse else .Forward) #[] = r
    obtain ⟨⟨answer, after⟩, log⟩ := r
    dsimp only
    cases answer with
    | error e => cases e <;> rfl
    | ok v =>
      show Rs.okOr (after.current_item.bind fun item => item.pipeline none) Gen.engine.TransformError.OutsideDomain = _
      dsimp only
      cases after.current_item.bind fun item => item.pipeline none <;> rfl

end ProjModel.T6Rows
