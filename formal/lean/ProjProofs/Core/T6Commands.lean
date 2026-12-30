import ProjProofs.LemmasC
import ProjModel.Gen.api.transformer
import ProjModel.Gen.proj_meta.s16
import ProjModel.Gen.projsync
import ProjModel.Gen.projinfo
import ProjModel.Gen.transform

/-! # `projsync`, `projinfo` and the operations of a transformer -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.T6Commands

open LotC

variable {α : Type} [Num α]

/-- What the `features` of an index are read as: the items of a list, the values of an object, nothing for anything else. -/
def t6_features : Gen.projsync.Json α → Array (Gen.projsync.Json α)
  | .Array items => items
  | .Object members => members.map fun p => p.2
  | _ => #[]

/-- An index is refused exactly when its text is no JSON, with the error of the reader, or when it is no object with a member `features`. Otherwise its entries are those of the features that have one, in their order. -/
theorem t6_index_parse (text : String) :
    Gen.projsync.Index.parse (α := α) text = (match Gen.projsync.Json.parse (α := α) text with
      | .error e => .error ⟨e⟩
      | .ok (.Object members) => match Gen.projsync.member members "features" with
        | none => .error ⟨"no features member"⟩
        | some features => .ok ⟨(t6_features features).filterMap Gen.projsync.entry_of⟩
      | .ok _ => .error ⟨"no features member"⟩) := by
  unfold Gen.projsync.Index.parse
  dsimp only [bind, Except.bind]
  cases Gen.projsync.Json.parse (α := α) text with
  | error e => rfl
  | ok root =>
    cases root with
    | Object members =>
      dsimp only [Except.mapError]
      cases Gen.projsync.member members "features" with
      | none => rfl
      | some features => cases features <;> rfl
    | _ => rfl

/-- A download that answers gives the path of the file in the directory asked, under the name the address ends with, after the whole of these steps: the name is there, the server answered, the directory was made, the body was written to another file, which took the name. Any refusal names the address. -/
theorem t6_download (dir url : String) :
    (∀ path, Gen.projsync.download (α := α) dir url = .ok path → ∃ name fetched temporary, Gen.projsync.file_name_of (α := α) url = some name ∧
      Gen.network.http_get_validated (α := α) url = some fetched ∧ (Gen.outside.create_dir_all (α := α) dir).toOption.isSome = true ∧
      (Gen.outside.write (α := α) temporary fetched.body).toOption.isSome = true ∧
      (Gen.outside.rename (α := α) temporary (Rs.pathJoin dir name)).toOption.isSome = true ∧ path = Rs.pathJoin dir name) ∧
    ∀ e, Gen.projsync.download (α := α) dir url = .error e → e = ⟨url⟩ := by
  unfold Gen.projsync.download
  dsimp only [bind, Except.bind, pure, Except.pure]
  cases h1 : Gen.projsync.file_name_of (α := α) url with
  | none => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h; rfl)⟩
  | some name =>
    cases h2 : Gen.network.http_get_validated (α := α) url with
    | none => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h; rfl)⟩
    | some fetched =>
      cases h3 : Gen.outside.create_dir_all (α := α) dir with
      | error e => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h; rfl)⟩
      | ok u =>
        dsimp only [Rs.okOr, Except.mapError]
        generalize Rs.pathJoin dir ("." ++ name ++ "." ++ (toString Rs.World.process) ++ "." ++ (toString (Gen.projsync.DOWNLOADS (α := α) : Int)) ++ ".download") = temporary
        generalize Gen.network_cache.DiskChunkCache.open' (α := α) _ = cache
        by_cases h4 : (Gen.outside.write (α := α) temporary fetched.body).toOption.isNone = true
        · rw [ite_eq_left h4]; exact ⟨fun _ h => (by cases h), fun _ h => (by cases h; rfl)⟩
        rw [ite_eq_right h4]
        by_cases h5 : (Gen.outside.rename (α := α) temporary (Rs.pathJoin dir name)).toOption.isNone = true
        · rw [ite_eq_left h5]
          cases cache <;> exact ⟨fun _ h => (by cases h), fun _ h => (by cases h; rfl)⟩
        · rw [ite_eq_right h5]
          have g : ∀ {γ : Type} (o : Option γ), ¬ o.isNone = true → o.isSome = true := by intro γ o; cases o <;> simp
          cases cache <;> exact ⟨fun _ h => (by cases h; exact ⟨name, fetched, temporary, rfl, rfl, rfl, g _ h4, g _ h5, rfl⟩), fun _ h => (by cases h)⟩

/-- The text of the version of the data. -/
def t6_version_text : Option String :=
  ((Gen.projdb.with_db (α := α) (fun connection => Gen.outside.optional (α := α) (connection.query_row "SELECT value FROM metadata WHERE key = 'PROJ_DATA.VERSION'" #[] (fun row => row.get_text 0)))).toOption).join

/-- The version of the data is given exactly when the database has the row; its text is kept whole, with the two numbers it starts with, or two zeros when it does not have them. -/
theorem t6_database_data_version :
    Gen.projsync.database_data_version (α := α) = (t6_version_text (α := α)).map fun text =>
      (((Gen.projsync.version_pair (α := α) text).getD (0, 0)).1, ((Gen.projsync.version_pair (α := α) text).getD (0, 0)).2, text) := by
  unfold Gen.projsync.database_data_version t6_version_text
  dsimp only [bind]
  cases ((Gen.projdb.with_db (α := α) (fun connection => Gen.outside.optional (α := α) (connection.query_row "SELECT value FROM metadata WHERE key = 'PROJ_DATA.VERSION'" #[] (fun row => row.get_text 0)))).toOption).join <;> rfl

/-- `run_on` gives the report of the command; a definition has a point motion only when the database opens, the text gives a CRS, and that one has one; the cause of a refused transform is the text of the error it holds. -/
theorem t6_wrappers (context : Option Gen.context.Context) (args : Array String) (definition : String) (c : Gen.proj.ProjCreateError) (e : Gen.proj.ProjError) :
    Gen.projinfo.run_on (α := α) context args = Gen.projinfo.command (α := α) args context ∧
    (Gen.proj_meta.has_point_motion (α := α) definition = true ↔ ∃ db object, Gen.iso19111.factory.DatabaseContext.create (α := α) = .ok db ∧
      Gen.iso19111.json.create_from_user_input definition db = .ok object ∧ Gen.iso19111.coordinate_metadata.has_point_motion object db = .ok true) ∧
    Gen.transform.TransformError.source (α := α) (.ProjCreateError c) = some ((c.fmt (α := α) "").toOption.getD "") ∧
    Gen.transform.TransformError.source (α := α) (.ProjError e) = some ((e.fmt (α := α) "").toOption.getD "") := by
  refine ⟨by unfold Gen.projinfo.run_on; simp, ?_, rfl, rfl⟩
  unfold Gen.proj_meta.has_point_motion
  cases h1 : Gen.iso19111.factory.DatabaseContext.create (α := α) with
  | error e => simp
  | ok db =>
    dsimp only
    cases h2 : Gen.iso19111.json.create_from_user_input definition db with
    | error e => constructor <;> intro h
                 · cases h
                 · obtain ⟨d, o, q1, q2, -⟩ := h; cases q1; rw [h2] at q2; cases q2
    | ok object =>
      show (Gen.iso19111.coordinate_metadata.has_point_motion object db).toOption.getD false = true ↔ _
      constructor
      · intro h
        refine ⟨db, object, rfl, h2, ?_⟩
        revert h
        cases Gen.iso19111.coordinate_metadata.has_point_motion object db with
        | error e => intro h; cases h
        | ok b => intro h; exact congrArg _ h
      · rintro ⟨d, o, q1, q2, q3⟩
        cases q1; rw [h2] at q2; cases q2
        rw [q3]; rfl

/-- What a transformer asks of the database for its pair: any registry, operations whose area meets the one asked, `area` being this one, and ballpark operations as it is set. -/
def t6_request (self : Gen.api.transformer.Transformer α) (db : Gen.iso19111.factory.DatabaseContext α) (area : Option (Gen.iso19111.model.ObjectDomain α)) : Gen.iso19111.factory.CoordinateOperationContext α :=
  { Gen.iso19111.factory.CoordinateOperationContext.create db "" with
    spatial_criterion := .PartialIntersection, area_of_interest := area,
    ballpark := match self.ballpark with | .Allowed => .Allow | .Forbidden => .Forbid }

/-- The operations of a transformer are those the factory answers for the pair and this request, each one described once and in their order: its name, its accuracy, its text for PROJ when it has one, and whether it holds a ballpark step. They are refused when the database does not open, when the area is no area, or when the factory refuses, and for nothing else. -/
theorem t6_operations (self : Gen.api.transformer.Transformer α) :
    self.operations = (match Gen.context.Context.database self.context.legacy with
      | .error e => .error (.NoOperation ((Gen.iso19111.model.FactoryError.fmt (α := α) e "").toOption.getD ""))
      | .ok db => match Rs.transposeO (self.area.map Gen.api.transformer.domain_of) with
        | .error e => .error e
        | .ok area => match Gen.iso19111.factory.CoordinateOperationFactory.create_operations (Gen.iso19111.factory.CoordinateOperationFactory.create (α := α)) self.source.object self.target.object (t6_request self db area) with
          | .error e => .error (.NoOperation ((Gen.iso19111.model.FactoryError.fmt (α := α) e "").toOption.getD ""))
          | .ok found => .ok (found.map fun operation => ⟨some operation.name, operation.accuracy, (operation.export_to_proj_string_with_database db .Single).toOption, operation.has_ballpark_transformation⟩)) := by
  unfold Gen.api.transformer.Transformer.operations
  cases Gen.context.Context.database (α := α) self.context.legacy with
  | error e => rfl
  | ok db =>
    have e : ∀ area use, ((((Gen.iso19111.factory.CoordinateOperationContext.create db "").set_spatial_criterion .PartialIntersection).2.set_area_of_interest area).2.set_ballpark_use use).2 =
        { Gen.iso19111.factory.CoordinateOperationContext.create db "" with spatial_criterion := .PartialIntersection, area_of_interest := area, ballpark := use } := fun _ _ => rfl
    have w : ∀ body : Unit → Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)), Gen.network.with_context self.context.net body = body () := fun _ => rfl
    dsimp only [bind, Except.bind, Except.mapError]
    cases Rs.transposeO (self.area.map (Gen.api.transformer.domain_of (α := α))) with
    | error e => rfl
    | ok area =>
      dsimp only
      rw [w, e]
      unfold t6_request
      cases self.ballpark <;> dsimp only
      · generalize Gen.iso19111.factory.CoordinateOperationFactory.create_operations (α := α) _ self.source.object self.target.object _ = x
        cases x <;> rfl
      · generalize Gen.iso19111.factory.CoordinateOperationFactory.create_operations (α := α) _ self.source.object self.target.object _ = x
        cases x <;> rfl

/-- A completion that answers. -/
def T6Ok (r : Except String String) : Prop := ∃ text, r = .ok text

theorem t6_ok_bind {β : Type} (v : β) (K : β → Except String String) (h : T6Ok (K v)) : T6Ok (Except.ok v >>= K) := h

theorem t6_ok_ite (c : Prop) [Decidable c] (a b : Except String String) (h : c → T6Ok a) (h' : ¬ c → T6Ok b) : T6Ok (if c then a else b) := by
  by_cases q : c
  · rw [ite_eq_left q]; exact h q
  · rw [ite_eq_right q]; exact h' q

theorem t6_ok_loop {β σ : Type} (l : Array β) (init : σ) (f : β → σ → Except String (ForInStep σ)) (K : σ → Except String String) (hf : ∀ a s, ∃ t, f a s = .ok t) (hK : ∀ s, T6Ok (K s)) :
    T6Ok (forIn l init f >>= K) := by
  rw [← Array.forIn_toList]
  generalize l.toList = l
  induction l generalizing init with
  | nil => exact hK _
  | cons a l ih =>
    rw [List.forIn_cons]
    obtain ⟨t, ht⟩ := hf a init
    rw [ht]
    cases t with
    | done s => exact hK _
    | yield s => exact ih s

theorem t6_any_loop {β σ : Type} (l : Array β) (init : σ) (f : β → σ → Except String (ForInStep σ)) (hf : ∀ a s, ∃ t, f a s = .ok t) : ∃ s, forIn l init f = .ok s := by
  rw [← Array.forIn_toList]
  generalize l.toList = l
  induction l generalizing init with
  | nil => exact ⟨_, rfl⟩
  | cons a l ih =>
    rw [List.forIn_cons]
    obtain ⟨t, ht⟩ := hf a init
    rw [ht]
    cases t with
    | done s => exact ⟨_, rfl⟩
    | yield s => exact ih s

theorem t6_loop_then {β σ γ : Type} (l : Array β) (init : σ) (f : β → σ → Except String (ForInStep σ)) (K : σ → Except String γ) (hf : ∀ a s, ∃ t, f a s = .ok t) (hK : ∀ s, ∃ t, K s = .ok t) :
    ∃ t, (forIn l init f >>= K) = .ok t := by
  obtain ⟨s, h⟩ := t6_any_loop l init f hf
  obtain ⟨t, ht⟩ := hK s
  exact ⟨t, by rw [h]; exact ht⟩

/-- The option `option` is the last word, or the one before it. -/
def t6_at (args : Array String) (last option : String) : Bool :=
  decide (last = option) || (decide (Int.ofNat args.size ≥ 2) && decide (Rs.idx args (Int.ofNat args.size - 2) = option))

/-- The completion of a command line is refused exactly when no word is empty and the database does not open, with the text of that error: with an empty word the answer is empty, and with a database every other failure on the way gives fewer words, not a refusal. -/
theorem t6_complete_shell (args : Array String) (context : Option Gen.context.Context) :
    (args.any (fun x => x.isEmpty) = true → Gen.projinfo.complete_shell (α := α) args context = .ok "") ∧
    (¬ args.any (fun x => x.isEmpty) = true → ∀ e, Gen.projinfo.database (α := α) context = .error e → Gen.projinfo.complete_shell (α := α) args context = .error e) ∧
    (∀ db, Gen.projinfo.database (α := α) context = .ok db → ∃ text, Gen.projinfo.complete_shell (α := α) args context = .ok text) := by
  unfold Gen.projinfo.complete_shell
  refine ⟨fun h => by dsimp only; rw [ite_eq_left h]; rfl, fun h e he => by dsimp only; rw [ite_eq_right h, he]; rfl, fun db hdb => ?_⟩
  rw [hdb]
  refine t6_ok_ite _ _ _ (fun _ => ⟨_, rfl⟩) (fun _ => ?_)
  refine t6_ok_bind _ _ ?_
  extract_lets -underBinder +onlyGivenNames db authorities line
  split
  swap
  · exact ⟨_, rfl⟩
  · rename_i last hlast
    extract_lets -underBinder +onlyGivenNames option_is words K
    have hK : ∀ u w, T6Ok (K u w) := by
      intro u w
      refine t6_ok_ite _ _ _ (fun _ => ⟨_, rfl⟩) (fun _ => ?_)
      refine t6_ok_ite _ _ _ (fun _ => ⟨_, rfl⟩) (fun _ => ?_)
      refine t6_ok_ite _ _ _ (fun _ => ⟨_, rfl⟩) (fun _ => ?_)
      refine t6_ok_ite _ _ _ (fun _ => ⟨_, rfl⟩) (fun _ => ?_)
      refine t6_ok_ite _ _ _ (fun _ => ⟨_, rfl⟩) (fun _ => ?_)
      refine t6_ok_ite _ _ _ (fun _ => t6_ok_ite _ _ _ (fun _ => ⟨_, rfl⟩) (fun _ => ⟨_, rfl⟩)) (fun _ => ?_)
      refine t6_ok_ite _ _ _ (fun _ => t6_ok_ite _ _ _ (fun _ => ⟨_, rfl⟩) (fun _ => ⟨_, rfl⟩)) (fun _ => ?_)
      cases Rs.find last (Rs.pChar ':') with
      | some colon =>
        refine t6_ok_loop _ _ _ _ (fun a s => ?_) (fun s => t6_ok_ite _ _ _ (fun _ => ⟨_, rfl⟩) (fun _ => ⟨_, rfl⟩))
        dsimp only
        split
        · split <;> exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
      | none =>
        refine t6_ok_loop _ _ _ _ (fun a s => ?_) (fun s => ?_)
        · refine t6_loop_then _ _ _ _ (fun i s => ?_) (fun s => ?_)
          · dsimp only
            repeat' split
            all_goals exact ⟨_, rfl⟩
          · dsimp only
            split <;> exact ⟨_, rfl⟩
        · obtain ⟨r, w⟩ := s
          cases r with
          | some r => exact ⟨_, rfl⟩
          | none =>
            dsimp only
            split <;> exact ⟨_, rfl⟩
    exact t6_ok_ite _ _ _ (fun _ => hK () _) (fun _ => hK () _)

/-- The options `projinfo` knows, as the completion lists them. -/
def t6_known : Array String := #["-o", "-k", "--summary", "-q", "--area", "--bbox",
    "--spatial-test", "--crs-extent-use", "--grid-check", "--pivot-crs", "--show-superseded", "--hide-ballpark",
    "--accuracy", "--allow-ellipsoidal-height-as-vertical-crs", "--boundcrs-to-wgs84", "--authority", "--main-db-path", "--aux-db-path",
    "--identify", "--3d", "--output-id", "--c-ify", "--single-line", "--searchpaths",
    "--remote-data", "--list-crs", "--dump-db-structure", "-s", "--s_epoch", "-t",
    "--t_epoch"]

/-- The answers that do not read a CRS, first one that fits. -/
def t6_fixed (args : Array String) (last : String) (authorities : Array String) : Option String :=
  if t6_at args last "-k" = true then some "crs operation datum ensemble ellipsoid\n"
  else if t6_at args last "-o" = true then
    some ((if Rs.startsWith last (Rs.pStr "WKT1:") = true then "GDAL ESRI" else if Rs.startsWith last (Rs.pStr "WKT2:") = true then "2019 2015"
      else "all PROJ WKT2:2019 WKT2:2015 WKT1:GDAL WKT1:ESRI PROJJSON SQL") ++ "\n")
  else if t6_at args last "--spatial-test" = true then some "contains intersects\n"
  else if t6_at args last "--crs-extent-use" = true then some "none both intersection smallest\n"
  else if t6_at args last "--grid-check" = true then some "none discard_missing sort known_available\n"
  else if t6_at args last "--pivot-crs" = true then
    if Rs.endsWith last (Rs.pChar ':') = true then some ""
    else some (Rs.join (#["always", "if_no_direct_transformation", "never"] ++ authorities.map fun a => a ++ ":") " " ++ "\n")
  else if Rs.startsWith last (Rs.pChar '-') = true then if t6_known.contains last = true then some "" else some (Rs.join t6_known " " ++ "\n")
  else none

/-- The words that complete a code `authority:code`: the CRS of the authority that are in use and whose code starts so, as code and name, or the code alone when one is left. -/
def t6_codes (infos : Array (Gen.iso19111.factory.CrsInfo α)) (start : String) : Array String :=
  let kept := infos.filter fun info => !info.deprecated && (start.isEmpty || Rs.startsWith info.code (Rs.pStr start))
  if kept.size = 1 then kept.map fun info => info.code else kept.map fun info => info.code ++ " -- " ++ info.name

theorem t6_codes_loop (infos : Array (Gen.iso19111.factory.CrsInfo α)) (start : String) (f : Gen.iso19111.factory.CrsInfo α → Array String × String → Except String (ForInStep (Array String × String)))
    (hf : ∀ info s, f info s = .ok (.yield (if (!info.deprecated && (start.isEmpty || Rs.startsWith info.code (Rs.pStr start))) = true then (s.1.push (info.code ++ " -- " ++ info.name), if s.1.isEmpty = true then info.code else s.2) else s))) :
    ∃ s, forIn infos ((#[] : Array String), "") f = .ok s ∧ (if s.1.size = 1 then #[s.2] else s.1) = t6_codes infos start := by
  have key : ∀ (l done : List (Gen.iso19111.factory.CrsInfo α)) (s : Array String × String), s.1 = (done.map fun info => info.code ++ " -- " ++ info.name).toArray → s.2 = (done.head?.map fun info => info.code).getD "" →
      ∃ r, forIn l s f = .ok r ∧ r.1 = ((done ++ l.filter fun info => !info.deprecated && (start.isEmpty || Rs.startsWith info.code (Rs.pStr start))).map fun info => info.code ++ " -- " ++ info.name).toArray ∧
        r.2 = ((done ++ l.filter fun info => !info.deprecated && (start.isEmpty || Rs.startsWith info.code (Rs.pStr start))).head?.map fun info => info.code).getD "" := by
    intro l
    induction l with
    | nil => intro done s h1 h2; exact ⟨s, rfl, by simpa using h1, by simpa using h2⟩
    | cons a l ih =>
      intro done s h1 h2
      rw [List.forIn_cons, hf, List.filter_cons]
      by_cases c : (!a.deprecated && (start.isEmpty || Rs.startsWith a.code (Rs.pStr start))) = true
      · rw [ite_eq_left c, ite_eq_left c]
        obtain ⟨r, r1, r2, r3⟩ := ih (done ++ [a]) (s.1.push (a.code ++ " -- " ++ a.name), if s.1.isEmpty = true then a.code else s.2) (by simp [h1]) (by
          cases done with
          | nil => simp [h1]
          | cons b d => simp [h1, h2])
        exact ⟨r, r1, by simpa using r2, by simpa using r3⟩
      · rw [ite_eq_right c, ite_eq_right c]
        exact ih done s h1 h2
  obtain ⟨r, r1, r2, r3⟩ := key infos.toList [] (#[], "") rfl rfl
  refine ⟨r, by rw [← Array.forIn_toList]; exact r1, ?_⟩
  unfold t6_codes
  rw [List.nil_append] at r2 r3
  have e : infos.filter (fun info => !info.deprecated && (start.isEmpty || Rs.startsWith info.code (Rs.pStr start))) =
      (infos.toList.filter fun info => !info.deprecated && (start.isEmpty || Rs.startsWith info.code (Rs.pStr start))).toArray :=
    Array.toList_inj.1 (Array.toList_filter ..)
  dsimp only
  rw [e]
  generalize infos.toList.filter (fun info => !info.deprecated && (start.isEmpty || Rs.startsWith info.code (Rs.pStr start))) = k at r2 r3
  rw [r2, r3]
  match k with
  | [] => simp
  | [a] => simp
  | a :: b :: k => simp

theorem t6_codes_then (infos : Array (Gen.iso19111.factory.CrsInfo α)) (start : String) (f : Gen.iso19111.factory.CrsInfo α → Array String × String → Except String (ForInStep (Array String × String)))
    (hf : ∀ info s, f info s = .ok (.yield (if (!info.deprecated && (start.isEmpty || Rs.startsWith info.code (Rs.pStr start))) = true then (s.1.push (info.code ++ " -- " ++ info.name), if s.1.isEmpty = true then info.code else s.2) else s)))
    (K : Array String × String → Except String String) (E : Except String String) (hK : ∀ s, (if s.1.size = 1 then #[s.2] else s.1) = t6_codes infos start → K s = E) :
    (forIn infos ((#[] : Array String), "") f >>= K) = E := by
  obtain ⟨s, h1, h2⟩ := t6_codes_loop infos start f hf
  rw [h1]; exact hK s h2

/-- An answer is the text of `F` when there is one, else the text of `R` at the first colon of the last word. -/
def T6Says (F : Option String) (last : String) (R : ℤ → String) (r : Except String String) : Prop :=
  (∀ text, F = some text → r = .ok text) ∧ ∀ colon, F = none → Rs.find last (Rs.pChar ':') = some colon → r = .ok (R colon)

theorem t6_says_bind {F : Option String} {last : String} {R : ℤ → String} {β : Type} (v : β) (K : β → Except String String) (h : T6Says F last R (K v)) : T6Says F last R (Except.ok v >>= K) := h

/-- With a database and no empty word, the last word decides: an option that takes a word of a known list gives this list, and `--pivot-crs` the authorities too; any other word that starts with a dash gives nothing when it is a known option, all of them otherwise; and a word `authority:code` gives the codes of `t6_codes`, each with its blanks escaped. -/
theorem t6_shell_answers (args : Array String) (context : Option Gen.context.Context) (db : Gen.iso19111.factory.DatabaseContext α) (last : String)
    (h : ¬ args.any (fun x => x.isEmpty) = true) (hdb : Gen.projinfo.database (α := α) context = .ok db) (hl : args.back? = some last) :
    (∀ text, t6_fixed args last (db.authorities.toOption.getD default) = some text → Gen.projinfo.complete_shell (α := α) args context = .ok text) ∧
    (∀ colon, t6_fixed args last (db.authorities.toOption.getD default) = none → Rs.find last (Rs.pChar ':') = some colon →
      Gen.projinfo.complete_shell (α := α) args context = .ok (Rs.join ((t6_codes ((Gen.projinfo.crs_infos db (Rs.sliceStr last 0 colon)).toOption.getD default)
        (Rs.sliceStr last (colon + 1) (Rs.slen last))).map (Gen.projinfo.escape_space (α := α))) " " ++ "\n")) := by
  obtain ⟨F, hF⟩ : ∃ F, F = t6_fixed args last (db.authorities.toOption.getD default) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℤ → String, R = fun colon => Rs.join ((t6_codes ((Gen.projinfo.crs_infos db (Rs.sliceStr last 0 colon)).toOption.getD default)
        (Rs.sliceStr last (colon + 1) (Rs.slen last))).map (Gen.projinfo.escape_space (α := α))) " " ++ "\n" := ⟨_, rfl⟩
  show (∀ text, _ = some text → _ = _) ∧ (∀ colon, _ = none → _ = _ → _ = Except.ok ((fun colon => Rs.join ((t6_codes ((Gen.projinfo.crs_infos db (Rs.sliceStr last 0 colon)).toOption.getD default)
        (Rs.sliceStr last (colon + 1) (Rs.slen last))).map (Gen.projinfo.escape_space (α := α))) " " ++ "\n") colon))
  rw [← hF, ← hR]
  have ite : ∀ (c : Prop) [Decidable c] (a b : Except String String), (c → T6Says F last R a) → (¬ c → T6Says F last R b) → T6Says F last R (if c then a else b) := by
    intro c _ a b h h'
    by_cases q : c
    · rw [ite_eq_left q]; exact h q
    · rw [ite_eq_right q]; exact h' q
  have leaf : ∀ t, F = some t → T6Says F last R (.ok t) := by
    intro t ht
    exact ⟨fun text q => by rw [ht] at q; cases q; rfl, fun c q => by rw [ht] at q; cases q⟩
  show T6Says F last R _
  unfold Gen.projinfo.complete_shell
  refine ite _ _ _ (fun q => absurd q h) (fun _ => ?_)
  rw [hdb]
  show T6Says F last R (_ : Except String String)
  refine t6_says_bind _ _ ?_
  extract_lets -underBinder +onlyGivenNames db' authorities line
  split
  swap
  · next q => exact absurd hl (q last)
  · rename_i last' hlast
    rw [hl] at hlast
    cases hlast
    extract_lets -underBinder +onlyGivenNames option_is words K
    have hK : ∀ u w, T6Says F last R (K u w) := by
      intro u w
      unfold t6_fixed at hF
      refine ite _ _ _ (fun c => leaf _ (by rw [hF, ite_eq_left (show t6_at args last "-k" = true from c)])) (fun c => ?_)
      rw [ite_eq_right (show ¬ t6_at args last "-k" = true from c)] at hF
      refine ite _ _ _ (fun c => leaf _ (by rw [hF, ite_eq_left (show t6_at args last "-o" = true from c)])) (fun c => ?_)
      rw [ite_eq_right (show ¬ t6_at args last "-o" = true from c)] at hF
      refine ite _ _ _ (fun c => leaf _ (by rw [hF, ite_eq_left (show t6_at args last "--spatial-test" = true from c)])) (fun c => ?_)
      rw [ite_eq_right (show ¬ t6_at args last "--spatial-test" = true from c)] at hF
      refine ite _ _ _ (fun c => leaf _ (by rw [hF, ite_eq_left (show t6_at args last "--crs-extent-use" = true from c)])) (fun c => ?_)
      rw [ite_eq_right (show ¬ t6_at args last "--crs-extent-use" = true from c)] at hF
      refine ite _ _ _ (fun c => leaf _ (by rw [hF, ite_eq_left (show t6_at args last "--grid-check" = true from c)])) (fun c => ?_)
      rw [ite_eq_right (show ¬ t6_at args last "--grid-check" = true from c)] at hF
      refine ite _ _ _ (fun c => ?_) (fun c => ?_)
      · rw [ite_eq_left (show t6_at args last "--pivot-crs" = true from c)] at hF
        exact ite _ _ _ (fun d => leaf _ (by rw [hF, ite_eq_left d])) (fun d => leaf _ (by rw [hF, ite_eq_right d]))
      rw [ite_eq_right (show ¬ t6_at args last "--pivot-crs" = true from c)] at hF
      refine ite _ _ _ (fun c => ?_) (fun c => ?_)
      · rw [ite_eq_left c] at hF
        refine ite _ _ _ (fun d => leaf _ (by rw [hF, ite_eq_left (show t6_known.contains last = true from d)])) (fun d => leaf _ ?_)
        rw [hF, ite_eq_right (show ¬ t6_known.contains last = true from d)]
        show some (Rs.join t6_known " " ++ "\n") = some (Rs.join (t6_known.map fun option => option) " " ++ "\n")
        rw [Array.map_id']
      rw [ite_eq_right c] at hF
      cases hc : Rs.find last (Rs.pChar ':') with
      | none => exact ⟨fun text q => (by rw [hF] at q; cases q), fun c _ q => (by rw [hc] at q; cases q)⟩
      | some colon =>
        refine ⟨fun text q => (by rw [hF] at q; cases q), fun c _ q => ?_⟩
        rw [hc] at q
        cases q
        rw [hR]
        refine t6_codes_then _ (Rs.sliceStr last (colon + 1) (Rs.slen last)) _ (fun info s => ?_) _ _ (fun s hs => ?_)
        · have b : (!info.deprecated && ((Rs.sliceStr last (colon + 1) (Rs.slen last)).isEmpty || Rs.startsWith info.code (Rs.pStr (Rs.sliceStr last (colon + 1) (Rs.slen last))))) = true ↔
              ¬ info.deprecated = true ∧ ((Rs.sliceStr last (colon + 1) (Rs.slen last)).isEmpty = true ∨ Rs.startsWith info.code (Rs.pStr (Rs.sliceStr last (colon + 1) (Rs.slen last))) = true) := by simp
          by_cases d : ¬ info.deprecated = true ∧ ((Rs.sliceStr last (colon + 1) (Rs.slen last)).isEmpty = true ∨ Rs.startsWith info.code (Rs.pStr (Rs.sliceStr last (colon + 1) (Rs.slen last))) = true)
          · rw [ite_eq_left (b.2 d)]
            dsimp only
            rw [ite_eq_left d]
            split <;> rfl
          · rw [ite_eq_right (fun q => d (b.1 q))]
            dsimp only
            rw [ite_eq_right d]; rfl
        · dsimp only
          rw [← hs]
          by_cases d : s.1.size = 1
          · rw [ite_eq_left d, ite_eq_left (by simp [d])]; rfl
          · rw [ite_eq_right d, ite_eq_right (by simp; omega)]; rfl
    exact ite _ _ _ (fun _ => hK () _) (fun _ => hK () _)

end ProjModel.T6Commands
