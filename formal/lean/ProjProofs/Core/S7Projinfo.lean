import ProjProofs.Iso.M2Quote
import ProjModel.Gen.projinfo

/-! # `projinfo`: the messages, the warnings, what is asked of the environment, the two doors -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace ProjModel.S7Projinfo

open Gen.projinfo Gen.iso19111 Gen.iso19111.insert.M2

variable {α : Type} [Num α]

/-! ## Texts -/

theorem s7_sub_inj (l m : List Char) (h : sub ' ' ['\\', ' '] l = sub ' ' ['\\', ' '] m) : l = m := by
  have last : ∀ (a : List Char) (x : Char), ∃ t, sub ' ' ['\\', ' '] (a ++ [x]) = t ++ [x] := by
    intro a x
    rw [sub_append]
    by_cases e : x = ' '
    · subst e; exact ⟨sub ' ' ['\\', ' '] a ++ ['\\'], by simp [sub]⟩
    · exact ⟨sub ' ' ['\\', ' '] a, by simp [sub, e]⟩
  induction l using List.reverseRecOn generalizing m with
  | nil =>
    induction m using List.reverseRecOn with
    | nil => rfl
    | append_singleton b y _ => obtain ⟨t, ht⟩ := last b y; rw [ht] at h; simp [sub] at h
  | append_singleton a x ih =>
    induction m using List.reverseRecOn with
    | nil => obtain ⟨t, ht⟩ := last a x; rw [ht] at h; simp [sub] at h
    | append_singleton b y _ =>
      obtain ⟨t, ht⟩ := last a x
      obtain ⟨u, hu⟩ := last b y
      have hxy : x = y := by
        rw [ht, hu] at h
        exact (List.append_inj' h rfl).2 |> List.singleton_inj.1
      subst hxy
      rw [sub_append, sub_append] at h
      rw [ih b (List.append_cancel_right h)]

/-- A name proposed to the shell has a backslash before each of its spaces and is otherwise as it was, so two names never become the same word. -/
theorem s7_escape_space (s t : String) :
    (escape_space (α := α) s).toList = s.toList.flatMap (fun c => if c = ' ' then ['\\', ' '] else [c]) ∧
      (escape_space (α := α) s = escape_space (α := α) t ↔ s = t) := by
  have h : ∀ s, (escape_space (α := α) s).toList = sub ' ' ['\\', ' '] s.toList := fun s => replace_char s ' ' "\\ "
  refine ⟨h s, fun e => ?_, fun e => by rw [e]⟩
  exact String.toList_inj.1 (s7_sub_inj _ _ (by rw [← h, ← h, e]))

theorem s7_locate_any (cs : Array Char) (l : List Char) : ∀ k, (Rs.locate (Rs.pAny cs) l k).isSome = true ↔ ∃ c ∈ l, c ∈ cs := by
  induction l with
  | nil => intro k; simp [Rs.locate, Rs.pAny, Rs.pFn]
  | cons x l ih =>
    intro k
    rw [Rs.locate]
    by_cases hx : x ∈ cs
    · simp [Rs.pAny, Rs.pFn, hx]
    · have : Rs.pAny cs (x :: l) = none := by simp [Rs.pAny, Rs.pFn, hx]
      rw [this]
      dsimp only
      rw [ih (k + 1)]
      simp [hx]

/-- A text is looked for among the names exactly when it holds no colon, brace nor equals sign, does not begin with a plus sign, and does not open like WKT, the space before it apart. -/
theorem s7_name_like (text : String) :
    name_like (α := α) text = true ↔ (∀ c ∈ text.toList, c ≠ ':' ∧ c ≠ '{' ∧ c ≠ '=') ∧
      json.opens_as_wkt (α := α) (Rs.trimStart text) = false ∧ (Rs.trimStart text).toList.head? ≠ some '+' := by
  have h1 : Rs.contains text (Rs.pAny #[':', '{', '=']) = false ↔ ∀ c ∈ text.toList, c ≠ ':' ∧ c ≠ '{' ∧ c ≠ '=' := by
    rw [← Bool.not_eq_true]
    unfold Rs.contains
    rw [s7_locate_any]
    simp
  have h2 : Rs.startsWith (Rs.trimStart text) (Rs.pChar '+') = false ↔ (Rs.trimStart text).toList.head? ≠ some '+' := by
    unfold Rs.startsWith
    cases (Rs.trimStart text).toList with
    | nil => simp [Rs.pChar, Rs.pFn]
    | cons c l => by_cases h : c = '+' <;> simp [Rs.pChar, Rs.pFn, h]
  unfold name_like
  simp only [Bool.and_eq_true, Bool.not_eq_true', h1, h2, and_assoc]

/-- What is said of an input that cannot be read. A code the database does not have is told by its kind alone, in lower case, neither the authority nor the code; any other error by its
own message. The input is quoted, after what it is for. A CRS is refused with this line exactly when the reading of the text is refused, and never otherwise. -/
theorem s7_unreadable (db : factory.DatabaseContext α) (text label why object authority code : String) (line : String) :
    unreadable (α := α) label text why = label ++ ": parsing of '" ++ text ++ "' failed: " ++ why ∧
      reason (α := α) (.NotFound object authority code) = Rs.lower object ++ " not found" ∧
      (∀ e : model.FactoryError, (∀ o a c, e ≠ .NotFound o a c) → e.fmt (α := α) "" = .ok (reason (α := α) e)) ∧
      (create_crs (α := α) db text = .error line ↔
        ∃ e, json.create_from_user_input (α := α) text db = .error e ∧ line = unreadable (α := α) (INPUT (α := α)) text (reason (α := α) e)) := by
  refine ⟨rfl, rfl, fun e h => ?_, ?_⟩
  · cases e with
    | NotFound o a c => exact absurd rfl (h o a c)
    | _ => rfl
  · unfold create_crs
    cases json.create_from_user_input (α := α) text db with
    | ok crs => exact ⟨fun h => (nomatch h), fun ⟨_, h, _⟩ => (nomatch h)⟩
    | error e =>
      constructor
      · intro h; injection h with h; exact ⟨e, rfl, h.symm⟩
      · rintro ⟨e', h, rfl⟩; cases h; rfl

/-- A side of a pair that is no CRS is told by its label, then one sentence: two sides never have the same message. -/
theorem s7_not_a_crs (label other : String) :
    not_a_crs (α := α) label = label ++ " string is not a CRS or a CoordinateMetadata" ∧ (not_a_crs (α := α) label = not_a_crs (α := α) other ↔ label = other) := by
  refine ⟨rfl, fun h => ?_, fun h => by rw [h]⟩
  have := congrArg String.toList h
  unfold not_a_crs at this
  simp only [String.toList_append, List.append_cancel_right_eq] at this
  exact String.toList_inj.1 this

/-! ## Warnings -/

/-- A warning goes after those already there, as its bytes: none is lost, moved or changed, and a text is kept as the line of its bytes is. -/
theorem s7_warnings (w : Warnings) (line : String) (bytes : Array Int) (lines : List String) :
    (w.push (α := α) line).f0 = w.f0 ++ #[Rs.bytes line] ∧ (w.push_bytes (α := α) bytes).f0 = w.f0 ++ #[bytes] ∧
      w.push (α := α) line = w.push_bytes (α := α) (Rs.bytes line) ∧
      (lines.foldl (fun w l => w.push (α := α) l) w).f0 = w.f0 ++ (lines.map Rs.bytes).toArray := by
  have one : ∀ (w : Warnings) l, (w.push (α := α) l).f0 = w.f0 ++ #[Rs.bytes l] := fun w l => Array.push_eq_append
  refine ⟨one w line, Array.push_eq_append, rfl, ?_⟩
  induction lines generalizing w with
  | nil => simp
  | cons l ls ih => rw [List.foldl_cons, ih, one]; simp

/-! ## Objects -/

/-- Only a geographic CRS has a number of geographic axes, the one of its coordinate system, and only a conversion is a conversion. -/
theorem s7_kinds_of_object (object : factory.AuthorityObject α) :
    (∀ n, geographic_axes (α := α) object = some n ↔ ∃ crs, object = .Crs (.Geographic crs) ∧ n = (crs.coordinate_system' (α := α)).axes'.size) ∧
      (is_conversion (α := α) object = true ↔ ∃ c, object = .Operation (.Conversion c)) := by
  constructor
  · intro n
    unfold geographic_axes
    split
    · next crs => exact ⟨fun h => ⟨crs, rfl, by cases h; rfl⟩, fun ⟨c, h, k⟩ => by cases h; rw [k]; rfl⟩
    · next h => exact ⟨fun k => (nomatch k), fun ⟨c, k, _⟩ => absurd k (h c)⟩
  · unfold is_conversion
    split
    · next c => exact ⟨fun _ => ⟨c, rfl⟩, fun _ => rfl⟩
    · next h => exact ⟨fun k => (nomatch k), fun ⟨c, k⟩ => absurd k (h c)⟩

/-- Of several objects of one name settled by their dimension, a geographic CRS with two axes is the answer whenever there is one, else one with three axes whenever there is one. -/
theorem s7_settle_dimension (found : Array (factory.AuthorityObject α)) (text : String) (hn : 1 < found.size) :
    ((∃ o ∈ found, geographic_axes (α := α) o = some 2) →
      ∃ o ∈ found, settle (α := α) found text .Dimension = .ok (some o) ∧ geographic_axes (α := α) o = some 2) ∧
    ((∀ o ∈ found, geographic_axes (α := α) o ≠ some 2) → (∃ o ∈ found, geographic_axes (α := α) o = some 3) →
      ∃ o ∈ found, settle (α := α) found text .Dimension = .ok (some o) ∧ geographic_axes (α := α) o = some 3) := by
  have small : ¬ ((Int.ofNat found.size) ≤ (1 : Int)) := by simp; omega
  have hit : ∀ n : Int, (∃ o ∈ found, geographic_axes (α := α) o = some n) →
      ∃ o ∈ found, found.find? (fun o => decide (geographic_axes (α := α) o = some n)) = some o ∧ geographic_axes (α := α) o = some n := by
    rintro n ⟨o, ho, h⟩
    cases e : found.find? (fun o => decide (geographic_axes (α := α) o = some n)) with
    | none => exact absurd h (by simpa using Array.find?_eq_none.1 e o ho)
    | some x => exact ⟨x, Array.mem_of_find?_eq_some e, rfl, by simpa using Array.find?_some e⟩
  constructor
  · intro h
    obtain ⟨o, ho, e, h⟩ := hit 2 h
    refine ⟨o, ho, ?_, h⟩
    unfold settle
    rw [ite_eq_right small]
    simp only [Array.forIn_toList.symm, List.forIn_cons, e]
    rfl
  · intro h2 h
    obtain ⟨o, ho, e, h⟩ := hit 3 h
    have e2 : found.find? (fun o => decide (geographic_axes (α := α) o = some 2)) = none :=
      Array.find?_eq_none.2 fun x hx => by simpa using h2 x hx
    refine ⟨o, ho, ?_, h⟩
    unfold settle
    rw [ite_eq_right small]
    simp only [Array.forIn_toList.symm, List.forIn_cons, e, e2]
    rfl

/-! ## Settings -/

/-- JSON is written on one line exactly with `--single-line`, with the schema and the indentation of the crate either way. -/
theorem s7_json_format (options : Options α) :
    ((json_format (α := α) options).lines = .Single ↔ options.single_line = true) ∧
      json_format (α := α) options = { json.JsonFormat.default' (α := α) with lines := (json_format (α := α) options).lines } := by
  unfold json_format json.JsonFormat.with_lines
  cases options.single_line <;> exact ⟨by simp, rfl⟩

/-- The grids of the candidates are checked unless `PROJINFO_NO_GRID_CHECK` is set, be it to nothing: then no policy applies, else the one given, or that of the default. -/
theorem s7_grid_check (options : Options α) :
    (checks_grids (α := α) = true ↔ Gen.outside.var_os (α := α) "PROJINFO_NO_GRID_CHECK" = none) ∧
      (summary_grid_check (α := α) options = none ↔ (Gen.outside.var_os (α := α) "PROJINFO_NO_GRID_CHECK").isSome = true) ∧
      ∀ policy, summary_grid_check (α := α) options = some policy ↔
        Gen.outside.var_os (α := α) "PROJINFO_NO_GRID_CHECK" = none ∧ policy = options.grid_check.getD default := by
  unfold summary_grid_check checks_grids
  cases Gen.outside.var_os (α := α) "PROJINFO_NO_GRID_CHECK" <;> simp [eq_comm]

/-- The database of a run is that of its context, or the default one without a context; when it cannot be opened the run says the message of that error. -/
theorem s7_database (context : Option Gen.context.Context) :
    let opened := match context with | some c => c.database (α := α) | none => factory.DatabaseContext.create (α := α)
    (∀ db, Gen.projinfo.database (α := α) context = .ok db ↔ opened = .ok db) ∧
      ∀ message, Gen.projinfo.database (α := α) context = .error message ↔ ∃ e, opened = .error e ∧ e.fmt (α := α) "" = .ok message := by
  intro opened
  have shown : ∀ e : model.FactoryError, e.fmt (α := α) "" = .ok ((e.fmt (α := α) "").toOption.getD "") := by intro e; cases e <;> rfl
  have d : Gen.projinfo.database (α := α) context = Except.mapError (fun e : model.FactoryError => (e.fmt (α := α) "").toOption.getD "") opened := rfl
  rw [d]
  cases opened with
  | ok db => exact ⟨fun _ => ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩, fun _ => ⟨fun h => (nomatch h), fun ⟨_, h, _⟩ => (nomatch h)⟩⟩
  | error e =>
    refine ⟨fun _ => ⟨fun h => (nomatch h), fun h => (nomatch h)⟩, fun m => ⟨fun h => ?_, ?_⟩⟩
    · injection h with h; exact ⟨e, rfl, h ▸ shown e⟩
    · rintro ⟨e', h, k⟩
      cases h
      rw [shown e] at k
      injection k with k
      exact congrArg _ k

/-- `--remote-data` answers with the address of the server exactly when the network is on, and otherwise with the reason why it is off; nothing else is ever written. -/
theorem s7_remote_data (answer : String) (h : remote_data (α := α) = .ok answer) :
    ∃ proj, Gen.proj.Proj.new (α := α) "+proj=longlat" = .ok proj ∧
      ((proj.network_enabled (α := α) = true ∧ ∃ endpoint, proj.get_url_endpoint (α := α) = .ok endpoint ∧ answer = "Status: enabled\nURL: " ++ endpoint) ∨
        (proj.network_enabled (α := α) = false ∧ answer = "Status: disabled\nReason: not enabled in proj.ini or PROJ_NETWORK=ON not specified")) := by
  unfold remote_data at h
  cases hp : Gen.proj.Proj.new (α := α) "+proj=longlat" with
  | error e => rw [hp] at h; exact nomatch h
  | ok proj =>
    rw [hp] at h
    refine ⟨proj, rfl, ?_⟩
    simp only [Except.mapError, Bind.bind, Except.bind] at h
    cases hn : proj.network_enabled (α := α) with
    | false => rw [hn] at h; injection h with h; exact .inr ⟨rfl, h.symm⟩
    | true =>
      rw [hn] at h
      cases he : proj.get_url_endpoint (α := α) with
      | error e => rw [he] at h; exact nomatch h
      | ok endpoint => rw [he] at h; injection h with h; exact .inl ⟨rfl, endpoint, rfl, h.symm⟩

/-! ## The run -/

/-- The help is the usage text alone, without a warning, whatever else is asked for; a command line that is refused is answered with the reason, then the same text, and writes nothing. -/
theorem s7_usage (args : Array String) (options : Options α) (warnings : Warnings) (context : Option Gen.context.Context)
    (hc : ¬ ((Int.ofNat args.size) ≥ (2 : Int) ∧ Rs.idx args (0 : Int) = "completion")) :
    (Options.parse (α := α) args = .ok options → options.help = true → execute (α := α) args warnings context = .ok (usage (α := α), warnings)) ∧
      ∀ why, Options.parse (α := α) args = .error why →
        (command (α := α) args context).errors = #[why, usage (α := α)] ∧ (command (α := α) args context).output = "" := by
  constructor
  · intro h hh
    unfold execute
    rw [ite_eq_right hc, h]
    change (if options.help = true then _ else _) = _
    rw [ite_eq_left hh]
    rfl
  · intro why h
    have e : ∀ w, execute (α := α) args w context = .error (.Usage why, w) := by
      intro w
      unfold execute
      rw [ite_eq_right hc, h]
      rfl
    unfold command
    dsimp only
    rw [e]
    exact ⟨rfl, rfl⟩

/-- The two doors of the program are one run, without a context and with one; a run with a callback has the status of the run without, whatever the callback. -/
theorem s7_run (args : Array String) (context : Gen.context.Context) (callback : Option (LogLevel → String → Unit)) :
    run (α := α) args = run_on (α := α) none args ∧ run_with_context (α := α) context args = run_on (α := α) (some context) args ∧
      run_with_callback (α := α) none args callback = (run (α := α) args).status ∧
      run_with_callback (α := α) (some context) args callback = (run_with_context (α := α) context args).status := by
  have key : ∀ c, run_with_callback (α := α) c args callback = (run_on (α := α) c args).status := by
    intro c
    unfold run_with_callback
    cases callback with
    | none => rfl
    | some f =>
      simp only [Id.run]
      split <;> rfl
  exact ⟨rfl, rfl, key none, key (some context)⟩

end ProjModel.S7Projinfo
