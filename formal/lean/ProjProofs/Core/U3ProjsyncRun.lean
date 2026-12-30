import ProjProofs.LemmasC
import ProjModel.Gen.bin.projsync

/-! # `projsync`: the selection, the downloads, the command -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.auxLemma false

namespace ProjModel.U3ProjsyncRun

open LotC

variable {α : Type} [Num α]

/-! ## The streams -/

/-- What a stream holds after `more` is written: a closed stream takes nothing. -/
def u3_add (stream : Gen.outside.Sink) (more : Array Int) : Gen.outside.Sink := if stream.open' = true then { stream with bytes := stream.bytes ++ more } else stream

theorem u3_sync_add_add (s : Gen.outside.Sink) (a b : Array Int) : u3_add (u3_add s a) b = u3_add s (a ++ b) := by
  unfold u3_add
  by_cases h : s.open' = true
  · simp [h, Array.append_assoc]
  · simp [h]

theorem u3_sync_add_nil (s : Gen.outside.Sink) : u3_add s #[] = s := by
  unfold u3_add; split_ifs <;> simp

theorem u3_sync_print (s : Gen.outside.Sink) (t : String) : Gen.outside.Sink.print (α := α) s t = u3_add s (Rs.bytes t) := by
  unfold Gen.outside.Sink.print u3_add
  by_cases h : s.open' = true <;> simp [h, id_pure, id_run]

theorem u3_sync_write (s : Gen.outside.Sink) (b : Array Int) : (match Gen.outside.Sink.write_all (α := α) s b with
    | .ok t => t
    | .error _ => s) = u3_add s b := by
  unfold Gen.outside.Sink.write_all u3_add
  by_cases h : s.open' = true
  · simp [h]; rfl
  · simp [h]; rfl

theorem u3_sync_step {β : Type} (s : Gen.outside.Sink) (b : Array Int) (k : Gen.outside.Sink → β) : (match Gen.outside.Sink.write_all (α := α) s b with
    | .ok t => k t
    | .error _ => k s) = k (u3_add s b) := by
  rw [← u3_sync_write (α := α)]
  cases Gen.outside.Sink.write_all (α := α) s b <;> rfl

/-- One line more on a stream. -/
def u3_line (stream : Gen.outside.Sink) (text : String) : Gen.outside.Sink := u3_add stream (Rs.bytes (text ++ "\n"))

/-- `say` and `warn` write the text and an end of line; a closed stream is no error. -/
theorem u3_say (text : String) (stream : Gen.outside.Sink) :
    Gen.bin.projsync.say (α := α) text stream = u3_line stream text ∧ Gen.bin.projsync.warn (α := α) text stream = u3_line stream text :=
  ⟨u3_sync_step (α := α) stream _ fun t => t, u3_sync_step (α := α) stream _ fun t => t⟩

/-! ## The run -/

/-- The server, without the slash at its end: the one of the options, else the one of the settings. -/
def u3_server (options : Gen.bin.projsync.Options α) : String :=
  Gen.bin.projsync.trim_trailing_slash (α := α) (options.endpoint.getD ((Gen.proj.ProjBuilder.get_url_endpoint (α := α) (Gen.proj.ProjBuilder.new (α := α))).toOption.getD ""))

/-- The folder: the one of the options without the slash at its end, else the one of the user. -/
def u3_folder (options : Gen.bin.projsync.Options α) : String := match options.target_dir with
  | some folder => Gen.bin.projsync.trim_trailing_slash (α := α) folder
  | none => Gen.proj.ProjBuilder.user_writable_directory (α := α) (Gen.proj.ProjBuilder.new (α := α))

/-- What is printed for one file of the index; `target` is the version of the data of the database. -/
def u3_note (options : Gen.bin.projsync.Options α) (target : String) : Gen.projsync.Decision α → List String
  | .TooRecent entry version => if options.verbose = true then ["Skipping " ++ entry.name ++ " as it is only useful starting with PROJ-data " ++ version ++ " and we are targeting " ++ target] else []
  | .Removed entry version => if options.verbose = true then ["Skipping " ++ entry.name ++ " as it is no longer useful starting with PROJ-data " ++ version ++ " and we are targeting " ++ target] else []
  | .Matched entry =>
    if options.list_files = true then [entry.name ++ "," ++ entry.area_of_use.getD "" ++ "," ++ entry.source_id.getD "" ++ "," ++ toString entry.file_size]
    else if Gen.projsync.is_download_needed (α := α) (u3_folder options) (u3_server options ++ "/" ++ entry.name) = true then []
    else if options.chatter = .Normal then [u3_server options ++ "/" ++ entry.name ++ " already downloaded."] else []

/-- The files to download, address and size: those that match and are not there yet; none when the files are only listed. -/
def u3_wanted (options : Gen.bin.projsync.Options α) : Gen.projsync.Decision α → List (String × Int)
  | .Matched entry =>
    if options.list_files = true then []
    else if Gen.projsync.is_download_needed (α := α) (u3_folder options) (u3_server options ++ "/" ++ entry.name) = true then [(u3_server options ++ "/" ++ entry.name, entry.file_size)] else []
  | _ => []

/-- The line of the total size. -/
def u3_total (options : Gen.bin.projsync.Options α) (files : List (String × Int)) : List String :=
  let total := (files.map (·.2)).sum
  if options.chatter = .Normal ∧ options.list_files = false ∧ 0 < total then
    [if 1048576 < total then "Total size to download: " ++ toString (total / 1048576) ++ " MB" else "Total to download: " ++ toString total ++ " bytes"]
  else []

/-- The downloads, one after the other, up to the first that fails: the address of that one, and the lines printed; `done` files came before, out of `count`. With `--dry-run` nothing is downloaded and nothing fails. -/
def u3_fetch (options : Gen.bin.projsync.Options α) (count : ℕ) : ℕ → List (String × Int) → Option String × List String
  | _, [] => (none, [])
  | before, (url, _) :: files =>
    let line := if options.chatter = .Normal then [(if options.dry_run = true then "Would download" else "Downloading") ++ " " ++ url ++ "... (" ++ toString (before + 1) ++ " / " ++ toString count ++ ")"] else []
    if options.dry_run = false ∧ (Gen.projsync.download (α := α) (u3_folder options) url).toOption.isNone = true then (some url, line)
    else ((u3_fetch options count (before + 1) files).1, line ++ (u3_fetch options count (before + 1) files).2)

/-- The code at the end: 1 when the source, the area or the file that is asked for is in no entry, with the known values. -/
def u3_end (query : Gen.projsync.Query α) (selection : Gen.projsync.Selection α) (err : Gen.outside.Sink) : Int × Gen.outside.Sink :=
  if query.source_id ≠ "" ∧ selection.found_source_id = false then Gen.bin.projsync.unknown_value (α := α) "--source-id" query.source_id selection.source_ids err
  else if query.area_of_use ≠ "" ∧ selection.found_area_of_use = false then Gen.bin.projsync.unknown_value (α := α) "--area-of-use" query.area_of_use selection.areas_of_use err
  else if query.file ≠ "" ∧ selection.found_file = false then Gen.bin.projsync.unknown_value (α := α) "--file" query.file selection.files err
  else (0, err)

/-- What is done with an index that is read. -/
def u3_serve (options : Gen.bin.projsync.Options α) (index : Gen.projsync.Index α) (out err : Gen.outside.Sink) : Int × Gen.outside.Sink × Gen.outside.Sink :=
  let known := Gen.projsync.database_data_version (α := α)
  let selection := Gen.projsync.select (α := α) index options.query (known.map fun v => (v.1, v.2.1))
  let notes := selection.decisions.toList.flatMap (u3_note options ((known.map fun v => v.2.2).getD ""))
  let files := selection.decisions.toList.flatMap (u3_wanted options)
  let fetched := u3_fetch options files.length 0 files
  let out := (notes ++ u3_total options files ++ fetched.2).foldl u3_line out
  match fetched.1 with
  | some url => (1, out, u3_line err ("Cannot download " ++ url))
  | none => ((u3_end options.query selection err).1, out, (u3_end options.query selection err).2)

/-- The file of the index: the one of the options, else the one that is downloaded into the folder. -/
def u3_index (options : Gen.bin.projsync.Options α) : Option String := match options.local_index with
  | some path => some path
  | none => if (Gen.projsync.download (α := α) (u3_folder options) (u3_server options ++ "/files.geojson")).toOption.isNone = true then none else some (Rs.pathJoin (u3_folder options) "files.geojson")

/-- From the text of the index on: it is read, its lines are printed, its files are downloaded. -/
def u3_text (options : Gen.bin.projsync.Options α) (text : String) (out err : Gen.outside.Sink) : Int × Gen.outside.Sink × Gen.outside.Sink :=
  match Gen.projsync.Index.parse (α := α) text with
  | .error error => (1, out, u3_line err ("Error: " ++ (Gen.projsync.IndexError.fmt (α := α) error "").toOption.getD ""))
  | .ok index => u3_serve options index out err

/-- From the path of the index on; when the files are only listed, the names of the columns come first. -/
def u3_open (options : Gen.bin.projsync.Options α) (path : String) (out err : Gen.outside.Sink) : Int × Gen.outside.Sink × Gen.outside.Sink :=
  match Gen.outside.read_to_string (α := α) path with
  | .error _ => (1, out, u3_line err ("Cannot open " ++ path))
  | .ok text => u3_text options text (if options.list_files = true then u3_line out "filename,area_of_use,source_id,file_size" else out) err

theorem u3_sync_sum (files : List (String × Int)) : Rs.sumI (files.toArray.map (fun x => x.2)) = (files.map (·.2)).sum := by
  unfold Rs.sumI
  rw [← Array.foldl_toList, Array.toList_map, List.sum_eq_foldl]

theorem u3_sync_id {σ τ : Type} {x : Id σ} {k : σ → Id τ} {v : σ} {r : τ} (h : Id.run x = v) (hk : Id.run (k v) = r) : Id.run (x >>= k) = r := by subst h; exact hk

theorem u3_sync_decide (note : Gen.projsync.Decision α → List String) (wanted : Gen.projsync.Decision α → List (String × Int)) (l : List (Gen.projsync.Decision α))
    (f : Gen.projsync.Decision α → Gen.outside.Sink × Array (String × Int) → Id (ForInStep (Gen.outside.Sink × Array (String × Int))))
    (hf : ∀ d o w, f d (o, w) = pure (.yield ((note d).foldl u3_line o, w ++ (wanted d).toArray))) (o : Gen.outside.Sink) (w : Array (String × Int)) :
    Id.run (forIn l (o, w) f) = ((l.flatMap note).foldl u3_line o, w ++ (l.flatMap wanted).toArray) := by
  induction l generalizing o w with
  | nil => simp [id_run, id_pure]
  | cons d l ih =>
    rw [List.forIn_cons, hf, List.flatMap_cons, List.flatMap_cons, List.foldl_append]
    refine (ih _ _).trans ?_
    simp [Array.append_assoc]

theorem u3_sync_fetch (options : Gen.bin.projsync.Options α) (count : ℕ) (err : Gen.outside.Sink) (l : List (String × Int)) (n : ℕ)
    (f : Int × String × Int → Option (Int × Gen.outside.Sink × Gen.outside.Sink) × Gen.outside.Sink × Gen.outside.Sink → Id (ForInStep (Option (Int × Gen.outside.Sink × Gen.outside.Sink) × Gen.outside.Sink × Gen.outside.Sink)))
    (hf : ∀ (k : ℕ) url size o, f ((k : Int), url, size) (none, o, err) =
      let o := (if options.chatter = .Normal then [(if options.dry_run = true then "Would download" else "Downloading") ++ " " ++ url ++ "... (" ++ toString (k + 1) ++ " / " ++ toString count ++ ")"] else []).foldl u3_line o
      if options.dry_run = false ∧ (Gen.projsync.download (α := α) (u3_folder options) url).toOption.isNone = true then pure (.done (some (1, o, u3_line err ("Cannot download " ++ url)), o, u3_line err ("Cannot download " ++ url)))
      else pure (.yield (none, o, err))) (o : Gen.outside.Sink) :
    Id.run (forIn (l.mapIdx fun k x => (((n + k : ℕ) : Int), x)) (none, o, err) f) =
      let o := (u3_fetch options count n l).2.foldl u3_line o
      match (u3_fetch options count n l).1 with
      | some url => (some (1, o, u3_line err ("Cannot download " ++ url)), o, u3_line err ("Cannot download " ++ url))
      | none => (none, o, err) := by
  induction l generalizing n o with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨url, size⟩ := x
    rw [List.mapIdx_cons, List.forIn_cons]
    dsimp only
    rw [Nat.add_zero, hf]
    unfold u3_fetch
    dsimp only
    by_cases c : options.dry_run = false ∧ (Gen.projsync.download (α := α) (u3_folder options) url).toOption.isNone = true
    · rw [ite_eq_left c, ite_eq_left c]; rfl
    · rw [ite_eq_right c, ite_eq_right c, List.foldl_append]
      have e : (fun (i : ℕ) (x : String × Int) => (((n + (i + 1) : ℕ) : Int), x)) = fun i x => (((n + 1 + i : ℕ) : Int), x) := by funext i x; rw [Nat.add_right_comm, Nat.add_assoc]
      rw [e]
      exact ih (n + 1) _

/-- The whole run. Every refusal has the code 1 and one line on the error stream. The network, the files on the disk and the version of the data of the database are what the outside says. -/
theorem u3_run (options : Gen.bin.projsync.Options α) (out err : Gen.outside.Sink) :
    Gen.bin.projsync.run (α := α) options out err =
      let first := if options.chatter = .Normal ∧ options.list_files = false then u3_line out ("Downloading from " ++ u3_server options ++ " into " ++ u3_folder options) else out
      match u3_index options with
      | none => (1, first, u3_line err "Cannot download files.geojson")
      | some path => u3_open options path first err := by
  unfold Gen.bin.projsync.run
  extract_lets o0 e0 builder endpoint folder path0 index0 files0 verb query url0 t7 e7 path1 jp1 t2 o2 first
  have hs : endpoint = u3_server options := rfl
  have hd : folder = u3_folder options := rfl
  clear_value endpoint folder
  subst hs hd
  have h1 : ∀ o, Id.run (jp1 () o) = 
      match u3_index options with
      | none => (1, o, u3_line err "Cannot download files.geojson")
      | some path => u3_open options path o err := by
    intro o
    dsimp -zeta only [jp1]
    extract_lets t12 o12 jpt jpp
    have ho : o12 = u3_line o "filename,area_of_use,source_id,file_size" := (u3_say _ _).1
    have ht : ∀ text, Id.run (jpt () err text) = u3_text options text (if options.list_files = true then u3_line o "filename,area_of_use,source_id,file_size" else o) err := by
      intro text
      dsimp -zeta only [jpt]
      clear jpp
      extract_lets text2 jpo
      have h2 : ∀ o, Id.run (jpo () o) = u3_text options text o err := by
        intro o
        dsimp -zeta only [jpo]
        clear jpo
        cases hk : Gen.projsync.database_data_version (α := α)
        all_goals
          dsimp -zeta only
          extract_lets jpi
          have h3 : ∀ index, Id.run (jpi () err index) = u3_serve options index o err := by
            intro index
            dsimp -zeta only [jpi]
            clear jpi
            unfold u3_serve
            rw [hk]
            extract_lets index2 selection known selection2 notes files fetched out2
            have hs : selection = selection2 := rfl
            clear_value selection
            subst hs
            refine u3_sync_id (v := (notes.foldl u3_line o, files.toArray)) ?_ ?_
            · rw [← Array.forIn_toList]
              refine (u3_sync_decide (u3_note options ((known.map fun v => v.2.2).getD "")) (u3_wanted options) _ _ ?_ o #[]).trans (by rw [Array.empty_append])
              intro d o w
              simp only [(u3_say _ _).1]
              cases d with
              | TooRecent entry version => dsimp only [u3_note, u3_wanted]; split_ifs <;> simp [known]
              | Removed entry version => dsimp only [u3_note, u3_wanted]; split_ifs <;> simp [known]
              | Matched entry => dsimp only [u3_note, u3_wanted]; split_ifs <;> simp
            · dsimp -zeta only
              extract_lets o3 todo total jpe t29 o29 t31 o31
              have tot : total = (files.map (·.2)).sum := u3_sync_sum files
              have he : ∀ o', Id.run (jpe () o') = match fetched.1 with
                  | some url => (1, fetched.2.foldl u3_line o', u3_line err ("Cannot download " ++ url))
                  | none => ((u3_end options.query selection2 err).1, fetched.2.foldl u3_line o', (u3_end options.query selection2 err).2) := by
                intro o'
                dsimp -zeta only [jpe]
                refine u3_sync_id (v := match fetched.1 with
                  | some url => (some (1, fetched.2.foldl u3_line o', u3_line err ("Cannot download " ++ url)), fetched.2.foldl u3_line o', u3_line err ("Cannot download " ++ url))
                  | none => (none, fetched.2.foldl u3_line o', err)) ?_ ?_
                · rw [← Array.forIn_toList, Array.toList_mapIdx]
                  have e : (fun (k : ℕ) (x : String × Int) => ((k : Int), x)) = fun k x => (((0 + k : ℕ) : Int), x) := by funext k x; rw [Nat.zero_add]
                  rw [e]
                  refine u3_sync_fetch options files.length err files 0 _ ?_ o'
                  intro k url size o
                  simp only [(u3_say _ _).1, (u3_say _ _).2]
                  have t1 : toString ((k : Int) + 1) = toString (k + 1) := rfl
                  have t2 : toString (Int.ofNat todo.size) = toString files.length := by show toString (Int.ofNat files.toArray.size) = _; rw [List.size_toArray]; rfl
                  have t3 : (¬options.dry_run = true ∧ (Gen.projsync.download (α := α) (u3_folder options) url).toOption.isNone = true) = (options.dry_run = false ∧ (Gen.projsync.download (α := α) (u3_folder options) url).toOption.isNone = true) := by rw [Bool.not_eq_true]
                  simp only [t3]
                  rw [t1, t2]
                  by_cases c1 : options.chatter = .Normal
                  · simp only [ite_eq_left c1]; rfl
                  · simp only [ite_eq_right c1]; rfl
                · unfold u3_end
                  cases fetched.1 with
                  | some url => rfl
                  | none =>
                    dsimp only
                    have b1 : ∀ (x : String) (b : Bool), (¬x.isEmpty = true ∧ ¬b = true) = (x ≠ "" ∧ b = false) := by intro x b; rw [String.isEmpty_iff, Bool.not_eq_true]
                    simp only [b1]
                    show Id.run (if options.query.source_id ≠ "" ∧ _ then _ else _) = _
                    split_ifs <;> rfl
              have ho2 : out2 = fetched.2.foldl u3_line ((u3_total options files).foldl u3_line o3) := by
                show List.foldl u3_line o (notes ++ u3_total options files ++ fetched.2) = _
                rw [List.foldl_append, List.foldl_append]
              rw [ho2]
              refine Eq.trans ?_ (he _)
              unfold u3_total
              rw [← tot]
              have lines : ∀ t, u3_line o3 t = [t].foldl u3_line o3 := fun _ => rfl
              by_cases c1 : options.chatter = .Normal ∧ options.list_files = false ∧ 0 < total
              · rw [ite_eq_left c1]
                refine (congrArg Id.run (ite_eq_left (by rw [Bool.not_eq_true, and_assoc]; exact c1))).trans ?_
                by_cases c2 : 1048576 < total
                · rw [ite_eq_left c2]
                  refine (congrArg Id.run (ite_eq_left (by norm_num; exact c2))).trans ?_
                  rw [show o29 = u3_line o3 ("Total size to download: " ++ toString (total.tdiv (1024 * 1024)) ++ " MB") from (u3_say _ _).1, Int.tdiv_eq_ediv_of_nonneg c1.2.2.le]; rfl
                · rw [ite_eq_right c2]
                  refine (congrArg Id.run (ite_eq_right (by norm_num; exact not_lt.mp c2))).trans ?_
                  rw [show o31 = u3_line o3 ("Total to download: " ++ toString total ++ " bytes") from (u3_say _ _).1]; rfl
              · rw [ite_eq_right c1]
                exact congrArg Id.run (ite_eq_right (by rw [Bool.not_eq_true, and_assoc]; exact c1))
          unfold u3_text
          cases Gen.projsync.Index.parse (α := α) text2 with
          | error e => dsimp only; rw [(u3_say _ _).2]; rfl
          | ok index => exact h3 index
      by_cases c : options.list_files = true
      · rw [ite_eq_left c, ite_eq_left c, ← ho]
        exact h2 _
      · rw [ite_eq_right c, ite_eq_right c]
        exact h2 _
    have hp : ∀ path, Id.run (jpp () err path) = u3_open options path o err := by
      intro path
      show Id.run (match Gen.outside.read_to_string (α := α) path with
        | .ok text => jpt () err text
        | .error _ => pure (1, o, Gen.bin.projsync.warn (α := α) ("Cannot open " ++ path) err)) = _
      rw [(u3_say _ _).2]
      unfold u3_open
      cases Gen.outside.read_to_string (α := α) path with
      | error e => rfl
      | ok text => exact ht text
    unfold u3_index
    cases options.local_index with
    | some path => exact hp path
    | none =>
      dsimp only
      have hu : url0 = u3_server options ++ "/files.geojson" := String.append_assoc
      by_cases c : (Gen.projsync.download (α := α) (u3_folder options) (u3_server options ++ "/files.geojson")).toOption.isNone = true
      · rw [ite_eq_left c]
        refine (congrArg Id.run (ite_eq_left (by rw [hu]; exact c))).trans ?_
        rw [show e7 = u3_line err "Cannot download files.geojson" from (u3_say _ _).2]; rfl
      · rw [ite_eq_right c]
        exact (congrArg Id.run (ite_eq_right (by rw [hu]; exact c))).trans (hp _)
  by_cases c : options.chatter = .Normal ∧ options.list_files = false
  · have hf : first = u3_line out ("Downloading from " ++ u3_server options ++ " into " ++ u3_folder options) := ite_eq_left c
    rw [hf]
    refine (congrArg Id.run (ite_eq_left (by simpa using c))).trans ?_
    rw [h1, show o2 = u3_line out ("Downloading from " ++ u3_server options ++ " into " ++ u3_folder options) from (u3_say _ _).1]
  · have hf : first = out := ite_eq_right c
    rw [hf]
    exact (congrArg Id.run (ite_eq_right (by simpa using c))).trans (h1 _)

end ProjModel.U3ProjsyncRun
