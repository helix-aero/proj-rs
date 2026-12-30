import ProjProofs.Reals
import ProjModel.Gen.bin.serve

/-! # The grids of `proj-rs serve` -/

namespace ProjModel

open Gen.bin.serve

variable {α : Type} [Num α]

private theorem u4_grid_loop {β σ : Type} (f : β → σ → Id (ForInStep σ)) (g : σ → β → σ) (h : ∀ a s, f a s = ForInStep.yield (g s a)) (l : Array β) (s : σ) :
    forIn (m := Id) l s f = l.toList.foldl g s := by
  simp only [← Array.forIn_toList]
  induction l.toList generalizing s with
  | nil => rfl
  | cons a l ih => simp only [List.forIn_cons, bind, h, List.foldl_cons]; exact ih _

/-! ## The grids of this machine -/

/-- A number of a corner in degrees: a number of at most one turn is taken as radians, a greater one is kept. -/
def u4_corner (v : α) : α := if Num.abs v ≤ (Rs.tau : α) then Rs.toDegrees v else v

/-- One grid of this machine in JSON: its format and extent when PROJ reads it, else its extension and `null`; and whether it opens as a vertical grid. -/
theorem u4_grids_item (f : GridFile) :
    let known := Gen.info.grid_info (α := α) f.name
    grid_item (α := α) f = "{\"name\":" ++ js (α := α) f.name ++ ",\"dir\":" ++ js (α := α) f.dir ++ ",\"size\":" ++ toString f.size ++ ",\"modified\":" ++ toString f.modified ++
      ",\"format\":" ++ js (α := α) (known.elim f.ext fun g => g.format) ++ ",\"extent\":" ++ (known.elim "null" fun g => "[" ++ num (u4_corner g.lower_left.lon) ++ "," ++ num (u4_corner g.lower_left.lat) ++ "," ++
        num (u4_corner g.upper_right.lon) ++ "," ++ num (u4_corner g.upper_right.lat) ++ "]") ++
      ",\"vertical\":" ++ toString (Gen.projections.gridshift.public'.VerticalShiftGridSet.open' (α := α) f.name).toOption.isSome ++ "}" := by
  intro known
  unfold grid_item
  simp only [known]
  cases Gen.info.grid_info (α := α) f.name <;> rfl

/-- The grids of one directory, by name: its files with one of the nine extensions, in any case, but not the index `files.geojson`. A directory that does not read has none. -/
def u4_dir_grids (dir : String) : List GridFile :=
  match Gen.outside.entries (α := α) dir with
  | none => []
  | some names => ((Rs.sortBy Rs.cmpS (names.filter fun name => Gen.outside.is_file (α := α) (Rs.pathJoin dir name))).toList.filter fun name =>
      ["tif", "tiff", "gtx", "gsb", "byn", "ct2", "lla", "json", "gvb"].contains (((Gen.outside.extension (α := α) (Rs.pathJoin dir name)).map Rs.lower).getD "") && decide (name ≠ "files.geojson")).map fun name =>
        { path := Rs.pathJoin dir name, dir := dir, name := name, ext := ((Gen.outside.extension (α := α) (Rs.pathJoin dir name)).map Rs.lower).getD "",
          size := ((Gen.outside.file_bytes (α := α) (Rs.pathJoin dir name)).map fun b => Int.ofNat b.size).getD 0, modified := (Gen.outside.modified (α := α) (Rs.pathJoin dir name)).getD 0 }

private theorem u4_grid_push {β γ : Type} (keep : β → Bool) (mk : β → γ) : ∀ (l : List β) (out : Array γ), l.foldl (fun out x => if keep x = true then out.push (mk x) else out) out = out ++ ((l.filter keep).map mk).toArray := by
  intro l
  induction l with
  | nil => intro out; simp
  | cons a l ih => intro out; rw [List.foldl_cons, ih]; by_cases h : keep a = true <;> simp [h]

/-- What `/api/grids` says: the grids of each directory, in the order of the directories. The text kept for a file is given again while its size and its date have not changed. -/
theorem u4_grids_local (s : State α) :
    local_grids s = "[" ++ Rs.join (((grid_dirs s).toList.flatMap (u4_dir_grids (α := α))).map fun f =>
      match Rs.mapGet s.grids f.path with
      | some kept => if kept.1 = f.size ∧ kept.2.1 = f.modified then kept.2.2 else grid_item (α := α) f
      | none => grid_item (α := α) f).toArray "," ++ "]" := by
  unfold local_grids
  simp only [Id.run, pure, bind]
  rw [u4_grid_loop _ (fun found dir => found ++ (u4_dir_grids (α := α) dir).toArray)]
  · have go : ∀ (l : List String) (out : Array GridFile), l.foldl (fun found dir => found ++ (u4_dir_grids (α := α) dir).toArray) out = out ++ (l.flatMap (u4_dir_grids (α := α))).toArray := by
      intro l
      induction l with
      | nil => intro out; simp
      | cons a l ih => intro out; rw [List.foldl_cons, ih]; simp
    rw [go]
    congr 2
    apply congrArg (fun x => Rs.join x ",")
    apply Array.toList_inj.mp
    simp only [Array.empty_append, Array.toList_map, List.toList_toArray]
    apply List.map_congr_left
    intro f _
    cases Rs.mapGet s.grids f.path with
    | none => rfl
    | some k =>
      by_cases h : k.1 = f.size ∧ k.2.1 = f.modified
      · simp [Option.filter, h]
      · simp only [Option.filter, h, ite_false]
        have : ¬ (k.1, k.2.1) = (f.size, f.modified) := fun z => h (Prod.mk.inj z)
        simp [this]
  · intro dir found
    unfold u4_dir_grids
    cases Gen.outside.entries (α := α) dir with
    | none => simp
    | some names =>
      simp only
      congr 1
      rw [← u4_grid_push]
      apply u4_grid_loop
      intro name out
      have e : (GRID_EXTENSIONS (α := α)).contains ((Option.map (fun e => Rs.lower e) (Gen.outside.extension (α := α) (Rs.pathJoin dir name))).getD default) =
          ["tif", "tiff", "gtx", "gsb", "byn", "ct2", "lla", "json", "gvb"].contains ((Option.map Rs.lower (Gen.outside.extension (α := α) (Rs.pathJoin dir name))).getD "") := by
        exact List.contains_toArray (l := ["tif", "tiff", "gtx", "gsb", "byn", "ct2", "lla", "json", "gvb"])
      rw [e]
      generalize ["tif", "tiff", "gtx", "gsb", "byn", "ct2", "lla", "json", "gvb"].contains ((Option.map Rs.lower (Gen.outside.extension (α := α) (Rs.pathJoin dir name))).getD "") = C
      by_cases h : name = "files.geojson"
      · cases C <;> simp [h]
      · cases C <;> simp [h] <;> rfl

/-! ## The grids of the network -/

/-- The file `files.geojson` of the user directory, fetched again when it is not there, is a day old, or bears a date to come. Each step that fails ends with a message that names the directory or the address. -/
theorem u4_grids_index (s : State α) :
    let dir := s.offline.user_directory (α := α)
    let path := Rs.pathJoin dir "files.geojson"
    let read : Except String (Gen.projsync.Index α) := match Gen.outside.read_to_string (α := α) path with
      | .error e => .error e.text
      | .ok text => match Gen.projsync.Index.parse (α := α) text with
        | .ok i => .ok i
        | .error e => .error ("IndexError(" ++ Rs.quoted ((e.fmt (α := α) "").toOption.getD "") ++ ")")
    index s = match Gen.outside.create_dir_all (α := α) dir with
      | .error e => .error (dir ++ ": " ++ e.text)
      | .ok _ => if (∃ t, Gen.outside.modified (α := α) path = some t ∧ t ≤ Rs.World.seconds ∧ Rs.World.seconds - t < 86400) then read else
        match Gen.projsync.download (α := α) dir (Rs.trimEndMatches (s.offline.endpoint (α := α)) (Rs.pChar '/') ++ "/files.geojson") with
        | .error e => .error ("download of " ++ e.url ++ " failed")
        | .ok _ => read := by
  intro dir path read
  unfold index
  simp only [bind, Except.bind, pure, Except.pure]
  have cached : (Option.map (fun (at' : Int) => (decide (at' ≤ Rs.World.seconds)) && (decide ((Rs.World.seconds - at') < (86400 : Int)))) (Gen.outside.modified (α := α) path)).getD false =
      decide (∃ t, Gen.outside.modified (α := α) path = some t ∧ t ≤ Rs.World.seconds ∧ Rs.World.seconds - t < 86400) := by
    cases Gen.outside.modified (α := α) path with
    | none => simp
    | some t => simp
  cases hd : Gen.outside.create_dir_all (α := α) (s.offline.user_directory (α := α)) with
  | error e => simp only [dir, hd, Except.mapError]; rfl
  | ok u =>
    simp only [dir, Except.mapError]
    have hp : Rs.pathJoin (s.offline.user_directory (α := α)) (Gen.projsync.INDEX_FILE_NAME (α := α)) = path := rfl
    have hu : Rs.trimEndMatches (s.offline.endpoint (α := α)) (Rs.pChar '/') ++ "/" ++ Gen.projsync.INDEX_FILE_NAME (α := α) = Rs.trimEndMatches (s.offline.endpoint (α := α)) (Rs.pChar '/') ++ "/files.geojson" := by
      rw [String.append_assoc]; rfl
    rw [hp, hu]
    by_cases c : ∃ t, Gen.outside.modified (α := α) path = some t ∧ t ≤ Rs.World.seconds ∧ Rs.World.seconds - t < 86400
    · rw [ite_eq_left c]
      refine (ite_eq_right (not_not.mpr (cached.trans (decide_eq_true c)))).trans ?_
      simp only [read]
      cases Gen.outside.read_to_string (α := α) path with
      | error e => rfl
      | ok text => simp only; cases Gen.projsync.Index.parse (α := α) text <;> rfl
    · rw [ite_eq_right c]
      refine (ite_eq_left (fun h => c (of_decide_eq_true (cached.symm.trans h)))).trans ?_
      simp only [read]
      cases Gen.projsync.download (α := α) _ _ with
      | error e => rfl
      | ok _ =>
        simp only
        cases Gen.outside.read_to_string (α := α) path with
        | error e => rfl
        | ok text => simp only; cases Gen.projsync.Index.parse (α := α) text <;> rfl

/-- What `/api/grids/download` does: it wants one file name, without `/`, `\` or `..`, and gives the path of the file it wrote in the user directory. -/
theorem u4_grids_download (s : State α) (p : Array (String × String)) :
    let dir := s.offline.user_directory (α := α)
    ((∀ name, Rs.mapGet p "name" = some name → name = "" ∨ Rs.contains name (Rs.pAny #['/', '\\']) = true ∨ Rs.contains name (Rs.pStr "..") = true) → download_grid s p = error (α := α) "a grid file name is required") ∧
    ∀ name, Rs.mapGet p "name" = some name → name ≠ "" → Rs.contains name (Rs.pAny #['/', '\\']) = false → Rs.contains name (Rs.pStr "..") = false →
      download_grid s p = match Gen.outside.create_dir_all (α := α) dir with
        | .error e => error (α := α) (dir ++ ": " ++ e.text)
        | .ok _ => match Gen.projsync.download (α := α) dir (Rs.trimEndMatches (s.offline.endpoint (α := α)) (Rs.pChar '/') ++ "/" ++ name) with
          | .ok path => json (α := α) ("{\"path\":" ++ js (α := α) path ++ "}")
          | .error e => error (α := α) ("download of " ++ e.url ++ " failed") := by
  intro dir
  constructor
  · intro h
    have : (Rs.mapGet p "name").filter (fun (n : String) => ((!n.isEmpty) && (!(Rs.contains n (Rs.pAny #['/', '\\'])))) && (!(Rs.contains n (Rs.pStr "..")))) = none := by
      cases k : Rs.mapGet p "name" with
      | none => rfl
      | some name =>
        rcases h name k with rfl | h | h
        · rfl
        · simp [Option.filter, h]
        · simp [Option.filter, h]
    unfold download_grid
    simp only [this, Id.run]; rfl
  · intro name h h1 h2 h3
    have h1 : name.isEmpty = false := by simpa using h1
    have : (Rs.mapGet p "name").filter (fun (n : String) => ((!n.isEmpty) && (!(Rs.contains n (Rs.pAny #['/', '\\'])))) && (!(Rs.contains n (Rs.pStr "..")))) = some name := by
      simp [h, Option.filter, h1, h2, h3]
    unfold download_grid
    simp only [this, Id.run, pure]
    cases Gen.outside.create_dir_all (α := α) (s.offline.user_directory (α := α)) with
    | error e => rfl
    | ok _ =>
      simp only
      cases Gen.projsync.download (α := α) _ _ <;> rfl

/-- The box of a grid of the network: the one of the index, or all longitudes between two latitudes; none when the index has no box for it. -/
def u4_remote_box (e : Gen.projsync.Entry α) : Option (Gen.api.crs.BBox α) :=
  match e.geometry with
  | .Bounds west south east north => some (Gen.api.crs.BBox.new west south east north)
  | .World south north => some (Gen.api.crs.BBox.new (-180.0) south 180.0 north)
  | _ => none

/-- The grids of the network a search keeps: those not withdrawn that are not a text file, that meet the box asked for when both have one, with every word in the name, the source or the area. -/
def u4_remote_wanted (area : Option (Gen.api.crs.BBox α)) (words : Array String) (e : Gen.projsync.Entry α) : Bool :=
  !e.version_removed.isSome && !Rs.endsWith e.name (Rs.pStr ".txt") &&
  (match area, u4_remote_box e with
    | some a, some b => intersects a b
    | _, _ => true) &&
  words.all fun w => Rs.contains (Rs.lower (e.name ++ " " ++ e.source_id.getD "" ++ " " ++ e.area_of_use.getD "")) (Rs.pStr w)

/-- One grid of the network in JSON, with whether a directory of this machine has it. -/
def u4_remote_item (dirs : Array String) (e : Gen.projsync.Entry α) : String :=
  "{\"name\":" ++ js (α := α) e.name ++ ",\"source\":" ++ js (α := α) (e.source_id.getD "") ++ ",\"area\":" ++ js (α := α) (e.area_of_use.getD "") ++ ",\"size\":" ++ toString e.file_size ++
    ",\"bbox\":" ++ bbox_json (u4_remote_box e) ++ ",\"local\":" ++ toString (dirs.any fun d => Gen.outside.is_file (α := α) (Rs.pathJoin d e.name)) ++ "}"

private theorem u4_remote_loop {β : Type} (want : β → Bool) (item : β → String) (f : β → Array String → Id (ForInStep (Array String)))
    (h : ∀ a s, s.size < 300 → f a s = if want a = true then (if (s.push (item a)).size = 300 then ForInStep.done (s.push (item a)) else ForInStep.yield (s.push (item a))) else ForInStep.yield s) :
    ∀ (l : List β) (s : Array String), s.size < 300 → (forIn (m := Id) l s f).toList = s.toList ++ ((l.filter want).map item).take (300 - s.size) := by
  intro l
  induction l with
  | nil => intro s _; simp [pure]
  | cons a l ih =>
    intro s hs
    rw [List.forIn_cons, h a s hs]
    by_cases w : want a = true
    · rw [ite_eq_left w]
      have e : (((a :: l).filter want).map item).take (300 - s.size) = item a :: ((l.filter want).map item).take (300 - (s.size + 1)) := by
        rw [show 300 - s.size = (300 - (s.size + 1)) + 1 by omega]; simp [w]
      rw [e]
      by_cases z : (s.push (item a)).size = 300
      · rw [ite_eq_left z]
        have : 300 - (s.size + 1) = 0 := by simp at z; omega
        rw [this]; simp [bind, pure]
      · rw [ite_eq_right z]
        have := ih (s.push (item a)) (by simp at z ⊢; omega)
        simp only [bind]; rw [this]; simp
    · rw [ite_eq_right w]
      simp only [bind]; rw [ih s hs]; simp [w]

/-- What `/api/grids/remote` says: the message of the index when it does not read, else the first 300 grids the search keeps, in the order of the index. -/
theorem u4_grids_remote (s : State α) (p : Array (String × String)) :
    (∀ e, index s = .error e → remote_grids s p = error (α := α) e) ∧
    ∀ i, index s = .ok i → remote_grids s p = json (α := α) ("[" ++ Rs.join (((i.entries.toList.filter (u4_remote_wanted (bbox_param p) (words_of (α := α) p))).map (u4_remote_item (grid_dirs s))).take 300).toArray "," ++ "]") := by
  refine ⟨fun e h => ?_, fun i h => ?_⟩
  · unfold remote_grids; simp only [h, Id.run]; rfl
  · unfold remote_grids; simp only [h, Id.run, pure, bind]
    congr 1
    apply congrArg (fun x => "[" ++ Rs.join x "," ++ "]")
    apply Array.toList_inj.mp
    rw [← Array.forIn_toList, u4_remote_loop (u4_remote_wanted (bbox_param p) (words_of (α := α) p)) (u4_remote_item (grid_dirs s))]
    · simp; rfl
    · intro e s' hs
      have size : ∀ x : String, (Int.ofNat (s'.push x).size ≥ 300) ↔ (s'.push x).size = 300 := by intro x; simp; omega
      simp only [size]
      unfold u4_remote_wanted u4_remote_item u4_remote_box
      generalize ((words_of (α := α) p).all fun w => Rs.contains (Rs.lower (e.name ++ " " ++ e.source_id.getD "" ++ " " ++ e.area_of_use.getD "")) (Rs.pStr w)) = L
      generalize e.version_removed.isSome = R
      generalize Rs.endsWith e.name (Rs.pStr ".txt") = T
      generalize bbox_param (α := α) p = A
      cases R <;> cases T <;> try rfl
      rcases A with _ | a
      · cases e.geometry <;> cases L <;> rfl
      · cases e.geometry with
        | Absent => cases L <;> rfl
        | Unusable => cases L <;> rfl
        | World south north =>
          rcases Bool.eq_false_or_eq_true (intersects (α := α) a (Gen.api.crs.BBox.new (-180.0) south 180.0 north)) with hI | hI <;> simp only [hI] <;> cases L <;> rfl
        | Bounds west south east north =>
          rcases Bool.eq_false_or_eq_true (intersects (α := α) a (Gen.api.crs.BBox.new west south east north)) with hI | hI <;> simp only [hI] <;> cases L <;> rfl
    · simp

/-! ## The undulation of a geoid -/

/-- The search paths given to a builder one after the other; none when one of them is refused. -/
def u4_paths (b : Gen.proj.ProjBuilder α) : List String → Option (Gen.proj.ProjBuilder α)
  | [] => some b
  | path :: l => match b.set_search_paths path with
    | .ok b => u4_paths b l
    | .error _ => none

/-- The step asked for, in degrees: 0.5 when none reads, and kept between 0.1 and 2. -/
def u4_step (p : Array (String × String)) : α := Rs.clampF ((((Rs.mapGet p "step").bind (number (α := α))).filter fun s => Num.isFinite s).getD 0.5) 0.1 2.0

/-- The steps from pole to pole. -/
def u4_rows (p : Array (String × String)) : Int := Rs.satInt 0 (2 ^ 64 - 1) (Num.round ((180.0 : α) / u4_step p))

/-- The undulations of a grid, from the south pole to the north pole, each row from 180 degrees west; `NaN` where the grid has no value. -/
def u4_geoid_values (op : Gen.proj.Proj α) (h : Int) : Array α :=
  (Rs.rangeI 0 ((h + 1) * (2 * h))).map fun i =>
    match op.convert_xyz (Rs.toRadians (-180.0 + (180.0 : α) / num_f64 h * num_f64 (Int.tmod i (2 * h)))) (Rs.toRadians (-90.0 + (180.0 : α) / num_f64 h * num_f64 (Int.tdiv i (2 * h)))) 0.0 with
    | .ok q => undulation q.2.2
    | .error _ => Num.nan

/-- The builder of `/api/geoid`: the one of the program with the network off. -/
def u4_geoid_builder : Gen.proj.ProjBuilder α := { Gen.proj.ProjBuilder.new (α := α) with net := { (Gen.proj.ProjBuilder.new (α := α)).net with enabled := false } }

private theorem u4_paths_loop (r : Reply) (f : String → Option Reply × Gen.proj.ProjBuilder α → Id (ForInStep (Option Reply × Gen.proj.ProjBuilder α)))
    (hok : ∀ path b b', b.set_search_paths path = .ok b' → f path (none, b) = ForInStep.yield (none, b')) (hno : ∀ path b e, b.set_search_paths path = .error e → f path (none, b) = ForInStep.done (some r, b)) :
    ∀ (l : List String) (b : Gen.proj.ProjBuilder α) (R : Option Reply × Gen.proj.ProjBuilder α), forIn (m := Id) l (none, b) f = R → (∀ b', u4_paths b l = some b' → R = (none, b')) ∧ (u4_paths b l = none → R.1 = some r) := by
  intro l
  induction l with
  | nil => intro b R hR; subst hR; exact ⟨fun b' h => by cases h; rfl, fun h => by cases h⟩
  | cons path l ih =>
    intro b R hR
    rw [List.forIn_cons] at hR
    cases k : b.set_search_paths path with
    | ok b1 => rw [hok _ _ _ k] at hR; simp only [u4_paths, k]; exact ih b1 R hR
    | error e => rw [hno _ _ _ k] at hR; simp only [u4_paths, k]; subst hR; exact ⟨fun b' h => (by cases h), fun _ => rfl⟩

/-- What `/api/geoid` does. The name of the grid must be one of a grid of this machine, without `/`, `\` or `..`; then PROJ must open it as a vertical grid; then one value at least must be finite. -/
theorem u4_grids_geoid (s : State α) (p : Array (String × String)) :
    (Rs.mapGet p "grid" = none → geoid s p = error (α := α) "grid is required") ∧
    ∀ name, Rs.mapGet p "grid" = some name →
      ((Rs.contains name (Rs.pAny #['/', '\\']) = true ∨ Rs.contains name (Rs.pStr "..") = true ∨ grid_is_local s name = false) → geoid s p = error (α := α) "unknown grid") ∧
      (Rs.contains name (Rs.pAny #['/', '\\']) = false → Rs.contains name (Rs.pStr "..") = false → grid_is_local s name = true →
        geoid s p = match u4_paths (u4_geoid_builder (α := α)) (s.offline.search_paths (α := α)).toList with
          | none => error (α := α) "a search path is not valid UTF-8"
          | some b => match b.proj ("+proj=vgridshift +grids=" ++ name ++ " +multiplier=1") with
            | .error e => error (α := α) (name ++ " is not a vertical grid: " ++ (e.fmt (α := α) "").toOption.getD "")
            | .ok op =>
              let h := u4_rows (α := α) p
              let values := u4_geoid_values op h
              let least := (values.filter fun v => Num.isFinite v).foldl (fun a b => if b < a then b else a) Num.infinity
              let most := (values.filter fun v => Num.isFinite v).foldl (fun a b => if b > a then b else a) (-Num.infinity)
              if Num.isFinite least = true then
                { status := "200 OK", content_type := "application/octet-stream", body := values.flatMap fun v => Gen.outside.single_bytes (α := α) v,
                  extra := "X-Geoid: " ++ header_value (α := α) ("{\"w\":" ++ toString (2 * h) ++ ",\"h\":" ++ toString (h + 1) ++ ",\"lon0\":-180,\"lat0\":-90,\"step\":" ++ num ((180.0 : α) / num_f64 h) ++
                    ",\"min\":" ++ Num.disp least ++ ",\"max\":" ++ Num.disp most ++ "}") ++ "\r\n" }
              else error (α := α) (name ++ " has no value on the Earth grid")) := by
  refine ⟨fun h => ?_, fun name hn => ⟨fun h => ?_, fun h1 h2 h3 => ?_⟩⟩
  · unfold geoid; simp only [h, Id.run]; rfl
  · have : ((Rs.contains name (Rs.pAny #['/', '\\']) = true ∨ Rs.contains name (Rs.pStr "..") = true) ∨ ¬ grid_is_local s name = true) := by
      rcases h with h | h | h
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      · exact .inr (by rw [h]; decide)
    unfold geoid; simp only [hn, Id.run]
    exact ite_eq_left this
  · have : ¬ ((Rs.contains name (Rs.pAny #['/', '\\']) = true ∨ Rs.contains name (Rs.pStr "..") = true) ∨ ¬ grid_is_local s name = true) := by
      rw [h1, h2, h3]; decide
    unfold geoid
    simp only [hn, Id.run]
    refine (ite_eq_right this).trans ?_
    simp only [pure, bind]
    have hr : Rs.satInt 0 (2 ^ 64 - 1) (Num.round ((180.0 : α) / Rs.clampF ((((Rs.mapGet p "step").bind fun s => number (α := α) s).filter fun s => Num.isFinite s).getD 0.5) 0.1 2.0)) = u4_rows (α := α) p := rfl
    simp only [hr]
    generalize u4_rows (α := α) p = h
    have hv : ∀ op : Gen.proj.Proj α, (Rs.rangeI 0 ((h + 1) * (2 * h))).map (fun i => (Option.map (fun (x : α × α × α) => undulation (α := α) x.2.2)
        (op.convert_xyz (Rs.toRadians (-180.0 + (180.0 : α) / num_f64 h * num_f64 (Int.tmod i (2 * h)))) (Rs.toRadians (-90.0 + (180.0 : α) / num_f64 h * num_f64 (Int.tdiv i (2 * h)))) 0.0).toOption).getD Num.nan) = u4_geoid_values op h := by
      intro op
      unfold u4_geoid_values
      congr 1
      funext i
      cases op.convert_xyz _ _ _ <;> rfl
    simp only [hv]
    have he : Gen.proj.ProjBuilder.enable_network (α := α) (Gen.proj.ProjBuilder.new (α := α)) false = .ok (0, u4_geoid_builder) := rfl
    rw [he]
    simp only
    rw [← Array.forIn_toList]
    generalize hf : (forIn (m := Id) (s.offline.search_paths (α := α)).toList (none, u4_geoid_builder (α := α)) _) = R
    have loop : (∀ b', u4_paths (u4_geoid_builder (α := α)) (s.offline.search_paths (α := α)).toList = some b' → R = (none, b')) ∧
        (u4_paths (u4_geoid_builder (α := α)) (s.offline.search_paths (α := α)).toList = none → (R : Option Reply × Gen.proj.ProjBuilder α).1 = some (error (α := α) "a search path is not valid UTF-8")) := by
      refine u4_paths_loop _ _ ?_ ?_ _ _ _ hf
      · intro path b b' k
        simp only [k]; rfl
      · intro path b e k
        simp only [k]; rfl
    · cases hb : u4_paths (u4_geoid_builder (α := α)) (s.offline.search_paths (α := α)).toList with
      | none =>
        have := loop.2 hb
        obtain ⟨r1, r2⟩ := R
        simp only at this
        subst this; rfl
      | some b =>
        have := loop.1 b hb
        subst this
        simp only
        cases b.proj (α := α) _ with
        | error e => rfl
        | ok op =>
          simp only
          by_cases m : Num.isFinite (Array.foldl (fun a b => if b < a then b else a) (Num.infinity : α) (Array.filter (fun v => Num.isFinite v) (u4_geoid_values op h))) = true
          · exact (ite_eq_right (not_not.mpr m)).trans (ite_eq_left m).symm
          · exact (ite_eq_left m).trans (ite_eq_right m).symm

/-- On real numbers a geoid has 90 to 1800 steps from pole to pole, whatever the query asks: from 16380 to 6483600 values. -/
theorem u4_grids_geoid_rows (p : Array (String × String)) : 90 ≤ u4_rows (α := ℝ) p ∧ u4_rows (α := ℝ) p ≤ 1800 := by
  have h : (0.1 : ℝ) ≤ u4_step p ∧ u4_step (α := ℝ) p ≤ 2.0 := by
    unfold u4_step Rs.clampF
    split
    · constructor <;> norm_num
    · split
      · constructor <;> norm_num
      · constructor <;> linarith
  obtain ⟨h1, h2⟩ := h
  have pos : (0 : ℝ) < u4_step p := by linarith
  have a : (90 : ℝ) ≤ 180.0 / u4_step p := by rw [le_div_iff₀ pos]; linarith
  have b : 180.0 / u4_step (α := ℝ) p ≤ 1800 := by rw [div_le_iff₀ pos]; linarith
  have e : (Num.round ((180.0 : ℝ) / u4_step p) : ℝ) = (⌊(180.0 : ℝ) / u4_step p + 1 / 2⌋ : ℝ) := by
    show (if (0 : ℝ) ≤ 180.0 / u4_step p then _ else _) = _
    rw [ite_eq_left (by linarith)]
  have c : 90 ≤ ⌊(180.0 : ℝ) / u4_step p + 1 / 2⌋ := by rw [Int.le_floor]; push_cast; linarith
  have d : ⌊(180.0 : ℝ) / u4_step p + 1 / 2⌋ < 1801 := by rw [Int.floor_lt]; push_cast; linarith
  have f : Num.toInt ((⌊(180.0 : ℝ) / u4_step p + 1 / 2⌋ : ℤ) : ℝ) = ⌊(180.0 : ℝ) / u4_step p + 1 / 2⌋ := by
    show (if (0 : ℝ) ≤ _ then _ else _) = _
    rw [ite_eq_left (by exact_mod_cast (by omega : (0 : ℤ) ≤ ⌊(180.0 : ℝ) / u4_step p + 1 / 2⌋)), Int.floor_intCast]
  unfold u4_rows
  rw [e]
  unfold Rs.satInt
  simp only [f]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  omega

end ProjModel
