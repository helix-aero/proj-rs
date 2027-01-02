import ProjProofs.Reals
import ProjModel.Gen.bin.serve

/-! # The conversions and the grids of `proj-rs serve` -/

namespace ProjModel

open Gen.bin.serve

variable {α : Type} [Num α]

private theorem u4_api_loop {β σ : Type} (f : β → σ → Id (ForInStep σ)) (g : σ → β → σ) (h : ∀ a s, f a s = ForInStep.yield (g s a)) (l : Array β) (s : σ) :
    forIn (m := Id) l s f = l.toList.foldl g s := by
  simp only [← Array.forIn_toList]
  induction l.toList generalizing s with
  | nil => rfl
  | cons a l ih => simp only [List.forIn_cons, bind, h, List.foldl_cons]; exact ih _

/-! ## Small pieces of JSON -/

/-- One operation in JSON: its name, accuracy and PROJ string, `null` when it has none, whether it is a ballpark one, and its grids with the optional ones and those on this machine marked. -/
theorem u4_api_operation_json (s : State α) (op : Gen.api.transformer.OperationInfo α) :
    operation_json s op = "{\"name\":" ++ (op.name'.elim "null" (js (α := α))) ++ ",\"accuracy\":" ++ (op.accuracy'.elim "null" num) ++ ",\"proj\":" ++ (op.proj_string'.elim "null" (js (α := α))) ++
      ",\"ballpark\":" ++ toString (op.is_ballpark (α := α)) ++ ",\"grids\":[" ++ Rs.join ((grids_of (α := α) (op.proj_string'.getD "")).map fun x =>
        "{\"name\":" ++ js (α := α) x.1 ++ ",\"optional\":" ++ toString x.2 ++ ",\"local\":" ++ toString (grid_is_local s x.1) ++ "}") "," ++ "]}" := by
  unfold operation_json
  cases op.name' <;> cases op.accuracy' <;> cases op.proj_string' <;> rfl

/-- A point as a longitude and a latitude: `null` unless the CRS converts to EPSG:4326 and both numbers are finite. -/
theorem u4_api_lonlat (s : State α) (crs : String) (point : Gen.api.point.Point α) (n : Gen.api.context.Network) :
    (∀ t q, s.transformer crs "EPSG:4326" n = .ok t → t.forward point = .ok q → lonlat s crs point n = if Num.isFinite q.x = true ∧ Num.isFinite q.y = true then "[" ++ num q.x ++ "," ++ num q.y ++ "]" else "null") ∧
    (∀ t e, s.transformer crs "EPSG:4326" n = .ok t → t.forward point = .error e → lonlat s crs point n = "null") ∧
    (∀ e, s.transformer crs "EPSG:4326" n = .error e → lonlat s crs point n = "null") := by
  refine ⟨fun t q h k => ?_, fun t e h k => ?_, fun e h => ?_⟩
  · unfold lonlat; simp only [h, k, Except.bind, Except.mapError]
  · unfold lonlat; simp only [h, k, Except.bind, Except.mapError]
  · unfold lonlat; simp only [h, Except.bind]

/-- The name of a kind of CRS in the JSON. -/
def u4_crs_kind : Gen.api.crs.CrsKind → String
  | .Geographic => "Geographic" | .Geocentric => "Geocentric" | .Projected => "Projected" | .Vertical => "Vertical"
  | .Compound => "Compound" | .Bound => "Bound" | .Engineering => "Engineering" | .Other => "Other"

/-- What `/api/crs/info` says: a CRS that reads gives its name, kind, area and definitions, an empty text for a definition it does not have. No code, or one that does not read, is an error. -/
theorem u4_api_crs_info (s : State α) (p : Array (String × String)) :
    (Rs.mapGet p "code" = none → crs_info s p = error (α := α) "code is missing") ∧
    (∀ code e, Rs.mapGet p "code" = some code → Gen.api.crs.Crs.from_user_input s.offline code = .error e →
      crs_info s p = error (α := α) (code ++ " : " ++ (e.fmt (α := α) "").toOption.getD "")) ∧
    ∀ code c, Rs.mapGet p "code" = some code → Gen.api.crs.Crs.from_user_input s.offline code = .ok c →
      crs_info s p = json (α := α) ("{\"code\":" ++ js (α := α) code ++ ",\"name\":" ++ js (α := α) (c.name (α := α)) ++ ",\"kind\":" ++ js (α := α) (u4_crs_kind (c.kind (α := α))) ++
        ",\"area\":" ++ js (α := α) ((c.area_name (α := α)).getD "") ++ ",\"bbox\":" ++ bbox_json (c.area_of_use (α := α)) ++
        ",\"proj\":" ++ js (α := α) ((c.to_proj_string (α := α)).toOption.getD "") ++ ",\"wkt\":" ++ js (α := α) ((c.to_wkt (α := α) .Wkt2019).toOption.getD "") ++
        ",\"projjson\":" ++ js (α := α) ((c.to_projjson (α := α)).toOption.getD "") ++ "}") := by
  refine ⟨fun h => ?_, fun code e h k => ?_, fun code c h k => ?_⟩
  · unfold crs_info; simp only [h]; rfl
  · unfold crs_info; simp only [h, k]; rfl
  · unfold crs_info; simp only [h, k]
    cases c.kind (α := α) <;> rfl

/-- What `/api/status` says: the versions, the directories, the endpoint and the number of CRS. The version of the crate is a value of the build. -/
theorem u4_api_status (s : State α) : status s =
    "{\"proj\":" ++ js (α := α) (((Gen.api.metadata.proj_version (α := α)).fmt (α := α) "").toOption.getD "") ++ ",\"version\":" ++ js (α := α) ((Rs.World.builtWith "CARGO_PKG_VERSION").getD "") ++
      ",\"network_feature\":" ++ "false" ++ ",\"user_directory\":" ++ js (α := α) (s.offline.user_directory (α := α)) ++ ",\"search_paths\":[" ++ Rs.join ((s.offline.search_paths (α := α)).map (js (α := α))) "," ++
      "],\"endpoint\":" ++ js (α := α) (s.offline.endpoint (α := α)) ++ ",\"crs_count\":" ++ toString (Int.ofNat s.catalog.size) ++ "}" := rfl

/-! ## One conversion -/

/-- The network is used only when the query says `network=1`. -/
def u4_net (p : Array (String × String)) : Gen.api.context.Network := if Rs.mapGet p "network" = some "1" then .Enabled else .Disabled

private theorem u4_net_eq (p : Array (String × String)) : (if ((Option.map (fun (n : String) => decide (n = "1")) (Rs.mapGet p "network")).getD false) = true then Gen.api.context.Network.Enabled else Gen.api.context.Network.Disabled) = u4_net p := by
  unfold u4_net
  cases Rs.mapGet p "network" with
  | none => rfl
  | some v => by_cases h : v = "1" <;> simp [h]

/-- A number of a query that may be left out: none, or a blank text, is `none`; a text that does not read is an error. -/
def u4_optional (p : Array (String × String)) (key : String) : Except Unit (Option α) :=
  match (Rs.mapGet p key).filter fun v => !(Rs.trim v).isEmpty with
  | none => .ok none
  | some v => match number (α := α) v with
    | some x => .ok (some x)
    | none => .error ()

/-- What `/api/transform` does, in order: it needs both CRS, two coordinates, a height that reads and an epoch that reads, when they are there; then a transformer and a point it converts. The height is 0 when it is left out. -/
def u4_transform (s : State α) (p : Array (String × String)) : Reply :=
  match Rs.mapGet p "src", Rs.mapGet p "dst" with
  | some src, some dst =>
    match (Rs.mapGet p "x").bind (angle (α := α)), (Rs.mapGet p "y").bind (angle (α := α)) with
    | some x, some y =>
      match u4_optional (α := α) p "z" with
      | .error _ => error (α := α) "the height must be a number"
      | .ok z => match u4_optional (α := α) p "t" with
        | .error _ => error (α := α) "the epoch must be a decimal year, such as 2024.5"
        | .ok epoch =>
          match s.transformer src dst (u4_net p) with
          | .error e => error (α := α) e
          | .ok t =>
            let input := match epoch with
              | some e => { Gen.api.point.Point.xyz x y (z.getD 0.0) with t := e }
              | none => Gen.api.point.Point.xyz x y (z.getD 0.0)
            match t.forward input with
            | .error e => error (α := α) ((e.fmt (α := α) "").toOption.getD "")
            | .ok q => json (α := α) ("{\"x\":" ++ num q.x ++ ",\"y\":" ++ num q.y ++ ",\"z\":" ++ num q.z ++
                ",\"used\":" ++ (t.last_used_operation (α := α)).elim "null" (operation_json s) ++ ",\"candidates\":[" ++ Rs.join (((t.operations (α := α)).toOption.getD #[]).map (operation_json s)) "," ++
                "],\"src_lonlat\":" ++ lonlat s src input (u4_net p) ++ ",\"dst_lonlat\":" ++ lonlat s dst q (u4_net p) ++ "}")
    | _, _ => error (α := α) "x and y must be numbers, or angles such as 48°51'24\"N"
  | _, _ => error (α := α) "src and dst are required"

theorem u4_api_transform (s : State α) (p : Array (String × String)) : transform s p = u4_transform s p := by
  unfold transform u4_transform u4_optional
  simp only [u4_net_eq, Id.run, pure, bind]
  generalize Rs.mapGet p "src" = a
  generalize Rs.mapGet p "dst" = b
  generalize Option.filter (fun v => !(Rs.trim v).isEmpty) (Rs.mapGet p "z") = c
  generalize Option.filter (fun v => !(Rs.trim v).isEmpty) (Rs.mapGet p "t") = d
  generalize Option.bind (Rs.mapGet p "x") _ = e
  generalize Option.bind (Rs.mapGet p "y") _ = f
  generalize u4_net p = n
  cases a <;> cases b <;> try rfl
  next src dst =>
  cases e <;> cases f <;> try rfl
  next x y =>
  have last : ∀ (input : Gen.api.point.Point α), (match s.transformer src dst n with
      | Except.ok t => match t.forward input with
        | Except.ok q => json (α := α) ("{\"x\":" ++ num q.x ++ ",\"y\":" ++ num q.y ++ ",\"z\":" ++ num q.z ++ ",\"used\":" ++ (Option.map (fun op => operation_json s op) (t.last_used_operation (α := α))).getD "null" ++
            ",\"candidates\":[" ++ Rs.join (Array.map (fun op => operation_json s op) ((t.operations (α := α)).toOption.getD default)) "," ++ "],\"src_lonlat\":" ++ lonlat s src input n ++ ",\"dst_lonlat\":" ++ lonlat s dst q n ++ "}")
        | Except.error e => error (α := α) ((e.fmt (α := α) "").toOption.getD "")
      | Except.error e => error (α := α) e) = (match s.transformer src dst n with
      | .error e => error (α := α) e
      | .ok t => match t.forward input with
        | .error e => error (α := α) ((e.fmt (α := α) "").toOption.getD "")
        | .ok q => json (α := α) ("{\"x\":" ++ num q.x ++ ",\"y\":" ++ num q.y ++ ",\"z\":" ++ num q.z ++
            ",\"used\":" ++ (t.last_used_operation (α := α)).elim "null" (operation_json s) ++ ",\"candidates\":[" ++ Rs.join (((t.operations (α := α)).toOption.getD #[]).map (operation_json s)) "," ++
            "],\"src_lonlat\":" ++ lonlat s src input n ++ ",\"dst_lonlat\":" ++ lonlat s dst q n ++ "}")) := by
    intro input
    cases s.transformer src dst n with
    | error e => rfl
    | ok t =>
      simp only
      cases t.forward input with
      | error e => rfl
      | ok q => simp only; cases t.last_used_operation (α := α) <;> rfl
  cases c with
  | none =>
    cases d with
    | none => exact last _
    | some v => simp only; cases number (α := α) v with
                | none => rfl
                | some t => exact last _
  | some w =>
    simp only
    cases number (α := α) w with
    | none => rfl
    | some z =>
      cases d with
      | none => exact last _
      | some v => simp only; cases number (α := α) v with
                  | none => rfl
                  | some t => exact last _

/-! ## Many conversions -/

/-- The three numbers of a point, eight bytes each; no point is three times `NaN`. -/
def u4_point_bytes (q : Option (Gen.api.point.Point α)) : List Int :=
  let q := q.getD (Gen.api.point.Point.xyz Num.nan Num.nan Num.nan)
  (Gen.outside.number_bytes (α := α) q.x).toList ++ (Gen.outside.number_bytes (α := α) q.y).toList ++ (Gen.outside.number_bytes (α := α) q.z).toList

/-- The results put back on the lines: a line that held a point takes the next result, another line has none. -/
def u4_spread {β : Type} : List Bool → List β → List (Option β)
  | [], _ => []
  | true :: v, r => r.head? :: u4_spread v r.tail
  | false :: v, r => none :: u4_spread v r

/-- The refusals of a batch, before a line is read: both CRS are needed, and a transformer between them. -/
theorem u4_api_batch_refused (s : State α) (p : Array (String × String)) (body : String) :
    (Rs.mapGet p "src" = none ∨ Rs.mapGet p "dst" = none → batch s p body = error (α := α) "src and dst are required") ∧
    ∀ src dst e, Rs.mapGet p "src" = some src → Rs.mapGet p "dst" = some dst → s.transformer src dst (u4_net p) = .error e → batch s p body = error (α := α) e := by
  refine ⟨fun h => ?_, fun src dst e h1 h2 h3 => ?_⟩
  · unfold batch
    rcases h with h | h
    · simp only [h, Id.run]; rfl
    · cases k : Rs.mapGet p "src" <;> simp only [h, k, Id.run] <;> rfl
  · unfold batch
    simp only [h1, h2, u4_net_eq, h3, Id.run]; rfl

private theorem u4_batch_out (valid : Array Bool) (points : Array (Gen.api.point.Point α)) (f : Bool → Array Int × Array (Gen.api.point.Point α) → Id (ForInStep (Array Int × Array (Gen.api.point.Point α))))
    (h : ∀ ok s, f ok s = ForInStep.yield (s.1 ++ (u4_point_bytes (if ok = true then Rs.getO s.2 0 else none)).toArray, if ok = true then Rs.slice s.2 1 (Int.ofNat s.2.size) else s.2)) :
    (forIn (m := Id) valid (#[], points) f).1 = ((u4_spread valid.toList points.toList).flatMap u4_point_bytes).toArray := by
  rw [u4_api_loop f _ h]
  have go : ∀ (l : List Bool) (out : Array Int) (pts : Array (Gen.api.point.Point α)), (l.foldl (fun (s : Array Int × Array (Gen.api.point.Point α)) ok =>
      (s.1 ++ (u4_point_bytes (if ok = true then Rs.getO s.2 0 else none)).toArray, if ok = true then Rs.slice s.2 1 (Int.ofNat s.2.size) else s.2)) (out, pts)).1.toList =
      out.toList ++ (u4_spread l pts.toList).flatMap u4_point_bytes := by
    intro l
    induction l with
    | nil => intro out pts; simp [u4_spread]
    | cons b l ih =>
      intro out pts
      rw [List.foldl_cons, ih]
      cases b with
      | false => simp [u4_spread]
      | true =>
        have e1 : (Rs.slice pts 1 (Int.ofNat pts.size)).toList = pts.toList.tail := by
          simp [Rs.slice]
        have e2 : Rs.getO pts 0 = pts.toList.head? := by
          simp [Rs.getO, List.head?_eq_getElem?]
        simp only [ite_true, e1, e2, u4_spread, List.flatMap_cons, Array.toList_append, List.append_assoc]
  apply Array.toList_inj.mp
  rw [go]; simp

/-- Points converted one at a time: a point that fails becomes three `NaN`, and gives one message with its line, counted from 1, while there are fewer than 50. -/
def u4_each (t : Gen.api.transformer.Transformer α) : List (Gen.api.point.Point α) → List Int → Array String → Array String × List (Gen.api.point.Point α)
  | p :: ps, line :: lines, errors => match t.forward p with
    | .ok q => ((u4_each t ps lines errors).1, q :: (u4_each t ps lines errors).2)
    | .error e =>
      let errors := if errors.size < 50 then errors.push ("{\"line\":" ++ toString (line + 1) ++ ",\"error\":" ++ js (α := α) ((e.fmt (α := α) "").toOption.getD "") ++ "}") else errors
      ((u4_each t ps lines errors).1, Gen.api.point.Point.xyz (α := α) Num.nan Num.nan Num.nan :: (u4_each t ps lines errors).2)
  | ps, _, errors => (errors, ps)

private def u4_each_step (t : Gen.api.transformer.Transformer α) (lines : Array Int) (s : Array String × Array (Gen.api.point.Point α)) (k : Int) : Array String × Array (Gen.api.point.Point α) :=
  match t.forward (Rs.idx s.2 k) with
  | .ok q => (s.1, Rs.setIdx s.2 k q)
  | .error e => (if Int.ofNat s.1.size < 50 then s.1.push ("{\"line\":" ++ toString (Rs.idx lines k + 1) ++ ",\"error\":" ++ js (α := α) ((e.fmt (α := α) "").toOption.getD "") ++ "}") else s.1,
      Rs.setIdx s.2 k (Gen.api.point.Point.xyz (α := α) Num.nan Num.nan Num.nan))

private theorem u4_each_go (t : Gen.api.transformer.Transformer α) : ∀ (ps : List (Gen.api.point.Point α)) (ls : List Int) (done : List (Gen.api.point.Point α)) (gone : List Int) (errs : Array String), done.length = gone.length →
    (List.range' done.length (min ps.length ls.length)).foldl (fun st (k : ℕ) => u4_each_step t (gone ++ ls).toArray st (k : Int)) (errs, (done ++ ps).toArray) = ((u4_each t ps ls errs).1, (done ++ (u4_each t ps ls errs).2).toArray) := by
  intro ps
  induction ps with
  | nil => intro ls done gone errs h; simp [u4_each]
  | cons p ps ih =>
    intro ls done gone errs h
    cases ls with
    | nil => simp [u4_each]
    | cons l ls =>
      have m : min (p :: ps).length (l :: ls).length = min ps.length ls.length + 1 := by simp
      have i1 : Rs.idx (done ++ p :: ps).toArray ((done.length : ℕ) : Int) = p := by simp [Rs.idx]
      have i2 : Rs.idx (gone ++ l :: ls).toArray ((done.length : ℕ) : Int) = l := by simp [Rs.idx, h]
      have i3 : ∀ v, Rs.setIdx (done ++ p :: ps).toArray ((done.length : ℕ) : Int) v = (done ++ [v] ++ ps).toArray := by intro v; simp [Rs.setIdx]
      have next : ∀ (v : Gen.api.point.Point α) (errs : Array String), (List.range' (done.length + 1) (min ps.length ls.length)).foldl (fun st (k : ℕ) => u4_each_step t (gone ++ l :: ls).toArray st (k : Int)) (errs, (done ++ [v] ++ ps).toArray) =
          ((u4_each t ps ls errs).1, (done ++ v :: (u4_each t ps ls errs).2).toArray) := by
        intro v errs
        have := ih ls (done ++ [v]) (gone ++ [l]) errs (by simp [h])
        simpa using this
      rw [m, List.range'_succ, List.foldl_cons]
      cases k : t.forward p with
      | ok q =>
        have e : u4_each_step t (gone ++ l :: ls).toArray (errs, (done ++ p :: ps).toArray) (done.length : Int) = (errs, (done ++ [q] ++ ps).toArray) := by
          simp only [u4_each_step, i1, k, i3]
        rw [e, next]; simp only [u4_each, k]
      | error x =>
        have e : u4_each_step t (gone ++ l :: ls).toArray (errs, (done ++ p :: ps).toArray) (done.length : Int) =
            (if errs.size < 50 then errs.push ("{\"line\":" ++ toString (l + 1) ++ ",\"error\":" ++ js (α := α) ((x.fmt (α := α) "").toOption.getD "") ++ "}") else errs, (done ++ [Gen.api.point.Point.xyz (α := α) Num.nan Num.nan Num.nan] ++ ps).toArray) := by
          simp only [u4_each_step, i1, i2, k, i3]
          have : (Int.ofNat errs.size < 50) ↔ errs.size < 50 := by simp
          simp only [this]
        rw [e, next]; simp only [u4_each, k]

private theorem u4_each_loop (t : Gen.api.transformer.Transformer α) (points : Array (Gen.api.point.Point α)) (lines : Array Int) (errs : Array String)
    (f : Int → Array String × Array (Gen.api.point.Point α) → Id (ForInStep (Array String × Array (Gen.api.point.Point α)))) (h : ∀ k s, f k s = ForInStep.yield (u4_each_step t lines s k)) :
    forIn (m := Id) (Rs.rangeI 0 (Rs.imin (Int.ofNat points.size) (Int.ofNat lines.size))) (errs, points) f = ((u4_each t points.toList lines.toList errs).1, (u4_each t points.toList lines.toList errs).2.toArray) := by
  rw [u4_api_loop f _ h]
  have e : (Rs.rangeI 0 (Rs.imin (Int.ofNat points.size) (Int.ofNat lines.size))).toList = (List.range' 0 (min points.size lines.size)).map fun k : ℕ => (k : Int) := by
    have : (min (points.size : Int) (lines.size : Int)).toNat = min points.size lines.size := by omega
    simp [Rs.rangeI, Rs.imin, this, List.range_eq_range']
  rw [e, List.foldl_map]
  have := u4_each_go t points.toList lines.toList [] [] errs rfl
  simpa using this

/-- The answer of a batch: for each line 24 bytes, those of its result or three `NaN`; and a header with the messages, the operation used and the times. The times are values of the outside. -/
def u4_batch_answer (s : State α) (t : Gen.api.transformer.Transformer α) (path : String) (valid : Array Bool) (errors : Array String) (points : List (Gen.api.point.Point α)) : Reply :=
  { status := "200 OK", content_type := "application/octet-stream", body := ((u4_spread valid.toList points).flatMap u4_point_bytes).toArray,
    extra := "X-Proj-Batch: " ++ header_value (α := α) ("{\"errors\":[" ++ Rs.join errors "," ++ "],\"used\":" ++ (t.last_used_operation (α := α)).elim "null" (operation_json s) ++
      ",\"timing\":{\"path\":\"" ++ path ++ "\",\"points\":" ++ toString (Int.ofNat valid.size) ++ ",\"parse_ms\":" ++ millis (α := α) (Rs.World.elapsed 0) ++
      ",\"transform_ms\":" ++ millis (α := α) (Rs.World.elapsed 1 - Rs.World.elapsed 0) ++ ",\"serialize_ms\":" ++ millis (α := α) (Rs.World.elapsed 2 - Rs.World.elapsed 1) ++ "}}") ++ "\r\n" }

/-- The answer to a batch. The points are converted together; when the query says `mode=scalar`, or when that conversion fails, each is converted alone and a point that fails becomes three `NaN` with a message. -/
theorem u4_api_batch (s : State α) (p : Array (String × String)) (body src dst : String) (t : Gen.api.transformer.Transformer α)
    (h1 : Rs.mapGet p "src" = some src) (h2 : Rs.mapGet p "dst" = some dst) (h3 : s.transformer src dst (u4_net p) = .ok t) :
    let r := parse_batch body ((Rs.mapGet p "t").bind fun v => number (α := α) v) #[]
    let lines := ((r.1.2.toList.zipIdx.filter (·.1)).map fun x => ((x.2 : ℕ) : Int))
    let alone := u4_each t r.1.1.toList lines r.2
    (∀ q, Rs.mapGet p "mode" ≠ some "scalar" → t.forward_slice r.1.1 = .ok q → batch s p body = u4_batch_answer s t "slice" r.1.2 r.2 q.toList) ∧
    ((Rs.mapGet p "mode" = some "scalar" ∨ ∃ e, t.forward_slice r.1.1 = .error e) → batch s p body = u4_batch_answer s t "scalar" r.1.2 alone.1 alone.2) := by
  intro r lines alone
  have hl : (((r.1.2.mapIdx fun k x => ((k : Int), x)).filter (fun ((_, ok) : (Int × Bool)) => ok)).map (fun ((i, _) : (Int × Bool)) => i)).toList = lines := by
    simp only [lines, Array.toList_map, Array.toList_filter, Array.toList_mapIdx, List.mapIdx_eq_zipIdx_map, List.filter_map, List.map_map]
    rfl
  have used : (Option.map (fun op => operation_json s op) (t.last_used_operation (α := α))).getD "null" = (t.last_used_operation (α := α)).elim "null" (operation_json s) := by
    cases t.last_used_operation (α := α) <;> rfl
  have hm : (Option.map (fun (m : String) => decide (m = "scalar")) (Rs.mapGet p "mode")).getD false = decide (Rs.mapGet p "mode" = some "scalar") := by
    cases k : Rs.mapGet p "mode" with
    | none => rfl
    | some m => simp
  have body3 : ∀ (q : Gen.api.point.Point α) (out : Array Int), (forIn (m := Id) #[q.x, q.y, q.z] out fun v o => ForInStep.yield (o ++ Gen.outside.number_bytes (α := α) v)) = out ++ (u4_point_bytes (some q)).toArray := by
    intro q out
    rw [u4_api_loop _ (fun o v => o ++ Gen.outside.number_bytes (α := α) v) (fun _ _ => rfl)]
    apply Array.toList_inj.mp
    simp [u4_point_bytes]
  constructor
  · intro q hm' hq
    have hm : (Option.map (fun (m : String) => decide (m = "scalar")) (Rs.mapGet p "mode")).getD false = false := by rw [hm]; exact decide_eq_false hm'
    unfold batch
    simp only [h1, h2, u4_net_eq, h3, Id.run, pure, bind, hm]
    simp only [show parse_batch body ((Rs.mapGet p "t").bind fun v => number (α := α) v) #[] = r from rfl, hq, Except.map, Except.toOption, Option.isSome, Bool.not_false, not_true_eq_false, ite_true, ite_false, used]
    rw [u4_batch_out]
    · rfl
    · intro ok s
      cases ok <;> simp only [body3, ite_true, ite_false, Bool.false_eq_true] <;> rfl
  · intro hh
    unfold batch
    simp only [h1, h2, u4_net_eq, h3, Id.run, pure, bind, hm]
    simp only [show parse_batch body ((Rs.mapGet p "t").bind fun v => number (α := α) v) #[] = r from rfl, used]
    by_cases k : Rs.mapGet p "mode" = some "scalar"
    · simp only [k, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, not_false_eq_true, ite_true, not_true_eq_false]
      rw [u4_each_loop, u4_batch_out]
      · rw [hl]; rfl
      · intro ok s
        cases ok <;> simp only [body3, ite_true, ite_false, Bool.false_eq_true] <;> rfl
      · intro k s
        simp only [u4_each_step]
        cases t.forward (Rs.idx s.2 k) with
        | ok q => rfl
        | error e => simp only; split <;> rfl
    · obtain ⟨e, he⟩ := hh.resolve_left k
      simp only [k, decide_false, Bool.not_false, ite_true, he, Except.map, Except.toOption, Option.isSome, Bool.false_eq_true, not_false_eq_true]
      rw [u4_each_loop, u4_batch_out]
      · rw [hl]; rfl
      · intro ok s
        cases ok <;> simp only [body3, ite_true, ite_false, Bool.false_eq_true] <;> rfl
      · intro k s
        simp only [u4_each_step]
        cases t.forward (Rs.idx s.2 k) with
        | ok q => rfl
        | error e => simp only; split <;> rfl

end ProjModel
