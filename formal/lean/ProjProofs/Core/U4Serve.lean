import ProjProofs.Reals
import ProjModel.Gen.bin.serve

/-! # The answers of `proj-rs serve` -/

namespace ProjModel

open Gen.bin.serve

private theorem u4_serve_loop {β σ : Type} (f : β → σ → Id (ForInStep σ)) (g : σ → β → σ) (h : ∀ a s, f a s = ForInStep.yield (g s a)) (l : Array β) (s : σ) :
    forIn (m := Id) l s f = l.toList.foldl g s := by
  simp only [← Array.forIn_toList]
  induction l.toList generalizing s with
  | nil => rfl
  | cons a l ih => simp only [List.forIn_cons, bind, h, List.foldl_cons]; exact ih _

variable {α : Type} [Num α]

/-! ## Replies and routes -/

/-- The three replies: a status, a type and a body without another header; JSON with status 200; an error with status 400 and the message as a JSON string. -/
theorem u4_serve_replies (status kind text : String) (body : Array Int) :
    reply (α := α) status kind body = { status := status, content_type := kind, body := body, extra := "" } ∧
    json (α := α) text = { status := "200 OK", content_type := "application/json; charset=utf-8", body := Rs.bytes text, extra := "" } ∧
    error (α := α) text = { status := "400 Bad Request", content_type := "application/json; charset=utf-8", body := Rs.bytes ("{\"error\":" ++ js (α := α) text ++ "}"), extra := "" } :=
  ⟨rfl, rfl, rfl⟩

/-- Each path of the server and what answers it. Any other path gets 404 and `not found`: no path is a file name. -/
theorem u4_serve_route (s : State α) (path : String) (p : Array (String × String)) :
    (∀ q ∈ ["/", "/index.html"], route s q p = { status := "200 OK", content_type := "text/html; charset=utf-8", body := Rs.bytes (PAGE (α := α)), extra := "" }) ∧
    route s "/api/status" p = json (α := α) (status s) ∧ route s "/api/crs" p = json (α := α) (crs_list s p) ∧ route s "/api/crs/info" p = crs_info s p ∧
    route s "/api/transform" p = transform s p ∧ route s "/api/grids" p = json (α := α) (local_grids s) ∧ route s "/api/geoid" p = geoid s p ∧
    route s "/api/grids/remote" p = remote_grids s p ∧ route s "/api/grids/download" p = download_grid s p ∧
    (path ∉ ["/", "/index.html", "/api/status", "/api/crs", "/api/crs/info", "/api/transform", "/api/grids", "/api/geoid", "/api/grids/remote", "/api/grids/download"] →
      route s path p = { status := "404 Not Found", content_type := "text/plain; charset=utf-8", body := Rs.bytes "not found", extra := "" }) := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> rfl
  · intro h
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    unfold route
    split <;> first | rfl | (rename_i e; exact absurd e (by assumption)) | contradiction

/-- Without the network feature the two routes of the grids on the network give one error, whatever is asked. -/
theorem u4_serve_without_network (s : State α) (p : Array (String × String)) :
    remote_grids_without_network s p = error (α := α) "proj-rs was built without the `network` feature" ∧
    download_grid_without_network s p = error (α := α) "proj-rs was built without the `network` feature" := ⟨rfl, rfl⟩

/-- The browser is started on the address; when it does not start, one line on the error stream asks to open it by hand. -/
theorem u4_serve_open_browser (url : String) (err : Gen.outside.Sink) :
    open_browser (α := α) url err = if Rs.World.spawned "xdg-open" #[url] = true then err else err.print (α := α) ("proj-rs serve: open " ++ url ++ " in a browser\n") := by
  unfold open_browser
  simp only [Id.run, pure, Bool.false_eq_true, ite_false]
  show (if ¬ Rs.World.spawned "xdg-open" #[url] = true then _ else _) = _
  cases Rs.World.spawned "xdg-open" #[url] <;> rfl

/-! ## The state of the server -/

/-- A context of the server has the directories, the user directory and the endpoint of the environment; the network and its cache are on together, or off. -/
theorem u4_serve_context_like (env : Gen.api.context.Context α) (n : Gen.api.context.Network) :
    context_like env n = { legacy := Gen.context.Context.new (α := α), net := { Gen.network.GridContext.load_with (α := α) (env.search_paths (α := α)) (some (env.user_directory (α := α))) with enabled := decide (n = .Enabled), cache_enabled := decide (n = .Enabled), endpoint := env.endpoint (α := α) } } := by
  unfold context_like
  simp only [Id.run, pure, bind]
  rw [u4_serve_loop _ (fun b path => Gen.api.context.ContextBuilder.search_path (α := α) b path) (fun _ _ => rfl)]
  have go : ∀ (l : List String) (b : Gen.api.context.ContextBuilder), l.foldl (fun b path => Gen.api.context.ContextBuilder.search_path (α := α) b path) b = { b with search_paths := b.search_paths ++ l.toArray } := by
    intro l
    induction l with
    | nil => intro b; simp
    | cons a l ih => intro b; rw [List.foldl_cons, ih, show Gen.api.context.ContextBuilder.search_path (α := α) b a = { b with search_paths := b.search_paths.push a } from rfl]; simp
  rw [go]
  cases n <;> simp [Gen.api.context.ContextBuilder.build, Gen.api.context.ContextBuilder.user_directory', Gen.api.context.ContextBuilder.endpoint', Gen.api.context.ContextBuilder.network',
    Gen.api.context.ContextBuilder.cache', Gen.api.context.Context.builder, Id.run, pure]

/-- The state the server starts with: both contexts from the environment, one without the network and one with it, no transformer, no download and no grid seen. The list of CRS is empty when the catalog cannot be read. -/
theorem u4_serve_state (env : Gen.api.context.Context α) (s : State α) :
    (Built.new env).offline = context_like env .Disabled ∧ (Built.new env).online = context_like env .Enabled ∧ (Built.new env).downloads = 0 ∧ (Built.new env).transformers = #[] ∧
    s.built' (α := α) = s.built ∧ (State.new (α := α)).built = Built.new Gen.api.context.Context.from_environment ∧
    (State.new (α := α)).offline = context_like Gen.api.context.Context.from_environment .Disabled ∧ (State.new (α := α)).grids = #[] ∧
    (State.new (α := α)).catalog = (((Gen.api.context.Context.from_environment (α := α)).crs_catalog (α := α)).list (α := α) (Gen.api.catalog.CrsFilter.new (α := α))).toOption.getD #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- After a grid is downloaded, the server counts one more download and keeps no conversion of before, and its two contexts are made again. -/
theorem u4_serve_grids_changed (s : State α) :
    (s.grids_changed (α := α)).downloads = s.built.downloads + 1 ∧ (s.grids_changed (α := α)).transformers = #[] ∧
      (s.grids_changed (α := α)).offline = context_like s.offline .Disabled ∧ (s.grids_changed (α := α)).online = context_like s.offline .Enabled :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The transformer between two CRS: the one kept for these two names and this network, else a new one. A refusal names the CRS that does not read. The network is only used when it is asked for. -/
theorem u4_serve_transformer (s : State α) (src dst : String) (n : Gen.api.context.Network) :
    let said := fun e : Gen.api.error.Error => (e.fmt (α := α) "").toOption.getD ""
    let ctx := if n = .Enabled then s.built.online else s.built.offline
    s.transformer src dst n = match Rs.mapGet s.built.transformers (src, dst, n) with
      | some t => .ok t
      | none => match Gen.api.crs.Crs.from_user_input ctx src with
        | .error e => .error (src ++ " : " ++ said e)
        | .ok a => match Gen.api.crs.Crs.from_user_input ctx dst with
          | .error e => .error (dst ++ " : " ++ said e)
          | .ok b => match ((Gen.api.transformer.Transformer.builder a b).normalize_axis_order (α := α)).build (α := α) with
            | .error e => .error (said e)
            | .ok t => .ok t := by
  intro said ctx
  unfold State.transformer
  have hb : s.built' (α := α) = s.built := rfl
  simp only [hb, bind, Except.bind, pure, Except.pure, ite_true]
  cases Rs.mapGet s.built.transformers (src, dst, n) with
  | some t => rfl
  | none =>
    have hc : (match n with | .Enabled => s.built.online | _ => s.built.offline) = ctx := by simp only [ctx]; cases n <;> rfl
    simp only
    cases n <;> simp only [ctx, ite_true, reduceCtorEq, ite_false]
    all_goals
      cases Gen.api.crs.Crs.from_user_input (α := α) _ src with
      | error e => rfl
      | ok a =>
        simp only [Except.mapError]
        cases Gen.api.crs.Crs.from_user_input (α := α) _ dst with
        | error e => rfl
        | ok b =>
          simp only
          cases Gen.api.transformer.TransformerBuilder.build (α := α) _ with
          | error e => rfl
          | ok t => rfl

/-! ## The directories of the grids -/

private def u4_add_dir (out : Array String) (p : String) : Array String := if out.contains p = true then out else out.push p

private theorem u4_add_dirs : ∀ (l : List String) (out : Array String), out.toList.Nodup → (l.foldl u4_add_dir out).toList.Nodup ∧ (∀ p, p ∈ l.foldl u4_add_dir out ↔ p ∈ out ∨ p ∈ l) ∧
    ∀ q, out[0]? = some q → (l.foldl u4_add_dir out)[0]? = some q := by
  intro l
  induction l with
  | nil => intro out h; exact ⟨h, fun p => by simp, fun q h => h⟩
  | cons a l ih =>
    intro out h
    rw [List.foldl_cons]
    by_cases k : out.contains a = true
    · have e : u4_add_dir out a = out := by simp only [u4_add_dir, k, ite_true]
      rw [e]
      obtain ⟨h1, h2, h3⟩ := ih out h
      have k : a ∈ out := by simpa using k
      refine ⟨h1, fun p => ?_, h3⟩
      rw [h2]; simp only [List.mem_cons]
      constructor
      · rintro (h | h); exact .inl h; exact .inr (.inr h)
      · rintro (h | rfl | h); exact .inl h; exact .inl k; exact .inr h
    · have e : u4_add_dir out a = out.push a := by unfold u4_add_dir; rw [ite_eq_right k]
      have k : a ∉ out := by simpa using k
      rw [e]
      obtain ⟨h1, h2, h3⟩ := ih (out.push a) (by rw [Array.toList_push, List.nodup_append]; exact ⟨h, by simp, by intro x hx y hy; simp at hy; subst hy; rintro rfl; exact k (by simpa using hx)⟩)
      refine ⟨h1, fun p => ?_, fun q hq => h3 q ?_⟩
      · rw [h2]; simp only [Array.mem_push, List.mem_cons]; tauto
      · have : 0 < out.size := by
          rcases Nat.eq_zero_or_pos out.size with z | z
          · rw [Array.getElem?_eq_none (by omega)] at hq; cases hq
          · exact z
        rw [Array.getElem?_push_lt this, ← hq, Array.getElem?_eq_getElem this]

/-- The directories where the server looks for grids: the user directory first, then the search paths and the directories of `PROJ_DATA`, or of `PROJ_LIB` when `PROJ_DATA` is not set, without the empty ones. Each one once. -/
theorem u4_serve_grid_dirs (s : State α) :
    let env := ((Gen.outside.var_os (α := α) "PROJ_DATA").or (Gen.outside.var_os (α := α) "PROJ_LIB")).elim [] fun e => (Gen.outside.split_paths (α := α) e).toList
    (grid_dirs s).toList.Nodup ∧ (grid_dirs s)[0]? = some (s.offline.user_directory (α := α)) ∧
    ∀ p, p ∈ grid_dirs s ↔ p = s.offline.user_directory (α := α) ∨ p ∈ s.offline.search_paths (α := α) ∨ (p ∈ env ∧ p ≠ "") := by
  intro env
  have eq : grid_dirs s = ((s.offline.search_paths (α := α)).toList ++ env.filter fun p => !p.isEmpty).foldl u4_add_dir #[s.offline.user_directory (α := α)] := by
    unfold grid_dirs
    simp only [Id.run, pure, bind]
    rw [u4_serve_loop _ (fun out p => if (!p.isEmpty) = true then u4_add_dir out p else out), u4_serve_loop _ (fun out p => u4_add_dir out p), List.foldl_append, List.foldl_filter]
    · congr 1
      simp only [env]
      cases (Gen.outside.var_os (α := α) "PROJ_DATA").or (Gen.outside.var_os (α := α) "PROJ_LIB") <;> simp
    · intro p out
      unfold u4_add_dir
      generalize out.contains p = B
      cases B <;> rfl
    · intro p out
      unfold u4_add_dir
      generalize out.contains p = B
      generalize p.isEmpty = C
      cases C <;> cases B <;> rfl
  rw [eq]
  obtain ⟨h1, h2, h3⟩ := u4_add_dirs ((s.offline.search_paths (α := α)).toList ++ env.filter fun p => !p.isEmpty) #[s.offline.user_directory (α := α)] (by simp)
  refine ⟨h1, h3 _ (by simp), fun p => ?_⟩
  rw [h2]; simp

/-- A grid is local when PROJ finds its file by name, or when a directory of the grids has a file of this name. -/
theorem u4_serve_grid_is_local (s : State α) (name : String) : grid_is_local s name = true ↔
    (∃ g, Gen.info.grid_info (α := α) name = some g ∧ g.filename ≠ none) ∨ ∃ d ∈ grid_dirs s, Gen.outside.is_file (α := α) (Rs.pathJoin d name) = true := by
  unfold grid_is_local
  rw [Bool.or_eq_true, Array.any_eq_true']
  cases Gen.info.grid_info (α := α) name with
  | none => simp
  | some g => simp [Option.isSome_iff_ne_none]

end ProjModel
