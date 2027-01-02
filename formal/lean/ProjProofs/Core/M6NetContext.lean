import ProjProofs.LemmasC
import ProjModel.Gen.network.s02
import ProjModel.Gen.network.s04

/-! # `network`: the settings a context reads

These hold over any `Num`: no real number is involved. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.M6NetContext

open Gen.network LotC

variable {α : Type} [Num α]

/-- What `proj.ini` cannot change: the directories, the certificates, the callbacks, the copies; and what the
environment has set (`skip`). -/
structure Kept (skip : IniSkip) (c d : GridContext α) : Prop where
  search_paths : d.search_paths = c.search_paths
  cache_dir : d.cache_dir = c.cache_dir
  cache_path : d.cache_path = c.cache_path
  ca_bundle : d.ca_bundle = c.ca_bundle
  hermetic : d.hermetic = c.hermetic
  callbacks : d.callbacks = c.callbacks
  file_api : d.file_api = c.file_api
  file_finder : d.file_finder = c.file_finder
  network : skip.network = true → d.enabled = c.enabled
  endpoint : skip.endpoint = true → d.endpoint = c.endpoint
  only_best : skip.only_best = true → d.only_best_default = c.only_best_default

theorem Kept.rfl' (skip : IniSkip) (c : GridContext α) : Kept skip c c := by constructor <;> intros <;> rfl

/-- The size of the copies is none (no limit) or at least a megabyte, the time to live fits 32 bits. -/
def Sound (c : GridContext α) : Prop :=
  (∀ b, c.cache_max_bytes = some b → 1024 * 1024 ≤ b ∧ b ≤ 2 ^ 64 - 1) ∧
    -(2 ^ 31) ≤ c.cache_ttl_seconds ∧ c.cache_ttl_seconds ≤ 2 ^ 31 - 1

theorem parseInt_range (lo hi : Int) (s : String) (n : Int) (h : (Rs.parseInt lo hi s).toOption = some n) : lo ≤ n ∧ n ≤ hi := by
  unfold Rs.parseInt at h
  dsimp only at h
  split at h
  · split at h
    · next hb => cases h; exact hb
    · cases h
  · cases h

theorem size_sound (v : String) (b : Int)
    (h : Option.map (fun (megabytes : Int) => Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (megabytes * ((1024 : Int) * (1024 : Int)))))
      ((Rs.parseInt 0 (2 ^ 64 - 1) v).toOption.filter (fun (megabytes : Int) => decide (megabytes > (0 : Int)))) = some b) :
    1024 * 1024 ≤ b ∧ b ≤ 2 ^ 64 - 1 := by
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 h
  have : 0 < m := by have := Option.filter_eq_some_iff.1 hm; simpa using this.2
  unfold Rs.imax Rs.imin
  omega

theorem ttl_sound (v : String) : -(2 ^ 31) ≤ (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) v).toOption.getD (0 : Int) ∧
    (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) v).toOption.getD (0 : Int) ≤ 2 ^ 31 - 1 := by
  cases h : (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) v).toOption with
  | none => simp
  | some n => exact parseInt_range _ _ _ _ h

theorem ini_loop (text : String) (ctx : GridContext α) (skip : IniSkip) :
    Kept skip ctx (apply_ini (α := α) text ctx skip) ∧ (Sound ctx → Sound (apply_ini (α := α) text ctx skip)) := by
  unfold apply_ini
  simp only [bind_pure]
  refine array_inv _ ctx _ (fun _ s => Kept skip ctx s ∧ (Sound ctx → Sound s)) (fun s => Kept skip ctx s ∧ (Sound ctx → Sound s))
    ⟨Kept.rfl' _ _, id⟩ (fun s h => h) ?_
  intro i hi s hs
  right
  split
  · exact ⟨s, rfl, hs⟩
  split
  · next key value _ =>
    have keep : ∀ (s' : GridContext α), Kept skip s s' → (Sound s → Sound s') → Kept skip ctx s' ∧ (Sound ctx → Sound s') := by
      rintro s' ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ h2
      obtain ⟨⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩, hs2⟩ := hs
      exact ⟨⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5, a6.trans b6, a7.trans b7, a8.trans b8,
        fun h => (a9 h).trans (b9 h), fun h => (a10 h).trans (b10 h), fun h => (a11 h).trans (b11 h)⟩, fun h => h2 (hs2 h)⟩
    generalize Rs.trim value = v
    generalize Rs.trim key = k
    by_cases k1 : k = "cdn_endpoint"
    · subst k1
      cases e : skip.endpoint
      · simp only [e, Bool.false_eq_true, not_false_eq_true, ite_true]
        exact ⟨_, rfl, keep _ (by constructor <;> intros <;> first | rfl | simp_all) id⟩
      · simp only [e, not_true_eq_false, ite_false, String.reduceEq, imp_self]
        exact ⟨_, rfl, keep _ (Kept.rfl' _ _) id⟩
    by_cases k2 : k = "network"
    · subst k2
      cases e : skip.network
      · simp only [e, Bool.false_eq_true, not_false_eq_true, ite_true, String.reduceEq, imp_self]
        exact ⟨_, rfl, keep _ (by constructor <;> intros <;> first | rfl | simp_all) id⟩
      · simp only [e, not_true_eq_false, ite_false, String.reduceEq, imp_self]
        exact ⟨_, rfl, keep _ (Kept.rfl' _ _) id⟩
    by_cases k3 : k = "cache_enabled"
    · subst k3
      simp only [String.reduceEq, imp_self]
      exact ⟨_, rfl, keep _ (by constructor <;> intros <;> rfl) id⟩
    by_cases k4 : k = "cache_size_MB"
    · subst k4
      simp only [String.reduceEq, imp_self]
      exact ⟨_, rfl, keep _ (by constructor <;> intros <;> rfl) fun h => ⟨fun b hb => size_sound _ b hb, h.2⟩⟩
    by_cases k5 : k = "cache_ttl_sec"
    · subst k5
      simp only [String.reduceEq, imp_self]
      exact ⟨_, rfl, keep _ (by constructor <;> intros <;> rfl) fun h => ⟨h.1, ttl_sound _⟩⟩
    by_cases k6 : k = "only_best_default"
    · subst k6
      cases e : skip.only_best
      · simp only [e, Bool.false_eq_true, not_false_eq_true, ite_true, String.reduceEq, imp_self]
        exact ⟨_, rfl, keep _ (by constructor <;> intros <;> first | rfl | simp_all) id⟩
      · simp only [e, not_true_eq_false, ite_false, String.reduceEq, imp_self]
        exact ⟨_, rfl, keep _ (Kept.rfl' _ _) id⟩
    simp only [k1, k2, k3, k4, k5, k6, imp_self]
    exact ⟨_, rfl, keep _ (Kept.rfl' _ _) id⟩
  · exact ⟨s, rfl, hs⟩

/-- `proj.ini` changes only the network, the address of the server, the rule of the best operation, and the size, the
life and the use of the copies; and none of the first three when the environment has set it. -/
theorem m6_ini_keeps (text : String) (ctx : GridContext α) (skip : IniSkip) :
    Kept skip ctx (apply_ini (α := α) text ctx skip) := (ini_loop text ctx skip).1

/-- Whatever `proj.ini` says, a copy on disk is limited to nothing or to a megabyte at least: `cache_size_MB = 0`, a
negative size or a word mean no limit. -/
theorem m6_ini_sound (text : String) (ctx : GridContext α) (skip : IniSkip) (h : Sound ctx) :
    Sound (apply_ini (α := α) text ctx skip) := (ini_loop text ctx skip).2 h

/-- What the environment has set. -/
def env_skip (α : Type) [Num α] : IniSkip :=
  ⟨(nonempty_env (α := α) "PROJ_NETWORK").isSome, (nonempty_env (α := α) "PROJ_NETWORK_ENDPOINT").isSome,
    (Gen.outside.var_os (α := α) "PROJ_ONLY_BEST_DEFAULT").isSome⟩

def start (paths : Array String) (dir : Option String) : GridContext α :=
  { GridContext.defaults (α := α) paths dir with
    only_best_default := only_best_from_env (α := α) (Gen.outside.var_os (α := α) "PROJ_ONLY_BEST_DEFAULT") }

/-- The fields that count here: what the environment says wins over `proj.ini`, whose words count when it says nothing. -/
theorem load_shape (paths : Array String) (dir : Option String) : ∃ c : GridContext α,
    Kept (env_skip α) (start paths dir) c ∧ Sound c ∧
    GridContext.load_with (α := α) paths dir =
      { c with
        enabled := ((nonempty_env (α := α) "PROJ_NETWORK").map (truthy (α := α))).getD c.enabled
        endpoint := if ((nonempty_env (α := α) "PROJ_NETWORK_ENDPOINT").getD c.endpoint).isEmpty = true then CDN_ENDPOINT (α := α)
          else (nonempty_env (α := α) "PROJ_NETWORK_ENDPOINT").getD c.endpoint } := by
  have h0 : Sound (start paths dir : GridContext α) := by
    constructor
    · intro b hb
      cases hb
      simp [DEFAULT_CACHE_MAX_BYTES]
    · simp [start, GridContext.defaults, DEFAULT_CACHE_TTL_SECONDS, Gen.network_cache.DEFAULT_TTL_SECONDS]
  unfold GridContext.load_with
  simp only [id_run, id_pure]
  rw [show ({ GridContext.defaults (α := α) paths dir with
    only_best_default := only_best_from_env (α := α) (Gen.outside.var_os (α := α) "PROJ_ONLY_BEST_DEFAULT") } : GridContext α)
      = start paths dir from rfl]
  cases read_proj_ini (α := α) (start paths dir) with
  | none =>
    refine ⟨_, Kept.rfl' _ _, h0, ?_⟩
    dsimp only
    cases nonempty_env (α := α) "PROJ_NETWORK" <;> cases nonempty_env (α := α) "PROJ_NETWORK_ENDPOINT" <;>
      dsimp only [Option.map, Option.getD] <;> split <;> rfl
  | some text =>
    refine ⟨_, m6_ini_keeps text _ (env_skip α), m6_ini_sound text _ (env_skip α) h0, ?_⟩
    dsimp only
    rw [show (IniSkip.mk (nonempty_env (α := α) "PROJ_NETWORK").isSome (nonempty_env (α := α) "PROJ_NETWORK_ENDPOINT").isSome
      (Gen.outside.var_os (α := α) "PROJ_ONLY_BEST_DEFAULT").isSome) = env_skip α from rfl]
    generalize apply_ini (α := α) text (start paths dir) (env_skip α) = c
    cases nonempty_env (α := α) "PROJ_NETWORK" <;> cases nonempty_env (α := α) "PROJ_NETWORK_ENDPOINT" <;>
      dsimp only [Option.map, Option.getD] <;> split <;> rfl

/-- A loaded context always has an address to download from, whatever the environment and `proj.ini` say. -/
theorem m6_load_endpoint (paths : Array String) (dir : Option String) : (GridContext.load_with (α := α) paths dir).endpoint ≠ "" := by
  obtain ⟨c, -, -, h⟩ := load_shape (α := α) paths dir
  rw [h]
  dsimp only
  split
  · simp [CDN_ENDPOINT]
  · next e => simpa using e

/-- The network is off by default: it is on only if `PROJ_NETWORK` says so, or `proj.ini` when that variable is not set. -/
theorem m6_load_network (paths : Array String) (dir : Option String) (v : String)
    (h : nonempty_env (α := α) "PROJ_NETWORK" = some v) :
    (GridContext.load_with (α := α) paths dir).enabled = truthy (α := α) v := by
  obtain ⟨c, -, -, e⟩ := load_shape (α := α) paths dir
  rw [e, h]; rfl

/-- `PROJ_NETWORK_ENDPOINT` wins over `cdn_endpoint` of `proj.ini`. -/
theorem m6_load_endpoint_env (paths : Array String) (dir : Option String) (v : String)
    (h : nonempty_env (α := α) "PROJ_NETWORK_ENDPOINT" = some v) :
    (GridContext.load_with (α := α) paths dir).endpoint = v := by
  obtain ⟨c, -, -, e⟩ := load_shape (α := α) paths dir
  have hv : v.isEmpty = false := by
    have := (Option.filter_eq_some_iff.1 h).2; simpa using this
  rw [e, h]; simp [hv]

/-- What the caller gives is kept: its search paths and its directory; a loaded context is never hermetic, has no
callback, and its copies are limited to nothing or to a megabyte at least. -/
theorem m6_load_keeps (paths : Array String) (dir : Option String) :
    let c := GridContext.load_with (α := α) paths dir
    c.search_paths = paths ∧ c.cache_dir = dir ∧ c.hermetic = false ∧ c.callbacks = none ∧ c.ca_bundle = none ∧ Sound c := by
  obtain ⟨c, k, s, e⟩ := load_shape (α := α) paths dir
  dsimp only
  rw [e]
  exact ⟨k.search_paths, k.cache_dir, k.hermetic, k.callbacks, k.ca_bundle, s⟩

/-! ## What a context answers -/

/-- A context reads a remote file with the callbacks of the caller when there are some, the network off included; with
the ones of the crate when the network is on; else not at all. -/
theorem m6_reading_callbacks (c : GridContext α) :
    (∀ k, c.callbacks = some k → c.reading_callbacks (α := α) = some k) ∧
      (c.reading_callbacks (α := α) = none ↔ c.callbacks = none ∧ c.enabled = false) := by
  unfold GridContext.reading_callbacks
  constructor
  · intro k h; simp [h]
  · cases c.callbacks <;> cases c.enabled <;> simp

/-- A hermetic context writes only in a directory it was given; any other one has always a place to write. -/
theorem m6_writable_directory (c : GridContext α) :
    c.writable_directory (α := α) = match c.cache_dir with
      | some dir => some dir
      | none => if c.hermetic = true then none else some (Gen.datadir.user_directory (α := α)) := by
  unfold GridContext.writable_directory
  cases c.cache_dir <;> cases c.hermetic <;> rfl

/-- No copy is kept when the copies are off, nor by a hermetic context with neither a file nor a directory for them;
else there is one, with the limits of the context. -/
theorem m6_chunk_cache (c : GridContext α) :
    (c.chunk_cache (α := α) = none ↔ c.cache_enabled = false ∨ (c.cache_path = none ∧ c.cache_dir = none ∧ c.hermetic = true)) ∧
      ∀ s, c.chunk_cache (α := α) = some s → s.max_bytes = c.cache_max_bytes ∧ s.ttl_seconds = c.cache_ttl_seconds ∧
        ∀ p, c.cache_path = some p → s.path = p := by
  unfold GridContext.chunk_cache
  simp only [m6_writable_directory]
  constructor
  · cases c.cache_enabled <;> cases c.cache_path <;> cases c.cache_dir <;> cases c.hermetic <;> simp
  · intro s
    cases c.cache_enabled <;> cases c.cache_path <;> cases c.cache_dir <;> cases c.hermetic <;> simp <;> rintro rfl <;> simp

/-- Suspending the network changes nothing else, and never turns it on. -/
theorem m6_suspended (c : GridContext α) :
    (suspended (α := α) c = c ∨ suspended (α := α) c = { c with enabled := false }) ∧
      suspended (α := α) (suspended (α := α) c) = suspended (α := α) c := by
  unfold suspended
  simp only [id_run, id_pure]
  split <;> simp

end ProjModel.M6NetContext
