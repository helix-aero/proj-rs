import ProjProofs.Reals
import ProjModel.Gen.names
import ProjModel.Gen.compat
import ProjModel.Gen.context.s01
import ProjModel.Gen.api.context.s05
import ProjModel.Gen.api.point
import ProjModel.Gen.datadir.s00
import ProjModel.Gen.proj.s05
import ProjModel.Gen.proj_meta.s06

/-! # Names, contexts, builders: what is set is what is read -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ProjModel.R5Settings

variable {α : Type} [Num α]

/-- A name space is known by its name and its separator: put together again they give it back, exactly when it is not the global one. The global one is called
"global", in itself. -/
theorem r5_name_space (s : Gen.names.NameSpace) :
    (Gen.names.NameSpace.new (α := α) (s.name' (α := α)) (s.separator' (α := α)) = s ↔ s.is_global (α := α) = false) ∧
      (s.is_global (α := α) = true → (s.name' (α := α)).name' (α := α) = "global" ∧
        (s.name' (α := α)).scope' (α := α) = Gen.names.NameSpace.global (α := α)) := by
  obtain ⟨n, sep⟩ := s
  cases n with
  | none =>
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun _ => ⟨rfl, rfl⟩⟩
    · unfold Gen.names.NameSpace.new at h
      injection h with h _
      cases h
    · cases h
  | some n => exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun h => by cases h⟩

/-- A name is known by its text and its name space, and it is written as its own text, without its name space. -/
theorem r5_local_name (n : Gen.names.LocalName) (before : String) :
    Gen.names.LocalName.new (α := α) (n.name' (α := α)) (some (n.scope' (α := α))) = n ∧
      Gen.names.LocalName.fmt (α := α) n before = .ok (before ++ n.name' (α := α)) := by
  obtain ⟨a, s⟩ := n
  exact ⟨rfl, rfl⟩

/-- The auxiliary databases of a context are those given to the builder, all of them, in the order they were given; nothing else moves. -/
theorem r5_auxiliary (paths : List String) (b : Gen.context.ContextBuilder) :
    let c := (paths.foldl (fun b p => b.auxiliary_database (α := α) p) b).build (α := α)
    c.auxiliary_database_paths (α := α) = b.settings.auxiliary ++ paths.toArray ∧ c.database_source (α := α) = (b.build (α := α)).database_source (α := α) ∧
      c.sqlite_vfs_name (α := α) = (b.build (α := α)).sqlite_vfs_name (α := α) ∧ c.init_rules (α := α) = (b.build (α := α)).init_rules (α := α) := by
  induction paths generalizing b with
  | nil => exact ⟨by simp [Gen.context.ContextBuilder.build, Gen.context.Context.auxiliary_database_paths], rfl, rfl, rfl⟩
  | cons p l ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih (b.auxiliary_database (α := α) p)
    refine ⟨?_, h2, h3, h4⟩
    simp only [List.foldl_cons]
    rw [h1]
    simp [Gen.context.ContextBuilder.auxiliary_database]

/-- The database, the rules of `+init` and the SQLite VFS given to a builder are those of the context, in whatever order they were given; a path is told for the
database exactly when it is a file. -/
theorem r5_builder (b : Gen.context.ContextBuilder) (s : Gen.context.DatabaseSource) (r : Gen.iso19111.json.InitRules) (v : Option String) :
    let c := (((b.database (α := α) s).init_rules (α := α) r).sqlite_vfs_name (α := α) v).build (α := α)
    c = (((b.sqlite_vfs_name (α := α) v).init_rules (α := α) r).database (α := α) s).build (α := α) ∧
      c.database_source (α := α) = s ∧ c.init_rules (α := α) = r ∧ c.sqlite_vfs_name (α := α) = v ∧
      ∀ p, c.database_path (α := α) = some p ↔ s = .File p := by
  cases v <;> cases s <;> refine ⟨rfl, rfl, rfl, rfl, fun p => ?_⟩ <;>
    simp [Gen.context.Context.database_path, Gen.context.ContextBuilder.build, Gen.context.ContextBuilder.database, Gen.context.ContextBuilder.init_rules,
      Gen.context.ContextBuilder.sqlite_vfs_name]

/-- The VFS set on a context is the one read; the last one wins, and setting the old one again gives the context back. -/
theorem r5_context_vfs (c : Gen.context.Context) (v w : Option String) :
    (c.set_sqlite_vfs_name (α := α) v).sqlite_vfs_name (α := α) = v ∧
      (c.set_sqlite_vfs_name (α := α) v).set_sqlite_vfs_name (α := α) w = c.set_sqlite_vfs_name (α := α) w ∧
      (c.set_sqlite_vfs_name (α := α) v).set_sqlite_vfs_name (α := α) (c.sqlite_vfs_name (α := α)) = c := by
  obtain ⟨⟨d, a, o, r⟩⟩ := c
  cases v <;> cases w <;> cases o <;> exact ⟨rfl, rfl, rfl⟩

/-- A context asked for in any of the three ways is the same one, and reads nothing but the embedded database, as long as the process changed no default. -/
theorem r5_default_context :
    Gen.context.Context.new (α := α) = Gen.context.Context.default' (α := α) ∧
      (Gen.context.Context.builder (α := α)).build (α := α) = Gen.context.Context.new (α := α) ∧
      (Gen.context.Context.new (α := α)).database_source (α := α) = Gen.context.Context.default_database (α := α) ∧
      (Gen.context.Context.new (α := α)).init_rules (α := α) = Gen.context.Context.default_init_rules (α := α) ∧
      (Gen.context.Context.new (α := α)).database_path (α := α) = none ∧ (Gen.context.Context.new (α := α)).auxiliary_database_paths (α := α) = #[] ∧
      (Gen.context.Context.new (α := α)).sqlite_vfs_name (α := α) = none := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A context built without a word on the network or on copies has neither, whatever the environment and `proj.ini` say; asked to be read from the environment, it has the
same database. -/
theorem r5_quiet_context :
    let c := (Gen.api.context.Context.builder (α := α)).build (α := α)
    c.net.enabled = false ∧ c.net.cache_enabled = false ∧ c.net.chunk_cache (α := α) = none ∧
      c.legacy = (Gen.api.context.Context.from_environment (α := α)).legacy := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  have h : ((Gen.api.context.Context.builder (α := α)).build (α := α)).net.cache_enabled = false := rfl
  unfold Gen.network.GridContext.chunk_cache
  rw [h]
  rfl

/-- The path of a name in a directory ends with the name, begins with the directory, and is one byte longer than both: two names never have the same path. -/
theorem r5_join (dir name other : String) :
    (Gen.datadir.join (α := α) dir name).toList = dir.toList ++ '/' :: name.toList ∧
      (Gen.datadir.join (α := α) dir name = Gen.datadir.join (α := α) dir other ↔ name = other) := by
  have h : ∀ n, (Gen.datadir.join (α := α) dir n).toList = dir.toList ++ '/' :: n.toList := by
    intro n
    unfold Gen.datadir.join
    simp [Gen.datadir.DIR_CHAR]
  refine ⟨h name, fun e => ?_, fun e => by rw [e]⟩
  have := congrArg String.toList e
  rw [h, h] at this
  exact String.toList_inj.1 (by simpa using this)

/-- The epoch given to an object is the one read, the last one wins, and nothing else changes: not its text, nor what it does. -/
theorem r5_epoch (p : Gen.proj.Proj α) (t u : α) :
    Gen.proj_meta.epoch_of (α := α) (Gen.proj_meta.with_epoch (α := α) p t) = t ∧
      Gen.proj_meta.with_epoch (α := α) (Gen.proj_meta.with_epoch (α := α) p t) u = Gen.proj_meta.with_epoch (α := α) p u ∧
      (Gen.proj_meta.with_epoch (α := α) p t).definition = p.definition ∧ (Gen.proj_meta.with_epoch (α := α) p t).body = p.body ∧
      (p.epoch = some t → Gen.proj_meta.with_epoch (α := α) p t = p) := by
  refine ⟨rfl, rfl, rfl, rfl, fun h => ?_⟩
  unfold Gen.proj_meta.with_epoch
  rw [← h]
  rfl

/-- Forgetting the grids met leaves the rest of a builder as it is: its address, its network, its directory, its paths and its certificates; doing it twice is doing
it once. -/
theorem r5_reset_grid_records (b : Gen.proj.ProjBuilder α) :
    let r := b.reset_grid_records (α := α)
    r.net.grid_info = default ∧ r.reset_grid_records (α := α) = r ∧ r.get_url_endpoint (α := α) = b.get_url_endpoint (α := α) ∧
      r.network_enabled (α := α) = b.network_enabled (α := α) ∧ r.user_writable_directory (α := α) = b.user_writable_directory (α := α) ∧
      r.search_paths (α := α) = b.search_paths (α := α) ∧ r.ca_bundle_path (α := α) = b.ca_bundle_path (α := α) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Over the reals, where the step of `next_up` is a stand-in of 2^-53 of |x|: the order of two numbers of the same sign is kept, and the step grows with the number. -/
theorem r5_next_up_mono (x y : ℝ) (hx : 0 < x) (h : x < y) (hx' : x ≠ Num.infinity) (hy' : y ≠ Num.infinity) :
    Gen.compat.next_up x < Gen.compat.next_up y ∧ Gen.compat.next_up x - x < Gen.compat.next_up y - y := by
  have e : ∀ z : ℝ, 0 < z → z ≠ Num.infinity → Gen.compat.next_up z = z + z * 1.1102230246251568e-16 := by
    intro z hz hz'
    unfold Gen.compat.next_up
    have z0 : ¬ z = (0.0 : ℝ) := by norm_num; exact hz.ne'
    simp only [num_isNan, num_eq, hz', Bool.false_eq_true, or_self, ite_false, num_abs, abs_of_pos hz, num_ofScientific, z0]
    rfl
  rw [e x hx hx', e y (hx.trans h) hy']
  constructor <;> nlinarith

end ProjModel.R5Settings
