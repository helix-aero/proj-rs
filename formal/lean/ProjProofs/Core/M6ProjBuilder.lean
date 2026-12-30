import ProjProofs.LemmasC
import ProjModel.Gen.proj.s03

/-! # `proj::ProjBuilder`: what each setting changes

These hold over any `Num`: no real number is involved. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.M6ProjBuilder

open Gen.proj

variable {α : Type} [Num α]

theorem contains_char (c : Char) (s : String) : Rs.contains s (Rs.pChar c) = true ↔ c ∈ s.toList := by
  have : ∀ (l : List Char) (k : ℕ), (Rs.locate (Rs.pChar c) l k).isSome = true ↔ c ∈ l := by
    intro l
    induction l with
    | nil => intro k; simp [Rs.locate, Rs.pChar, Rs.pFn]
    | cons d l ih =>
      intro k
      unfold Rs.locate
      by_cases h : d = c
      · simp [Rs.pChar, Rs.pFn, h]
      · have : (d == c) = false := by simpa using h
        simp only [Rs.pChar, Rs.pFn, this]
        have := ih (k + 1)
        simp only [Rs.pChar] at this
        simp [this, Ne.symm h]
  exact this _ _

theorem ok_bind {ε β γ : Type} (x : β) (f : β → Except ε γ) : ((.ok x : Except ε β) >>= f) = f x := rfl

/-- A search path goes after the ones already there; only a path with a zero in it is refused, and it changes nothing. -/
theorem m6_set_search_paths (b : ProjBuilder α) (path : String) :
    ('\x00' ∈ path.toList → b.set_search_paths (α := α) path = .error .Path) ∧
      ('\x00' ∉ path.toList → ∃ b', b.set_search_paths (α := α) path = .ok b' ∧
        b'.search_paths (α := α) = (b.search_paths (α := α)).push path) := by
  unfold ProjBuilder.set_search_paths
  simp only [Rs.okOr, ok_bind]
  constructor
  · intro h
    rw [← contains_char] at h
    rw [ite_eq_left h]; rfl
  · intro h
    rw [← contains_char] at h
    rw [ite_eq_right h]
    exact ⟨_, rfl, rfl⟩

/-- The certificates: a path with a zero in it is refused, any other one is read back as it was given, and an empty path too. -/
theorem m6_set_ca_bundle_path (b : ProjBuilder α) (path : String) :
    ('\x00' ∈ path.toList → b.set_ca_bundle_path (α := α) path = .error .Path) ∧
      ('\x00' ∉ path.toList → ∃ b', b.set_ca_bundle_path (α := α) path = .ok b' ∧
        b'.ca_bundle_path (α := α) = some path ∧ b'.search_paths (α := α) = b.search_paths (α := α)) := by
  unfold ProjBuilder.set_ca_bundle_path
  simp only [Rs.okOr, ok_bind]
  constructor
  · intro h
    rw [← contains_char] at h
    rw [ite_eq_left h]; rfl
  · intro h
    rw [← contains_char] at h
    rw [ite_eq_right h]
    exact ⟨_, rfl, rfl, rfl⟩

/-- The writable directory changes only when it could be created; else the builder is not given back. -/
theorem m6_set_user_writable_directory (b b' : ProjBuilder α) (path : String)
    (h : b.set_user_writable_directory (α := α) path = .ok b') :
    '\x00' ∉ path.toList ∧ Gen.network.create_directory_all (α := α) b.net path = .ok () ∧
      b'.user_writable_directory (α := α) = path := by
  unfold ProjBuilder.set_user_writable_directory at h
  simp only [Rs.okOr, ok_bind] at h
  by_cases c : '\x00' ∈ path.toList
  · rw [← contains_char] at c
    rw [ite_eq_left c] at h
    exact nomatch h
  · refine ⟨c, ?_⟩
    rw [← contains_char] at c
    rw [ite_eq_right c] at h
    cases e : Gen.network.create_directory_all (α := α) b.net path with
    | error x => rw [e] at h; cases h
    | ok u =>
      rw [e] at h
      cases h
      exact ⟨rfl, rfl⟩

/-- The directory set by the caller is the one read back, until it is cleared: then a hermetic context has none, and any
other one has that of the user. -/
theorem m6_user_directory_path (b : ProjBuilder α) (path : String) :
    (b.set_user_directory_path (α := α) path).user_writable_directory (α := α) = path ∧
      ((b.set_user_directory_path (α := α) path).clear_user_writable_directory (α := α)).user_writable_directory (α := α)
        = if b.net.hermetic = true then "" else Gen.datadir.user_directory (α := α) := by
  refine ⟨rfl, ?_⟩
  unfold ProjBuilder.user_writable_directory Gen.network.GridContext.cache_directory Gen.network.GridContext.writable_directory
    ProjBuilder.clear_user_writable_directory Gen.network.GridContext.clear_cache_dir ProjBuilder.set_user_directory_path
    Gen.network.GridContext.set_cache_dir
  cases h : b.net.hermetic <;> simp [h] <;> rfl

/-- The network is on or off as asked, always; the answer is 1 only when it is on and something can read the network
(callbacks given by the caller, in the model built without the download feature). -/
theorem m6_enable_network (b : ProjBuilder α) (on : Bool) : ∃ n b', b.enable_network (α := α) on = .ok (n, b') ∧
    b'.network_enabled (α := α) = on ∧ (n = 0 ∨ n = 1) ∧ (n = 1 ↔ on = true ∧ b.net.callbacks.isSome = true) := by
  unfold ProjBuilder.enable_network
  refine ⟨_, _, rfl, rfl, ?_, ?_⟩ <;> cases on <;> cases h : b.net.callbacks <;>
    simp [Gen.network.GridContext.network_possible, h]

/-- The two ways to turn the copies on and off do the same. -/
theorem m6_grid_cache_enable (b : ProjBuilder α) (on : Bool) :
    b.grid_cache_enable (α := α) on = b.set_grid_cache_enabled (α := α) (if on = true then .Enabled else .Disabled) ∧
      ∃ b', b.grid_cache_enable (α := α) on = .ok b' ∧ b'.net.cache_enabled = on := by
  cases on <;> exact ⟨rfl, _, rfl, rfl⟩

/-- With the copies off, there is nothing to clear: no file is touched, and it is not an error. -/
theorem m6_clear_grid_cache_off (b : ProjBuilder α) (h : b.net.cache_enabled = false) : b.clear_grid_cache (α := α) = .ok () := by
  unfold ProjBuilder.clear_grid_cache
  simp [h]; rfl

/-- The file of the copies is the one set; its life and size do not move it. -/
theorem m6_grid_cache_path (b b1 b2 b3 : ProjBuilder α) (path : String) (ttl : GridCacheTtl) (mb : Option Int)
    (h1 : b.set_grid_cache_path (α := α) path = .ok b1) (h2 : b1.set_grid_cache_ttl (α := α) ttl = .ok b2)
    (h3 : b2.set_grid_cache_max_size_mb (α := α) mb = .ok b3) :
    b1.grid_cache_path (α := α) = path ∧ b3.grid_cache_path (α := α) = path := by
  cases h1; cases h2; cases h3; exact ⟨rfl, rfl⟩

/-- `Never` is a life of -1 second, for which no copy expires. -/
theorem m6_grid_cache_ttl_never (b b' : ProjBuilder α) (h : b.set_grid_cache_ttl (α := α) .Never = .ok b')
    (p : Gen.network_cache.FileProperties) (now : Int) :
    Gen.network_cache.expired (α := α) p b'.net.cache_ttl_seconds now = false := by
  cases h
  simp [Gen.network_cache.expired]

/-- The size of the copies in megabytes; `none` is no limit, and 0 reads `PROJ_GRID_CACHE_MAX_SIZE_BYTES`, or is no limit. -/
theorem m6_grid_cache_max_size (b b' : ProjBuilder α) (mb : Option Int) (h : b.set_grid_cache_max_size_mb (α := α) mb = .ok b') :
    (mb = none → b'.net.cache_max_bytes = none) ∧ (∀ m, mb = some m → m ≠ 0 → b'.net.cache_max_bytes = some (m * 1048576)) ∧
      (mb = some 0 → ∀ n, b'.net.cache_max_bytes = some n → 0 < n) := by
  cases h
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; rfl
  · rintro m rfl hm
    dsimp only
    split
    · simp_all
    · next e => cases e; exact absurd rfl hm
    · next e => cases e; congr 1; ring
  · rintro rfl n hn
    have := (Option.filter_eq_some_iff.1 hn).2
    simpa using this

/-- A file finder set and then cleared leaves the builder without one, and the rest as it was. -/
theorem m6_file_finder (b : ProjBuilder α) (f : String → Option String) :
    ((b.set_file_finder (α := α) f).clear_file_finder (α := α)).net = { b.net with file_finder := none } ∧
      (b.set_file_finder (α := α) f).net.finder (α := α) = some ⟨f⟩ := ⟨rfl, rfl⟩

/-- `replace_search_paths` forgets the paths added before. -/
theorem m6_replace_search_paths (b : ProjBuilder α) (paths : Array String) :
    (b.replace_search_paths (α := α) paths).search_paths (α := α) = paths ∧
      (b.replace_search_paths (α := α) paths).net.cache_dir = b.net.cache_dir := ⟨rfl, rfl⟩

/-- Callbacks of the caller come with an empty memory of chunks: what other callbacks read is not served. -/
theorem m6_set_network_callbacks (b : ProjBuilder α) (k : Gen.network.NetworkCallbacks α) (url : String) (i : Int) :
    ∃ c, (b.set_network_callbacks (α := α) k).net.reading_callbacks (α := α) = some c ∧ c.imp = k ∧
      c.chunks.get (α := α) url i = none := ⟨_, rfl, rfl, rfl⟩

end ProjModel.M6ProjBuilder
