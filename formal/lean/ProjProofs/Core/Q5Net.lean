import ProjProofs.Reals
import ProjModel.Gen.gridpath.s09
import ProjModel.Gen.network_chunks.s07
import ProjModel.Gen.network_download.s00
import ProjModel.Gen.network_download.s01
import ProjModel.Gen.network_download.s03
import ProjModel.Gen.datadir.s01
import ProjModel.Gen.grid_file.s03

/-! # Files on the disk and on the network: where they are looked for, how much is asked for -/

namespace ProjModel.Q5Net

open ProjModel ProjModel.Gen

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

variable {α : Type} [Num α]

/-! ## Numbers -/

theorem q5_clamp (v : Int) (h : 0 ≤ v) :
    (if 0 ≤ v ∧ v ≤ 2 ^ 64 - 1 then Except.ok v else Except.error ()).toOption.getD (2 ^ 64 - 1 : Int) = min v (2 ^ 64 - 1) := by
  by_cases c : v ≤ 2 ^ 64 - 1
  · rw [if_pos ⟨h, c⟩, min_eq_left c]; rfl
  · rw [if_neg (fun k => c k.2), min_eq_right (by omega)]; rfl

/-- **A size too big for 64 bits becomes the biggest one, any other is unchanged**, in the cache, in the downloads and for the length of
what was received; the pieces asked for are of 16384 bytes. -/
theorem q5_sizes (v : Int) (h : 0 ≤ v) (bytes : Array Int) :
    network_cache.to_usize (α := α) v = min v (2 ^ 64 - 1) ∧ network_download.usize_of (α := α) v = min v (2 ^ 64 - 1) ∧
      network_chunks.len_u64 (α := α) bytes = min (bytes.size : Int) (2 ^ 64 - 1) ∧ network_chunks.chunk_bytes (α := α) = 16384 :=
  ⟨q5_clamp v h, q5_clamp v h, q5_clamp _ (Int.natCast_nonneg _), rfl⟩

/-- **The part of a download already done is between 0 and 1**, 1 exactly at the end, and grows with what is written. -/
theorem q5_fraction (w w' t : Int) (w0 : 0 ≤ w) (ww : w < w') (wt : w' ≤ t) :
    0 ≤ network_download.fraction (α := ℝ) w t ∧ network_download.fraction (α := ℝ) w t < network_download.fraction (α := ℝ) w' t ∧
      network_download.fraction (α := ℝ) w' t ≤ 1 ∧ (network_download.fraction (α := ℝ) w' t = 1 ↔ w' = t) := by
  have t0 : (0 : ℝ) < t := by exact_mod_cast (by omega : (0 : Int) < t)
  have h0 : (0 : ℝ) ≤ w := by exact_mod_cast w0
  have h1 : (w : ℝ) < w' := by exact_mod_cast ww
  have h2 : (w' : ℝ) ≤ t := by exact_mod_cast wt
  unfold network_download.fraction
  change 0 ≤ (w : ℝ) / t ∧ (w : ℝ) / t < w' / t ∧ (w' : ℝ) / t ≤ 1 ∧ ((w' : ℝ) / t = 1 ↔ _)
  refine ⟨by positivity, by gcongr, (div_le_one t0).2 h2, ?_⟩
  rw [div_eq_one_iff_eq t0.ne']
  exact Int.cast_inj

/-- **A download always advances**: the size of a piece is a positive number of 64 bits, whatever `PROJ_FULL_FILE_CHUNK_SIZE` says. -/
theorem q5_chunk_size : 0 < network_download.chunk_size (α := α) ∧ network_download.chunk_size (α := α) ≤ 2 ^ 64 - 1 := by
  unfold network_download.chunk_size
  cases h : ((outside.var (α := α) "PROJ_FULL_FILE_CHUNK_SIZE").toOption.bind (fun (value : String) =>
      (Rs.parseInt 0 (2 ^ 64 - 1) (Rs.trim value)).toOption)) with
  | none => simp [network_download.FULL_FILE_CHUNK_SIZE]
  | some v =>
    have top : v ≤ 2 ^ 64 - 1 := by
      cases o : (outside.var (α := α) "PROJ_FULL_FILE_CHUNK_SIZE").toOption with
      | none => rw [o] at h; cases h
      | some text =>
        rw [o] at h
        simp only [Option.bind_some] at h
        unfold Rs.parseInt at h
        dsimp only at h
        split at h
        · split at h
          · rename_i c; cases h; exact c.2
          · cases h
        · cases h
    by_cases c : 0 < v
    · simp [Option.filter, c, top]; omega
    · simp [Option.filter, c, network_download.FULL_FILE_CHUNK_SIZE]

/-! ## What is kept on the disk -/

/-- **Two records of a file are the same file exactly when the size, the date and the tag of the server are the same**: when it was last
checked does not count. -/
theorem q5_same_file (a b : network_cache.FileProperties) :
    network_chunks.Validators.from_FileProperties (α := α) a = network_chunks.Validators.from_FileProperties (α := α) b ↔
      a.size = b.size ∧ a.last_modified = b.last_modified ∧ a.etag = b.etag := by
  simp [network_chunks.Validators.from_FileProperties]

/-- **How old a kept file may be**: without a positive delay it never expires; a longer delay never makes expire a file which a shorter one
keeps; both for the clock of the machine. -/
theorem q5_is_expired (props : network_cache.FileProperties) (ttl ttl' : Int) :
    (ttl ≤ 0 → network_cache.is_expired (α := α) props ttl = false) ∧
      (0 < ttl → ttl ≤ ttl' → network_cache.is_expired (α := α) props ttl' = true → network_cache.is_expired (α := α) props ttl = true) := by
  unfold network_cache.is_expired network_cache.expired
  generalize network_cache.unix_now (α := α) = now
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not, Rs.imax, Rs.imin]
  refine ⟨fun h => .inl (by omega), fun h0 h1 ⟨h2, h3⟩ => ⟨h0, ?_⟩⟩
  have h3 := of_decide_eq_true h3
  refine decide_eq_true ?_
  omega

/-! ## The network -/

/-- **Without a network the built-in callbacks refuse every request**, to open a file and to read a piece of it, with a reason. -/
theorem q5_no_network (url : String) (offset size : Int) (handle : network.NetworkHandle) :
    (network.builtin_callbacks (α := α)).imp.open' url offset size = .error (.Open "Network functionality not available") ∧
      (network.builtin_callbacks (α := α)).imp.read_range handle offset size = .error (.ReadRange "Network functionality not available") :=
  ⟨rfl, rfl⟩

/-- **The size, date and tag of a remote file are asked for with one byte**, and only when the network may be used: an answer means that the file
opened, and its size is the one after the `/` of `Content-Range`; a server which does not say the size gives no answer. -/
theorem q5_probe (ctx : network.GridContext α) (url : String) (size : Int) (date tag : String)
    (h : network_download.probe_properties ctx url = some (size, date, tag)) :
    ∃ callbacks reply, network.GridContext.reading_callbacks ctx = some callbacks ∧ callbacks.imp.open' url 0 1 = .ok reply ∧
      (∃ value, callbacks.imp.header reply.handle "Content-Range" = some value ∧ network.content_range_total (α := α) value = some size) ∧
      date = (callbacks.imp.header reply.handle "Last-Modified").getD "" ∧ tag = (callbacks.imp.header reply.handle "ETag").getD "" := by
  unfold network_download.probe_properties at h
  dsimp only at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨callbacks, hc, reply, ho, s, ⟨value, hv, ht⟩, e⟩ := h
  cases e
  refine ⟨callbacks, reply, hc, ?_, ⟨value, hv, ht⟩, rfl, rfl⟩
  change (callbacks.imp.open' url 0 1).toOption = some reply at ho
  cases k : callbacks.imp.open' url 0 1 with
  | error e => rw [k] at ho; cases ho
  | ok r => rw [k] at ho; cases ho; rfl

/-! ## The disk -/

/-- **A grid is read from the disk when its name is found there, and only else from the network**: a file found but unreadable is not
downloaded in its place. For a caller who gave no file functions of his own. -/
theorem q5_read (name : String) (bytes : Array Int) (own : network.file_api (α := α) = none) :
    gridpath.read (α := α) name = some bytes ↔
      (∃ path, gridpath.resolve (α := α) name = some path ∧ outside.read (α := α) path = .ok bytes) ∨
        (gridpath.resolve (α := α) name = none ∧ network.fetch_missing (α := α) name = some bytes) := by
  unfold gridpath.read
  cases h : gridpath.resolve (α := α) name with
  | none => simp
  | some path =>
    have : network.read_file (α := α) path = outside.read (α := α) path := by
      unfold network.read_file
      rw [own]
    dsimp only
    rw [this]
    cases hh : outside.read (α := α) path <;> simp [Except.toOption, hh]

/-- **A local file opened tells the size of its content, never changes, and stays the same file once released or after a piece is
read**: the next read gives the same bytes. -/
theorem q5_local_file (path : String) (f : grid_file.LocalFile α) (h : grid_file.LocalFile.open' (α := α) path = .ok f) (offset len : Int) :
    (∃ content, outside.read (α := α) path = .ok content ∧ grid_file.GridFile.size (.Local f) = some (content.size : Int)) ∧
      grid_file.GridFile.has_changed (.Local f) = false ∧
      (grid_file.GridFile.read_at (grid_file.GridFile.release (.Local f)) offset len).map Prod.fst =
        (grid_file.GridFile.read_at (.Local f) offset len).map Prod.fst ∧
      (grid_file.GridFile.read_at (grid_file.GridFile.chunk_read (.Local f)) offset len).map Prod.fst =
        (grid_file.GridFile.read_at (.Local f) offset len).map Prod.fst := by
  unfold grid_file.LocalFile.open' at h
  cases hr : outside.read (α := α) path with
  | error e => rw [hr] at h; cases h
  | ok content =>
    rw [hr] at h
    cases h
    exact ⟨⟨content, rfl, rfl⟩, rfl, rfl, rfl⟩

/-! ## Names and folders -/

/-- **A bare file name is never taken for a path**: a name of at least three bytes with no `/` is looked for in the folders of data, not in the
working folder nor in the one of the user. A name whose first byte is `/` is a path, and so is one that begins with `./` or `../`. -/
theorem q5_is_path (name : String) :
    (3 ≤ (Rs.bytes name).size → (∀ b ∈ Rs.bytes name, b ≠ 47) →
      datadir.is_rel_or_absolute_filename (α := α) name = false ∧ datadir.is_tilde_slash (α := α) name = false) ∧
    ((Rs.bytes name)[0]? = some 47 ∨ ((Rs.bytes name)[0]? = some 46 ∧ (Rs.bytes name)[1]? = some 47) ∨
      ([46, 46, 47] <+: (Rs.bytes name).toList) → datadir.is_rel_or_absolute_filename (α := α) name = true) := by
  unfold datadir.is_rel_or_absolute_filename datadir.is_tilde_slash
  generalize Rs.bytes name = b
  obtain ⟨l⟩ := b
  dsimp only
  constructor
  · intro size no
    rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩ <;> simp at size
    have dir : ∀ v : Int, v ≠ 47 → datadir.is_dir_char (α := α) (some v) = false := by
      intro v h
      unfold datadir.is_dir_char
      split <;> simp_all
    have g0 : Rs.getO (⟨x :: y :: z :: l⟩ : Array Int) 0 = some x := rfl
    have g1 : Rs.getO (⟨x :: y :: z :: l⟩ : Array Int) 1 = some y := rfl
    have g2 : Rs.getO (⟨x :: y :: z :: l⟩ : Array Int) 2 = some z := rfl
    simp only [g0, g1, g2, dir x (no x (by simp)), dir y (no y (by simp)), dir z (no z (by simp))]
    simp
  · have dir : datadir.is_dir_char (α := α) (some 47) = true := rfl
    rintro (h | ⟨h, k⟩ | h)
    · have g0 : Rs.getO (⟨l⟩ : Array Int) 0 = some 47 := h
      simp only [g0, dir]; rfl
    · have g0 : Rs.getO (⟨l⟩ : Array Int) 0 = some 46 := h
      have g1 : Rs.getO (⟨l⟩ : Array Int) 1 = some 47 := k
      simp only [g0, g1, dir]; simp
    · obtain ⟨t, rfl⟩ := h
      have g2 : Rs.getO (⟨[46, 46, 47] ++ t⟩ : Array Int) 2 = some 47 := rfl
      simp only [g2, dir]; simp

/-- **The folder of data asked for**: `PROJ_DATA` counts before `PROJ_LIB`, and an empty value is as if nothing was asked for, never the
root of the disk. An empty `PROJ_DATA` hides `PROJ_LIB`. -/
theorem q5_proj_data_env (value : String) : datadir.proj_data_env (α := α) = some value ↔ value ≠ "" ∧
    (outside.var_os (α := α) "PROJ_DATA" = some value ∨
      (outside.var_os (α := α) "PROJ_DATA" = none ∧ outside.var_os (α := α) "PROJ_LIB" = some value)) := by
  unfold datadir.proj_data_env
  cases h : outside.var_os (α := α) "PROJ_DATA" with
  | some v => simp [Option.filter]; (rintro rfl; rfl)
  | none =>
    cases k : outside.var_os (α := α) "PROJ_LIB" with
    | some v => simp [Option.filter]; (rintro rfl; rfl)
    | none => simp

/-- **The folder of the user is never empty**: the value of `PROJ_USER_WRITABLE_DIRECTORY` when it is not empty, else a path that ends
with `/proj`. -/
theorem q5_user_directory : (∃ v, outside.var_os (α := α) "PROJ_USER_WRITABLE_DIRECTORY" = some v ∧ v ≠ "" ∧ datadir.user_directory (α := α) = v) ∨
    ∃ base, datadir.user_directory (α := α) = base ++ "/proj" := by
  unfold datadir.user_directory datadir.user_directory_from
  dsimp only
  cases h : (outside.var_os (α := α) "PROJ_USER_WRITABLE_DIRECTORY").filter (fun dir => !dir.isEmpty) with
  | some dir =>
    left
    obtain ⟨a, b⟩ := Option.filter_eq_some_iff.mp h
    exact ⟨dir, a, by simpa using b, rfl⟩
  | none =>
    right
    dsimp only
    repeat' split
    all_goals exact ⟨_, rfl⟩

end ProjModel.Q5Net
