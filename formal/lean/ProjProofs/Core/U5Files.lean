import ProjProofs.LemmasC
import ProjModel.Gen.grid_file.s05
import ProjModel.Gen.network.s02
import ProjModel.Gen.network_cache.s01

/-! # Grid files on the disk, the base of the chunks, and the names of the grids in `proj.db` -/

set_option linter.unusedSectionVars false

namespace ProjModel.U5Files

open LotC

variable {α : Type} [Num α]

/-! ## A file on the disk -/

/-- What opens the file at `path`: the functions of the application when there are some, else the disk. -/
def u5_opened (api : Option (Gen.file_api.FileApi α)) (path : String) : Except Gen.outside.IoError Gen.outside.File :=
  match api with
  | some api => api.open' path .ReadOnly
  | none => Gen.outside.File.open' (α := α) path

private theorem u5_handle (f : Gen.grid_file.LocalFile α) :
    f.handle' = match f.handle with
      | some h => .ok (h, f)
      | none => (u5_opened f.api f.path).map fun h => (h, { f with handle := some h }) := by
  obtain ⟨path, api, size, handle⟩ := f
  unfold Gen.grid_file.LocalFile.handle' u5_opened
  cases handle with
  | some h => rfl
  | none =>
    cases api with
    | some api => dsimp only; cases api.open' path .ReadOnly <;> rfl
    | none => dsimp only; cases Gen.outside.File.open' (α := α) path <;> rfl

private theorem u5_wrapI (n : ℤ) (h0 : 0 ≤ n) (h1 : n < 2 ^ 63) : Rs.wrapI 64 n = n := by
  unfold Rs.wrapI
  have e : n % 2 ^ 64 = n := Int.emod_eq_of_lt h0 (by omega)
  simp only [e]
  rw [ite_eq_right (by omega)]

private theorem u5_wrapU (n : ℤ) (h0 : 0 ≤ n) (h1 : n < 2 ^ 64) : Rs.wrapU 64 n = n := Int.emod_eq_of_lt h0 h1

private theorem u5_start (h : Gen.outside.File) (o : ℤ) (h0 : 0 ≤ o) (h1 : o < 2 ^ 63) :
    h.seek (α := α) (.Start o) = .ok (o, { h with at' := o }) := by
  unfold Gen.outside.File.seek
  dsimp only
  rw [u5_wrapI o h0 h1, u5_wrapU o h0 (by omega), ite_eq_right (by omega)]
  rfl

private theorem u5_end (h : Gen.outside.File) (h1 : (h.bytes.size : ℤ) < 2 ^ 63) :
    h.seek (α := α) (.End 0) = .ok (h.bytes.size, { h with at' := h.bytes.size }) := by
  unfold Gen.outside.File.seek
  dsimp only
  have h0 : (0 : ℤ) ≤ h.bytes.size := Int.natCast_nonneg _
  rw [show Int.ofNat h.bytes.size = (h.bytes.size : ℤ) from rfl, u5_wrapI _ h0 h1, add_zero, u5_wrapU _ h0 (by omega), ite_eq_right (by omega)]
  rfl

/-- A file that opens, under 2^63 bytes, is kept open with its size, that of its bytes; one that does not gives the error of the opening. -/
theorem u5_open (path : String) :
    (∀ h, u5_opened (Gen.network.file_api (α := α)) path = .ok h → (h.bytes.size : ℤ) < 2 ^ 63 →
      Gen.grid_file.LocalFile.open_written (α := α) path =
        .ok { path := path, api := Gen.network.file_api (α := α), size := h.bytes.size, handle := some { h with at' := h.bytes.size } }) ∧
    ∀ e, u5_opened (Gen.network.file_api (α := α)) path = .error e → Gen.grid_file.LocalFile.open_written (α := α) path = .error e := by
  constructor
  · intro h k small
    unfold Gen.grid_file.LocalFile.open_written
    dsimp only
    rw [u5_handle]
    dsimp only
    rw [k]
    show (h.seek (α := α) (.End 0) >>= _) = _
    rw [u5_end h small]; rfl
  · intro e k
    unfold Gen.grid_file.LocalFile.open_written
    dsimp only
    rw [u5_handle]
    dsimp only
    rw [k]; rfl

/-- A reading from an open file, from byte `o` on: the bytes there, `n` of them, or those up to the end of the file, and none past it; the file stays
open, with the same bytes. When these bytes are those of the file on the disk, it is what the reading of the model gives. -/
theorem u5_read_at (f : Gen.grid_file.LocalFile α) (h : Gen.outside.File) (o n : ℤ) (hh : f.handle = some h) (h0 : 0 ≤ o) (h1 : o < 2 ^ 63)
    (n0 : 0 ≤ n) (n1 : n < 2 ^ 64) :
    ∃ g, f.read_at_written o n = .ok (h.bytes.extract o.toNat (o + n).toNat, g) ∧ g.path = f.path ∧ g.size = f.size ∧ g.api = f.api ∧
      (∃ h', g.handle = some h' ∧ h'.bytes = h.bytes) ∧
      (Gen.outside.read (α := α) f.path = .ok h.bytes → (f.read_at o n).map (·.1) = (f.read_at_written o n).map (·.1)) := by
  have e : f.read_at_written o n = .ok (h.bytes.extract o.toNat (o + n).toNat,
      { f with handle := some ((({ h with at' := o } : Gen.outside.File).read_at_most (α := α) n).2) }) := by
    unfold Gen.grid_file.LocalFile.read_at_written
    dsimp only
    rw [u5_handle, hh]
    dsimp only
    show (h.seek (α := α) (.Start o) >>= _) = _
    rw [u5_start h o h0 h1, ite_eq_left (by omega)]
    have : (({ h with at' := o } : Gen.outside.File).read_at_most (α := α) n).1 = h.bytes.extract o.toNat (o + n).toNat := by
      unfold Gen.outside.File.read_at_most
      simp only [id_run, id_pure, Rs.slice, Rs.imin, Int.ofNat_eq_natCast]
      apply Array.ext
      · simp only [Array.size_extract]; omega
      · intro i h1 h2
        simp only [Array.size_extract] at h1 h2
        simp only [Array.getElem_extract]
        congr 1; omega
    rw [← this]; rfl
  refine ⟨_, e, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, fun k => ?_⟩
  rw [e]
  unfold Gen.grid_file.LocalFile.read_at
  dsimp only
  rw [k]
  show Except.ok (Rs.slice h.bytes _ _) = Except.ok _
  congr 1
  simp only [Rs.slice, Rs.imin, Int.ofNat_eq_natCast]
  apply Array.ext
  · simp only [Array.size_extract]; omega
  · intro i h1 h2
    simp only [Array.size_extract] at h1 h2
    simp only [Array.getElem_extract]
    congr 1; omega

/-! ## The base of the chunks -/

/-- The time written is the one of the clock when it is after 1970, else 0. -/
theorem u5_unix_now : Gen.network_cache.unix_now_written (α := α) = max 0 (Gen.network_cache.unix_now (α := α)) := by
  unfold Gen.network_cache.unix_now_written Gen.network_cache.unix_now Gen.outside.since_epoch
  generalize hs : Rs.wrapI 64 (Gen.outside.unix_seconds (α := α)) = s
  have b1 : -(2 ^ 63) ≤ s ∧ s < 2 ^ 63 := by
    rw [← hs]; unfold Rs.wrapI; dsimp only
    split <;> omega
  dsimp only
  by_cases h : s < 0
  · rw [ite_eq_left h, max_eq_left (by omega)]; rfl
  · rw [ite_eq_right h, max_eq_right (by omega), u5_wrapU s (by omega) (by omega)]
    show ((if -(2 ^ 63) ≤ Int.tdiv (s * 1000) 1000 ∧ Int.tdiv (s * 1000) 1000 ≤ 2 ^ 63 - 1 then Except.ok (Int.tdiv (s * 1000) 1000) else Except.error () : Except Unit ℤ).toOption).getD 0 = s
    rw [Int.mul_tdiv_cancel _ (by norm_num), ite_eq_left (by omega)]; rfl

open Gen.network_cache in
/-- Dropping the base commits; what is given back is the same base, the effect of the commit not being in the model. -/
theorem u5_cache_drop (c : DiskChunkCache α) : c.drop = c := rfl

private theorem u5_lock {β : Type} (X : Except Gen.outside.SqlError Unit) (M : ℤ) (hM : M < 10 ^ 6)
    (f : ℕ → Option β × ℤ → Option (ForInStep (Option β × ℤ)))
    (hf : ∀ i s, f i (none, s) = match X with
      | .ok _ => some (.done (none, s))
      | .error e => if Gen.network_cache.is_busy (α := α) e = true then (if s ≥ M then none else some (.yield (none, s + 1))) else none) :
    forIn [0:Rs.loopFuel] (none, 0) f = match X with | .ok _ => some (none, 0) | .error _ => none := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have len : (List.range' 0 (Std.Legacy.Range.size [0:Rs.loopFuel]) 1).length = 1000000 := by simp [Rs.loopFuel, Std.Legacy.Range.size]
  show forIn (List.range' 0 (Std.Legacy.Range.size [0:Rs.loopFuel]) 1) _ f = _
  generalize List.range' 0 (Std.Legacy.Range.size [0:Rs.loopFuel]) 1 = l at len
  cases X with
  | ok u =>
    cases l with
    | nil => cases len
    | cons i l => rw [List.forIn_cons, hf]; rfl
  | error e =>
    have go : ∀ (l : List ℕ) (s : ℤ), 0 < l.length → M - s < l.length → forIn l ((none, s) : Option β × ℤ) f = none := by
      intro l
      induction l with
      | nil =>
        intro s h
        cases h
      | cons i l ih =>
        intro s _ h
        rw [List.forIn_cons, hf]
        dsimp only
        split
        · split
          · rfl
          · next k => rw [List.length_cons] at h; push_cast at h; exact ih (s + 1) (by omega) (by omega)
        · rfl
    exact go l 0 (by rw [len]; norm_num) (by rw [len]; push_cast; omega)

/-- When the base of the chunks opens, and which one it is, the number of tries of the lock being under a million (30 when it is not set): the file is
there or can be written, SQLite takes the two orders, the foreign keys off and the exclusive lock, and the table of the properties is found, or the
tables could be made. It is then the base of this very file. A lock that stays busy to the last try, or any other failure, gives no base. -/
theorem u5_cache_open (path : String) (c : Gen.network_cache.DiskChunkCache α) (hM : Gen.network_cache.lock_max_iterations (α := α) < 10 ^ 6) :
    Gen.network_cache.DiskChunkCache.open_written (α := α) path = some c ↔
      c = ⟨Gen.outside.database (α := α) path⟩ ∧ (Gen.outside.is_file (α := α) path = true ∨ Gen.outside.writable (α := α) path = true) ∧
      c.conn.pragma_update (α := α) none "foreign_keys" "0" = .ok () ∧ c.conn.execute_batch (α := α) "BEGIN EXCLUSIVE" = .ok () ∧
      ∃ found, Gen.outside.optional (α := α) (c.conn.query_row (α := α) "SELECT 1 FROM sqlite_master WHERE name = 'properties'" #[] fun row => row.get_int (α := α) 0) = .ok found ∧
        (found = none → c.conn.execute_batch (α := α) (Gen.network_cache.SCHEMA (α := α)) = .ok ()) := by
  have op : (Gen.outside.Connection.open' (α := α) path).toOption =
      if Gen.outside.is_file (α := α) path = true ∨ Gen.outside.writable (α := α) path = true then some (Gen.outside.database (α := α) path) else none := by
    unfold Gen.outside.Connection.open'
    by_cases h : Gen.outside.is_file (α := α) path = true ∨ Gen.outside.writable (α := α) path = true
    · rw [ite_eq_left h, ite_eq_right (by rintro ⟨a, b⟩; exact h.elim a b)]; rfl
    · rw [ite_eq_right h, ite_eq_left (not_or.1 h)]; rfl
  unfold Gen.network_cache.DiskChunkCache.open_written
  dsimp only
  repeat' split
  all_goals
    rw [op]
    by_cases h : Gen.outside.is_file (α := α) path = true ∨ Gen.outside.writable (α := α) path = true
    swap
    · rw [ite_eq_right h]
      constructor
      · intro k; cases k
      · rintro ⟨_, k, _⟩; exact absurd k h
    rw [ite_eq_left h, Option.bind_eq_bind, Option.bind_some]
    generalize Gen.outside.database (α := α) path = conn
    cases h1 : conn.pragma_update (α := α) none "foreign_keys" "0" with
    | error e =>
      constructor
      · intro k; cases k
      · rintro ⟨rfl, _, k, _⟩; rw [h1] at k; cases k
    | ok u =>
      dsimp only [Except.toOption]
      rw [Option.bind_eq_bind, Option.bind_some]
      rw [u5_lock (α := α) (conn.execute_batch (α := α) "BEGIN EXCLUSIVE") _ hM _ (by
        intro i s
        cases conn.execute_batch (α := α) "BEGIN EXCLUSIVE" with
        | ok u => rfl
        | error e => dsimp only; split <;> [split <;> rfl; rfl])]
      cases h2 : conn.execute_batch (α := α) "BEGIN EXCLUSIVE" with
      | error e =>
        constructor
        · intro k; cases k
        · rintro ⟨rfl, _, _, k, _⟩; rw [h2] at k; cases k
      | ok u =>
        dsimp only
        rw [Option.bind_eq_bind, Option.bind_some]
        dsimp only
        cases h3 : Gen.outside.optional (α := α) (conn.query_row (α := α) "SELECT 1 FROM sqlite_master WHERE name = 'properties'" #[] fun row => row.get_int (α := α) 0) with
        | error e =>
          constructor
          · intro k; cases k
          · rintro ⟨rfl, _, _, _, f, k, _⟩; rw [h3] at k; cases k
        | ok f =>
          dsimp only
          rw [Option.bind_eq_bind, Option.bind_some]
          cases f with
          | some v =>
            constructor
            · intro k; cases k; exact ⟨rfl, h, h1, h2, _, h3, fun k => by cases k⟩
            · rintro ⟨rfl, _⟩; rfl
          | none =>
            rw [ite_eq_left (by simp)]
            cases h4 : conn.execute_batch (α := α) (Gen.network_cache.SCHEMA (α := α)) with
            | error e =>
              constructor
              · intro k; cases k
              · rintro ⟨rfl, _, _, _, f, k, k'⟩; rw [h3] at k; cases k; have := k' rfl; rw [h4] at this; cases this
            | ok u =>
              constructor
              · intro k; cases k; exact ⟨rfl, h, h1, h2, _, h3, fun _ => h4⟩
              · rintro ⟨rfl, _⟩; rfl

end ProjModel.U5Files
