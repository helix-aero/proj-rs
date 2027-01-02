import ProjProofs.LemmasC
import ProjModel.Gen.network_chunks.s02

/-! # `network_chunks`: a chunk that is cut, and the first chunk of a file -/

set_option linter.unusedSectionVars false

namespace ProjModel.U5Remote

open LotC Gen.network_chunks

variable {α : Type} [Num α]

/-- A chunk is cut exactly when the size of the file is known and the piece is shorter than what the file holds of this chunk, 16384 bytes at most, and
than the byte asked for: a piece that ends with the file, or that has what is asked for, is whole. -/
theorem u5_is_cut (f : RemoteFile α) (i u : ℤ) (piece : Array ℤ) (i0 : 0 ≤ i) (ht : ∀ t, f.total = some t → 0 ≤ t ∧ t < 2 ^ 64) :
    f.is_cut (α := α) i piece u = true ↔ ∃ t, f.total = some t ∧ (piece.size : ℤ) < t - i * 16384 ∧ piece.size < 16384 ∧ (piece.size : ℤ) < u := by
  have c : chunk_bytes (α := α) = 16384 := rfl
  have l : len_u64 (α := α) piece = min (piece.size : ℤ) (2 ^ 64 - 1) := by
    unfold len_u64
    split
    · next h => show Int.ofNat piece.size = _; simp only [Int.ofNat_eq_natCast] at h ⊢; omega
    · next h => show (2 ^ 64 - 1 : ℤ) = _; simp only [Int.ofNat_eq_natCast] at h; omega
  unfold RemoteFile.is_cut
  rw [c, l]
  cases h : f.total with
  | none => simp
  | some t =>
    obtain ⟨t0, t1⟩ := ht t h
    simp only [Option.some.injEq, exists_eq_left']
    show decide (_ < _) = true ↔ _
    rw [decide_eq_true_eq]
    simp only [Rs.imin, Rs.imax]
    omega

/-- The first chunk, for every file: the cache of the file is trimmed and gets what the disk has of the first chunk; the piece found there is given, else
the one that is fetched, 16384 bytes at most; a failure of the fetch is the failure given. -/
theorem u5_first_chunk (f : RemoteFile α) :
    f.first_chunk (α := α) =
      (let trimmed : RemoteFile α := { f with callbacks := { f.callbacks with chunks := ChunkCache.trim (α := α) (f.cache (α := α)) } }
       let loaded : RemoteFile α := { trimmed with callbacks := { trimmed.callbacks with chunks := trimmed.load_from_disk (α := α) 0 0 } }
       match loaded.cached (α := α) 0 with
       | .error e => .error e
       | .ok (some piece, g) => .ok (piece.extract 0 16384, g)
       | .ok (none, g) => (g.fetch (α := α) 0 0).map fun r => (r.1.extract 0 16384, r.2)) := by
  unfold RemoteFile.first_chunk
  dsimp only
  generalize RemoteFile.cached (α := α) _ 0 = c
  match c with
  | .error e => rfl
  | .ok (some piece, g) => rfl
  | .ok (none, g) =>
    show (RemoteFile.fetch (α := α) g 0 0 >>= _) = _
    dsimp only
    cases RemoteFile.fetch (α := α) g 0 0 <;> rfl

end ProjModel.U5Remote
