import ProjProofs.LemmasC
import ProjModel.Gen.network_chunks.s02
import ProjModel.Gen.network_chunks.s04

/-! # A remote file: what is kept of a reply, and the place of its reader -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace ProjModel.T5Remote

open ProjModel LotC Gen.network_chunks

variable {α : Type} [Num α]

/-- A reply is kept only when the memory holds the very version this file reads, size, date and tag; its pieces are then stored from the first one
on, in memory and in `cache.db`. With another version, or none on one side alone, the memory is left as it was: no byte of one version is ever put with
those of another, and nothing goes to the disk. -/
theorem t5_keep (f : RemoteFile α) (low : ℤ) (data : Array ℤ) :
    (Rs.mapGet f.cache.properties f.url = f.version → f.keep low data = (f.cache.store (α := α) f.url low data,
      match f.version with | some v => f.store_on_disk low data v | none => #[])) ∧
    (Rs.mapGet f.cache.properties f.url ≠ f.version → f.keep low data = (f.cache, #[])) := by
  constructor
  · intro h
    unfold RemoteFile.keep
    exact (ite_eq_right (c := Rs.mapGet f.cache.properties f.url ≠ f.version) (not_not.2 h)).trans rfl
  · intro h
    unfold RemoteFile.keep
    exact (ite_eq_left (c := Rs.mapGet f.cache.properties f.url ≠ f.version) h).trans rfl

/-- A file without a `cache.db`, or whose `cache.db` does not open: loading leaves the memory as it is, nothing is written, neither pieces nor
properties, and the file learns nothing, size and version included. -/
theorem t5_no_disk (f : RemoteFile α) (first last : ℤ) (data : Array ℤ) (v : Validators)
    (hb : ∀ s, f.disk = some s → Gen.network_cache.DiskChunkCache.open' (α := α) s.path = none) :
    f.load_from_disk first last = f.cache ∧ f.store_on_disk first data v = #[] ∧ f.properties_to_disk v = none ∧
      f.properties_from_disk = f := by
  unfold RemoteFile.load_from_disk RemoteFile.store_on_disk RemoteFile.properties_to_disk RemoteFile.properties_from_disk
  dsimp only
  cases h : f.disk with
  | none => exact ⟨rfl, rfl, rfl, rfl⟩
  | some s =>
    dsimp only
    rw [hb s h]
    refine ⟨?_, rfl, rfl, rfl⟩
    rw [ite_eq_left trivial]
    cases Rs.mapGet f.cache.properties f.url with
    | none => rfl
    | some k =>
      dsimp only
      split <;> rfl

/-- Moving in a remote file. From the start: always, to this place. From here, or from the end: exactly when the place is from 0 to `2^64 - 1`, and
from the end only if the size is known. The answer is the new place, only the place changes, and a refusal gives no reader back. -/
theorem t5_seek (r : RemoteReader α) (d place : ℤ) (r' : RemoteReader α) :
    r.seek (.Start d) = .ok (d, { r with position := d }) ∧
    (r.seek (.Current d) = .ok (place, r') ↔
      place = r.position + d ∧ 0 ≤ place ∧ place ≤ 2 ^ 64 - 1 ∧ r' = { r with position := place }) ∧
    (r.seek (.End d) = .ok (place, r') ↔ ∃ size, Gen.grid_file.GridFile.size (α := α) r.file' = some size ∧
      place = size + d ∧ 0 ≤ place ∧ place ≤ 2 ^ 64 - 1 ∧ r' = { r with position := place }) := by
  have last : ∀ n : ℤ, ((Rs.okOr (if 0 ≤ n ∧ n ≤ (2 ^ 64 - 1) then some n else none)
        (Gen.outside.IoError.other (α := α) "seek before the start of the file") >>= fun k =>
        (pure (k, ({ r with position := k } : RemoteReader α)) : Except Gen.outside.IoError _)) = .ok (place, r')) ↔
      place = n ∧ 0 ≤ place ∧ place ≤ 2 ^ 64 - 1 ∧ r' = { r with position := place } := by
    intro n
    by_cases h : 0 ≤ n ∧ n ≤ (2 ^ 64 - 1)
    · rw [ite_eq_left h]
      change (Except.ok (n, ({ r with position := n } : RemoteReader α)) : Except Gen.outside.IoError _) = _ ↔ _
      constructor
      · intro k; cases k; exact ⟨rfl, h.1, h.2, rfl⟩
      · rintro ⟨rfl, _, _, rfl⟩; rfl
    · rw [ite_eq_right h]
      constructor
      · intro k; cases k
      · rintro ⟨rfl, a, b, _⟩; exact absurd ⟨a, b⟩ h
  refine ⟨rfl, last _, ?_⟩
  unfold RemoteReader.seek
  dsimp only
  cases h : Gen.grid_file.GridFile.size (α := α) r.file' with
  | none =>
    constructor
    · intro k; cases k
    · rintro ⟨s, k, _⟩; cases k
  | some s =>
    refine (last (s + d)).trans ⟨fun k => ⟨s, rfl, k⟩, ?_⟩
    rintro ⟨s', e, k⟩; cases e; exact k

end ProjModel.T5Remote
