import ProjProofs.Core.M6Remote
import ProjProofs.Core.M6Chunks
import ProjModel.Gen.network.s08
import ProjModel.Gen.network_chunks.s07

/-! # `network_chunks`, `network`: what a file fetched is

Over any `Num`. The server is not in the model: a statement here holds for every reply. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.N6Remote

open Gen.network_chunks LotC

variable {α : Type} [Num α]

/-- A file read as a whole is not empty, no longer than allowed, and did not change on the server while it was read. -/
theorem n6_read_whole (f g : RemoteFile α) (m : Int) (b : Array Int) (h : f.read_whole m = (some b, g)) :
    b ≠ #[] ∧ len_u64 (α := α) b ≤ m ∧ g.changed = false := by
  unfold RemoteFile.read_whole at h
  simp only [id_run, id_pure, id_bind] at h
  generalize hr : (forIn (Rs.rangeI 0 (MAX_WHOLE_READS (α := α))) ((none, f) : Option (Option (Array Int) × RemoteFile α) × RemoteFile α) _ : Id _) = r at h
  have q : ∀ x, r.1 = some x → ∀ b, x.1 = some b → b ≠ #[] ∧ len_u64 (α := α) b ≤ m ∧ x.2.changed = false := by
    rw [← hr]
    refine array_inv (Rs.rangeI 0 (MAX_WHOLE_READS (α := α))) _ _ (fun _ (s : Option (Option (Array Int) × RemoteFile α) × RemoteFile α) => s.1 = none)
      (fun (s : Option (Option (Array Int) × RemoteFile α) × RemoteFile α) => ∀ x, s.1 = some x → ∀ b, x.1 = some b → b ≠ #[] ∧ len_u64 (α := α) b ≤ m ∧ x.2.changed = false) rfl
      (fun s hs x hx => by rw [hs] at hx; cases hx) ?_
    intro i hi s hs
    by_cases c : (s.2.read_whole_once m).2.changed = true
    · right; simp only [c, not_true_eq_false, ite_false]; exact ⟨_, rfl, rfl⟩
    · left; simp only [c, not_false_eq_true, ite_true]
      refine ⟨_, rfl, ?_⟩
      intro x hx b hb
      cases hx
      obtain ⟨h1, n, h2, h3, _⟩ := M6Remote.m6_read_whole_once s.2 (s.2.read_whole_once m).2 m b (Prod.ext hb rfl)
      exact ⟨h1, by omega, by simpa using c⟩
  cases hx : r.1 with
  | none => rw [hx] at h; cases h
  | some x => rw [hx] at h; simp only at h; subst h; exact q _ hx _ rfl

/-- What a url gives, read through the callbacks, is not empty and is 512 MiB at most. -/
theorem n6_fetch_with_callbacks (c : Gen.network.Callbacks α) (url : String) (b : Array Int)
    (h : Gen.network.fetch_with_callbacks c url = some b) : b ≠ #[] ∧ len_u64 (α := α) b ≤ 536870912 := by
  unfold Gen.network.fetch_with_callbacks at h
  simp only [id_run, id_pure, id_bind] at h
  have q : ∀ k : RemoteFile α, (k.read_whole (Gen.network.MAX_GRID_BYTES (α := α))).1 = some b → b ≠ #[] ∧ len_u64 (α := α) b ≤ 536870912 := by
    intro k hk
    have := n6_read_whole k _ _ b (Prod.ext hk rfl)
    exact ⟨this.1, this.2.1⟩
  repeat' split at h
  all_goals first | cases h | exact q _ h

/-- Reading from a remote file: never more bytes than the buffer holds, the buffer keeps its size and what it had after
the bytes read, and the reader moves by as many bytes. -/
theorem n6_reader_read (r r' : RemoteReader α) (buf buf' : Array Int) (n : Int) (hp : 0 ≤ r.position)
    (h : r.read buf = .ok (n, r', buf')) :
    0 ≤ n ∧ n ≤ buf.size ∧ buf'.size = buf.size ∧ (∀ i : Nat, n ≤ i → buf'[i]? = buf[i]?) ∧
      r'.position = Rs.imin (2 ^ 64 - 1) (r.position + n) ∨ (buf = #[] ∧ n = 0 ∧ r' = r ∧ buf' = buf) := by
  have bl : ∀ x : Array Int, x.size ≤ buf.size → (Rs.blit buf 0 x).size = buf.size ∧ ∀ i : Nat, (x.size : Int) ≤ i → (Rs.blit buf 0 x)[i]? = buf[i]? := by
    intro x hx
    unfold Rs.blit
    refine ⟨by simp; omega, fun i hi => ?_⟩
    have hi' : x.size ≤ i := by omega
    simp only [Array.getElem?_append, Array.size_append, Array.size_extract, Array.getElem?_extract]
    have e : x.size + (i - x.size) = i := by omega
    simp
    split
    · omega
    · by_cases hb : i < buf.size
      · rw [e]; try rw [if_pos (by omega)]
      · simp [hb]; try omega
  have pos : ∀ x : Array Int, Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (r.position + len_u64 (α := α) x)) = Rs.imin (2 ^ 64 - 1) (r.position + (x.size : Int)) := by
    intro x
    have a : len_u64 (α := α) x = x.size ∨ (len_u64 (α := α) x = 2 ^ 64 - 1 ∧ (2 ^ 64 - 1 : Int) < x.size) := by
      unfold len_u64
      split
      · left; rfl
      · next h => right; have : 0 ≤ Int.ofNat x.size := Int.natCast_nonneg _; rw [not_and] at h; have := h this; exact ⟨rfl, by simpa using this⟩
    simp only [Rs.imax, Rs.imin]
    rcases a with a | ⟨a, b⟩ <;> rw [a] <;> omega
  unfold RemoteReader.read at h
  extract_lets s0 b0 at h
  split at h
  · next c => right; injection h with h; injection h with h1 h; injection h with h2 h; exact ⟨by simpa [b0] using c, h1.symm, h2.symm, h.symm⟩
  · left
    have w := M6Chunks.m6_window_read r (Int.ofNat buf.size) (Int.natCast_nonneg _)
    cases hw : r.window with
    | none =>
      rw [w.1 hw] at h
      dsimp only at h
      obtain ⟨⟨bytes, u⟩, _, h⟩ := bind_eq_ok h
      cases h
      have hs : (Rs.slice bytes 0 (Rs.imin (Int.ofNat bytes.size) (Int.ofNat buf.size))).size = min bytes.size buf.size := by
        simp only [Rs.slice, Rs.imin, Array.size_extract]; simp; omega
      obtain ⟨b1, b2⟩ := bl _ (by rw [hs]; exact min_le_right _ _)
      refine ⟨by simp [Rs.imin], by simp only [Rs.imin, b0]; simp, b1, fun i hi => b2 i ?_, ?_⟩
      · rw [hs]; simpa [Rs.imin] using hi
      · show Rs.imax 0 _ = _
        rw [pos, hs]; simp [Rs.imin, b0]
    | some q =>
      obtain ⟨start, bytes⟩ := q
      obtain ⟨w1, served, w2, w3, _⟩ := w.2 start bytes hw
      rw [show r.window_read (Int.ofNat buf.size) = (some served, r) from Prod.ext w2 w1] at h
      cases h
      obtain ⟨b1, b2⟩ := bl served (by have : (served.size : Int) ≤ buf.size := w3; omega)
      exact ⟨Int.natCast_nonneg _, w3, b1, b2, pos served⟩

/-- A grid fetched by its name was allowed: the callbacks were there and the network was on for it; it is not empty and
is 512 MiB at most. -/
theorem n6_fetch_missing (name : String) (b : Array Int) (h : Gen.network.fetch_missing (α := α) name = some b) :
    b ≠ #[] ∧ len_u64 (α := α) b ≤ 536870912 ∧ ∃ t, Gen.network.decide_download (α := α) name = some t ∧
      ∃ c, Gen.network.GridContext.reading_callbacks (α := α) (Gen.network.context (α := α)) = some c ∧
        Gen.network.fetch_with_callbacks c t.url = some b := by
  unfold Gen.network.fetch_missing at h
  rw [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨t, ht, h⟩ := h
  dsimp only at h
  rw [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨c, hc, h⟩ := h
  exact ⟨(n6_fetch_with_callbacks c _ b h).1, (n6_fetch_with_callbacks c _ b h).2, t, ht, c, hc, h⟩

/-- A file opened for the callbacks of the caller: they were there, the network was on for this name, and the file is a
new one on the address the name was decided to have. -/
theorem n6_callback_file (name : String) (f : RemoteFile α) :
    callback_file (α := α) name = some f ↔
    ∃ t c, Gen.network.decide_download (α := α) name = some t ∧
      Gen.network.GridContext.reading_callbacks (α := α) (Gen.network.context (α := α)) = some c ∧ f = RemoteFile.new t.url c := by
  unfold callback_file
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq]
  constructor
  · rintro ⟨c, hc, t, ht, h⟩; exact ⟨t, c, ht, hc, h.symm⟩
  · rintro ⟨t, c, ht, hc, h⟩; exact ⟨c, hc, t, ht, h.symm⟩

end ProjModel.N6Remote
