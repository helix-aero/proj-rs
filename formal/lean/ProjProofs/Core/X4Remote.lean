import ProjProofs.LemmasC
import ProjModel.Gen.network_chunks.s04
import ProjModel.Gen.network_chunks.s05

/-! # A file read over the network: the bytes of the file, whatever the chunks they came in -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel.X4Remote

open Gen.network_chunks LotC

variable {α : Type} [Num α]

theorem x4_until {σ ε : Type} (f : ℕ → σ → Except ε (ForInStep σ)) (Inv : ℕ → σ → Prop) (Post : σ → Prop)
    (last : ∀ x s, Inv 0 s → f x s = .ok (.done s) ∧ Post s)
    (step : ∀ n x s, Inv (n + 1) s → ∃ t, (f x s = .ok (.done t) ∧ Post t) ∨ (f x s = .ok (.yield t) ∧ ∃ m ≤ n, Inv m t)) :
    ∀ (l : List ℕ) (n : ℕ) (s : σ), Inv n s → n < l.length → ∃ t, forIn l s f = .ok t ∧ Post t := by
  intro l
  induction l with
  | nil => intro n s h le; simp at le
  | cons a l ih =>
    intro n s h le
    rcases n with _ | n
    · obtain ⟨e, p⟩ := last a s h
      exact ⟨s, by rw [List.forIn_cons, e]; rfl, p⟩
    · obtain ⟨t, ⟨e, p⟩ | ⟨e, m, hm, p⟩⟩ := step n a s h
      · exact ⟨t, by rw [List.forIn_cons, e]; rfl, p⟩
      · obtain ⟨u, e', p'⟩ := ih m t p (by simp at le; omega)
        exact ⟨u, by rw [List.forIn_cons, e]; exact e', p'⟩

/-- The bytes `i` to `j` of a file. -/
def x4_part (F : Array ℤ) (i j : ℤ) : Array ℤ := F.extract i.toNat j.toNat

/-- What is asked of the ways to get a chunk, as long as the state of the reader stays in `Good`: the size known is the one of `F`; a chunk of the memory is made of bytes of `F` from its place on, as many as one wants, a
part of a chunk included; a request to the server gives the bytes of `F` from the place of the first chunk asked on, this chunk at least and as many others as one wants. -/
structure X4Honest (F : Array ℤ) (Good : RemoteFile α → Prop) : Prop where
  size : ∀ s, Good s → s.total = some (F.size : ℤ)
  trim : ∀ s, Good s → Good { s with callbacks := { s.callbacks with chunks := ChunkCache.trim (α := α) (RemoteFile.cache (α := α) s) } }
  disk : ∀ s i, Good s → Good { s with callbacks := { s.callbacks with chunks := RemoteFile.load_from_disk (α := α) s i i } }
  memory : ∀ s (i : ℤ), Good s → 0 ≤ i → ∃ piece s', RemoteFile.cached (α := α) s i = .ok (piece, s') ∧ Good s' ∧ ∀ p, piece = some p → ∃ e, i * 16384 ≤ e ∧ p = x4_part F (i * 16384) e
  server : ∀ s (i j : ℤ), Good s → 0 ≤ i → i ≤ j → i * 16384 < (F.size : ℤ) → ∃ s' e, RemoteFile.fetch (α := α) s i j = .ok (x4_part F (i * 16384) e, s') ∧ Good s' ∧ (i + 1) * 16384 ≤ e

theorem x4_len (a : Array ℤ) (h : (a.size : ℤ) < 2 ^ 63) : len_u64 (α := α) a = a.size := by
  unfold len_u64
  rw [if_pos ⟨by rw [Int.ofNat_eq_natCast]; omega, by rw [Int.ofNat_eq_natCast]; omega⟩]; rfl

theorem x4_chunk : chunk_bytes (α := α) = 16384 := by
  unfold chunk_bytes CHUNK_SIZE
  rw [if_pos (by norm_num)]; rfl

/-- The part of the loop of `read_at` that takes from a region the bytes asked: a helper, tied to the code in `x4_read`. -/
def x4_take (left : ℤ) (out : Array ℤ) (pos index : ℤ) (self : RemoteFile α) (region : Array ℤ) : Except Gen.network.NetworkError (ForInStep (RemoteFile α × ℤ × Array ℤ × ℤ)) :=
  let skip := pos - index * chunk_bytes (α := α)
  let available := Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (len_u64 (α := α) region - skip))
  if available = 0 then pure (.done (self, left, out, pos)) else
    match ((if 0 ≤ skip ∧ skip ≤ (2 ^ 64 - 1) then Except.ok skip else Except.error (), if 0 ≤ (skip + Rs.imin left available) ∧ (skip + Rs.imin left available) ≤ (2 ^ 64 - 1) then Except.ok (skip + Rs.imin left available) else Except.error ()) : Except Unit ℤ × Except Unit ℤ) with
    | (.ok from', .ok until') =>
      if ((Int.ofNat region.size) < (CHUNK_SIZE (α := α) : Int)) ∧ (left - Rs.imin left available ≠ (0 : Int)) then pure (.done (self, left - Rs.imin left available, out ++ Rs.slice region from' until', pos + Rs.imin left available))
      else pure (.yield (self, left - Rs.imin left available, out ++ Rs.slice region from' until', pos + Rs.imin left available))
    | _ => pure (.done (self, left, out, pos))

theorem x4_take_eq (F : Array ℤ) (self : RemoteFile α) (offset left pos i e : ℤ) (h0 : 0 ≤ offset) (h1 : offset ≤ pos) (h2 : 0 < left) (h3 : pos + left ≤ F.size) (big : (F.size : ℤ) < 2 ^ 63) (hi : 0 ≤ i) (i1 : i * 16384 ≤ pos)
    (i2 : pos < (i + 1) * 16384) (he : i * 16384 ≤ e) (enough : min (min (F.size - i * 16384) 16384) (pos - i * 16384 + left) ≤ min e F.size - i * 16384) :
    ∃ count, 0 < count ∧ count ≤ left ∧ x4_take left (x4_part F offset pos) pos i self (x4_part F (i * 16384) e) = .ok (.yield (self, left - count, x4_part F offset (pos + count), pos + count)) := by
  have sz : ((x4_part F (i * 16384) e).size : ℤ) = min e F.size - i * 16384 := by
    unfold x4_part
    rw [Array.size_extract]; omega
  refine ⟨min left (min e F.size - pos), by omega, by omega, ?_⟩
  have av : Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (len_u64 (α := α) (x4_part F (i * 16384) e) - (pos - i * 16384))) = min e F.size - pos := by
    rw [x4_len _ (by omega), sz]
    unfold Rs.imax Rs.imin; omega
  have mn : Rs.imin left (min e F.size - pos) = min left (min e F.size - pos) := by unfold Rs.imin; omega
  unfold x4_take
  dsimp only
  rw [x4_chunk, av, if_neg (by omega), mn, if_pos (by omega), if_pos (by omega)]
  dsimp only
  rw [if_neg (by rw [Int.ofNat_eq_natCast, sz]; unfold CHUNK_SIZE; omega)]
  have cat : x4_part F offset pos ++ Rs.slice (x4_part F (i * 16384) e) (pos - i * 16384) (pos - i * 16384 + min left (min e F.size - pos)) = x4_part F offset (pos + min left (min e F.size - pos)) := by
    unfold Rs.slice x4_part
    rw [Array.extract_extract, show (i * 16384).toNat + (pos - i * 16384).toNat = pos.toNat by omega,
      show min ((i * 16384).toNat + (pos - i * 16384 + min left (min e F.size - pos)).toNat) e.toNat = (pos + min left (min e F.size - pos)).toNat by omega, Array.extract_append_extract]
    congr 1 <;> omega
  rw [cat]; rfl

/-- A file read over the network gives every byte asked, no less and in order: for any place and any length, the bytes of the file from there on, up to its end. The hypothesis is on the ways to get a chunk (`X4Honest`),
not on how the bytes are cut in chunks, nor on which of them are in the memory; less than a million bytes in one read. -/
theorem x4_read (F : Array ℤ) (Good : RemoteFile α → Prop) (honest : X4Honest F Good) (s : RemoteFile α) (hs : Good s) (offset len : ℤ) (h0 : 0 ≤ offset) (hl : 0 ≤ len) (small : len < Rs.loopFuel) (big : (F.size : ℤ) < 2 ^ 63) :
    ∃ s', RemoteFile.read_at (α := α) s offset len = .ok (x4_part F offset (offset + len), s') ∧ Good s' := by
  have none' : ∀ j, j ≤ offset ∨ (F.size : ℤ) ≤ offset → x4_part F offset j = #[] := by
    intro j hj
    unfold x4_part
    apply Array.eq_empty_of_size_eq_zero
    rw [Array.size_extract]; omega
  have fuel : (Rs.loopFuel : ℤ) = 1000000 := rfl
  unfold RemoteFile.read_at
  dsimp only
  by_cases l0 : len = 0
  · rw [if_pos l0, none' (offset + len) (.inl (by omega))]; exact ⟨s, rfl, hs⟩
  rw [if_neg l0, honest.size s hs]
  dsimp only
  by_cases past : offset ≥ F.size
  · rw [if_pos past, none' (offset + len) (.inr past)]; exact ⟨s, rfl, hs⟩
  rw [if_neg past, if_pos (by omega)]
  have lf : Rs.imin (Rs.imin ((Except.ok len : Except Unit ℤ).toOption.getD (2 ^ 64 - 1)) (2 ^ 64 - 1 - offset)) (F.size - offset) = min len (F.size - offset) := by
    unfold Rs.imin Except.toOption; simp only [Option.getD_some]; omega
  rw [lf, Std.Legacy.Range.forIn_eq_forIn_range']
  generalize hf : (fun (x : ℕ) (s : RemoteFile α × ℤ × Array ℤ × ℤ) => _) = f
  have run := x4_until f
    (fun n q => Good q.1 ∧ q.2.1 = n ∧ offset ≤ q.2.2.2 ∧ q.2.2.2 + q.2.1 = offset + min len (F.size - offset) ∧ q.2.2.1 = x4_part F offset q.2.2.2)
    (fun q => Good q.1 ∧ q.2.2.1 = x4_part F offset (offset + len)) (by
      rintro x ⟨s, left, out, pos⟩ ⟨g, e1, e2, e3, e4⟩
      dsimp only at g e1 e2 e3 e4
      constructor
      · rw [← hf]; dsimp only
        rw [if_pos (by omega)]; rfl
      · refine ⟨g, ?_⟩
        dsimp only
        rw [e4]
        unfold x4_part
        apply Array.ext
        · rw [Array.size_extract, Array.size_extract]; omega
        · intro k h1 h2; simp) (by
      rintro n x ⟨s, left, out, pos⟩ ⟨g, e1, e2, e3, e4⟩
      dsimp only at g e1 e2 e3 e4
      subst e4
      obtain ⟨i, hi⟩ : ∃ i, i = pos.tdiv 16384 := ⟨_, rfl⟩
      have hi' : i = pos / 16384 := by rw [hi]; exact Int.tdiv_eq_ediv_of_nonneg (by omega)
      obtain ⟨j, hj⟩ : ∃ j, j = (pos + left - 1).tdiv 16384 := ⟨_, rfl⟩
      have hj' : j = (pos + left - 1) / 16384 := by rw [hj]; exact Int.tdiv_eq_ediv_of_nonneg (by omega)
      have use : ∀ (s2 : RemoteFile α) (e : ℤ), Good s2 → i * 16384 ≤ e → min (min (F.size - i * 16384) 16384) (pos - i * 16384 + left) ≤ min e F.size - i * 16384 → ∃ t, (x4_take left (x4_part F offset pos) pos i s2 (x4_part F (i * 16384) e) = .ok (.done t) ∧ Good t.1 ∧ t.2.2.1 = x4_part F offset (offset + len)) ∨
          (x4_take left (x4_part F offset pos) pos i s2 (x4_part F (i * 16384) e) = .ok (.yield t) ∧ ∃ m ≤ n, Good t.1 ∧ t.2.1 = m ∧ offset ≤ t.2.2.2 ∧ t.2.2.2 + t.2.1 = offset + min len (F.size - offset) ∧ t.2.2.1 = x4_part F offset t.2.2.2) := by
        intro s2 e g2 he en
        obtain ⟨c, c1, c2, q⟩ := x4_take_eq F s2 offset left pos i e h0 e2 (by omega) (by omega) big (by omega) (by omega) (by omega) he en
        exact ⟨_, .inr ⟨q, (left - c).toNat, by omega, g2, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, rfl⟩⟩
      obtain ⟨piece, s1, c1, g1, c2⟩ := honest.memory _ i (honest.disk s i g) (by omega)
      rw [← hf]
      dsimp only
      rw [if_neg (by omega), x4_chunk, ← hi, ← hj, c1]
      simp only [except_bind_ok]
      cases piece with
      | some p =>
        obtain ⟨e, he, rfl⟩ := c2 p rfl
        dsimp only
        by_cases cut : s1.is_cut (α := α) i (x4_part F (i * 16384) e) (pos - i * 16384 + left) = true
        · obtain ⟨s2, e2', q, g2, he2⟩ := honest.server s1 i j g1 (by omega) (by omega) (by omega)
          rw [if_pos cut, q]
          simp only [except_bind_ok]
          have u := use s2 e2' g2 (by omega) (by omega)
          unfold x4_take at u
          rw [x4_chunk] at u
          exact u
        · rw [if_neg cut]
          have en : min (min (F.size - i * 16384) 16384) (pos - i * 16384 + left) ≤ min e F.size - i * 16384 := by
            have sz : ((x4_part F (i * 16384) e).size : ℤ) = min e F.size - i * 16384 := by
              unfold x4_part
              rw [Array.size_extract]; omega
            unfold RemoteFile.is_cut at cut
            dsimp only at cut
            rw [honest.size s1 g1, x4_len _ (by omega), x4_chunk, sz] at cut
            simp only [Option.map_some, Option.getD_some, decide_eq_true_eq] at cut
            unfold Rs.imax Rs.imin at cut
            omega
          have u := use s1 e g1 he en
          unfold x4_take at u
          rw [x4_chunk] at u
          exact u
      | none =>
        dsimp only
        obtain ⟨s2, e2', q, g2, he2⟩ := honest.server s1 i j g1 (by omega) (by omega) (by omega)
        rw [q]
        simp only [except_bind_ok]
        by_cases cut : s2.is_cut (α := α) i (x4_part F (i * 16384) e2') (pos - i * 16384 + left) = true
        · obtain ⟨s3, e3', q, g3, he3⟩ := honest.server s2 i j g2 (by omega) (by omega) (by omega)
          rw [if_pos cut, q]
          simp only [except_bind_ok]
          have u := use s3 e3' g3 (by omega) (by omega)
          unfold x4_take at u
          rw [x4_chunk] at u
          exact u
        · rw [if_neg cut]
          have u := use s2 e2' g2 (by omega) (by omega)
          unfold x4_take at u
          rw [x4_chunk] at u
          exact u)
  obtain ⟨t, e, g, o⟩ := run (List.range' [:Rs.loopFuel].start [:Rs.loopFuel].size [:Rs.loopFuel].step) (min len (F.size - offset)).toNat
    ({ s with callbacks := { s.callbacks with chunks := ChunkCache.trim (α := α) (RemoteFile.cache (α := α) s) } }, min len (F.size - offset), #[], offset)
    ⟨honest.trim s hs, (Int.toNat_of_nonneg (show 0 ≤ min len (F.size - offset) by omega)).symm, le_rfl, rfl, (none' offset (.inl le_rfl)).symm⟩ (by simp [Std.Legacy.Range.size]; omega)
  refine ⟨t.1, ?_, g⟩
  rw [← o]
  have e' := e
  simp only [honest.size s hs] at e'
  first
    | rw [e]; rfl
    | rw [e']; rfl

theorem x4_reader (F : Array ℤ) (Good : RemoteFile α → Prop) (honest : X4Honest F Good) (r : RemoteReader α) (s : RemoteFile α) (hf : r.file = .Remote s) (hs : Good s) (hw : r.window = none) (h0 : 0 ≤ r.position)
    (hp : r.position ≤ F.size) (big : (F.size : ℤ) < 2 ^ 63) (buf : Array ℤ) (small : buf.size < Rs.loopFuel) :
    ∃ out, RemoteReader.read (α := α) r buf = .ok (min (buf.size : ℤ) (F.size - r.position), { r with position := r.position + min (buf.size : ℤ) (F.size - r.position) }, out) ∧ out.size = buf.size ∧
      out.extract 0 (min (buf.size : ℤ) (F.size - r.position)).toNat = x4_part F r.position (r.position + buf.size) := by
  unfold RemoteReader.read
  dsimp only
  by_cases e : buf.isEmpty = true
  · obtain rfl : buf = #[] := by simpa using e
    refine ⟨#[], ?_, rfl, ?_⟩
    · rw [if_pos e]
      have : min ((#[] : Array ℤ).size : ℤ) (F.size - r.position) = 0 := by simp; omega
      rw [this, add_zero]; rfl
    · unfold x4_part; simp
  · rw [if_neg e]
    have wr : RemoteReader.window_read (α := α) r (Int.ofNat buf.size) = (none, r) := by
      unfold RemoteReader.window_read
      simp only [hw]
      rfl
    obtain ⟨s', q, -⟩ := x4_read F Good honest s hs r.position buf.size h0 (by omega) (by exact_mod_cast small) big
    have fl : RemoteReader.file' (α := α) r = .Remote s := by unfold RemoteReader.file'; rw [hf]; rfl
    have ga : Gen.grid_file.GridFile.read_at (α := α) (.Remote s) r.position (Int.ofNat buf.size) = .ok (x4_part F r.position (r.position + buf.size), .Remote s') := by
      unfold Gen.grid_file.GridFile.read_at
      dsimp only
      rw [show (Int.ofNat buf.size) = (buf.size : ℤ) from rfl, q]
      rfl
    have sz : ((x4_part F r.position (r.position + buf.size)).size : ℤ) = min (buf.size : ℤ) (F.size - r.position) := by
      unfold x4_part
      rw [Array.size_extract]; omega
    rw [wr]
    dsimp only
    rw [fl, ga]
    simp only [except_bind_ok]
    have cnt : Rs.imin (Int.ofNat (x4_part F r.position (r.position + buf.size)).size) (Int.ofNat buf.size) = min (buf.size : ℤ) (F.size - r.position) := by
      rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, sz]; unfold Rs.imin; omega
    have sl : Rs.slice (x4_part F r.position (r.position + buf.size)) 0 (min (buf.size : ℤ) (F.size - r.position)) = x4_part F r.position (r.position + buf.size) := by
      unfold Rs.slice
      rw [Array.extract_eq_self_iff]; right; constructor
      · rfl
      · omega
    rw [cnt, sl, x4_len _ (by omega), sz, show Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (r.position + min (buf.size : ℤ) (F.size - r.position))) = r.position + min (buf.size : ℤ) (F.size - r.position) by unfold Rs.imax Rs.imin; omega]
    refine ⟨_, rfl, ?_, ?_⟩
    · unfold Rs.blit
      simp only [Array.size_append, Array.size_extract]
      omega
    · unfold Rs.blit
      have k : (min (buf.size : ℤ) (F.size - r.position)).toNat = (x4_part F r.position (r.position + buf.size)).size := by omega
      rw [k]
      simp

/-- A reader that is asked again and again, with buffers of any sizes: the bytes put in them, one after the other. -/
def x4_again : RemoteReader α → List (Array ℤ) → Except Gen.outside.IoError (Array ℤ × RemoteReader α)
  | r, [] => .ok (#[], r)
  | r, buf :: l => do
    let (n, r, out) ← RemoteReader.read (α := α) r buf
    let (rest, r) ← x4_again r l
    return (out.extract 0 n.toNat ++ rest, r)

/-- A file of the network read piece after piece is the file: whatever the sizes of the buffers, the bytes that they get one after the other are those of the file from the place of the reader on, as many as the buffers hold
in all or up to the end of the file, and the reader is left just after the last one. -/
theorem x4_pieces (F : Array ℤ) (Good : RemoteFile α → Prop) (honest : X4Honest F Good) (s : RemoteFile α) (hs : Good s) (big : (F.size : ℤ) < 2 ^ 63) (bufs : List (Array ℤ)) :
    ∀ r : RemoteReader α, r.file = .Remote s → r.window = none → 0 ≤ r.position → r.position ≤ F.size → (∀ b ∈ bufs, b.size < Rs.loopFuel) →
      x4_again r bufs = .ok (x4_part F r.position (r.position + (bufs.map Array.size).sum), { r with position := min (r.position + (bufs.map Array.size).sum) F.size }) := by
  induction bufs with
  | nil =>
    intro r _ _ h0 hp _
    unfold x4_again x4_part
    simp [min_eq_left hp]
  | cons b l ih =>
    intro r hf hw h0 hp small
    obtain ⟨out, q, -, o⟩ := x4_reader F Good honest r s hf hs hw h0 hp big b (small b (by simp))
    have next := ih { r with position := r.position + min (b.size : ℤ) (F.size - r.position) } hf hw (by dsimp only; omega) (by dsimp only; omega) (fun c hc => small c (by simp [hc]))
    unfold x4_again
    rw [q]
    simp only [except_bind_ok]
    rw [next]
    simp only [except_bind_ok]
    rw [o, List.map_cons, List.sum_cons]
    generalize (l.map Array.size).sum = S
    have join : x4_part F r.position (r.position + b.size) ++ x4_part F (r.position + min (b.size : ℤ) (F.size - r.position)) (r.position + min (b.size : ℤ) (F.size - r.position) + S) =
        x4_part F r.position (r.position + ((b.size + S : ℕ) : ℤ)) := by
      unfold x4_part
      by_cases c : (b.size : ℤ) ≤ F.size - r.position
      · rw [min_eq_left c, Array.extract_append_extract]
        congr 1 <;> push_cast <;> omega
      · have : F.extract (r.position + min (b.size : ℤ) (F.size - r.position)).toNat (r.position + min (b.size : ℤ) (F.size - r.position) + S).toNat = #[] := by
          apply Array.eq_empty_of_size_eq_zero; rw [Array.size_extract]; omega
        rw [this, Array.append_empty]
        apply Array.ext
        · rw [Array.size_extract, Array.size_extract]; omega
        · intro k h1 h2; simp
    rw [join, show min (r.position + min (b.size : ℤ) (F.size - r.position) + S) (F.size : ℤ) = min (r.position + ((b.size + S : ℕ) : ℤ)) F.size by push_cast; omega]
    rfl

end ProjModel.X4Remote
