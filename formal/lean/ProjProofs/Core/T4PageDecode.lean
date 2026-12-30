import ProjProofs.LemmasC
import ProjModel.Gen.projdb_pages.s01

/-! # `projdb_pages`: what a stream gives, and the page of a group -/

namespace ProjModel.T4PageDecode

open Gen.projdb_pages

variable {α : Type} [Num α]

theorem t4_setIdx_size (a : Array Int) (i v : Int) : (Rs.setIdx a i v).size = a.size := by simp [Rs.setIdx]

theorem t4_idx_setIdx (a : Array Int) (i j v : Int) (hi : 0 ≤ i) (hj : 0 ≤ j) (h : i < a.size) :
    Rs.idx (Rs.setIdx a i v) j = if j = i then v else Rs.idx a j := by
  have hi' : i.toNat < a.size := by omega
  unfold Rs.idx Rs.setIdx
  by_cases e : j = i
  · subst e; simp [Array.getD, hi']
  · have e' : ¬ i.toNat = j.toNat := by omega
    simp only [if_neg e, Array.getD, Array.size_setIfInBounds]
    split_ifs with q
    · exact Array.getElem_setIfInBounds_ne q e'
    · rfl

theorem t4_idx_slice (a : Array Int) (lo hi i : Int) (h0 : 0 ≤ lo) (hi0 : 0 ≤ i) (h : lo + i < hi) (hs : hi ≤ a.size) :
    Rs.idx (Rs.slice a lo hi) i = Rs.idx a (lo + i) := by
  have e : (lo + i).toNat = lo.toNat + i.toNat := by omega
  have h1 : lo.toNat + i.toNat < a.size := by omega
  have h2 : i.toNat < min hi.toNat a.size - lo.toNat := by omega
  simp [Rs.idx, Rs.slice, Array.getD, e, h1, h2]

theorem t4_slice_size (a : Array Int) (lo hi : Int) (h0 : 0 ≤ lo) (h : lo ≤ hi) (hs : hi ≤ a.size) :
    ((Rs.slice a lo hi).size : Int) = hi - lo := by
  simp only [Rs.slice, Array.size_extract]; omega

theorem t4_ext (a b : Array Int) (hs : a.size = b.size) (h : ∀ i : Int, 0 ≤ i → i < a.size → Rs.idx a i = Rs.idx b i) :
    a = b := by
  apply Array.ext hs
  intro i h1 h2
  have := h i (by omega) (by exact_mod_cast h1)
  simpa [Rs.idx, Array.getD, h1, h2] using this

/-- The bytes that `inflated` gives go to `out` from `from'` on; the others stay. Too many bytes, or none, and `out` is as
it was. -/
theorem t4_decompress (d : Gen.outside.DecompressorOxide) (stream out : Array Int) (from' flags : Int) (h0 : 0 ≤ from') :
    match Gen.outside.inflated (α := α) (d.fed ++ stream) (Rs.slice out 0 from') with
    | none => Gen.outside.decompress (α := α) d stream out from' flags
        = ((.NeedsMoreInput, Int.ofNat stream.size, 0), ⟨d.fed ++ stream⟩, out)
    | some bytes =>
      if from' + bytes.size > out.size then Gen.outside.decompress (α := α) d stream out from' flags
        = ((.HasMoreOutput, Int.ofNat stream.size, 0), ⟨d.fed ++ stream⟩, out)
      else ∃ r, Gen.outside.decompress (α := α) d stream out from' flags
          = ((.Done, Int.ofNat stream.size, Int.ofNat bytes.size), ⟨d.fed ++ stream⟩, r) ∧ r.size = out.size
        ∧ ∀ i, 0 ≤ i → Rs.idx r i = if from' ≤ i ∧ i < from' + bytes.size then Rs.idx bytes (i - from') else Rs.idx out i := by
  unfold Gen.outside.decompress
  cases h : Gen.outside.inflated (α := α) (d.fed ++ stream) (Rs.slice out 0 from') with
  | none => simp only [h]; rfl
  | some bytes =>
    simp only [h]
    by_cases c : from' + bytes.size > out.size
    · have c' : from' + Int.ofNat bytes.size > Int.ofNat out.size := c
      rw [if_pos c, if_pos c']; rfl
    · have c' : ¬ from' + Int.ofNat bytes.size > Int.ofNat out.size := c
      rw [if_neg c, if_neg c']
      refine LotC.array_inv (bytes.mapIdx fun k x => ((k : Int), x)) out _
        (fun k r => r.size = out.size ∧ ∀ i, 0 ≤ i →
          Rs.idx r i = if from' ≤ i ∧ i < from' + k then Rs.idx bytes (i - from') else Rs.idx out i)
        (fun r => ∃ r', ((Gen.outside.TINFLStatus.Done, Int.ofNat stream.size, Int.ofNat bytes.size),
            (⟨d.fed ++ stream⟩ : Gen.outside.DecompressorOxide), r)
          = ((.Done, Int.ofNat stream.size, Int.ofNat bytes.size), ⟨d.fed ++ stream⟩, r') ∧ r'.size = out.size
          ∧ ∀ i, 0 ≤ i → Rs.idx r' i = if from' ≤ i ∧ i < from' + bytes.size then Rs.idx bytes (i - from') else Rs.idx out i)
        ⟨rfl, ?_⟩ ?_ ?_
      · intro i hi; rw [if_neg (by omega)]
      · rintro r ⟨h1, h2⟩
        exact ⟨r, rfl, h1, by simpa using h2⟩
      · rintro k hk r ⟨h1, h2⟩
        have hk' : k < bytes.size := by simpa using hk
        refine .inr ⟨_, rfl, ?_, ?_⟩
        · rw [t4_setIdx_size, h1]
        · intro i hi
          simp only [Array.getElem_mapIdx]
          rw [t4_idx_setIdx _ _ _ _ (by omega) hi (by omega), h2 i hi]
          by_cases e : i = from' + k
          · rw [if_pos e, if_pos (by omega), e, show from' + (k : Int) - from' = k by ring]
            simp [Rs.idx, Array.getD, hk']
          · rw [if_neg e]
            by_cases q : from' ≤ i ∧ i < from' + k
            · rw [if_pos q, if_pos (by push_cast; omega)]
            · rw [if_neg q, if_neg (by push_cast; omega)]

/-- The end of a stream gives its number of bytes and writes them from `from'` on, after the bytes that served as its
dictionary. A stream that is cut, or too long for `out`, is refused and writes nothing. -/
theorem t4_inflate (d : Gen.outside.DecompressorOxide) (stream out : Array Int) (from' : Int) (h0 : 0 ≤ from') :
    match Gen.outside.inflated (α := α) (d.fed ++ stream) (Rs.slice out 0 from') with
    | none => inflate (α := α) d stream out from' = (none, ⟨d.fed ++ stream⟩, out)
    | some bytes =>
      if from' + bytes.size > out.size then inflate (α := α) d stream out from' = (none, ⟨d.fed ++ stream⟩, out)
      else ∃ r, inflate (α := α) d stream out from' = (some (bytes.size : Int), ⟨d.fed ++ stream⟩, r) ∧ r.size = out.size
        ∧ ∀ i, 0 ≤ i → Rs.idx r i = if from' ≤ i ∧ i < from' + bytes.size then Rs.idx bytes (i - from') else Rs.idx out i := by
  have h := t4_decompress (α := α) d stream out from' (Gen.outside.TINFL_FLAG_USING_NON_WRAPPING_OUTPUT_BUF (α := α)) h0
  unfold inflate
  cases e : Gen.outside.inflated (α := α) (d.fed ++ stream) (Rs.slice out 0 from') with
  | none => simp only [e] at h ⊢; rw [h]; rfl
  | some bytes =>
    simp only [e] at h ⊢
    by_cases c : from' + bytes.size > out.size
    · rw [if_pos c] at h ⊢; rw [h]; rfl
    · rw [if_neg c] at h ⊢
      obtain ⟨r, h1, h2⟩ := h
      exact ⟨r, by rw [h1]; rfl, h2⟩

/-- A whole stream is accepted when it gives as many bytes as `out` has, and `out` is then these bytes. -/
theorem t4_inflate_whole (stream out : Array Int) :
    (inflate_whole (α := α) stream out).1 = (match Gen.outside.inflated (α := α) stream #[] with
      | some bytes => if bytes.size = out.size then some () else none
      | none => none)
    ∧ ∀ bytes, Gen.outside.inflated (α := α) stream #[] = some bytes → bytes.size = out.size →
      inflate_whole (α := α) stream out = (some (), bytes) := by
  have h := t4_inflate (α := α) default stream out 0 le_rfl
  have e0 : (default : Gen.outside.DecompressorOxide).fed ++ stream = stream := by
    show #[] ++ stream = stream; simp
  have e1 : Rs.slice out 0 0 = #[] := by simp [Rs.slice]
  rw [e0, e1] at h
  unfold inflate_whole
  cases e : Gen.outside.inflated (α := α) stream #[] with
  | none => simp only [e] at h ⊢; rw [h]; exact ⟨rfl, fun b hb => by cases hb⟩
  | some bytes =>
    simp only [e] at h ⊢
    by_cases c : (0 : Int) + bytes.size > out.size
    · rw [if_pos c] at h; rw [h, if_neg (by omega)]
      exact ⟨rfl, fun b hb hs => by cases hb; omega⟩
    · rw [if_neg c] at h
      obtain ⟨r, h1, h2, h3⟩ := h
      rw [h1]
      by_cases s : bytes.size = out.size
      · have er : r = bytes := by
          refine t4_ext r bytes (by omega) fun i hi hl => ?_
          rw [h3 i hi, if_pos (by omega), sub_zero]
        subst er
        rw [if_pos s]
        have : (if decide ((r.size : Int) = Int.ofNat r.size) then some () else none) = some () := by simp
        exact ⟨this, fun b hb _ => by cases hb; exact Prod.ext this rfl⟩
      · rw [if_neg s]
        refine ⟨?_, fun b hb hs => by cases hb; exact absurd hs s⟩
        have : ¬ (bytes.size : Int) = Int.ofNat r.size := by simp only [Int.ofNat_eq_natCast]; omega
        show (if decide ((bytes.size : Int) = Int.ofNat r.size) then some () else none) = none
        rw [decide_eq_false this]; rfl

/-- The triggers: the entry after the last group, a stream inside the file, that gives as many bytes as the header says, and
these bytes are UTF-8. Anything else is refused. -/
theorem t4_triggers (p : Pages) (text : String) (h0 : 0 ≤ p.triggers) :
    p.triggers' (α := α) = some text ↔ ∃ g f t bytes, p.entry (α := α) (p.count + 2 * p.groups) = some (g, f, t)
      ∧ f ≤ t ∧ t ≤ p.bytes.size ∧ Gen.outside.inflated (α := α) (Rs.slice p.bytes f t) #[] = some bytes
      ∧ (bytes.size : Int) = p.triggers ∧ Rs.fromUtf8 bytes = .ok text := by
  unfold Pages.triggers'
  rcases e : p.entry (α := α) (p.count + 2 * p.groups) with _ | ⟨g, f, t⟩
  · simp
  · simp only [Option.bind_eq_bind, Option.bind_some]
    by_cases c : f ≤ t ∧ t ≤ Int.ofNat p.bytes.size
    · rw [if_pos c]
      have w := t4_inflate_whole (α := α) (Rs.slice p.bytes f t) (Array.replicate p.triggers.toNat 0)
      cases i : Gen.outside.inflated (α := α) (Rs.slice p.bytes f t) #[] with
      | none =>
        simp only [i] at w
        simp only [w.1]
        constructor
        · intro h; cases h
        · rintro ⟨g', f', t', b, q, -, -, hb, -⟩; cases q; rw [i] at hb; cases hb
      | some bytes =>
        simp only [i] at w
        by_cases s : bytes.size = (Array.replicate p.triggers.toNat (0 : Int)).size
        · rw [w.2 bytes rfl s]
          rw [Array.size_replicate] at s
          constructor
          · intro h
            refine ⟨g, f, t, bytes, rfl, c.1, c.2, i, by omega, ?_⟩
            show Rs.fromUtf8 bytes = _
            cases u : Rs.fromUtf8 bytes with
            | error _ => simp only [u] at h; cases h
            | ok s => simp only [u] at h; cases h; rfl
          · rintro ⟨g', f', t', b, q, -, -, hb, -, hu⟩; cases q; rw [i] at hb; cases hb
            simp only [hu]; rfl
        · have w1 := w.1
          rw [if_neg s] at w1
          rw [Array.size_replicate] at s
          simp only [w1]
          constructor
          · intro h; cases h
          · rintro ⟨g', f', t', b, q, -, -, hb, hs, -⟩; cases q; rw [i] at hb; cases hb; omega
    · rw [if_neg c]
      constructor
      · intro h; cases h
      · rintro ⟨g', f', t', b, q, q1, q2, -⟩; cases q; exact absurd ⟨q1, q2⟩ c

/-- A group turns a stream into a page: accepted when the stream gives, after the dictionary, exactly the bytes that are left
in the window and as many as `out` has. The answer is those bytes with their cell pointers put back; the group keeps its
decoder, its dictionary and the size of its window. -/
theorem t4_group_decode (g : Group) (body : Array Int) (index : Int) (out : Array Int) (h0 : 0 ≤ g.dictionary)
    (hw : g.dictionary ≤ g.window.size) :
    (let r := g.decode (α := α) body index out
     (r.1, r.2.2) = match Gen.outside.inflated (α := α) (g.decoder.fed ++ body) (Rs.slice g.window 0 g.dictionary) with
      | some bytes => if g.dictionary + bytes.size = g.window.size ∧ bytes.size = out.size
          then unfilter (α := α) index bytes bytes else (none, out)
      | none => (none, out))
    ∧ ∃ w, (g.decode (α := α) body index out).2.1 = { g with window := w } ∧ w.size = g.window.size
      ∧ Rs.slice w 0 g.dictionary = Rs.slice g.window 0 g.dictionary := by
  have h := t4_inflate (α := α) g.decoder body g.window g.dictionary h0
  unfold Group.decode
  cases e : Gen.outside.inflated (α := α) (g.decoder.fed ++ body) (Rs.slice g.window 0 g.dictionary) with
  | none => simp only [e] at h ⊢; rw [h]; exact ⟨rfl, g.window, rfl, rfl, rfl⟩
  | some bytes =>
    simp only [e] at h ⊢
    by_cases c : g.dictionary + bytes.size > g.window.size
    · rw [if_pos c] at h; 
      have n : ¬ (g.dictionary + bytes.size = g.window.size ∧ bytes.size = out.size) := by omega
      rw [h, if_neg n]; exact ⟨rfl, g.window, rfl, rfl, rfl⟩
    · rw [if_neg c] at h
      obtain ⟨r, h1, h2, h3⟩ := h
      have hd : Rs.slice r 0 g.dictionary = Rs.slice g.window 0 g.dictionary := by
        have s1 := t4_slice_size r 0 g.dictionary le_rfl h0 (by omega)
        have s2 := t4_slice_size g.window 0 g.dictionary le_rfl h0 (by omega)
        refine t4_ext _ _ (by omega) fun i hi hl => ?_
        rw [t4_idx_slice _ _ _ _ le_rfl hi (by omega) (by omega), t4_idx_slice _ _ _ _ le_rfl hi (by omega) (by omega),
          h3 _ (by omega), if_neg (by omega)]
      have hp := t4_slice_size r g.dictionary r.size h0 (by omega) le_rfl
      rw [h1]
      have c1 : g.dictionary ≤ Int.ofNat r.size ∧ Int.ofNat r.size ≤ Int.ofNat r.size := ⟨by simp only [Int.ofNat_eq_natCast]; omega, le_rfl⟩
      simp only [if_pos c1]
      by_cases s : g.dictionary + bytes.size = g.window.size ∧ bytes.size = out.size
      · have ep : Rs.slice r g.dictionary (Int.ofNat r.size) = bytes := by
          refine t4_ext _ _ (by simp only [Int.ofNat_eq_natCast]; omega) fun i hi hl => ?_
          simp only [Int.ofNat_eq_natCast] at hl ⊢
          rw [t4_idx_slice _ _ _ _ h0 hi (by omega) le_rfl, h3 _ (by omega), if_pos (by omega)]
          congr 1; ring
        rw [if_pos s, ep, if_neg]
        · exact ⟨rfl, r, rfl, h2, hd⟩
        · simp only [Int.ofNat_eq_natCast]; omega
      · rw [if_neg s, if_pos]
        · exact ⟨rfl, r, rfl, h2, hd⟩
        · simp only [Int.ofNat_eq_natCast]; omega

/-- What `group` makes: the bytes of the dictionary stream, then a page of zeros, and the decoder that was fed the header
stream, which must end before a page starts. Another group than those of the file, a stream that is not there, a dictionary
longer than the window or a header that is itself complete are refused. -/
theorem t4_group (p : Pages) (id' : Int) (g : Group) :
    p.group (α := α) id' = some g ↔ id' < p.groups ∧ ∃ x f t body dict y f2 t2 header,
      p.entry (α := α) (p.count + 2 * id' + 1) = some (x, f, t) ∧ p.stream (α := α) f t = some body
      ∧ Gen.outside.inflated (α := α) body #[] = some dict ∧ dict.size ≤ 12288
      ∧ p.entry (α := α) (p.count + 2 * id') = some (y, f2, t2) ∧ p.stream (α := α) f2 t2 = some header
      ∧ Gen.outside.inflated (α := α) header dict = none
      ∧ g = ⟨id', ⟨header⟩, dict ++ Array.replicate (min 4096 (12288 - dict.size)) 0, dict.size⟩ := by
  unfold Pages.group
  by_cases c : id' ≥ p.groups
  · rw [if_pos c]
    constructor
    · intro h; cases h
    · rintro ⟨h, -⟩; omega
  rw [if_neg c]
  rcases e1 : p.entry (α := α) (p.count + 2 * id' + 1) with _ | ⟨x, f, t⟩
  · constructor
    · intro h; cases h
    · rintro ⟨-, _, _, _, _, _, _, _, _, _, h, -⟩; cases h
  cases e2 : p.stream (α := α) f t with
  | none =>
    simp only [Option.bind_eq_bind, Option.bind_some, e2]
    constructor
    · intro h; cases h
    · rintro ⟨-, _, _, _, _, _, _, _, _, _, h, h2, -⟩; cases h; rw [e2] at h2; cases h2
  | some body =>
  simp only [Option.bind_eq_bind, Option.bind_some, e2]
  have h := t4_inflate (α := α) default body (Array.replicate 12288 0) 0 le_rfl
  have e0 : (default : Gen.outside.DecompressorOxide).fed ++ body = body := by
    show #[] ++ body = body; simp
  have e00 : ∀ b : Array Int, (default : Gen.outside.DecompressorOxide).fed ++ b = b := by
    intro b; show #[] ++ b = b; simp
  have e3 : Rs.slice (Array.replicate 12288 (0 : Int)) 0 0 = #[] := by simp [Rs.slice]
  have e4 : (DICTIONARY (α := α) + PAGE (α := α)).toNat = 12288 := rfl
  rw [e0, e3] at h
  rw [e4]
  cases e5 : Gen.outside.inflated (α := α) body #[] with
  | none =>
    simp only [e5] at h
    rw [h]
    constructor
    · intro h; cases h
    · rintro ⟨-, _, _, _, _, _, _, _, _, _, h, h2, h3, -⟩; cases h; rw [e2] at h2; cases h2; rw [e5] at h3; cases h3
  | some dict =>
  simp only [e5] at h
  by_cases s : (0 : Int) + dict.size > (Array.replicate 12288 (0 : Int)).size
  · rw [if_pos s] at h
    rw [h]
    rw [Array.size_replicate] at s
    constructor
    · intro h; cases h
    · rintro ⟨-, _, _, _, _, _, _, _, _, _, h, h2, h3, h4, -⟩; cases h; rw [e2] at h2; cases h2; rw [e5] at h3; cases h3
      omega
  rw [if_neg s] at h
  rw [Array.size_replicate] at s
  obtain ⟨r, h1, h2, h3⟩ := h
  rw [Array.size_replicate] at h2
  rw [h1]
  have look : ∀ i : Int, 0 ≤ i → i < dict.size + min 4096 (12288 - dict.size) → Rs.idx (dict ++ Array.replicate (min 4096 (12288 - dict.size)) 0) i
      = if i < dict.size then Rs.idx dict i else 0 := by
    intro i hi hl
    have b : i.toNat < (dict ++ Array.replicate (min 4096 (12288 - dict.size)) (0 : Int)).size := by
      simp only [Array.size_append, Array.size_replicate]; omega
    unfold Rs.idx
    simp only [Array.getD, b, dite_true]
    show (dict ++ Array.replicate (min 4096 (12288 - dict.size)) (0 : Int))[i.toNat] = _
    by_cases q : i < dict.size
    · have q' : i.toNat < dict.size := by omega
      rw [Array.getElem_append_left q']; simp only [q, q', if_true, dite_true]; rfl
    · rw [Array.getElem_append_right (by omega)]; simp [q]
  have z : ∀ i, Rs.idx (Array.replicate 12288 (0 : Int)) i = 0 := by
    intro i; unfold Rs.idx; simp only [Array.getD]
    split_ifs
    · exact Array.getElem_replicate ..
    · rfl
  have w : Rs.slice r 0 (dict.size + PAGE (α := α)) = dict ++ Array.replicate (min 4096 (12288 - dict.size)) 0 := by
    have hz : (Rs.slice r 0 (dict.size + PAGE (α := α))).size = dict.size + min 4096 (12288 - dict.size) := by
      simp only [Rs.slice, Array.size_extract, show (PAGE (α := α) : Int) = 4096 from rfl]; omega
    refine t4_ext _ _ (by simp only [hz, Array.size_append, Array.size_replicate]) fun i hi hl => ?_
    rw [hz] at hl
    rw [look i hi (by push_cast at hl ⊢; omega)]
    have q : Rs.slice r 0 (dict.size + PAGE (α := α)) = Rs.slice r 0 (dict.size + min 4096 (12288 - dict.size) : Nat) := by
      unfold Rs.slice
      rw [← Array.extract_eq_extract_right.2]
      simp only [show (PAGE (α := α) : Int) = 4096 from rfl]; omega
    rw [q, t4_idx_slice _ _ _ _ le_rfl hi (by omega) (by omega), h3 _ (by omega), zero_add, zero_add, sub_zero, z]
    by_cases q : i < dict.size
    · rw [if_pos ⟨hi, q⟩, if_pos q]
    · rw [if_neg (fun h => q h.2), if_neg q]
  have pre : Rs.slice (dict ++ Array.replicate (min 4096 (12288 - dict.size)) (0 : Int)) 0 dict.size = dict := by
    simp [Rs.slice]
  simp only [w]
  rcases e6 : p.entry (α := α) (p.count + 2 * id') with _ | ⟨y, f2, t2⟩
  · constructor
    · intro h; cases h
    · rintro ⟨-, _, _, _, _, _, _, _, _, _, _, _, _, _, h, -⟩; cases h
  simp only [Option.bind_some]
  cases e7 : p.stream (α := α) f2 t2 with
  | none =>
    constructor
    · intro h; cases h
    · rintro ⟨-, _, _, _, _, _, _, _, _, _, _, _, _, _, h, h2, -⟩; cases h; rw [e7] at h2; cases h2
  | some header =>
  simp only [Option.bind_some]
  have k := t4_decompress (α := α) default header (dict ++ Array.replicate (min 4096 (12288 - dict.size)) 0) dict.size
    (Rs.bitOr (Gen.outside.TINFL_FLAG_HAS_MORE_INPUT (α := α)) (Gen.outside.TINFL_FLAG_USING_NON_WRAPPING_OUTPUT_BUF (α := α)))
    (by omega)
  rw [pre, e00] at k
  cases e8 : Gen.outside.inflated (α := α) header dict with
  | none =>
    simp only [e8] at k
    rw [k]
    simp only [decide_true, Bool.and_self, not_true, if_false]
    constructor
    · intro h; cases h
      exact ⟨by omega, x, f, t, body, dict, y, f2, t2, header, rfl, e2, e5, by omega, rfl, e7, e8, rfl⟩
    · rintro ⟨-, _, _, _, _, _, _, _, _, _, a1, a2, a3, -, a5, a6, a7, rfl⟩
      cases a1; rw [e2] at a2; cases a2; rw [e5] at a3; cases a3; cases a5; rw [e7] at a6; cases a6; rfl
  | some b =>
    have no : ¬ ∃ x' f' t' body' dict' y' f2' t2' header', some (x, f, t) = some (x', f', t')
        ∧ p.stream (α := α) f' t' = some body' ∧ Gen.outside.inflated (α := α) body' #[] = some dict' ∧ dict'.size ≤ 12288
        ∧ some (y, f2, t2) = some (y', f2', t2') ∧ p.stream (α := α) f2' t2' = some header'
        ∧ Gen.outside.inflated (α := α) header' dict' = none
        ∧ g = ⟨id', ⟨header'⟩, dict' ++ Array.replicate (min 4096 (12288 - dict'.size)) 0, dict'.size⟩ := by
      rintro ⟨_, _, _, _, _, _, _, _, _, a1, a2, a3, -, a5, a6, a7, -⟩
      cases a1; rw [e2] at a2; cases a2; rw [e5] at a3; cases a3; cases a5; rw [e7] at a6; cases a6
      rw [e8] at a7; cases a7
    simp only [e8] at k
    refine iff_of_false ?_ fun h => no h.2
    split_ifs at k with q
    · rw [k]; intro h; cases h
    · obtain ⟨r', k1, -⟩ := k
      rw [k1]; intro h; cases h

/-- A group can stand for another when it decodes with the same tables and the same dictionary, in a window of the same size. -/
def t4_same (g g' : Group) : Prop :=
  g.decoder = g'.decoder ∧ g.dictionary = g'.dictionary ∧ g.window.size = g'.window.size ∧ 0 ≤ g.dictionary
    ∧ g.dictionary ≤ g.window.size ∧ Rs.slice g.window 0 g.dictionary = Rs.slice g'.window 0 g'.dictionary

/-- `decode` is refused past the last page, and otherwise is the decoding of the stream of the page by its group: the one kept
ready, or else the one read from the file. -/
theorem t4_decode (p : Pages) (index : Int) (out : Array Int) :
    p.decode (α := α) index out = if index ≥ p.count then (none, out) else
      match p.entry (α := α) index with
      | none => (none, out)
      | some (id', f, t) =>
        match (p.take (α := α) id').or (p.group (α := α) id'), p.stream (α := α) f t with
        | some g, some body => ((g.decode (α := α) body index out).1, (g.decode (α := α) body index out).2.2)
        | _, _ => (none, out) := by
  unfold Pages.decode
  by_cases c : index ≥ p.count
  · rw [if_pos c, if_pos c]; rfl
  rw [if_neg c, if_neg c]
  rcases p.entry (α := α) index with _ | ⟨id', f, t⟩
  · rfl
  dsimp only
  cases p.take (α := α) id' <;> cases p.group (α := α) id' <;> cases p.stream (α := α) f t <;> rfl

/-- The groups kept ready do not change any page: if each of them can stand for the group of the file with its id, `decode`
answers as if none was kept. A group keeps this property when it decodes a page, and a group just read has it. -/
theorem t4_cache (p : Pages) (index : Int) (out : Array Int)
    (h : ∀ g ∈ p.ready, ∃ g', p.group (α := α) g.id' = some g' ∧ t4_same g g') :
    p.decode (α := α) index out = Pages.decode (α := α) { p with ready := #[] } index out
    ∧ (∀ g g' body i o, t4_same g g' → t4_same (g.decode (α := α) body i o).2.1 g')
    ∧ ∀ id' g, p.group (α := α) id' = some g → g.id' = id' ∧ t4_same g g := by
  have gr : ∀ id' g, p.group (α := α) id' = some g → g.id' = id' ∧ t4_same g g := by
    intro id' g hg
    obtain ⟨-, x, f, t, body, dict, y, f2, t2, header, -, -, -, -, -, -, -, rfl⟩ := (t4_group p id' g).1 hg
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, rfl⟩
    · show (0 : Int) ≤ dict.size; omega
    · show (dict.size : Int) ≤ (dict ++ Array.replicate (min 4096 (12288 - dict.size)) (0 : Int)).size
      simp only [Array.size_append]; push_cast; omega
  refine ⟨?_, ?_, gr⟩
  · rw [t4_decode, t4_decode]
    have en : Pages.entry (α := α) { p with ready := #[] } index = p.entry (α := α) index := rfl
    have gn : ∀ i, Pages.group (α := α) { p with ready := #[] } i = p.group (α := α) i := fun _ => rfl
    have sn : ∀ f t, Pages.stream (α := α) { p with ready := #[] } f t = p.stream (α := α) f t := fun _ _ => rfl
    have tn : ∀ i, Pages.take (α := α) { p with ready := #[] } i = none := by
      intro i
      have r : (Except.ok (#[] : Array Group) : Except Unit (Array Group)).toOption.getD default = #[] := rfl
      unfold Pages.take; simp [r]
    simp only [en, gn, sn, tn]
    by_cases c : index ≥ p.count
    · rw [if_pos c, if_pos c]
    rw [if_neg c, if_neg c]
    rcases p.entry (α := α) index with _ | ⟨id', f, t⟩
    · rfl
    dsimp only
    cases k : p.take (α := α) id' with
    | none => rfl
    | some g =>
      have m : g ∈ p.ready ∧ g.id' = id' := by
        unfold Pages.take at k
        have r : (Except.ok p.ready : Except Unit (Array Group)).toOption.getD default = p.ready := rfl
        simp only [r] at k
        cases q : p.ready.reverse.findIdx? fun (g : Group) => decide (g.id' = id') with
        | none => rw [q] at k; cases k
        | some n =>
          rw [q] at k
          rw [Array.findIdx?_eq_some_iff_getElem] at q
          obtain ⟨hn, h1, -⟩ := q
          have hn' := hn
          rw [Array.size_reverse] at hn'
          have e : (Int.ofNat p.ready.size - 1 - (n : Int)).toNat = p.ready.size - 1 - n := by
            simp only [Int.ofNat_eq_natCast]; omega
          have b : p.ready.size - 1 - n < p.ready.size := by omega
          have k' : some (Rs.idx p.ready (Int.ofNat p.ready.size - 1 - (n : Int))) = some g := k
          unfold Rs.idx at k'
          rw [e] at k'
          have k2 : p.ready[p.ready.size - 1 - n] = g := by simpa [Array.getD, b] using k'
          rw [← k2]
          exact ⟨Array.getElem_mem b, by simpa [Array.getElem_reverse] using h1⟩
      obtain ⟨g', h1, s⟩ := h g m.1
      rw [m.2] at h1
      rw [h1]
      cases p.stream (α := α) f t with
      | none => rfl
      | some body =>
        obtain ⟨s1, s2, s3, s4, s5, s6⟩ := s
        have a := (t4_group_decode (α := α) g body index out s4 s5).1
        have b := (t4_group_decode (α := α) g' body index out (by omega) (by omega)).1
        rw [s2] at s6
        rw [s1, s2, s3, s6] at a
        exact a.trans b.symm
  · intro g g' body i o ⟨s1, s2, s3, s4, s5, s6⟩
    obtain ⟨w, h1, h2, h3⟩ := (t4_group_decode (α := α) g body i o s4 s5).2
    rw [h1]
    exact ⟨s1, s2, h2.trans s3, s4, by show g.dictionary ≤ (w.size : Int); omega, h3.trans s6⟩

end ProjModel.T4PageDecode
