import ProjProofs.LemmasC
import ProjModel.Gen.network_http

/-! # `network_http`: a body sent in chunks, and a reply cut in its parts -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace ProjModel.U5Chunked

open LotC Gen.network_http

variable {α : Type} [Num α]

/-! ## The first place of a mark -/

/-- In `line` followed by the mark `m`, the mark is found at the end of `line` first. -/
def u5_first (m line : Array ℤ) : Prop := ∀ j, (line ++ m).extract j (j + m.size) = m → line.size ≤ j

private theorem u5_window (b m : Array ℤ) (i : ℕ) : (Rs.windowsA b (m.size : ℤ)).findIdx? (fun mark => decide (mark = m)) = some i ↔
    i < b.size + 1 - m.size ∧ b.extract i (i + m.size) = m ∧ ∀ j < i, b.extract j (j + m.size) ≠ m := by
  unfold Rs.windowsA
  rw [Array.findIdx?_eq_some_iff_getElem]
  simp only [Int.toNat_natCast, Array.size_map, Array.size_range, Array.getElem_map, Array.getElem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun j hj => h3 j hj⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun j hj => h3 j hj⟩

private theorem u5_parts (line m rest : Array ℤ) :
    (line ++ m ++ rest).extract 0 line.size = line ∧ (line ++ m ++ rest).extract (line.size + m.size) (line ++ m ++ rest).size = rest ∧
      (line ++ m ++ rest).extract line.size (line.size + m.size) = m := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · apply Array.toList_inj.1
    simp [List.extract_eq_take_drop, List.drop_append, List.take_append]

private theorem u5_inside (line m rest : Array ℤ) (j : ℕ) (h : j ≤ line.size) :
    (line ++ m ++ rest).extract j (j + m.size) = (line ++ m).extract j (j + m.size) := by
  apply Array.ext
  · simp only [Array.size_extract, Array.size_append]; omega
  · intro i h1 h2
    simp only [Array.size_extract, Array.size_append] at h1 h2
    simp only [Array.getElem_extract]
    rw [Array.getElem_append_left (by rw [Array.size_append]; omega)]

/-- Where the first mark of a text is, for a mark that is not empty: after `line`, exactly when the text is `line`, the mark and a rest, the mark not
being found before. -/
theorem u5_find (b m : Array ℤ) (hm : 0 < m.size) (i : ℕ) :
    (Rs.windowsA b (m.size : ℤ)).findIdx? (fun mark => decide (mark = m)) = some i ↔ ∃ line rest, b = line ++ m ++ rest ∧ line.size = i ∧ u5_first m line := by
  rw [u5_window]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have e : b = b.extract 0 i ++ m ++ b.extract (i + m.size) b.size := by
      conv_rhs => rw [← h2]
      apply Array.toList_inj.1
      simp only [Array.size_extract, Array.toList_append, Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
      have k : min (i + m.size) b.size - i = m.size := by omega
      rw [k, Nat.add_sub_cancel_left, List.take_of_length_le (l := b.toList.drop (i + m.size)) (by simp), List.append_assoc, ← List.drop_drop,
        List.take_append_drop, List.take_append_drop]
    refine ⟨_, _, e, by rw [Array.size_extract]; omega, fun j hj => ?_⟩
    by_contra g
    rw [Array.size_extract] at g
    refine h3 j (by omega) ?_
    rw [e, u5_inside _ _ _ _ (by rw [Array.size_extract]; omega)]
    exact hj
  · rintro ⟨line, rest, rfl, rfl, h⟩
    refine ⟨by simp only [Array.size_append]; omega, (u5_parts line m rest).2.2, fun j hj k => ?_⟩
    rw [u5_inside _ _ _ _ (by omega)] at k
    have := h j k; omega

/-! ## Chunks -/

/-- The end of a line. -/
def u5_crlf : Array ℤ := #[13, 10]

/-- The number a line of size gives: in base 16, without a sign, before the first `;`, blanks around left out. -/
def u5_size (line : Array ℤ) : Option ℤ :=
  (Rs.fromUtf8 line).toOption.bind fun t => (Rs.getO (Rs.split t (Rs.pChar ';')) 0).bind fun f =>
    if Rs.startsWith (Rs.trim f) (Rs.pChar '+') = true then none else (Rs.parseRadix 0 (2 ^ 64 - 1) (Rs.trim f) 16).toOption

/-- `body` is `out` sent in chunks: each one is its size on a line, as many bytes, and the end of a line. A chunk of size 0 ends it, whatever comes
after, and nothing else does. -/
inductive u5_chunks : Array ℤ → Array ℤ → Prop
  | last (line rest : Array ℤ) (h : u5_first u5_crlf line) (z : u5_size line = some 0) : u5_chunks (line ++ u5_crlf ++ rest) #[]
  | more (line data rest out : Array ℤ) (h : u5_first u5_crlf line) (z : u5_size line = some (data.size : ℤ)) (n : 0 < data.size)
      (t : u5_chunks rest out) : u5_chunks (line ++ u5_crlf ++ (data ++ u5_crlf ++ rest)) (data ++ out)

/-- One chunk read: nothing when it is not one, else its bytes and what follows, or the end. -/
private def u5_step (b : Array ℤ) : Option (Option (Array ℤ × Array ℤ)) :=
  ((Rs.windowsA b 2).findIdx? (fun mark => decide (mark = u5_crlf))).bind fun i => (u5_size (Rs.slice b 0 (Int.ofNat i))).bind fun n =>
    let r := Rs.slice b (Int.ofNat i + 2) (Int.ofNat b.size)
    if n = 0 then some none else if Int.ofNat r.size < n + 2 then none else if Rs.slice r n (n + 2) ≠ u5_crlf then none
    else some (some (Rs.slice r 0 n, Rs.slice r (n + 2) (Int.ofNat r.size)))

private theorem u5_radix_pos (t : String) (n : ℤ) (h : (Rs.parseRadix 0 (2 ^ 64 - 1) t 16).toOption = some n) : 0 ≤ n := by
  unfold Rs.parseRadix at h
  dsimp only at h
  split at h
  · split at h
    · next k => cases h; exact k.1
    · cases h
  · cases h

private theorem u5_size_pos (line : Array ℤ) (n : ℤ) (h : u5_size line = some n) : 0 ≤ n := by
  unfold u5_size at h
  obtain ⟨t, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨f, _, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · cases h
  exact u5_radix_pos _ _ h

private theorem u5_step_end (b : Array ℤ) : u5_step b = some none ↔ ∃ line rest, b = line ++ u5_crlf ++ rest ∧ u5_first u5_crlf line ∧ u5_size line = some 0 := by
  unfold u5_step
  constructor
  · intro h
    obtain ⟨i, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨n, h2, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨line, rest, rfl, rfl, h3⟩ := (u5_find b u5_crlf (by decide) i).1 h1
    have e : Rs.slice (line ++ u5_crlf ++ rest) 0 (Int.ofNat line.size) = line := (u5_parts line u5_crlf rest).1
    rw [e] at h2
    dsimp only at h
    split at h
    · next z => subst z; exact ⟨line, rest, rfl, h3, h2⟩
    · split at h
      · cases h
      · split at h <;> cases h
  · rintro ⟨line, rest, rfl, h3, h2⟩
    refine Option.bind_eq_some_iff.2 ⟨line.size, (u5_find _ u5_crlf (by decide) _).2 ⟨line, rest, rfl, rfl, h3⟩, ?_⟩
    have e : Rs.slice (line ++ u5_crlf ++ rest) 0 (Int.ofNat line.size) = line := (u5_parts line u5_crlf rest).1
    rw [e, h2]; rfl

private theorem u5_step_more (b data rest : Array ℤ) : u5_step b = some (some (data, rest)) ↔ ∃ line, b = line ++ u5_crlf ++ (data ++ u5_crlf ++ rest) ∧
    u5_first u5_crlf line ∧ u5_size line = some (data.size : ℤ) ∧ 0 < data.size := by
  unfold u5_step
  constructor
  · intro h
    obtain ⟨i, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨n, h2, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨line, r, rfl, rfl, h3⟩ := (u5_find b u5_crlf (by decide) i).1 h1
    have e : Rs.slice (line ++ u5_crlf ++ r) 0 (Int.ofNat line.size) = line := (u5_parts line u5_crlf r).1
    have e2 : Rs.slice (line ++ u5_crlf ++ r) (Int.ofNat line.size + 2) (Int.ofNat (line ++ u5_crlf ++ r).size) = r := (u5_parts line u5_crlf r).2.1
    rw [e] at h2
    rw [e2] at h
    have pos := u5_size_pos _ _ h2
    dsimp only at h
    split at h
    · cases h
    · next z =>
      split at h
      · cases h
      · next big =>
        split at h
        · cases h
        · next mk =>
          have mk := not_not.1 mk
          have h := Option.some.inj (Option.some.inj h)
          obtain ⟨d1, d2⟩ := Prod.mk.inj h
          obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le pos
          have big : k + 2 ≤ r.size := by simp only [Int.ofNat_eq_natCast] at big; omega
          have sz : data.size = k := by rw [← d1]; simp only [Rs.slice, Array.size_extract]; simp; omega
          have rr : r = data ++ u5_crlf ++ rest := by
            rw [← d1, ← d2, ← mk]
            simp only [Rs.slice]
            rw [show ((k : ℤ) + 2).toNat = k + 2 by omega, show ((k : ℤ)).toNat = k by omega]
            simp only [Int.toNat_zero, Int.ofNat_eq_natCast, Int.toNat_natCast]
            apply Array.toList_inj.1
            simp only [Array.toList_append, Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero]
            rw [Nat.add_sub_cancel_left, List.take_of_length_le (l := r.toList.drop (k + 2)) (by simp), List.append_assoc, ← List.drop_drop,
              List.take_append_drop, List.take_append_drop]
          exact ⟨line, by rw [rr], h3, by rw [h2, sz], by omega⟩
  · rintro ⟨line, rfl, h3, h2, h0⟩
    refine Option.bind_eq_some_iff.2 ⟨line.size, (u5_find _ u5_crlf (by decide) _).2 ⟨line, _, rfl, rfl, h3⟩, ?_⟩
    have e : Rs.slice (line ++ u5_crlf ++ (data ++ u5_crlf ++ rest)) 0 (Int.ofNat line.size) = line := (u5_parts line u5_crlf _).1
    have e2 : Rs.slice (line ++ u5_crlf ++ (data ++ u5_crlf ++ rest)) (Int.ofNat line.size + 2) (Int.ofNat (line ++ u5_crlf ++ (data ++ u5_crlf ++ rest)).size) =
      data ++ u5_crlf ++ rest := (u5_parts line u5_crlf _).2.1
    rw [e, h2, Option.bind_some, e2]
    dsimp only
    have big : (data ++ u5_crlf ++ rest).size = data.size + 2 + rest.size := by simp only [Array.size_append]; rfl
    rw [ite_eq_right (by omega), ite_eq_right (by rw [big]; simp only [Int.ofNat_eq_natCast]; push_cast; omega)]
    have p := u5_parts data u5_crlf rest
    have c1 : Rs.slice (data ++ u5_crlf ++ rest) (data.size : ℤ) ((data.size : ℤ) + 2) = u5_crlf := p.2.2
    have c2 : Rs.slice (data ++ u5_crlf ++ rest) 0 (data.size : ℤ) = data := p.1
    have c3 : Rs.slice (data ++ u5_crlf ++ rest) ((data.size : ℤ) + 2) (Int.ofNat (data ++ u5_crlf ++ rest).size) = rest := p.2.1
    rw [ite_eq_right (not_not.2 c1), c2, c3]

private theorem u5_step_size (b data rest : Array ℤ) (h : u5_step b = some (some (data, rest))) : rest.size + 5 ≤ b.size := by
  obtain ⟨line, rfl, _, _, h0⟩ := (u5_step_more b data rest).1 h
  simp only [Array.size_append, show u5_crlf.size = 2 from rfl]
  omega

private theorem u5_inv (b o : Array ℤ) : u5_chunks b o ↔ (u5_step b = some none ∧ o = #[]) ∨
    ∃ data rest o', u5_step b = some (some (data, rest)) ∧ u5_chunks rest o' ∧ o = data ++ o' := by
  constructor
  · intro h
    cases h with
    | last line rest h z => exact .inl ⟨(u5_step_end _).2 ⟨_, _, rfl, h, z⟩, rfl⟩
    | more line data rest o' h z n t => exact .inr ⟨data, rest, o', (u5_step_more _ _ _).2 ⟨_, rfl, h, z, n⟩, t, rfl⟩
  · rintro (⟨h, rfl⟩ | ⟨data, rest, o', h, t, rfl⟩)
    · obtain ⟨line, rest, rfl, h1, h2⟩ := (u5_step_end _).1 h
      exact .last _ _ h1 h2
    · obtain ⟨line, rfl, h1, h2, h3⟩ := (u5_step_more _ _ _).1 h
      exact .more _ _ _ _ h1 h2 h3 t

/-- An empty body is no list of chunks: the last one is missing. -/
theorem u5_chunks_empty (o : Array ℤ) : ¬ u5_chunks #[] o := by
  intro h
  have big : ∀ line rest : Array ℤ, (#[] : Array ℤ) ≠ line ++ u5_crlf ++ rest := by
    intro line rest h
    have := congrArg Array.size h
    simp only [Array.size_append, show u5_crlf.size = 2 from rfl, List.size_toArray, List.length_nil] at this
    omega
  rcases (u5_inv _ _).1 h with ⟨h, _⟩ | ⟨data, rest, _, h, _⟩
  · obtain ⟨line, rest, h, _⟩ := (u5_step_end _).1 h; exact big _ _ h
  · obtain ⟨line, h, _⟩ := (u5_step_more _ _ _).1 h; exact big _ _ h

/-- After a whole chunk, a body is what its rest is, put after the bytes of the chunk. -/
theorem u5_chunks_more (line data rest o : Array ℤ) (h : u5_first u5_crlf line) (z : u5_size line = some (data.size : ℤ)) (n : 0 < data.size) :
    u5_chunks (line ++ u5_crlf ++ (data ++ u5_crlf ++ rest)) o ↔ ∃ o', u5_chunks rest o' ∧ o = data ++ o' := by
  have q := (u5_step_more _ data rest).2 ⟨line, rfl, h, z, n⟩
  constructor
  · intro k
    rcases (u5_inv _ _).1 k with ⟨k2, _⟩ | ⟨_, _, o', k2, t, rfl⟩
    · rw [q] at k2; cases k2
    · rw [q] at k2; cases k2; exact ⟨o', t, rfl⟩
  · rintro ⟨o', t, rfl⟩; exact .more _ _ _ _ h z n t

private theorem u5_loop (f : ℕ → Option (Array ℤ) × Array ℤ × Array ℤ → Option (ForInStep (Option (Array ℤ) × Array ℤ × Array ℤ)))
    (hf : ∀ i b o, ∃ e, f i (none, b, o) = match u5_step b with
      | none => none
      | some none => some (.done (some o, e, o))
      | some (some (data, rest)) => some (.yield (none, rest, o ++ data)))
    (K : Option (Array ℤ) × Array ℤ × Array ℤ → Option (Array ℤ)) (hK : ∀ r b o, K (some r, b, o) = some r)
    (l : List ℕ) : ∀ b o out, b.size < 5 * l.length → ((forIn l (none, b, o) f >>= K) = some out ↔
      ∃ o', u5_chunks b o' ∧ out = o ++ o') := by
  induction l with
  | nil => intro b o out h; simp at h
  | cons i l ih =>
    intro b o out h
    rw [List.length_cons] at h
    obtain ⟨e, he⟩ := hf i b o
    rw [List.forIn_cons, he]
    cases q : u5_step b with
    | none =>
      constructor
      · intro k; cases k
      · rintro ⟨o', k, rfl⟩
        rcases (u5_inv _ _).1 k with ⟨k, _⟩ | ⟨data, rest, _, k, _⟩
        · rw [q] at k; cases k
        · rw [q] at k; cases k
    | some r =>
      cases r with
      | none =>
        show K _ = some out ↔ _
        rw [hK]
        constructor
        · intro k; cases k; exact ⟨#[], (u5_inv _ _).2 (.inl ⟨q, rfl⟩), by simp⟩
        · rintro ⟨o', k, rfl⟩
          rcases (u5_inv _ _).1 k with ⟨_, rfl⟩ | ⟨data, rest, _, k, _⟩
          · simp
          · rw [q] at k; cases k
      | some r =>
        obtain ⟨data, rest⟩ := r
        have sz := u5_step_size _ _ _ q
        refine (ih rest (o ++ data) out (by omega)).trans ?_
        constructor
        · rintro ⟨o', k, rfl⟩
          exact ⟨data ++ o', (u5_inv _ _).2 (.inr ⟨_, _, _, q, k, rfl⟩), by simp⟩
        · rintro ⟨o', k, rfl⟩
          rcases (u5_inv _ _).1 k with ⟨k, _⟩ | ⟨data', rest', o'', k2, k1, rfl⟩
          · rw [q] at k; cases k
          · rw [q] at k2; cases k2; exact ⟨o'', k1, by simp⟩

/-- The end of a line after `n` bytes, seen by the two bytes there or by the start of what follows, and the rest after it. -/
private theorem u5_tail (r : Array ℤ) (n : ℕ) :
    ((n ≤ r.size ∧ [13, 10].isPrefixOf (Rs.slice r (n : ℤ) (Int.ofNat r.size)).toList = true) ↔ (n + 2 ≤ r.size ∧ Rs.slice r (n : ℤ) ((n : ℤ) + 2) = u5_crlf)) ∧
      Rs.slice (Rs.slice r (n : ℤ) (Int.ofNat r.size)) 2 (Int.ofNat (Rs.slice r (n : ℤ) (Int.ofNat r.size)).size) = Rs.slice r ((n : ℤ) + 2) (Int.ofNat r.size) := by
  have e1 : Rs.slice r (n : ℤ) (Int.ofNat r.size) = (r.toList.drop n).toArray := by
    apply Array.toList_inj.1
    simp only [Rs.slice, Array.toList_extract, List.extract_eq_take_drop, Int.ofNat_eq_natCast, Int.toNat_natCast]
    exact List.take_of_length_le (by simp)
  have e2 : Rs.slice r (n : ℤ) ((n : ℤ) + 2) = ((r.toList.drop n).take 2).toArray := by
    apply Array.toList_inj.1
    simp only [Rs.slice, Array.toList_extract, List.extract_eq_take_drop, Int.toNat_natCast]
    rw [show ((n : ℤ) + 2).toNat - n = 2 by omega]
  constructor
  · rw [e1, e2, List.isPrefixOf_iff_prefix, List.prefix_iff_eq_take]
    have len : (r.toList.drop n).length = r.size - n := by simp
    constructor
    · rintro ⟨h1, h2⟩
      have h2 : [13, 10] = (r.toList.drop n).take 2 := h2
      have := congrArg List.length h2
      rw [List.length_take, len] at this
      simp only [List.length_cons, List.length_nil] at this
      exact ⟨by omega, by rw [← h2]; rfl⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, (congrArg Array.toList h2).symm⟩
  · rw [e1]
    apply Array.toList_inj.1
    simp only [Rs.slice, Array.toList_extract, List.extract_eq_take_drop, Int.ofNat_eq_natCast, Int.toNat_natCast]
    rw [show ((n : ℤ) + 2).toNat = n + 2 by omega, show (2 : ℤ).toNat = 2 from rfl, List.drop_drop, List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp)]

/-- What a chunked body is read as, for every body under 5000000 bytes, the fuel of the model: `out` exactly when the body is `out` sent in chunks. So
the answer is the chunks put end to end, and any other body is refused: a size that is no number in base 16, a chunk shorter than its size, a chunk
without its end of line, a body without its last chunk. -/
theorem u5_decode_chunks (body out : Array ℤ) (hb : body.size < 5000000) : decode_chunks (α := α) body = some out ↔ u5_chunks body out := by
  have len : (List.range' 0 (Std.Legacy.Range.size [0:Rs.loopFuel]) 1).length = 1000000 := by simp [Rs.loopFuel, Std.Legacy.Range.size]
  unfold decode_chunks
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine (u5_loop _ ?_ _ (fun _ _ _ => rfl) (List.range' 0 (Std.Legacy.Range.size [0:Rs.loopFuel]) 1) body #[] out (by rw [len]; omega)).trans ?_
  · intro i b o
    refine ⟨Rs.slice b ((((Rs.windowsA b 2).findIdx? (fun mark => decide (mark = u5_crlf))).map Int.ofNat).getD 0 + 2) (Int.ofNat b.size), ?_⟩
    dsimp only
    unfold u5_step u5_size
    have cr : (Rs.windowsA b 2).findIdx? (fun mark => decide (mark = #[13, 10])) = (Rs.windowsA b 2).findIdx? (fun mark => decide (mark = u5_crlf)) := rfl
    rw [cr]
    cases (Rs.windowsA b 2).findIdx? (fun mark => decide (mark = u5_crlf)) with
    | none => rfl
    | some j =>
      dsimp only [Option.map_some, Option.bind_some, Option.bind_eq_bind, Option.getD_some]
      cases (Rs.fromUtf8 (Rs.slice b 0 (Int.ofNat j))).toOption with
      | none => rfl
      | some t =>
        dsimp only [Option.bind_some]
        cases Rs.getO (Rs.split t (Rs.pChar ';')) 0 with
        | none => rfl
        | some x =>
          dsimp only [Option.bind_some]
          by_cases plus : Rs.startsWith (Rs.trim x) (Rs.pChar '+') = true
          · rw [ite_eq_left plus, ite_eq_left plus]; rfl
          rw [ite_eq_right plus, ite_eq_right plus]
          have pos := u5_radix_pos (Rs.trim x)
          cases e : (Rs.parseRadix 0 (2 ^ 64 - 1) (Rs.trim x) 16).toOption with
          | none => rfl
          | some n =>
            obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (pos n e)
            dsimp only [Option.bind_some]
            generalize Rs.slice b (Int.ofNat j + 2) (Int.ofNat b.size) = r
            by_cases z : (k : ℤ) = 0
            · rw [ite_eq_left z, ite_eq_left z]; rfl
            rw [ite_eq_right z, ite_eq_right z]
            obtain ⟨t1, t2⟩ := u5_tail r k
            by_cases c : k ≤ r.size ∧ [13, 10].isPrefixOf (Rs.slice r (k : ℤ) (Int.ofNat r.size)).toList = true
            · obtain ⟨d1, d2⟩ := t1.1 c
              rw [ite_eq_right (by simp only [Int.ofNat_eq_natCast]; omega), ite_eq_right (not_not.2 c.2), t2,
                ite_eq_right (by simp only [Int.ofNat_eq_natCast]; omega), ite_eq_right (not_not.2 d2)]
              rfl
            · have d := fun h => c (t1.2 h)
              have right : (if Int.ofNat r.size < (k : ℤ) + 2 then (none : Option (Option (Array ℤ × Array ℤ))) else if Rs.slice r (k : ℤ) ((k : ℤ) + 2) ≠ u5_crlf then none
                  else some (some (Rs.slice r 0 (k : ℤ), Rs.slice r ((k : ℤ) + 2) (Int.ofNat r.size)))) = none := by
                by_cases g : Int.ofNat r.size < (k : ℤ) + 2
                · exact ite_eq_left g
                · rw [ite_eq_right g]
                  exact ite_eq_left (fun h => d ⟨by simp only [Int.ofNat_eq_natCast] at g; omega, h⟩)
              rw [right]
              by_cases g : Int.ofNat r.size < (k : ℤ)
              · rw [ite_eq_left g]; rfl
              · rw [ite_eq_right g, ite_eq_left (fun h => c ⟨by simp only [Int.ofNat_eq_natCast] at g; omega, h⟩)]; rfl
  · simp

/-! ## A reply -/

/-- The status: the second word of the first line, a number of 16 bits. -/
def u5_status (head : String) : Option ℤ :=
  (Rs.getO (Rs.split head (Rs.pStr "\r\n")) 0).bind fun line => (Rs.getO (Rs.words line) 1).bind fun w => (Rs.parseInt 0 (2 ^ 16 - 1) w).toOption

/-- The headers: each line after the first one that has a colon, its name in small letters, both sides without the blanks around. -/
def u5_headers (head : String) : Array (String × String) :=
  ((Rs.split head (Rs.pStr "\r\n")).toList.tail.filterMap fun line =>
    (Rs.splitOnce line (Rs.pChar ':')).map fun e => (Rs.lower (Rs.trim e.1), Rs.trim e.2)).toArray

/-- The body: the chunks when `transfer-encoding` has `chunked`; else as many bytes as `content-length` says, and nothing when there are fewer; else
all that came. -/
def u5_body (headers : Array (String × String)) (rest : Array ℤ) : Option (Array ℤ) :=
  if ((header_value (α := α) headers "transfer-encoding").map fun v => Rs.contains (Rs.lower v) (Rs.pStr "chunked")).getD false = true then
    decode_chunks (α := α) rest
  else match header_value (α := α) headers "content-length" with
    | some length => (Rs.parseInt 0 (2 ^ 64 - 1) length).toOption.bind fun n => if (rest.size : ℤ) < n then none else some (rest.extract 0 n.toNat)
    | none => some rest

private theorem u5_header_loop (l : List String) (f : String → Array (String × String) → Option (ForInStep (Array (String × String))))
    (hf : ∀ line s, f line s = match Rs.splitOnce line (Rs.pChar ':') with
      | some (name, value) => some (.yield (s.push (Rs.lower (Rs.trim name), Rs.trim value)))
      | none => some (.yield s)) :
    ∀ s, forIn l s f = some (s ++ (l.filterMap fun line => (Rs.splitOnce line (Rs.pChar ':')).map fun e => (Rs.lower (Rs.trim e.1), Rs.trim e.2)).toArray) := by
  induction l with
  | nil => intro s; simp
  | cons line l ih =>
    intro s
    rw [List.forIn_cons, hf]
    cases h : Rs.splitOnce line (Rs.pChar ':') with
    | none =>
      show forIn l s f = _
      rw [ih, List.filterMap_cons_none (by rw [h]; rfl)]
    | some e =>
      show forIn l (s.push _) f = _
      rw [ih, List.filterMap_cons_some (by rw [h]; rfl)]
      simp

/-- What a reply is read as, for every reply: it is cut at the first empty line; what is before is text, whose first line gives the status and the
others the headers; what is after gives the body. It is refused exactly when one of these is missing: no empty line, a head that is not text, no
status, a body that is cut short. -/
theorem u5_split_http (raw : Array ℤ) (r : HttpReply) :
    split_http (α := α) raw = some r ↔ ∃ head rest text, raw = head ++ #[13, 10, 13, 10] ++ rest ∧ u5_first #[13, 10, 13, 10] head ∧ Rs.fromUtf8 head = .ok text ∧
      u5_status text = some r.status ∧ r.headers = u5_headers text ∧ u5_body (α := α) r.headers rest = some r.body := by
  have tail : ∀ text rest, ((do
        let t'4 ← Rs.getO (Rs.split text (Rs.pStr "\r\n")) 0
        let t'5 ← Rs.getO (Rs.words t'4) (1 : Int)
        let t'6 ← (Rs.parseInt 0 (2 ^ 16 - 1) t'5).toOption
        let b ← u5_body (α := α) (u5_headers text) rest
        some ({ status := t'6, headers := u5_headers text, body := b } : HttpReply)) = some r) ↔
      u5_status text = some r.status ∧ r.headers = u5_headers text ∧ u5_body (α := α) r.headers rest = some r.body := by
    intro text rest
    unfold u5_status
    constructor
    · intro h
      obtain ⟨a, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨b, h2, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨c, h3, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨d, h4, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      exact ⟨by rw [h1, Option.bind_some, h2, Option.bind_some, h3], rfl, h4⟩
    · rintro ⟨h, h5, h4⟩
      obtain ⟨a, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨b, h2, h⟩ := Option.bind_eq_some_iff.1 h
      rw [h5] at h4
      refine Option.bind_eq_some_iff.2 ⟨a, h1, Option.bind_eq_some_iff.2 ⟨b, h2, Option.bind_eq_some_iff.2 ⟨_, h, Option.bind_eq_some_iff.2 ⟨_, h4, ?_⟩⟩⟩⟩
      rw [← h5]
  have code : split_http (α := α) raw = ((Rs.windowsA raw 4).findIdx? (fun mark => decide (mark = #[13, 10, 13, 10]))).bind fun i =>
      (Rs.fromUtf8 (raw.extract 0 i)).toOption.bind fun text => (do
        let t'4 ← Rs.getO (Rs.split text (Rs.pStr "\r\n")) 0
        let t'5 ← Rs.getO (Rs.words t'4) (1 : Int)
        let t'6 ← (Rs.parseInt 0 (2 ^ 16 - 1) t'5).toOption
        let b ← u5_body (α := α) (u5_headers text) (raw.extract (i + 4) raw.size)
        some ({ status := t'6, headers := u5_headers text, body := b } : HttpReply)) := by
    unfold split_http
    dsimp only
    cases (Rs.windowsA raw 4).findIdx? (fun mark => decide (mark = #[13, 10, 13, 10])) with
    | none => rfl
    | some i =>
      dsimp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
      refine congrArg _ (funext fun text => congrArg _ (funext fun a => congrArg _ (funext fun b => congrArg _ (funext fun c => ?_))))
      have hs : ∀ f : String → Array (String × String) → Option (ForInStep (Array (String × String))),
          (∀ line s, f line s = match Rs.splitOnce line (Rs.pChar ':') with
            | some (name, value) => some (.yield (s.push (Rs.lower (Rs.trim name), Rs.trim value)))
            | none => some (.yield s)) →
          forIn (Rs.slice (Rs.split text (Rs.pStr "\r\n")) 1 (Int.ofNat (Rs.split text (Rs.pStr "\r\n")).size)) (#[] : Array (String × String)) f = some (u5_headers text) := by
        intro f hf
        rw [← Array.forIn_toList, u5_header_loop _ _ hf]
        have : (Rs.slice (Rs.split text (Rs.pStr "\r\n")) 1 (Int.ofNat (Rs.split text (Rs.pStr "\r\n")).size)).toList = (Rs.split text (Rs.pStr "\r\n")).toList.tail := by
          simp only [Rs.slice, Array.toList_extract, List.extract_eq_take_drop, Int.toNat_one, List.drop_one]
          exact List.take_of_length_le (by simp)
        rw [this]
        unfold u5_headers
        simp
      rw [hs _ (by intro line s; cases Rs.splitOnce line (Rs.pChar ':') <;> rfl), Option.bind_some]
      unfold u5_body
      rw [show Rs.slice raw (Int.ofNat i + 4) (Int.ofNat raw.size) = raw.extract (i + 4) raw.size from rfl]
      generalize raw.extract (i + 4) raw.size = rest
      split
      · rfl
      · cases header_value (α := α) (u5_headers text) "content-length" with
        | none => rfl
        | some length =>
          dsimp only
          cases (Rs.parseInt 0 (2 ^ 64 - 1) length).toOption with
          | none => rfl
          | some n =>
            rw [Option.bind_some, Option.bind_some]
            by_cases h : (rest.size : ℤ) < n
            · rw [ite_eq_left h]; exact ite_eq_left h
            · rw [ite_eq_right h]; exact ite_eq_right h
  rw [code]
  constructor
  · intro h
    obtain ⟨i, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨text, h2, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨head, rest, rfl, rfl, h3⟩ := (u5_find raw #[13, 10, 13, 10] (by decide) i).1 h1
    have p := u5_parts head #[13, 10, 13, 10] rest
    rw [p.1] at h2
    rw [show head.size + 4 = head.size + (#[13, 10, 13, 10] : Array ℤ).size from rfl, p.2.1] at h
    refine ⟨head, rest, text, rfl, h3, ?_, (tail text rest).1 h⟩
    cases q : Rs.fromUtf8 head with
    | error e => rw [q] at h2; cases h2
    | ok t => rw [q] at h2; cases h2; rfl
  · rintro ⟨head, rest, text, rfl, h3, h2, h⟩
    have p := u5_parts head #[13, 10, 13, 10] rest
    refine Option.bind_eq_some_iff.2 ⟨head.size, (u5_find _ #[13, 10, 13, 10] (by decide) _).2 ⟨head, rest, rfl, rfl, h3⟩, ?_⟩
    rw [p.1, h2]
    show (do _ : Option HttpReply) = _
    rw [show head.size + 4 = head.size + (#[13, 10, 13, 10] : Array ℤ).size from rfl, p.2.1]
    exact (tail text rest).2 h

end ProjModel.U5Chunked
