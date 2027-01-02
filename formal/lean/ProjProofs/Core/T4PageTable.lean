import ProjProofs.Reals
import ProjModel.Gen.projdb_pages.s01

/-! # `projdb_pages`: the header and the table of the pages file -/

namespace ProjModel.T4PageTable

open Gen.projdb_pages

variable {α : Type} [Num α]

theorem t4_slice_map (a : Array Int) (at' : Int) (n : Nat) (h0 : 0 ≤ at') (h : at' + n ≤ a.size) :
    Rs.slice a at' (at' + n) = (Array.range n).map fun (k : Nat) => Rs.idx a (at' + k) := by
  apply Array.ext
  · simp [Rs.slice]; omega
  · intro i h1 h2
    simp only [Rs.slice, Array.size_extract, Array.size_map, Array.size_range] at h1 h2
    have e : (at' + (i : Int)).toNat = at'.toNat + i := by omega
    have hi : at'.toNat + i < a.size := by omega
    simp [Rs.slice, Rs.idx, e, hi, Array.getD]

theorem t4_le4 (a : Array Int) (at' : Int) (h0 : 0 ≤ at') (h : at' + 4 ≤ a.size) :
    Rs.leInt (Rs.slice a at' (at' + 4)) = Rs.idx a at' + 256 * Rs.idx a (at' + 1) + 65536 * Rs.idx a (at' + 2)
      + 16777216 * Rs.idx a (at' + 3) := by
  have e := t4_slice_map a at' 4 h0 (by exact_mod_cast h)
  have r : (Array.range 4).toList = [0, 1, 2, 3] := by decide
  rw [show ((4 : Nat) : Int) = 4 from rfl] at e
  rw [e, Rs.leInt, Array.toList_map, r]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_zero]
  ring

theorem t4_le8 (a : Array Int) (at' : Int) (h0 : 0 ≤ at') (h : at' + 8 ≤ a.size) :
    Rs.leInt (Rs.slice a at' (at' + 8)) = Rs.idx a at' + 256 * Rs.idx a (at' + 1) + 65536 * Rs.idx a (at' + 2)
      + 16777216 * Rs.idx a (at' + 3) + 4294967296 * (Rs.idx a (at' + 4) + 256 * Rs.idx a (at' + 5)
      + 65536 * Rs.idx a (at' + 6) + 16777216 * Rs.idx a (at' + 7)) := by
  have e := t4_slice_map a at' 8 h0 (by exact_mod_cast h)
  have r : (Array.range 8).toList = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  rw [show ((8 : Nat) : Int) = 8 from rfl] at e
  rw [e, Rs.leInt, Array.toList_map, r]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_zero]
  ring

theorem t4_idx_byte (a : Array Int) (hb : ∀ b ∈ a, 0 ≤ b ∧ b < 256) (i : Int) : 0 ≤ Rs.idx a i ∧ Rs.idx a i < 256 := by
  unfold Rs.idx
  by_cases h : i.toNat < a.size
  · simp only [Array.getD, h, dite_true]; exact hb _ (Array.getElem_mem h)
  · simp only [Array.getD, h, dite_false]; decide

/-- Four bytes, the least significant first, wherever they are inside the file, and nothing past its end. -/
theorem t4_read_u32 (bytes : Array Int) (at' : Int) (h0 : 0 ≤ at') :
    read_u32 (α := α) bytes at' = if at' + 4 ≤ bytes.size then
      some (Rs.idx bytes at' + 256 * Rs.idx bytes (at' + 1) + 65536 * Rs.idx bytes (at' + 2)
        + 16777216 * Rs.idx bytes (at' + 3)) else none := by
  unfold read_u32
  by_cases h : at' + 4 ≤ bytes.size
  · have c : at' ≤ at' + 4 ∧ at' + 4 ≤ Int.ofNat bytes.size := ⟨by omega, by simpa using h⟩
    rw [if_pos c, if_pos h]
    simp only [Option.bind_eq_bind, Option.bind_some, t4_le4 bytes at' h0 h]
  · have c : ¬ (at' ≤ at' + 4 ∧ at' + 4 ≤ Int.ofNat bytes.size) := fun c => h (by simpa using c.2)
    rw [if_neg c, if_neg h]; rfl

/-- On bytes, `number` and `long` refuse only what goes past the end of the file. -/
theorem t4_number_long (bytes : Array Int) (hb : ∀ b ∈ bytes, 0 ≤ b ∧ b < 256) (at' : Int) (h0 : 0 ≤ at') :
    (number (α := α) bytes at' = if at' + 4 ≤ bytes.size then
      some (Rs.idx bytes at' + 256 * Rs.idx bytes (at' + 1) + 65536 * Rs.idx bytes (at' + 2)
        + 16777216 * Rs.idx bytes (at' + 3)) else none)
    ∧ long (α := α) bytes at' = if at' + 8 ≤ bytes.size then
      some (Rs.idx bytes at' + 256 * Rs.idx bytes (at' + 1) + 65536 * Rs.idx bytes (at' + 2)
        + 16777216 * Rs.idx bytes (at' + 3) + 4294967296 * (Rs.idx bytes (at' + 4) + 256 * Rs.idx bytes (at' + 5)
        + 65536 * Rs.idx bytes (at' + 6) + 16777216 * Rs.idx bytes (at' + 7))) else none := by
  have b0 := t4_idx_byte bytes hb at'
  have b1 := t4_idx_byte bytes hb (at' + 1)
  have b2 := t4_idx_byte bytes hb (at' + 2)
  have b3 := t4_idx_byte bytes hb (at' + 3)
  have b4 := t4_idx_byte bytes hb (at' + 4)
  have b5 := t4_idx_byte bytes hb (at' + 5)
  have b6 := t4_idx_byte bytes hb (at' + 6)
  have b7 := t4_idx_byte bytes hb (at' + 7)
  constructor
  · unfold number
    rw [t4_read_u32 bytes at' h0]
    by_cases h : at' + 4 ≤ bytes.size
    · simp only [if_pos h, Option.bind_eq_bind, Option.bind_some]
      rw [if_pos ⟨by omega, by norm_num; omega⟩]; rfl
    · simp only [if_neg h]; rfl
  · unfold long
    by_cases h : at' + 8 ≤ bytes.size
    · have c : at' ≤ at' + 8 ∧ at' + 8 ≤ Int.ofNat bytes.size := ⟨by omega, by simpa using h⟩
      rw [if_pos c, if_pos h]
      simp only [Option.bind_eq_bind, Option.bind_some, t4_le8 bytes at' h0 h]
      rw [if_pos ⟨by omega, by norm_num; omega⟩]; rfl
    · have c : ¬ (at' ≤ at' + 8 ∧ at' + 8 ≤ Int.ofNat bytes.size) := fun c => h (by simpa using c.2)
      rw [if_neg c, if_neg h]; rfl

/-- Entry `index` of the table: its fourth byte is the group, the three others the place after the table. -/
theorem t4_half_entry (p : Pages) (hb : ∀ b ∈ p.bytes, 0 ≤ b ∧ b < 256) (index : Int) (h0 : 0 ≤ index) :
    p.half_entry (α := α) index = if 32 + 4 * index + 4 ≤ p.bytes.size then
      some (Rs.idx p.bytes (32 + 4 * index + 3), 32 + 4 * (p.count + 2 * p.groups + 2)
        + (Rs.idx p.bytes (32 + 4 * index) + 256 * Rs.idx p.bytes (32 + 4 * index + 1)
          + 65536 * Rs.idx p.bytes (32 + 4 * index + 2))) else none := by
  have b0 := t4_idx_byte p.bytes hb (32 + 4 * index)
  have b1 := t4_idx_byte p.bytes hb (32 + 4 * index + 1)
  have b2 := t4_idx_byte p.bytes hb (32 + 4 * index + 2)
  have b3 := t4_idx_byte p.bytes hb (32 + 4 * index + 3)
  unfold Pages.half_entry
  simp only [show (HEADER (α := α) : Int) = 32 from rfl, (t4_number_long (α := α) p.bytes hb (32 + 4 * index) (by omega)).1]
  by_cases h : 32 + 4 * index + 4 ≤ p.bytes.size
  · simp only [if_pos h, Option.bind_eq_bind, Option.bind_some]
    generalize Rs.idx p.bytes (32 + 4 * index) = x0 at *
    generalize Rs.idx p.bytes (32 + 4 * index + 1) = x1 at *
    generalize Rs.idx p.bytes (32 + 4 * index + 2) = x2 at *
    generalize Rs.idx p.bytes (32 + 4 * index + 3) = x3 at *
    have e1 : Rs.shr (x0 + 256 * x1 + 65536 * x2 + 16777216 * x3) 24 = x3 := by
      show _ / (2 : Int) ^ 24 = _
      norm_num; omega
    have e2 : Rs.bitAnd (x0 + 256 * x1 + 65536 * x2 + 16777216 * x3) 16777215 = x0 + 256 * x1 + 65536 * x2 := by
      unfold Rs.bitAnd
      rw [show (16777215 : Int).toNat = 2 ^ 24 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
      simp only [Int.ofNat_eq_natCast]; norm_num; omega
    rw [e1, e2]; rfl
  · simp only [if_neg h]; rfl

/-- An entry needs its own four bytes and those of the next entry: the stream goes from one to the other. The place of the
first stream is just after the `count + 2 groups + 2` entries of the table. -/
theorem t4_entry (p : Pages) (index : Int) :
    (∀ g f t, p.entry (α := α) index = some (g, f, t) ↔
      p.half_entry (α := α) index = some (g, f) ∧ ∃ g', p.half_entry (α := α) (index + 1) = some (g', t))
    ∧ (p.entry (α := α) index = none ↔ p.half_entry (α := α) index = none ∨ p.half_entry (α := α) (index + 1) = none)
    ∧ p.data (α := α) = 32 + 4 * (p.count + 2 * p.groups + 2) := by
  refine ⟨?_, ?_, rfl⟩
  · intro g f t
    unfold Pages.entry
    cases h1 : p.half_entry (α := α) index <;> cases h2 : p.half_entry (α := α) (index + 1) <;>
      simp [Prod.ext_iff, and_assoc]
  · unfold Pages.entry
    cases h1 : p.half_entry (α := α) index <;> cases h2 : p.half_entry (α := α) (index + 1) <;> simp

/-- What `in_place` accepts, and what it answers: the magic word `PRJ2`, pages of 4096 bytes, a length that is that of all the
pages, and a table that is whole. The file of the executable is not looked for. -/
theorem t4_in_place (bytes : Array Int) (p : Pages) :
    Pages.in_place (α := α) bytes = some p ↔
      ∃ count groups len triggers, number (α := α) bytes 8 = some count ∧ number (α := α) bytes 12 = some groups
        ∧ long (α := α) bytes 16 = some len ∧ long (α := α) bytes 24 = some triggers
        ∧ p = ⟨bytes, none, count, groups, len, triggers, #[]⟩
        ∧ Rs.slice bytes 0 4 = #[80, 82, 74, 50] ∧ number (α := α) bytes 4 = some 4096
        ∧ count * 4096 = len ∧ 0 ≤ len ∧ len < 2 ^ 64 ∧ 32 + 4 * (count + 2 * groups + 2) ≤ bytes.size := by
  unfold Pages.in_place
  cases h1 : number (α := α) bytes 8 with
  | none => simp
  | some c =>
  cases h2 : number (α := α) bytes 12 with
  | none => simp
  | some g =>
  cases h3 : long (α := α) bytes 16 with
  | none => simp
  | some l =>
  cases h4 : long (α := α) bytes 24 with
  | none => simp
  | some t =>
  have s4 : (0 : Int) ≤ 4 ∧ (4 : Int) ≤ Int.ofNat bytes.size := by
    unfold number at h1
    cases h : read_u32 (α := α) bytes 8 with
    | none => rw [h] at h1; cases h1
    | some v =>
      rw [t4_read_u32 bytes 8 (by norm_num)] at h
      split_ifs at h with q
      refine ⟨by norm_num, ?_⟩
      simp only [Int.ofNat_eq_natCast]; omega
  simp only [Option.bind_eq_bind, Option.bind_some, if_pos s4, Option.pure_def]
  by_cases m : Rs.slice bytes 0 4 = MAGIC (α := α)
  · have m' : Rs.slice bytes 0 4 = #[80, 82, 74, 50] := m
    cases h5 : number (α := α) bytes 4 with
    | none => simp [m]
    | some v =>
      by_cases hv : v = 4096
      · subst hv
        by_cases hl : 0 ≤ c * 4096 ∧ c * 4096 ≤ 2 ^ 64 - 1
        · have ck : Rs.checkedI 0 (2 ^ 64 - 1) (c * 4096) = some (c * 4096) := if_pos hl
          simp only [m, ck, decide_true, if_true, Option.bind_some, show (PAGE (α := α) : Int) = 4096 from rfl,
            Pages.data, show (HEADER (α := α) : Int) = 32 from rfl]
          constructor
          · intro h
            split_ifs at h with q
            cases h
            simp only [Bool.and_eq_true, decide_eq_true_eq] at q
            refine ⟨c, g, l, t, rfl, rfl, rfl, rfl, rfl, rfl, trivial, q.1, ?_, ?_, ?_⟩
            · omega
            · omega
            · simpa using q.2
          · rintro ⟨c', g', l', t', e1, e2, e3, e4, rfl, -, -, q1, -, -, q2⟩
            cases e1; cases e2; cases e3; cases e4
            rw [if_pos]
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨q1, by simpa using q2⟩
        · have ck : Rs.checkedI 0 (2 ^ 64 - 1) (c * 4096) = none := if_neg hl
          simp only [m, ck, decide_true, if_true, Option.bind_some, show (PAGE (α := α) : Int) = 4096 from rfl]
          constructor
          · intro h; cases h
          · rintro ⟨c', g', l', t', e1, e2, e3, e4, rfl, -, -, q1, q3, q4, q2⟩
            cases e1; cases e3
            exact absurd ⟨by omega, by omega⟩ hl
      · have hv' : ¬ v = PAGE (α := α) := hv
        simp [m, hv, hv']
  · have m' : ¬ Rs.slice bytes 0 4 = #[80, 82, 74, 50] := m
    simp [m, m']

/-- What `parse` accepts, and what it answers: what `in_place` does, with the place of the bytes in the file of the executable. -/
theorem t4_parse (bytes : Array Int) (p : Pages) :
    Pages.parse (α := α) bytes = some p ↔
      ∃ count groups len triggers, number (α := α) bytes 8 = some count ∧ number (α := α) bytes 12 = some groups
        ∧ long (α := α) bytes 16 = some len ∧ long (α := α) bytes 24 = some triggers
        ∧ p = ⟨bytes, locate (α := α) bytes, count, groups, len, triggers, #[]⟩
        ∧ Rs.slice bytes 0 4 = #[80, 82, 74, 50] ∧ number (α := α) bytes 4 = some 4096
        ∧ count * 4096 = len ∧ 0 ≤ len ∧ len < 2 ^ 64 ∧ 32 + 4 * (count + 2 * groups + 2) ≤ bytes.size := by
  have e : Pages.parse (α := α) bytes = some p ↔
      ∃ q, Pages.in_place (α := α) bytes = some q ∧ p = { q with file := locate (α := α) bytes } := by
    unfold Pages.parse
    cases Pages.in_place (α := α) bytes with
    | none => simp
    | some q => simp [eq_comm]
  rw [e]
  constructor
  · rintro ⟨q, h, rfl⟩
    obtain ⟨c, g, l, t, h1, h2, h3, h4, rfl, r⟩ := (t4_in_place bytes q).1 h
    exact ⟨c, g, l, t, h1, h2, h3, h4, rfl, r⟩
  · rintro ⟨c, g, l, t, h1, h2, h3, h4, rfl, r⟩
    exact ⟨_, (t4_in_place bytes _).2 ⟨c, g, l, t, h1, h2, h3, h4, rfl, r⟩, rfl⟩

/-- `len` is the length of the header, that of all the pages. -/
theorem t4_len (bytes : Array Int) (p : Pages) (h : Pages.parse (α := α) bytes = some p) :
    p.len' (α := α) = 4096 * p.count := by
  obtain ⟨c, g, l, t, -, -, -, -, rfl, -, -, q, -⟩ := (t4_parse bytes p).1 h
  show l = 4096 * c
  omega

/-- A stream is a range of the file when the executable cannot be read, `none` when it is not inside; else as many bytes read
from the executable, `base` further, and never more than a stream may have (5120). -/
theorem t4_stream (p : Pages) (from' to' : Int) :
    p.stream (α := α) from' to' = match p.file with
      | none => if from' ≤ to' ∧ to' ≤ p.bytes.size then some (Rs.slice p.bytes from' to') else none
      | some (f, base) =>
        if 0 ≤ to' - from' ∧ to' - from' ≤ 5120 ∧ base + to' ≤ f.bytes.size
        then some (Rs.slice f.bytes (base + from') (base + to')) else none := by
  unfold Pages.stream
  rcases h : p.file with _ | ⟨f, base⟩
  · rfl
  · by_cases c : 0 ≤ to' - from' ∧ to' - from' ≤ 2 ^ 64 - 1
    · have ck : Rs.checkedI 0 (2 ^ 64 - 1) (to' - from') = some (to' - from') := if_pos c
      have e : base + from' + (to' - from') = base + to' := by ring
      simp only [ck, Option.bind_eq_bind, Option.bind_some, show (STREAM (α := α) : Int) = 5120 from rfl,
        Gen.outside.File.read_exact_at, e, Int.ofNat_eq_natCast]
      by_cases l : to' - from' > 5120
      · rw [if_pos l, if_neg (by omega)]
      · by_cases s : base + to' > f.bytes.size
        · rw [if_neg l, if_pos s, if_neg (by omega)]; rfl
        · rw [if_neg l, if_neg s, if_pos (by omega)]; rfl
    · have ck : Rs.checkedI 0 (2 ^ 64 - 1) (to' - from') = none := if_neg c
      simp only [ck]
      rw [if_neg (by omega)]; rfl

end ProjModel.T4PageTable
