import ProjProofs.Reals
import ProjModel.Gen.projdb_pages.s01

/-! # `projdb_pages`: the place of the pages in the executable file -/

namespace ProjModel.T4Locate

open Gen.projdb_pages

variable {α : Type} [Num α]

theorem t4_ok {β ε : Type} (x : Except ε β) (v : β) : x.toOption = some v ↔ x = .ok v := by
  cases x <;> simp [Except.toOption]

theorem t4_none {β γ : Type} (x : Option β) (k : β → Option γ) (r : γ) :
    (x >>= k) = some r ↔ ∃ v, x = some v ∧ k v = some r := by
  cases x <;> simp

theorem t4_if {β : Type} (b : Bool) (v r : β) : (if b = true then some v else none) = some r ↔ b = true ∧ v = r := by
  cases b <;> simp

/-- A line of `/proc/self/maps` is used when it has its six fields, `from-to perms offset dev inode path`, two addresses in
hexadecimal that hold the whole range, an offset in hexadecimal and an inode in decimal. The answer is the path without the
spaces before it, the offset in the file of the start of the range, and the inode. -/
theorem t4_mapping (line : String) (start stop : Int) (path : String) (offset inode : Int) :
    mapping (α := α) line start stop = some (path, offset, inode) ↔
      ∃ range perms off dev ino rest a b lo hi at', Rs.splitn line 6 (Rs.pChar ' ') = #[range, perms, off, dev, ino, rest]
        ∧ Rs.splitOnce range (Rs.pChar '-') = some (a, b)
        ∧ Rs.parseRadix 0 (2 ^ 64 - 1) a 16 = .ok lo ∧ Rs.parseRadix 0 (2 ^ 64 - 1) b 16 = .ok hi ∧ lo ≤ start ∧ stop ≤ hi
        ∧ Rs.parseRadix 0 (2 ^ 64 - 1) off 16 = .ok at' ∧ Rs.parseInt 0 (2 ^ 64 - 1) ino = .ok inode
        ∧ path = Rs.trimStart rest ∧ offset = at' + (start - lo) := by
  have len : ∀ (p : Rs.Pattern) (n : Nat) (s : List Char), (Rs.splitGo p n s).length ≤ n + 1 := by
    intro p n
    induction n with
    | zero => intro s; simp [Rs.splitGo]
    | succ n ih =>
      intro s
      unfold Rs.splitGo
      rcases Rs.locate p s 0 with _ | ⟨k, m⟩
      · simp
      · simp only [List.length_cons]; have := ih (s.drop (k + m)); omega
  have six : (Rs.splitn line 6 (Rs.pChar ' ')).size ≤ 6 := by
    unfold Rs.splitn
    rw [if_neg (by norm_num)]
    simpa using len (Rs.pChar ' ') 5 line.toList
  unfold mapping
  generalize Rs.splitn line 6 (Rs.pChar ' ') = fields at six ⊢
  simp only [t4_none]
  constructor
  · rintro ⟨range, g0, ⟨a, b⟩, hab, lo, hlo, hi, hhi, h⟩
    by_cases c : lo > start ∨ stop > hi
    · rw [if_pos c] at h; cases h
    rw [if_neg c] at h
    simp only [t4_none] at h
    obtain ⟨perms, g1, off, g2, at', hat, dev, g3, ino, g4, inode', hin, rest, g5, h⟩ := h
    cases h
    refine ⟨range, perms, off, dev, ino, rest, a, b, lo, hi, at', ?_, hab, (t4_ok _ _).1 hlo, (t4_ok _ _).1 hhi, by omega, by omega,
      (t4_ok _ _).1 hat, (t4_ok _ _).1 hin, rfl, rfl⟩
    unfold Rs.getO at g0 g1 g2 g3 g4 g5
    have e : fields.size = 6 := by
      have : (5 : Int).toNat < fields.size := (Array.getElem?_eq_some_iff.1 g5).1
      have : 5 < fields.size := this
      omega
    apply Array.ext
    · rw [e]; rfl
    · intro i h1 h2
      have h3 : i < 6 := by omega
      have get : ∀ (j : Nat) (hj : j < fields.size) v, fields[j]? = some v → fields[j] = v := by
        intro j hj v hv; exact (Array.getElem?_eq_some_iff.1 hv).2
      rcases i with _ | _ | _ | _ | _ | _ | i
      · exact get 0 h1 _ g0
      · exact get 1 h1 _ g1
      · exact get 2 h1 _ g2
      · exact get 3 h1 _ g3
      · exact get 4 h1 _ g4
      · exact get 5 h1 _ g5
      · omega
  · rintro ⟨range, perms, off, dev, ino, rest, a, b, lo, hi, at', rfl, hab, hlo, hhi, h1, h2, hat, hin, rfl, rfl⟩
    refine ⟨range, rfl, (a, b), hab, lo, (t4_ok _ _).2 hlo, hi, (t4_ok _ _).2 hhi, ?_⟩
    rw [if_neg (by omega)]
    simp only [t4_none]
    exact ⟨perms, rfl, off, rfl, at', (t4_ok _ _).2 hat, dev, rfl, ino, rfl, inode, (t4_ok _ _).2 hin, rest, rfl, rfl⟩

theorem t4_exact (f : Gen.outside.File) (n o : Int) (b : Array Int) :
    (match f.read_exact_at (α := α) n o with | .ok buffer => decide (buffer = b) | .error _ => false) = true
      ↔ o + n ≤ f.bytes.size ∧ Rs.slice f.bytes o (o + n) = b := by
  unfold Gen.outside.File.read_exact_at
  by_cases c : o + n > Int.ofNat f.bytes.size
  · dsimp only
    rw [if_pos c]
    simp only [Int.ofNat_eq_natCast] at c
    constructor
    · intro h; cases h
    · rintro ⟨h, -⟩; omega
  · dsimp only
    rw [if_neg c]
    simp only [Int.ofNat_eq_natCast] at c
    show decide (Rs.slice f.bytes o (o + n) = b) = true ↔ _
    rw [decide_eq_true_eq]
    exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩

/-- When the pages are read from the executable file: the first mapping that holds them all gives a path that is absolute and
not deleted, the file there opens and has the inode of the mapping, and its bytes at the offset are the same as in memory on
the first 4096 bytes and on the last ones. In every other case the answer is `none`, and the bytes are read in place. -/
theorem t4_locate (bytes : Array Int) (f : Gen.outside.File) (offset : Int) :
    locate (α := α) bytes = some (f, offset) ↔
      ∃ maps path inode, 0 ≤ Gen.outside.address_of (α := α) bytes + bytes.size
        ∧ Gen.outside.address_of (α := α) bytes + bytes.size < 2 ^ 64
        ∧ Gen.outside.read_to_string (α := α) "/proc/self/maps" = .ok maps
        ∧ (Rs.lines maps).findSome? (fun line => mapping (α := α) line (Gen.outside.address_of (α := α) bytes)
            (Gen.outside.address_of (α := α) bytes + bytes.size)) = some (path, offset, inode)
        ∧ inode ≠ 0 ∧ Rs.startsWith path (Rs.pChar '/') = true ∧ Rs.endsWith path (Rs.pStr " (deleted)") = false
        ∧ Gen.outside.File.open' (α := α) path = .ok f ∧ Gen.outside.inode (α := α) path = inode
        ∧ offset + bytes.size ≤ f.bytes.size
        ∧ Rs.slice f.bytes offset (offset + min (bytes.size : Int) 4096) = Rs.slice bytes 0 (min (bytes.size : Int) 4096)
        ∧ Rs.slice f.bytes (offset + (bytes.size - min (bytes.size : Int) 4096)) (offset + bytes.size)
          = Rs.slice bytes (bytes.size - min (bytes.size : Int) 4096) bytes.size := by
  unfold locate
  simp only [t4_none, Int.ofNat_eq_natCast, Rs.imin]
  constructor
  · rintro ⟨stop, h1, maps, h2, ⟨path, off, inode⟩, h3, h⟩
    have h1' : (0 ≤ Gen.outside.address_of (α := α) bytes + bytes.size ∧ Gen.outside.address_of (α := α) bytes + bytes.size ≤ 2 ^ 64 - 1)
        ∧ stop = Gen.outside.address_of (α := α) bytes + bytes.size := by
      unfold Rs.checkedI at h1; split_ifs at h1 with c; cases h1; exact ⟨c, rfl⟩
    obtain ⟨c1, rfl⟩ := h1'
    by_cases c : (inode = 0 ∨ ¬ Rs.startsWith path (Rs.pChar '/') = true) ∨ Rs.endsWith path (Rs.pStr " (deleted)") = true
    · rw [if_pos c] at h; cases h
    rw [if_neg c] at h
    simp only [t4_none] at h
    obtain ⟨f', h4, h⟩ := h
    by_cases d : Gen.outside.inode (α := α) path ≠ inode
    · rw [if_pos d] at h; cases h
    rw [if_neg d] at h
    obtain ⟨e, h⟩ := (t4_if _ _ _).1 h
    cases h
    rw [Bool.and_eq_true] at e
    have e1 := (t4_exact (α := α) f _ _ _).1 e.1
    have e2 := (t4_exact (α := α) f _ _ _).1 e.2
    push_neg at c
    refine ⟨maps, path, inode, c1.1, by omega, (t4_ok _ _).1 h2, h3, c.1.1, c.1.2, by simpa using c.2, (t4_ok _ _).1 h4, not_not.1 d, ?_, e1.2, ?_⟩
    · have := e2.1; omega
    · have := e2.2
      rwa [show offset + ((bytes.size : Int) - min (bytes.size : Int) 4096) + min (bytes.size : Int) 4096 = offset + bytes.size by ring] at this
  · rintro ⟨maps, path, inode, a0, a1, h2, h3, i0, s1, s2, h4, h5, h6, h7, h8⟩
    refine ⟨_, if_pos ⟨a0, by omega⟩, maps, (t4_ok _ _).2 h2, (path, offset, inode), h3, ?_⟩
    dsimp only
    rw [if_neg (by rintro ((h | h) | h); exacts [i0 h, h s1, by rw [s2] at h; cases h])]
    simp only [t4_none]
    refine ⟨f, (t4_ok _ _).2 h4, ?_⟩
    rw [if_neg (not_not.2 h5)]
    refine (t4_if _ _ _).2 ⟨?_, rfl⟩
    rw [Bool.and_eq_true]
    refine ⟨(t4_exact (α := α) f _ _ _).2 ⟨by omega, h7⟩, (t4_exact (α := α) f _ _ _).2 ⟨by omega, ?_⟩⟩
    rw [show offset + ((bytes.size : Int) - min (bytes.size : Int) 4096) + min (bytes.size : Int) 4096 = offset + bytes.size by ring]
    exact h8

end ProjModel.T4Locate
