import ProjProofs.LemmasC
import ProjModel.Gen.network_http

/-! # `network_http`: addresses, hosts, ports and the proxy -/

set_option linter.unusedSectionVars false

namespace ProjModel.U5Http

open LotC Gen.network_http

variable {α : Type} [Num α]

/-! ## Texts -/

private theorem u5_locate_no (c : Char) (l : List Char) (h : c ∉ l) (k : ℕ) : Rs.locate (Rs.pChar c) l k = none := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    rw [List.mem_cons, not_or] at h
    have : Rs.pChar c (a :: l) = none := by simp [Rs.pChar, Rs.pFn, Ne.symm h.1]
    unfold Rs.locate
    rw [this]; exact ih h.2 _

private theorem u5_locate_at (c : Char) (a b : List Char) (h : c ∉ a) (k : ℕ) : Rs.locate (Rs.pChar c) (a ++ c :: b) k = some (k + a.length, 1) := by
  induction a generalizing k with
  | nil => unfold Rs.locate; simp [Rs.pChar, Rs.pFn]
  | cons x a ih =>
    rw [List.mem_cons, not_or] at h
    have : Rs.pChar c (x :: (a ++ c :: b)) = none := by simp [Rs.pChar, Rs.pFn, Ne.symm h.1]
    rw [List.cons_append]
    unfold Rs.locate
    rw [this]
    show Rs.locate _ _ _ = _
    rw [ih h.2, List.length_cons]; congr 2; omega

/-- Cutting at the first `c`: exactly the two parts put back with `c` between, the first one without `c`. -/
theorem u5_split_once (s a b : String) (c : Char) :
    Rs.splitOnce s (Rs.pChar c) = some (a, b) ↔ s.toList = a.toList ++ c :: b.toList ∧ c ∉ a.toList := by
  unfold Rs.splitOnce
  by_cases h : c ∈ s.toList
  · obtain ⟨x, y, e, hx⟩ := List.eq_append_cons_of_mem h
    rw [e, u5_locate_at c x y hx]
    simp only [Nat.zero_add, Option.map_some, List.take_left', Option.some.injEq, Prod.mk.injEq]
    rw [show (x ++ c :: y).drop (x.length + 1) = y by rw [← List.drop_drop]; simp]
    constructor
    · rintro ⟨rfl, rfl⟩; simpa using hx
    · rintro ⟨h1, h2⟩
      have : x = a.toList ∧ y = b.toList := by
        have k : x.length = a.toList.length := by
          have q := congrArg (List.takeWhile (fun d => decide (d ≠ c))) h1
          have tw : ∀ u v : List Char, c ∉ u → (u ++ c :: v).takeWhile (fun d => decide (d ≠ c)) = u := by
            intro u v hu
            rw [List.takeWhile_append_of_pos (by intro d hd; simp; rintro rfl; exact hu hd)]
            simp
          rw [tw _ _ hx, tw _ _ h2] at q; rw [q]
        have := List.append_inj h1 k
        exact ⟨this.1, (List.cons.inj this.2).2⟩
      rw [this.1, this.2]; simp
  · rw [u5_locate_no c _ h]
    constructor
    · intro k; cases k
    · rintro ⟨k, _⟩; exact absurd (by rw [k]; simp) h

/-- Nothing is cut exactly when `c` is not there. -/
theorem u5_split_once_none (s : String) (c : Char) : Rs.splitOnce s (Rs.pChar c) = none ↔ c ∉ s.toList := by
  constructor
  · intro h k
    obtain ⟨x, y, e, hx⟩ := List.eq_append_cons_of_mem k
    rw [(u5_split_once s (String.ofList x) (String.ofList y) c).2 (by simpa using ⟨e, hx⟩)] at h
    cases h
  · intro h
    unfold Rs.splitOnce; rw [u5_locate_no c _ h]; rfl

private theorem u5_last (c : Char) (a b : List Char) (h : c ∉ b) : Rs.locateLast (Rs.pChar c) (a ++ c :: b) = some (a.length, 1) := by
  have at' : ∀ k, (Rs.pChar c ((a ++ c :: b).drop k)).map (fun n => (k, n)) = if k = a.length then some (a.length, 1) else
      if a.length < k then none else (Rs.pChar c ((a ++ c :: b).drop k)).map (fun n => (k, n)) := by
    intro k
    by_cases e : k = a.length
    · subst e; simp [Rs.pChar, Rs.pFn]
    · rw [ite_eq_right e]
      split
      · next g =>
        obtain ⟨j, rfl⟩ : ∃ j, k = a.length + (j + 1) := ⟨k - a.length - 1, by omega⟩
        rw [← List.drop_drop, List.drop_left, List.drop_succ_cons]
        cases q : b.drop j with
        | nil => rfl
        | cons d t =>
          have : d ∈ b := List.mem_of_mem_drop (by rw [q]; simp)
          have : d ≠ c := by rintro rfl; exact h this
          simp [Rs.pChar, Rs.pFn, this]
      · rfl
  have go : ∀ n, a.length < n → (List.range n).reverse.findSome? (fun k => (Rs.pChar c ((a ++ c :: b).drop k)).map fun n => (k, n)) = some (a.length, 1) := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.findSome?_cons, at']
      by_cases e : n = a.length
      · rw [ite_eq_left e]
      · rw [ite_eq_right e, ite_eq_left (by omega)]
        exact ih (by omega)
  exact go _ (by simp)

private theorem u5_last_none (c : Char) (l : List Char) (h : c ∉ l) : Rs.locateLast (Rs.pChar c) l = none := by
  unfold Rs.locateLast
  rw [List.findSome?_eq_none_iff]
  intro k _
  cases q : l.drop k with
  | nil => rfl
  | cons d t =>
    have : d ∈ l := List.mem_of_mem_drop (by rw [q]; simp)
    have : d ≠ c := by rintro rfl; exact h this
    simp [Rs.pChar, Rs.pFn, this]

private theorem u5_last_mem (c : Char) (l : List Char) (h : c ∈ l) : ∃ a b, l = a ++ c :: b ∧ c ∉ b := by
  obtain ⟨x, y, e, hx⟩ := List.eq_append_cons_of_mem (List.mem_reverse.2 h)
  refine ⟨y.reverse, x.reverse, ?_, by simpa using hx⟩
  have := congrArg List.reverse e
  simpa using this

/-- Cutting at the last `c`: exactly the two parts put back with `c` between, the second one without `c`. -/
theorem u5_rsplit_once (s a b : String) (c : Char) :
    Rs.rsplitOnce s (Rs.pChar c) = some (a, b) ↔ s.toList = a.toList ++ c :: b.toList ∧ c ∉ b.toList := by
  have fwd : ∀ x y : List Char, c ∉ y → s.toList = x ++ c :: y → Rs.rsplitOnce s (Rs.pChar c) = some (String.ofList x, String.ofList y) := by
    intro x y hy e
    unfold Rs.rsplitOnce
    rw [e, u5_last c x y hy]
    simp only [Option.map_some, List.take_left']
    rw [show (x ++ c :: y).drop (x.length + 1) = y by rw [← List.drop_drop]; simp]
  constructor
  · intro h
    by_cases k : c ∈ s.toList
    · obtain ⟨x, y, e, hy⟩ := u5_last_mem c _ k
      rw [fwd x y hy e] at h
      cases h
      simpa using ⟨e, hy⟩
    · unfold Rs.rsplitOnce at h; rw [u5_last_none c _ k] at h; cases h
  · rintro ⟨e, hy⟩
    rw [fwd _ _ hy e]; simp

theorem u5_rsplit_once_none (s : String) (c : Char) : Rs.rsplitOnce s (Rs.pChar c) = none ↔ c ∉ s.toList := by
  constructor
  · intro h k
    obtain ⟨x, y, e, hy⟩ := u5_last_mem c _ k
    rw [(u5_rsplit_once s (String.ofList x) (String.ofList y) c).2 (by simpa using ⟨e, hy⟩)] at h
    cases h
  · intro h
    unfold Rs.rsplitOnce; rw [u5_last_none c _ h]; rfl

private theorem u5_strip_char (s : String) (c : Char) (t : String) : Rs.stripPrefix s (Rs.pChar c) = some t ↔ s.toList = c :: t.toList := by
  unfold Rs.stripPrefix
  cases h : s.toList with
  | nil => simp [Rs.pChar, Rs.pFn]
  | cons d l =>
    by_cases e : d = c
    · subst e
      simp only [Rs.pChar, Rs.pFn, beq_self_eq_true, if_true, Option.map_some, List.drop_succ_cons, List.drop_zero, Option.some.injEq, List.cons.injEq, true_and]
      constructor
      · rintro rfl; simp
      · rintro rfl; simp
    · simp [Rs.pChar, Rs.pFn, e]

private theorem u5_strip_char_none (s : String) (c : Char) : Rs.stripPrefix s (Rs.pChar c) = none ↔ s.toList.head? ≠ some c := by
  unfold Rs.stripPrefix
  cases h : s.toList with
  | nil => simp [Rs.pChar, Rs.pFn]
  | cons d l => by_cases e : d = c <;> simp [Rs.pChar, Rs.pFn, e]

/-! ## Numbers -/

private theorem u5_digit (c : Char) : Rs.isDigit (Rs.cp c) = true ↔ 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  unfold Rs.isDigit Rs.cp
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  omega

private theorem u5_toDigits (n : Nat) : ∀ c ∈ Nat.toDigits 10 n, Rs.isDigit (Rs.cp c) = true := by
  intro c hc
  have h := Nat.isDigit_of_mem_toDigits (b := 10) (by omega) (by omega) hc
  unfold Char.isDigit at h
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  exact (u5_digit c).2 ⟨UInt32.le_iff_toNat_le.mp h.1, UInt32.le_iff_toNat_le.mp h.2⟩

private theorem u5_digits (n : Nat) : Rs.digits (Nat.toDigits 10 n) = some n := by
  unfold Rs.digits
  have a : (Nat.toDigits 10 n).all (fun c => Rs.isDigit (Rs.cp c)) = true := List.all_eq_true.mpr (u5_toDigits n)
  have e : (Nat.toDigits 10 n).isEmpty = false := by
    have := Nat.length_toDigits_pos (b := 10) (n := n)
    cases h : Nat.toDigits 10 n with
    | nil => rw [h] at this; simp at this
    | cons a b => rfl
  rw [a, e, ite_eq_right (by decide)]
  have := Nat.ofDigitChars_toDigits (b := 10) (n := n) (by omega) (by omega)
  rw [Nat.ofDigitChars_eq_foldl] at this
  exact congrArg some this

private theorem u5_ascii (l : List Char) (h : ∀ c ∈ l, c.toNat ≤ 127) : (Rs.bytes (String.ofList l)).toList = l.map Rs.cp := by
  have e : (String.ofList l).toUTF8 = l.utf8Encode := String.toByteArray_ofList
  unfold Rs.bytes
  rw [e, Array.toList_map]
  simp only [List.utf8Encode, List.map_flatMap, List.data_toByteArray]
  induction l with
  | nil => rfl
  | cons c l ih =>
    have v : c.val.toNat = c.toNat := rfl
    have b := h c (by simp)
    rw [List.flatMap_cons, List.map_cons, ih (fun d hd => h d (by simp [hd])) String.toByteArray_ofList]
    unfold String.utf8EncodeChar
    simp only [v, b, ite_true, List.map_cons, List.map_nil, Rs.cp]
    simp; omega

/-- A port as it is written is read back as it, and is made of digits. -/
private theorem u5_port (p : ℤ) (h0 : 0 ≤ p) (h1 : p ≤ 2 ^ 16 - 1) :
    Rs.parseInt 0 (2 ^ 16 - 1) (toString p) = .ok p ∧ toString p ≠ "" ∧ (Rs.bytes (toString p)).all (fun b => Rs.isDigit b) = true ∧
      ∀ c ∈ (toString p).toList, Rs.isDigit (Rs.cp c) = true := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have t : toString (n : ℤ) = String.ofList (Nat.toDigits 10 n) := rfl
  have dg := u5_toDigits n
  rw [t]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Rs.parseInt
    rw [String.toList_ofList]
    have d := u5_digits n
    cases q : Nat.toDigits 10 n with
    | nil => rw [q] at d; cases d
    | cons c r =>
      have hc := (u5_digit c).1 (dg c (by rw [q]; simp))
      split
      · rename_i e; rw [(List.cons.inj e).1] at hc; exact absurd hc (by decide)
      · rename_i e; rw [(List.cons.inj e).1] at hc; exact absurd hc (by decide)
      · rw [← q, d]
        exact ite_eq_left ⟨h0, h1⟩
  · intro h
    have := congrArg String.toList h
    have l := Nat.length_toDigits_pos (b := 10) (n := n)
    rw [String.toList_ofList] at this
    rw [this] at l; simp at l
  · rw [← Array.all_toList, u5_ascii _ (fun c hc => by have := (u5_digit c).1 (dg c hc); omega), List.all_map, List.all_eq_true]
    exact dg
  · rw [String.toList_ofList]; exact dg

/-! ## Host and port -/

/-- A text of digits only, one at least. -/
def u5_number (t : String) : Prop := t ≠ "" ∧ (Rs.bytes t).all (fun b => Rs.isDigit b) = true

private theorem u5_empty (t : String) : t.isEmpty = true ↔ t = "" := String.isEmpty_iff

/-- What the host and the port of an address are, for every text. In brackets: what is before the first closing one, not empty, with the default port
when nothing follows, or the number after a colon. Without brackets: when the text ends in a colon and digits, with something before, what is before
and this number; else the whole text, not empty, with the default port. A number over 65535 and everything else is refused. -/
theorem u5_split_host_port (t : String) (d : ℤ) (h : String) (p : ℤ) :
    split_host_port (α := α) t d = some (h, p) ↔ h ≠ "" ∧
      if t.toList.head? = some '[' then ']' ∉ h.toList ∧ ((t = "[" ++ h ++ "]" ∧ p = d) ∨
          ∃ port, t = "[" ++ h ++ "]:" ++ port ∧ port ≠ "" ∧ Rs.parseInt 0 (2 ^ 16 - 1) port = .ok p)
      else (∃ port, t = h ++ ":" ++ port ∧ u5_number port ∧ ':' ∉ port.toList ∧ Rs.parseInt 0 (2 ^ 16 - 1) port = .ok p) ∨
        (t = h ∧ p = d ∧ ∀ a port, t = a ++ ":" ++ port → a ≠ "" → ':' ∉ port.toList → ¬ u5_number port) := by
  have str : ∀ a b : String, a = b ↔ a.toList = b.toList := fun a b => String.toList_inj.symm
  unfold split_host_port
  cases hs : Rs.stripPrefix t (Rs.pChar '[') with
  | some rest =>
    have ht := (u5_strip_char _ _ _).1 hs
    rw [ite_eq_left (show t.toList.head? = some '[' by rw [ht]; rfl)]
    have form : ∀ u : String, t = "[" ++ h ++ "]" ++ u ↔ rest.toList = h.toList ++ ']' :: u.toList := by
      intro u
      rw [str, ht]
      simp only [String.toList_append]
      show '[' :: rest.toList = ['['] ++ h.toList ++ [']'] ++ u.toList ↔ _
      simp
    have rhs : (']' ∉ h.toList ∧ ((t = "[" ++ h ++ "]" ∧ p = d) ∨ ∃ port, t = "[" ++ h ++ "]:" ++ port ∧ port ≠ "" ∧ Rs.parseInt 0 (2 ^ 16 - 1) port = .ok p)) ↔
        ∃ tail, Rs.splitOnce rest (Rs.pChar ']') = some (h, tail) ∧ ((tail = "" ∧ p = d) ∨ ∃ port, tail.toList = ':' :: port.toList ∧ port ≠ "" ∧
          Rs.parseInt 0 (2 ^ 16 - 1) port = .ok p) := by
      constructor
      · rintro ⟨h1, ⟨h2, h3⟩ | ⟨port, h2, h3⟩⟩
        · exact ⟨"", (u5_split_once _ _ _ _).2 ⟨(form "").1 (by simpa using h2), h1⟩, .inl ⟨rfl, h3⟩⟩
        · refine ⟨":" ++ port, (u5_split_once _ _ _ _).2 ⟨(form (":" ++ port)).1 ?_, h1⟩, .inr ⟨port, by rw [String.toList_append]; rfl, h3⟩⟩
          rw [h2, str]; simp
      · rintro ⟨tail, h1, h2⟩
        obtain ⟨h1, h3⟩ := (u5_split_once _ _ _ _).1 h1
        have h1 := (form tail).2 h1
        refine ⟨h3, ?_⟩
        rcases h2 with ⟨rfl, h2⟩ | ⟨port, h2, h4⟩
        · exact .inl ⟨by simpa using h1, h2⟩
        · refine .inr ⟨port, ?_, h4⟩
          rw [h1, str]; simp [h2]
    rw [rhs]
    dsimp only
    cases hc : Rs.splitOnce rest (Rs.pChar ']') with
    | none =>
      constructor
      · intro k; cases k
      · rintro ⟨_, _, k, _⟩; cases k
    | some r =>
      obtain ⟨host, tail⟩ := r
      rw [Option.bind_eq_bind, Option.bind_some]
      dsimp only
      by_cases he : host = ""
      · rw [ite_eq_left ((u5_empty _).2 he)]
        constructor
        · intro k; cases k
        · rintro ⟨k, _, k', _⟩; cases k'; exact absurd he k
      rw [ite_eq_right (fun k => he ((u5_empty _).1 k))]
      cases hp : Rs.stripPrefix tail (Rs.pChar ':') with
      | some port =>
        have hp := (u5_strip_char _ _ _).1 hp
        dsimp only
        by_cases pe : port = ""
        · rw [ite_eq_left ((u5_empty _).2 pe)]
          constructor
          · intro k; cases k
          · rintro ⟨_, _, k, ⟨rfl, _⟩ | ⟨port', k1, k2, _⟩⟩
            · cases k; cases hp
            · cases k; rw [hp] at k1; exact absurd (((str _ _).2 (List.cons.inj k1).2).symm.trans pe) k2
        rw [ite_eq_right (fun k => pe ((u5_empty _).1 k))]
        cases hn : (Rs.parseInt 0 (2 ^ 16 - 1) port : Except Unit ℤ) with
        | error e =>
          constructor
          · intro k; cases k
          · rintro ⟨_, _, k, ⟨rfl, _⟩ | ⟨port', k1, _, k2⟩⟩
            · cases k; cases hp
            · cases k; rw [hp] at k1; rw [← (str _ _).2 (List.cons.inj k1).2, hn] at k2; cases k2
        | ok n =>
          constructor
          · intro k; cases k; exact ⟨he, tail, rfl, .inr ⟨port, hp, pe, hn⟩⟩
          · rintro ⟨_, _, k, ⟨rfl, _⟩ | ⟨port', k1, _, k2⟩⟩
            · cases k; cases hp
            · cases k; rw [hp] at k1; rw [← (str _ _).2 (List.cons.inj k1).2, hn] at k2; cases k2; rfl
      | none =>
        have hp := (u5_strip_char_none _ _).1 hp
        dsimp only
        by_cases te : tail = ""
        · rw [ite_eq_left ((u5_empty _).2 te)]
          constructor
          · intro k; cases k; exact ⟨he, tail, rfl, .inl ⟨te, rfl⟩⟩
          · rintro ⟨_, _, k, ⟨_, rfl⟩ | ⟨port', k1, _⟩⟩
            · cases k; rfl
            · cases k; rw [te] at k1; cases k1
        · rw [ite_eq_right (fun k => te ((u5_empty _).1 k))]
          constructor
          · intro k; cases k
          · rintro ⟨_, _, k, ⟨k1, _⟩ | ⟨port', k1, _⟩⟩
            · cases k; exact absurd k1 te
            · cases k; rw [k1] at hp; exact absurd rfl hp
  | none =>
    have ht := (u5_strip_char_none _ _).1 hs
    rw [ite_eq_right ht]
    have form : ∀ a port : String, (t = a ++ ":" ++ port ∧ ':' ∉ port.toList) ↔ Rs.rsplitOnce t (Rs.pChar ':') = some (a, port) := by
      intro a port
      rw [u5_rsplit_once, str]
      refine and_congr_left fun _ => ?_
      simp only [String.toList_append]
      show t.toList = a.toList ++ [':'] ++ port.toList ↔ _
      simp
    have tl : ((if t.isEmpty = true then none else some (t, d)) = some (h, p)) ↔ h ≠ "" ∧ t = h ∧ p = d := by
      by_cases te : t = ""
      · rw [ite_eq_left ((u5_empty _).2 te)]
        constructor
        · intro k; cases k
        · rintro ⟨k, k', _⟩; exact absurd (k'.symm.trans te) k
      · rw [ite_eq_right (fun k => te ((u5_empty _).1 k))]
        constructor
        · intro k; cases k; exact ⟨te, rfl, rfl⟩
        · rintro ⟨_, rfl, rfl⟩; rfl
    dsimp only
    cases hc : Rs.rsplitOnce t (Rs.pChar ':') with
    | none =>
      refine tl.trans (and_congr_right fun _ => ⟨fun k => .inr ⟨k.1, k.2, fun a port k1 _ k2 => ?_⟩, ?_⟩)
      · rw [(form a port).1 ⟨k1, k2⟩] at hc; cases hc
      · rintro (⟨port, k1, _, k2, _⟩ | ⟨k1, k2, _⟩)
        · rw [(form h port).1 ⟨k1, k2⟩] at hc; cases hc
        · exact ⟨k1, k2⟩
    | some r =>
      obtain ⟨host, port⟩ := r
      dsimp only
      by_cases g : ((¬ host.isEmpty = true) ∧ ¬ port.isEmpty = true) ∧ (Rs.bytes port).all (fun b => Rs.isDigit b) = true
      · rw [ite_eq_left g]
        rw [u5_empty, u5_empty] at g
        have num : u5_number port := ⟨g.1.2, g.2⟩
        have back := (form host port).2 hc
        have only : (h ≠ "" ∧ ((∃ port, t = h ++ ":" ++ port ∧ u5_number port ∧ ':' ∉ port.toList ∧ Rs.parseInt 0 (2 ^ 16 - 1) port = .ok p) ∨
            (t = h ∧ p = d ∧ ∀ a port, t = a ++ ":" ++ port → a ≠ "" → ':' ∉ port.toList → ¬ u5_number port))) ↔
            h = host ∧ Rs.parseInt 0 (2 ^ 16 - 1) port = .ok p := by
          constructor
          · rintro ⟨_, ⟨port', k1, _, k2, k3⟩ | ⟨_, _, k⟩⟩
            · rw [(form h port').1 ⟨k1, k2⟩] at hc; cases hc; exact ⟨rfl, k3⟩
            · exact absurd num (k host port back.1 g.1.1 back.2)
          · rintro ⟨rfl, k⟩; exact ⟨g.1.1, .inl ⟨port, back.1, num, back.2, k⟩⟩
        rw [only]
        cases hn : (Rs.parseInt 0 (2 ^ 16 - 1) port : Except Unit ℤ) with
        | error e =>
          constructor
          · intro k; cases k
          · rintro ⟨_, k⟩; cases k
        | ok n =>
          constructor
          · intro k; cases k; exact ⟨rfl, rfl⟩
          · rintro ⟨rfl, k⟩; cases k; rfl
      · rw [ite_eq_right g]
        refine tl.trans (and_congr_right fun hne => ⟨fun k => .inr ⟨k.1, k.2, fun a port' k1 k3 k2 k4 => ?_⟩, ?_⟩)
        · rw [(form a port').1 ⟨k1, k2⟩] at hc; cases hc
          exact g ⟨⟨fun k => k3 ((u5_empty _).1 k), fun k => k4.1 ((u5_empty _).1 k)⟩, k4.2⟩
        · rintro (⟨port', k1, k4, k2, _⟩ | ⟨k1, k2, _⟩)
          · rw [(form h port').1 ⟨k1, k2⟩] at hc; cases hc
            exact absurd ⟨⟨fun k => hne ((u5_empty _).1 k), fun k => k4.1 ((u5_empty _).1 k)⟩, k4.2⟩ g
          · exact ⟨k1, k2⟩

/-- Host and port put together are cut back in the same two, for every port and any host not empty that does not start with a bracket, even one with
colons, as an IPv6 address; in brackets, for any host without a closing bracket, with its port or without. -/
theorem u5_host_port_back (h : String) (p d : ℤ) (h0 : h ≠ "") (p0 : 0 ≤ p) (p1 : p ≤ 65535) :
    (h.toList.head? ≠ some '[' → split_host_port (α := α) (h ++ ":" ++ toString p) d = some (h, p)) ∧
    (h.toList.head? ≠ some '[' → ':' ∉ h.toList → split_host_port (α := α) h d = some (h, d)) ∧
    (']' ∉ h.toList → split_host_port (α := α) ("[" ++ h ++ "]:" ++ toString p) d = some (h, p) ∧
      split_host_port (α := α) ("[" ++ h ++ "]") d = some (h, d)) := by
  obtain ⟨q1, q2, q3, q4⟩ := u5_port p p0 (by omega)
  have hd : ∀ u : String, (h ++ u).toList.head? = h.toList.head? := by
    intro u
    rw [String.toList_append, List.head?_append]
    cases k : h.toList with
    | nil => exact absurd (String.toList_inj.1 (k.trans rfl)) h0
    | cons c l => rfl
  refine ⟨fun k => ?_, fun k k' => ?_, fun k => ⟨?_, ?_⟩⟩
  · rw [u5_split_host_port, ite_eq_right (by rw [String.append_assoc, hd]; exact k)]
    refine ⟨h0, .inl ⟨_, rfl, ⟨q2, q3⟩, fun k => ?_, q1⟩⟩
    exact absurd (q4 _ k) (by decide)
  · rw [u5_split_host_port, ite_eq_right k]
    refine ⟨h0, .inr ⟨rfl, rfl, fun a port e _ _ _ => k' ?_⟩⟩
    rw [e]; simp
  · rw [u5_split_host_port, ite_eq_left (by simp only [String.toList_append]; rfl)]
    exact ⟨h0, k, .inr ⟨_, rfl, q2, q1⟩⟩
  · rw [u5_split_host_port, ite_eq_left (by simp only [String.toList_append]; rfl)]
    exact ⟨h0, k, .inl ⟨rfl, rfl⟩⟩

end ProjModel.U5Http
