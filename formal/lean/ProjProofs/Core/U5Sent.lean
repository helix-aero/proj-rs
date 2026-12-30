import ProjProofs.Core.TextStrtod
import ProjProofs.Core.U5Chunked
import ProjProofs.Core.U5Http

/-! # `network_http`: what is sent in chunks is read back -/

set_option linter.unusedSectionVars false

namespace ProjModel.U5Sent

open LotC Gen.network_http U5Chunked TextE2N

variable {α : Type} [Num α]

private theorem u5_digit16 (d : ℕ) (h : d < 16) : Rs.toDigit (Nat.digitChar d) 16 = some (d : ℤ) ∧ Rs.isWs (Nat.digitChar d) = false ∧
    33 ≤ (Nat.digitChar d).toNat ∧ (Nat.digitChar d).toNat < 128 ∧ Nat.digitChar d ≠ ';' ∧ Nat.digitChar d ≠ '+' ∧ Nat.digitChar d ≠ '-' := by
  interval_cases d <;> decide

private theorem u5_hex (n : ℕ) : Nat.toDigits 16 n ≠ [] ∧ (∀ c ∈ Nat.toDigits 16 n, ∃ d < 16, c = Nat.digitChar d) ∧
    (Nat.toDigits 16 n).foldlM (fun (n : ℤ) c => (Rs.toDigit c 16).map fun d => n * 16 + d) 0 = some (n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 16
    · rw [Nat.toDigits_of_lt_base h]
      refine ⟨by simp, by intro c hc; exact ⟨n, h, by simpa using hc⟩, ?_⟩
      simp [(u5_digit16 n h).1]
    · obtain ⟨_, h2, h3⟩ := ih (n / 16) (by omega)
      rw [Nat.toDigits_of_base_le (by omega) (by omega)]
      refine ⟨by simp, ?_, ?_⟩
      · intro c hc
        rcases List.mem_append.1 hc with hc | hc
        · exact h2 c hc
        · exact ⟨n % 16, by omega, by simpa using hc⟩
      · rw [List.foldlM_append, h3]
        simp [(u5_digit16 (n % 16) (by omega)).1]
        omega

/-- The bytes of a size, written in base 16. -/
def u5_line (n : ℕ) : Array ℤ := bytes (Nat.toDigits 16 n)

private theorem u5_trim (l : List Char) (h : ∀ c ∈ l, Rs.isWs c = false) : Rs.trim (String.ofList l) = String.ofList l := by
  have d : ∀ l : List Char, (∀ c ∈ l, Rs.isWs c = false) → Rs.dropWs l = l := by
    intro l h
    cases l with
    | nil => rfl
    | cons c l => unfold Rs.dropWs; rw [List.dropWhile_cons_of_neg (by rw [h c (by simp)]; simp)]
  unfold Rs.trim Rs.trimStart Rs.trimEnd
  rw [String.toList_ofList, String.toList_ofList, d l h, d _ (by intro c hc; exact h c (List.mem_reverse.1 hc)), List.reverse_reverse]

/-- A size written in base 16 is read as itself, and holds no end of line. -/
theorem u5_size_line (n : ℕ) (h : n < 2 ^ 64) : u5_size (u5_line n) = some (n : ℤ) ∧ u5_first u5_crlf (u5_line n) := by
  obtain ⟨h1, h2, h3⟩ := u5_hex n
  have all : ∀ c ∈ Nat.toDigits 16 n, Rs.isWs c = false ∧ 33 ≤ c.toNat ∧ c.toNat < 128 ∧ c ≠ ';' ∧ c ≠ '+' ∧ c ≠ '-' := by
    intro c hc; obtain ⟨d, hd, rfl⟩ := h2 c hc; exact (u5_digit16 d hd).2
  constructor
  · have s1 : Rs.getO (Rs.split (String.ofList (Nat.toDigits 16 n)) (Rs.pChar ';')) 0 = some (String.ofList (Nat.toDigits 16 n)) := by
      have k : ';' ∉ (String.ofList (Nat.toDigits 16 n)).toList := by
        rw [String.toList_ofList]; intro hc; exact (all _ hc).2.2.2.1 rfl
      have no := (U5Http.u5_split_once_none _ _).2 k
      unfold Rs.splitOnce at no
      rw [Option.map_eq_none_iff] at no
      unfold Rs.split Rs.getO
      cases (String.ofList (Nat.toDigits 16 n)).length with
      | zero => simp [Rs.splitGo]
      | succ m => unfold Rs.splitGo; rw [no]; simp
    unfold u5_size u5_line
    rw [fromUtf8_ascii _ (fun c hc => (all c hc).2.2.1)]
    show (Rs.getO _ 0).bind _ = _
    rw [s1, Option.bind_some, u5_trim _ (fun c hc => (all c hc).1)]
    have plus : ¬ Rs.startsWith (String.ofList (Nat.toDigits 16 n)) (Rs.pChar '+') = true := by
      unfold Rs.startsWith
      rw [String.toList_ofList]
      cases e : Nat.toDigits 16 n with
      | nil => exact absurd e h1
      | cons c l =>
        have := (all c (by rw [e]; simp)).2.2.2.2.1
        simp [Rs.pChar, Rs.pFn, this]
    rw [ite_eq_right plus]
    unfold Rs.parseRadix
    dsimp only
    rw [String.toList_ofList]
    cases e : Nat.toDigits 16 n with
    | nil => exact absurd e h1
    | cons c l =>
      rw [e] at h3 all
      obtain ⟨d, hd, k⟩ := h2 c (by rw [e]; simp)
      have go : ∀ v : Option ℤ, v = some (n : ℤ) → (match v with
          | some n => if (0 : ℤ) ≤ n ∧ n ≤ 2 ^ 64 - 1 then (Except.ok n : Except Unit ℤ) else .error ()
          | none => .error ()).toOption = some (n : ℤ) := by
        rintro _ rfl
        dsimp only
        rw [ite_eq_left (by omega)]; rfl
      refine go _ (Eq.trans ?_ h3)
      rw [k]
      interval_cases d <;> rfl
  · intro j hj
    by_contra g
    have hs : u5_crlf.size = 2 := rfl
    have hk : ∀ b ∈ u5_line n, (33 : ℤ) ≤ b := by
      intro b hb
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (List.mem_toArray.1 hb)
      have := (all c hc).2.1
      unfold byte; omega
    have g : j < (u5_line n).size := by omega
    have e : ((u5_line n ++ u5_crlf).extract j (j + u5_crlf.size))[0]? = u5_crlf[0]? := by rw [hj]
    rw [Array.getElem?_extract, ite_eq_left (by rw [Array.size_append]; omega), Nat.add_zero, Array.getElem?_append_left g, Array.getElem?_eq_getElem g] at e
    have := hk _ (Array.getElem_mem g)
    rw [Option.some.inj e] at this
    exact absurd this (by decide)

/-- Pieces as a server sends them: the size of each in base 16, an end of line, the piece, an end of line; then `0` and what comes after. -/
def u5_sent (rest : Array ℤ) : List (Array ℤ) → Array ℤ
  | [] => u5_line 0 ++ u5_crlf ++ rest
  | d :: l => u5_line d.size ++ u5_crlf ++ (d ++ u5_crlf ++ u5_sent rest l)

/-- Pieces that are not empty, sent in chunks, are read back put end to end, whatever follows the last chunk. -/
theorem u5_sent_back (rest : Array ℤ) (l : List (Array ℤ)) (h : ∀ d ∈ l, 0 < d.size) (hb : (u5_sent rest l).size < 5000000) :
    decode_chunks (α := α) (u5_sent rest l) = some (l.foldr (· ++ ·) #[]) := by
  refine (u5_decode_chunks _ _ hb).2 ?_
  induction l with
  | nil => exact .last _ _ (u5_size_line 0 (by omega)).2 (u5_size_line 0 (by omega)).1
  | cons d l ih =>
    have sz : d.size + (u5_sent rest l).size ≤ (u5_sent rest (d :: l)).size := by
      rw [show u5_sent rest (d :: l) = u5_line d.size ++ u5_crlf ++ (d ++ u5_crlf ++ u5_sent rest l) from rfl]
      simp only [Array.size_append]; omega
    have k := u5_size_line d.size (by omega)
    exact .more _ _ _ _ k.2 k.1 (h d (by simp)) (ih (fun e he => h e (by simp [he])) (by omega))

/-- Pieces as `u5_sent` sends them, cut before the last chunk. -/
def u5_cut (l : List (Array ℤ)) : Array ℤ := l.foldr (fun d b => u5_line d.size ++ u5_crlf ++ (d ++ u5_crlf ++ b)) #[]

/-- A body cut before its last chunk is refused, whatever was sent before: it is not taken as whole. -/
theorem u5_cut_seen (l : List (Array ℤ)) (h : ∀ d ∈ l, 0 < d.size) (hb : (u5_cut l).size < 5000000) :
    decode_chunks (α := α) (u5_cut l) = none := by
  have no : ∀ out, ¬ u5_chunks (u5_cut l) out := by
    induction l with
    | nil => exact u5_chunks_empty
    | cons d l ih =>
      intro out k
      have sz : d.size + (u5_cut l).size ≤ (u5_cut (d :: l)).size := by
        rw [show u5_cut (d :: l) = u5_line d.size ++ u5_crlf ++ (d ++ u5_crlf ++ u5_cut l) from rfl]
        simp only [Array.size_append]; omega
      have q := u5_size_line d.size (by omega)
      obtain ⟨o', t, _⟩ := (u5_chunks_more _ _ _ _ q.2 q.1 (h d (by simp))).1 k
      exact ih (fun e he => h e (by simp [he])) (by omega) o' t
  cases e : decode_chunks (α := α) (u5_cut l) with
  | none => rfl
  | some out => exact absurd ((u5_decode_chunks _ _ hb).1 e) (no out)

end ProjModel.U5Sent
