import ProjProofs.LemmasC
import ProjModel.Gen.network.s00
import ProjModel.Gen.network.s01
import ProjModel.Gen.network.s02

/-! # `network`: names of files, URLs and settings

These hold over any `Num`: no real number is involved. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.M6NetNames

open Gen.network

variable {α : Type} [Num α]

/-! ## Pieces of a text -/

theorem locate_first (f : Char → Bool) (a : List Char) (k : ℕ) :
    (Rs.locate (Rs.pFn f) a k = none ∧ ∀ c ∈ a, f c = false) ∨
      ∃ l c r, a = l ++ c :: r ∧ (∀ c ∈ l, f c = false) ∧ f c = true ∧ Rs.locate (Rs.pFn f) a k = some (k + l.length, 1) := by
  induction a generalizing k with
  | nil => exact .inl ⟨rfl, by simp⟩
  | cons c a ih =>
    cases hc : f c with
    | true => exact .inr ⟨[], c, a, rfl, by simp, hc, by unfold Rs.locate; simp [Rs.pFn, hc]⟩
    | false =>
      have e : Rs.locate (Rs.pFn f) (c :: a) k = Rs.locate (Rs.pFn f) a (k + 1) := by
        conv_lhs => unfold Rs.locate
        simp [Rs.pFn, hc]
      rw [e]
      rcases ih (k + 1) with ⟨h, h'⟩ | ⟨l, d, r, rfl, hl, hd, h⟩
      · exact .inl ⟨h, by simpa [hc] using h'⟩
      · exact .inr ⟨c :: l, d, r, rfl, by simpa [hc] using hl, hd, by rw [h]; simp; omega⟩

/-- No piece of a cut text holds a character it is cut at, and its characters are those of the text. -/
theorem splitGo_pieces (f : Char → Bool) (n : ℕ) (a : List Char) (hn : a.length ≤ n) :
    ∀ p ∈ Rs.splitGo (Rs.pFn f) n a, ∀ c ∈ p.toList, f c = false ∧ c ∈ a := by
  induction n generalizing a with
  | zero =>
    have : a = [] := List.length_eq_zero_iff.1 (by omega)
    subst this
    simp [Rs.splitGo]
  | succ n ih =>
    unfold Rs.splitGo
    rcases locate_first f a 0 with ⟨h, h'⟩ | ⟨l, d, r, rfl, hl, hd, h⟩
    · rw [h]
      intro p hp c hc
      simp only [List.mem_singleton] at hp
      subst hp
      rw [String.toList_ofList] at hc
      exact ⟨h' c hc, hc⟩
    · rw [h]
      intro p hp c hc
      simp only [Nat.zero_add, List.take_left, List.mem_cons] at hp
      rcases hp with rfl | hp
      · rw [String.toList_ofList] at hc
        exact ⟨hl c hc, by simp [hc]⟩
      · rw [show l ++ d :: r = (l ++ [d]) ++ r by simp, List.drop_left' (by simp)] at hp
        obtain ⟨h1, h2⟩ := ih r (by simp at hn; omega) p hp c hc
        exact ⟨h1, by simp [h2]⟩

theorem split_pieces (f : Char → Bool) (s p : String) (h : p ∈ Rs.split s (Rs.pFn f)) :
    ∀ c ∈ p.toList, f c = false ∧ c ∈ s.toList := by
  refine splitGo_pieces f s.length s.toList (le_of_eq String.length_toList) p ?_
  unfold Rs.split at h
  exact List.mem_toArray.1 h

theorem contains_iff (f : Char → Bool) (s : String) : Rs.contains s (Rs.pFn f) = true ↔ ∃ c ∈ s.toList, f c = true := by
  unfold Rs.contains
  rcases locate_first f s.toList 0 with ⟨h, h'⟩ | ⟨l, d, r, e, hl, hd, h⟩
  · rw [h]; simp; exact h'
  · rw [h, e]; simp only [Option.isSome_some, true_iff]; exact ⟨d, by simp, hd⟩

theorem contains_char (c : Char) (s : String) : Rs.contains s (Rs.pChar c) = true ↔ c ∈ s.toList := by
  rw [show Rs.pChar c = Rs.pFn (· == c) from rfl, contains_iff]; simp

/-! ## The name of the copy on disk -/

/-- The name of the copy on disk of a remote file is the name of one file: never empty, `.` or `..`, with no `/`, no
`\` and no zero in it, so that no address can write outside of the directory of the copies. -/
theorem m6_cache_file_name_safe (url file : String) (h : cache_file_name (α := α) url = some file) :
    file ≠ "" ∧ file ≠ "." ∧ file ≠ ".." ∧ '/' ∉ file.toList ∧ '\\' ∉ file.toList ∧ '?' ∉ file.toList ∧
      '\x00' ∉ file.toList := by
  unfold cache_file_name at h
  simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.bind_none] at h
  split at h
  · cases h
  next h0 =>
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · cases h
  next h1 =>
  cases h
  have hm : file ∈ Rs.split url (Rs.pFn #['/', '\\', '?'].contains) := by
    unfold Rs.getO at hp
    have := Array.mem_reverse.1 (Array.mem_of_getElem? hp)
    exact this
  have hc := split_pieces _ _ _ hm
  have no : ∀ c ∈ file.toList, c ≠ '/' ∧ c ≠ '\\' ∧ c ≠ '?' := by
    intro c hc'
    have := (hc c hc').1
    simpa using this
  refine ⟨fun e => h1 (.inl (.inl (by simp [e]))), fun e => h1 (.inl (.inr e)), fun e => h1 (.inr e),
    fun e => (no _ e).1 rfl, fun e => (no _ e).2.1 rfl, fun e => (no _ e).2.2 rfl, ?_⟩
  intro e
  exact h0 (.inl (.inr ((contains_char _ _).2 (hc _ e).2)))

/-- An address with a `..` between two separators has no copy on disk. -/
theorem m6_cache_file_name_dots (url : String) (h : ".." ∈ Rs.split url (Rs.pAny #['/', '\\'])) :
    cache_file_name (α := α) url = none := by
  unfold cache_file_name
  have : (Rs.split url (Rs.pAny #['/', '\\'])).any (fun part => decide (part = "..")) = true := by
    rw [Array.any_eq_true']; exact ⟨_, h, by simp⟩
  simp [this]

/-! ## Joining an address and a file -/

/-- An address and a file are joined with one `/`; nothing is joined when one of the two is empty, or when the file
has a zero in it. -/
theorem m6_join_endpoint (endpoint file : String) :
    join_endpoint (α := α) endpoint file =
      if endpoint = "" ∨ file = "" ∨ '\x00' ∈ file.toList then none
      else some (endpoint ++ (if Rs.endsWith endpoint (Rs.pChar '/') = true then "" else "/") ++ file) := by
  unfold join_endpoint
  simp only [LotC.id_run, LotC.id_pure, contains_char, String.isEmpty_iff, or_assoc]
  split
  · rfl
  · split <;> simp

/-! ## What a name is -/

/-- A plain name is a non-empty one with no `/` and no `\`. -/
theorem m6_plain_name (name : String) (h : plain_name (α := α) name = true) :
    name ≠ "" ∧ '/' ∉ name.toList ∧ '\\' ∉ name.toList := by
  unfold plain_name at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', String.isEmpty_eq_false_iff] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, -⟩ := h
  refine ⟨h1, fun e => ?_, fun e => ?_⟩
  · rw [(contains_char _ _).2 e] at h2; cases h2
  · rw [(contains_char _ _).2 e] at h3; cases h3

/-- A short name is a plain one without `.tif`. -/
theorem m6_bare_short_name (name : String) :
    bare_short_name (α := α) name = true ↔ plain_name (α := α) name = true ∧ Rs.contains name (Rs.pStr ".tif") = false := by
  unfold bare_short_name; simp

/-- No name is renamed that holds a separator or an address: the database is asked for plain names only. -/
theorem m6_rename_plain (name old new : String) (h : old_grid_filename (α := α) name = some old ∨ proj_grid_filename (α := α) name = some new) :
    plain_name (α := α) name = true := by
  rcases h with h | h
  · by_contra c
    unfold old_grid_filename at h
    simp [c] at h
  · by_contra c
    unfold proj_grid_filename at h
    simp [bare_short_name, c] at h

/-! ## Words for yes -/

/-- A setting is on for `on`, `yes` and `true`, in any case; any other word, `1` included, is off. -/
theorem m6_truthy (value : String) :
    truthy (α := α) value = true ↔ Rs.lower value = "on" ∨ Rs.lower value = "yes" ∨ Rs.lower value = "true" := by
  unfold truthy Rs.eqIgnoreCase
  rw [show Rs.lower "on" = "on" by decide, show Rs.lower "yes" = "yes" by decide, show Rs.lower "true" = "true" by decide]
  simp [or_assoc]

/-- `PROJ_ONLY_BEST_DEFAULT` decides only when it is set and not empty. -/
theorem m6_only_best_from_env (value : Option String) :
    only_best_from_env (α := α) value = none ↔ value = none ∨ value = some "" := by
  unfold only_best_from_env
  cases value with
  | none => simp
  | some v => simp [Option.filter]

/-! ## The size of a remote file -/

theorem parseInt_range (lo hi : Int) (s : String) (n : Int) (h : (Rs.parseInt lo hi s).toOption = some n) : lo ≤ n ∧ n ≤ hi := by
  unfold Rs.parseInt at h
  dsimp only at h
  split at h
  · split at h
    · next hb => cases h; exact hb
    · cases h
  · cases h

theorem rsplitOnce_mem (s : String) (c : Char) (r : String × String) (h : Rs.rsplitOnce s (Rs.pChar c) = some r) : c ∈ s.toList := by
  unfold Rs.rsplitOnce at h
  obtain ⟨⟨k, m⟩, h, -⟩ := Option.map_eq_some_iff.1 h
  unfold Rs.locateLast at h
  obtain ⟨j, -, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨m, h, -⟩ := Option.map_eq_some_iff.1 h
  cases e : s.toList.drop j with
  | nil => rw [e] at h; cases h
  | cons d t =>
    rw [e] at h
    simp only [Rs.pChar, Rs.pFn] at h
    split at h
    · next hd =>
      have : d ∈ s.toList := List.mem_of_mem_drop (by rw [e]; simp)
      rwa [show d = c by simpa using hd] at this
    · cases h

/-- The size read from `Content-Range` fits 64 bits, and there is none without a `/`. -/
theorem m6_content_range_total (value : String) (n : Int) (h : content_range_total (α := α) value = some n) :
    0 ≤ n ∧ n ≤ 2 ^ 64 - 1 ∧ '/' ∈ value.toList := by
  unfold content_range_total at h
  simp only [Option.bind_eq_bind] at h
  obtain ⟨⟨a, b⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨(parseInt_range _ _ _ _ h).1, (parseInt_range _ _ _ _ h).2, rsplitOnce_mem _ _ _ h1⟩

/-! ## The address of a grid -/

/-- A path is never looked for on the network, and an address is used as it is. -/
theorem m6_remote_url_in (ctx : GridContext α) (name : String) :
    (is_explicit_path (α := α) name = true → remote_url_in (α := α) ctx name = none) ∧
      (is_explicit_path (α := α) name = false → is_http (α := α) name = true → remote_url_in (α := α) ctx name = some name) := by
  unfold remote_url_in
  exact ⟨fun h => by simp [h], fun h h' => by simp [h, h']⟩

theorem m6_build_url (ctx : GridContext α) (name : String) (h : is_http (α := α) name = true ∨ is_explicit_path (α := α) name = true) :
    build_url (α := α) ctx name = name := by
  unfold build_url; simp [h]

/-- A plain name goes after the address of the server, one `/` between. -/
theorem m6_build_url_plain (ctx : GridContext α) (name : String) (h : plain_name (α := α) name = true)
    (h0 : '\x00' ∉ name.toList) (he : ctx.endpoint ≠ "") :
    build_url (α := α) ctx name = ctx.endpoint ++ (if Rs.endsWith ctx.endpoint (Rs.pChar '/') = true then "" else "/") ++ name := by
  have h' := h
  unfold plain_name at h'
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h'
  unfold build_url
  rw [m6_join_endpoint]
  simp [h'.1.2, h'.2, he, (m6_plain_name name h).1, h0]

end ProjModel.M6NetNames
