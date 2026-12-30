import ProjProofs.LemmasC
import ProjModel.Gen.datadir.s00
import ProjModel.Gen.datadir.s01
import ProjModel.Gen.datadir.s03

/-! # `datadir`: where a data file is looked for

These hold over any `Num`: no real number is involved. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.M6Datadir

open Gen.datadir

variable {α : Type} [Num α]

/-! ## The writable directory of the user -/

/-- `PROJ_USER_WRITABLE_DIRECTORY` wins over everything, as it is written, on every system. An empty value counts as none. -/
theorem m6_user_directory_env (os : Os) (env : String → Option String) (w : String → Bool) (dir : String)
    (h : env "PROJ_USER_WRITABLE_DIRECTORY" = some dir) (hd : dir.isEmpty = false) :
    user_directory_from (α := α) os env w = dir := by
  unfold user_directory_from
  simp [h, hd, Option.filter]

/-- Without that variable, on Linux: `XDG_DATA_HOME`, else `HOME/.local/share` when `HOME` can be written, else `/tmp`;
then `/proj`. `writable` is asked about `HOME` only. -/
theorem m6_user_directory_unix (env : String → Option String) (w : String → Bool)
    (h : env "PROJ_USER_WRITABLE_DIRECTORY" = none) :
    user_directory_from (α := α) .Unix env w =
      (match env "XDG_DATA_HOME" with
        | some x => x
        | none => match env "HOME" with
          | some home => if w home then home ++ "/.local/share" else "/tmp"
          | none => "/tmp") ++ "/proj" := by
  unfold user_directory_from
  simp only [h, Option.filter, LotC.id_run]
  cases env "XDG_DATA_HOME" with
  | some x => rfl
  | none =>
    cases env "HOME" with
    | none => rfl
    | some home => cases hw : w home <;> simp [hw, Option.filter]

/-- On Windows: `LOCALAPPDATA`, else `TEMP`, else `c:/users`; neither `HOME` nor `XDG_DATA_HOME` counts. -/
theorem m6_user_directory_windows (env : String → Option String) (w : String → Bool)
    (h : env "PROJ_USER_WRITABLE_DIRECTORY" = none) :
    user_directory_from (α := α) .Windows env w =
      ((env "LOCALAPPDATA").or (env "TEMP")).getD "c:/users" ++ "/proj" := by
  unfold user_directory_from
  simp only [h, Option.filter, LotC.id_run]
  rfl

/-! ## The search -/

theorem hit_some {ex : String → Bool} {c p : String} (h : (if ex c = true then some c else none) = some p) :
    ex p = true := by
  split at h
  · cases h; assumption
  · cases h

/-- What the search gives exists: every place is tried before it is answered. -/
theorem m6_find_exists (l : Lookup) (name p : String) (ex : String → Bool) (h : l.find (α := α) name ex = some p) :
    ex p = true := by
  unfold Lookup.find at h
  simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some] at h
  have first : ∀ (a : Array String) (g : String → String),
      a.findSome? (fun d => if ex (g d) = true then some (g d) else none) = some p → ex p = true := by
    intro a g h
    obtain ⟨d, _, h⟩ := Array.exists_of_findSome?_eq_some h
    exact hit_some h
  have bound : ∀ (o : Option String) (g : String → String),
      (o.bind fun d => if ex (g d) = true then some (g d) else none) = some p → ex p = true := by
    intro o g h
    obtain ⟨d, _, h⟩ := Option.bind_eq_some_iff.1 h
    exact hit_some h
  split at h
  · exact bound _ _ h
  split at h
  · exact hit_some h
  split at h
  · exact hit_some h
  split at h
  · exact first _ _ h
  split at h
  · next e => cases h; exact bound _ _ e
  split at h
  · exact first _ (fun dir => join (α := α) (strip_quotes (α := α) dir) name) h
  split at h
  · next e => cases h; exact bound _ (fun a => a ++ "/" ++ name) e
  split at h
  · next e => cases h; exact bound _ _ e
  split at h
  · cases h
  · exact hit_some h

/-- A path (`/x`, `./x`, `../x`, `c:/x`) is looked for where it says, and nowhere else. -/
theorem m6_find_path (l : Lookup) (name : String) (ex : String → Bool) (h0 : is_tilde_slash (α := α) name = false)
    (h : is_rel_or_absolute_filename (α := α) name = true) :
    l.find (α := α) name ex = if ex name then some name else none := by
  unfold Lookup.find
  simp only [h0, h]
  cases ex name <;> rfl

/-- `~/x` is looked for in the home directory only; without one it is not found. -/
theorem m6_find_home (l : Lookup) (name : String) (ex : String → Bool) (h : is_tilde_slash (α := α) name = true) :
    l.find (α := α) name ex = l.home.bind fun home =>
      if ex (join (α := α) home name) then some (join (α := α) home name) else none := by
  unfold Lookup.find
  simp only [h]
  cases l.home with
  | none => rfl
  | some home => cases hx : ex (join (α := α) home name) <;> simp [hx]

/-- With search paths set by the caller, a plain name is looked for there only, in their order: the environment, the
user directory and the current directory are not read. -/
theorem m6_find_search_paths (l : Lookup) (name : String) (ex : String → Bool) (h0 : is_tilde_slash (α := α) name = false)
    (h1 : is_rel_or_absolute_filename (α := α) name = false) (hf : l.finder = none) (hs : l.search_paths.isEmpty = false) :
    l.find (α := α) name ex = l.search_paths.findSome? fun dir =>
      if ex (join (α := α) dir name) then some (join (α := α) dir name) else none := by
  unfold Lookup.find
  simp [h0, h1, hf, hs]

/-- The file finder of the caller, when it answers, is the only one asked: a file it names and that is not there is
not looked for elsewhere. -/
theorem m6_find_finder (l : Lookup) (name path : String) (ex : String → Bool) (h0 : is_tilde_slash (α := α) name = false)
    (h1 : is_rel_or_absolute_filename (α := α) name = false) (f : Gen.network.FileFinder) (hf : l.finder = some f)
    (hp : f.f0 name = some path) : l.find (α := α) name ex = if ex path then some path else none := by
  unfold Lookup.find
  simp only [h0, h1, hf, Option.bind_some, hp]
  cases ex path <;> rfl

/-- `PROJ_DATA` closes the search: with no search path, a plain name is in the user directory or in one of its
directories, never beside the program nor in the current directory. -/
theorem m6_find_proj_data (l : Lookup) (name list : String) (ex : String → Bool) (h0 : is_tilde_slash (α := α) name = false)
    (h1 : is_rel_or_absolute_filename (α := α) name = false) (hf : l.finder = none) (hs : l.search_paths.isEmpty = true)
    (hu : l.user_dir = none) (hd : l.proj_data = some list) :
    l.find (α := α) name ex = (split_list (α := α) list).findSome? fun dir =>
      if ex (join (α := α) (strip_quotes (α := α) dir) name) then some (join (α := α) (strip_quotes (α := α) dir) name)
      else none := by
  unfold Lookup.find
  simp [h0, h1, hf, hs, hu, hd]

/-- A hermetic context with no directory of its own finds no plain name: not even in the current directory. -/
theorem m6_find_hermetic (ctx : Gen.network.GridContext α) (name : String) (ex : String → Bool)
    (h0 : is_tilde_slash (α := α) name = false) (h1 : is_rel_or_absolute_filename (α := α) name = false)
    (hh : ctx.hermetic = true) (hf : ctx.file_finder = none) (hs : ctx.search_paths = #[]) (hc : ctx.cache_dir = none) :
    (Lookup.of (α := α) ctx).find (α := α) name ex = none := by
  have e : Lookup.of (α := α) ctx = Lookup.hermetic' (α := α) ctx := by
    unfold Lookup.of; simp [Gen.network.GridContext.is_hermetic, hh]
  rw [e]
  unfold Lookup.find Lookup.hermetic'
  simp [h0, h1, Gen.network.GridContext.finder, hf, Gen.network.GridContext.added_search_paths, hs,
    Gen.network.GridContext.writable_directory, hc, hh]

/-- A hermetic context reads neither `HOME` nor `PROJ_DATA`, nor what is beside the program. -/
theorem m6_lookup_hermetic (ctx : Gen.network.GridContext α) (hh : ctx.hermetic = true) :
    (Lookup.of (α := α) ctx).home = none ∧ (Lookup.of (α := α) ctx).proj_data = none ∧
      (Lookup.of (α := α) ctx).relative_share = none ∧ (Lookup.of (α := α) ctx).compiled = none ∧
      (Lookup.of (α := α) ctx).user_dir = ctx.cache_dir := by
  have e : Lookup.of (α := α) ctx = Lookup.hermetic' (α := α) ctx := by
    unfold Lookup.of; simp [Gen.network.GridContext.is_hermetic, hh]
  rw [e]
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  unfold Lookup.hermetic' Gen.network.GridContext.writable_directory
  cases h : ctx.cache_dir <;> simp [h, hh]

/-! ## The list of the directories -/

/-- The directories listed are the search paths when there are some; else the user directory, then those of `PROJ_DATA`
without their quotes, or else the ones beside the program and of the build. -/
theorem m6_directories (l : Lookup) :
    l.directories (α := α) = if l.search_paths.isEmpty = false then l.search_paths else
      l.user_dir.toArray ++ match l.proj_data with
        | some list => (split_list (α := α) list).map fun dir => strip_quotes (α := α) dir
        | none => l.relative_share.toArray ++ l.compiled.toArray := by
  unfold Lookup.directories
  cases h : l.search_paths.isEmpty <;> cases l.proj_data <;> simp [h, Array.append_assoc]

/-! ## The small readers -/

/-- What ends a directory name: the end of the text or `/`. A `\` does not, on Linux. -/
theorem m6_is_dir_char (n : Option Int) : is_dir_char (α := α) n = true ↔ n = none ∨ n = some 47 := by
  unfold is_dir_char
  split <;> simp_all

theorem locate_none (f : Char → Bool) (a : List Char) (h : ∀ c ∈ a, f c = false) (k : ℕ) : Rs.locate (Rs.pFn f) a k = none := by
  induction a generalizing k with
  | nil => rfl
  | cons c a ih =>
    unfold Rs.locate
    simp only [Rs.pFn, h c (by simp)]
    exact ih (fun d hd => h d (by simp [hd])) _

theorem locate_at (f : Char → Bool) (a r : List Char) (c : Char) (h : ∀ c ∈ a, f c = false) (hc : f c = true) (k : ℕ) :
    Rs.locate (Rs.pFn f) (a ++ c :: r) k = some (k + a.length, 1) := by
  induction a generalizing k with
  | nil => unfold Rs.locate; simp [Rs.pFn, hc]
  | cons d a ih =>
    rw [List.cons_append]
    unfold Rs.locate
    simp only [Rs.pFn, h d (by simp)]
    rw [show (if false = true then some 1 else none : Option ℕ) = none from rfl]
    dsimp only
    rw [ih (fun d hd => h d (by simp [hd]))]
    simp; omega

theorem splitGo_join (c : Char) (ts : List (List Char)) (a : List Char) (ha : c ∉ a) (ht : ∀ t ∈ ts, c ∉ t) (n : ℕ)
    (hn : ts.length ≤ n) :
    Rs.splitGo (Rs.pChar c) n (a ++ (ts.map (c :: ·)).flatten) = String.ofList a :: ts.map String.ofList := by
  have f : ∀ a : List Char, c ∉ a → ∀ d ∈ a, (d == c) = false := by
    intro a ha d hd
    simp only [beq_eq_false_iff_ne]; rintro rfl; exact ha hd
  induction ts generalizing a n with
  | nil =>
    cases n with
    | zero => simp [Rs.splitGo]
    | succ n =>
      unfold Rs.splitGo
      simp only [List.map_nil, List.flatten_nil, List.append_nil]
      rw [show Rs.pChar c = Rs.pFn (· == c) from rfl, locate_none _ a (f a ha)]
  | cons t ts ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    unfold Rs.splitGo
    simp only [List.map_cons, List.flatten_cons, List.cons_append]
    rw [show Rs.pChar c = Rs.pFn (· == c) from rfl, locate_at _ a _ c (f a ha) (by simp)]
    dsimp only
    rw [Nat.zero_add, List.take_left, show a ++ c :: (t ++ (ts.map (c :: ·)).flatten) =
      (a ++ [c]) ++ (t ++ (ts.map (c :: ·)).flatten) by simp, List.drop_left' (by simp)]
    rw [show Rs.pFn (· == c) = Rs.pChar c from rfl, ih t (ht t (by simp)) (fun u hu => ht u (by simp [hu])) n (by simpa using hn)]

/-- `PROJ_DATA` is cut at each `:`: directories with no `:` in their name come back in their order, empty ones too. -/
theorem m6_split_list (d : String) (ds : List String) (hd : ':' ∉ d.toList) (hs : ∀ e ∈ ds, ':' ∉ e.toList) :
    split_list (α := α) (String.ofList (d.toList ++ (ds.map fun e => ':' :: e.toList).flatten)) = (d :: ds).toArray := by
  unfold split_list Rs.split
  rw [show LIST_SEPARATOR (α := α) = ':' from rfl]
  have := splitGo_join ':' (ds.map String.toList) d.toList hd (by simpa using hs)
    (d.toList ++ (ds.map fun e => ':' :: e.toList).flatten).length (by
      have : ∀ l : List String, l.length ≤ ((l.map fun e => ':' :: e.toList).flatten).length := by
        intro l; induction l with
        | nil => simp
        | cons a l ih => simp at ih ⊢; omega
      have := this ds
      simp only [List.length_map, List.length_append]; omega)
  simp only [List.map_map] at this
  simp only [String.toList_ofList, String.length_ofList]
  rw [show (List.map ((fun x => ':' :: x) ∘ String.toList) ds) = List.map (fun e : String => ':' :: e.toList) ds from rfl] at this
  rw [this]
  simp [Function.comp_def]

/-- Quotes around a directory are taken off, both at once; what they hold is kept as it is, spaces and quotes included. -/
theorem m6_strip_quotes (d : String) : strip_quotes (α := α) ("\"" ++ d ++ "\"") = d := by
  have h1 : Rs.stripPrefix ("\"" ++ d ++ "\"") (Rs.pChar '"') = some (d ++ "\"") := by
    unfold Rs.stripPrefix
    have : ("\"" ++ d ++ "\"").toList = '"' :: (d ++ "\"").toList := by simp
    rw [this]; simp [Rs.pChar, Rs.pFn]
  have h2 : Rs.stripSuffix (d ++ "\"") (Rs.pChar '"') = some d := by
    unfold Rs.stripSuffix
    have e : (List.range ((d ++ "\"").length + 1)).find? (fun k => Rs.pChar '"' ((d ++ "\"").toList.drop k) == some ((d ++ "\"").length - k))
        = some d.length := by
      rw [List.find?_range_eq_some]
      have hl : (d ++ "\"").length = d.length + 1 := by rw [String.length_append]; rfl
      refine ⟨?_, by simp, ?_⟩
      · rw [hl, String.toList_append, ← String.length_toList, List.drop_left]; simp [Rs.pChar, Rs.pFn]
      · intro j hj
        rw [hl]
        cases hx : (d ++ "\"").toList.drop j with
        | nil => simp [Rs.pChar, Rs.pFn]
        | cons c t =>
          simp only [Rs.pChar, Rs.pFn]
          split <;> simp; omega
    rw [e, String.toList_append]; simp [← String.length_toList]
  have h3 : (2 : Int) ≤ Rs.slen ("\"" ++ d ++ "\"") := by
    unfold Rs.slen; simp [String.utf8ByteSize_append]
    have : ("\"" : String).utf8ByteSize = 1 := by decide
    omega
  unfold strip_quotes
  simp only [h1, Option.bind_some, h2, ge_iff_le, h3, ite_true]

/-- A directory that does not start with a quote is kept. -/
theorem m6_strip_quotes_plain (d : String) (h : d.toList.head? ≠ some '"') : strip_quotes (α := α) d = d := by
  have h1 : Rs.stripPrefix d (Rs.pChar '"') = none := by
    unfold Rs.stripPrefix Rs.pChar
    cases hd : d.toList with
    | nil => rfl
    | cons c t => simp [hd] at h; simp [Rs.pFn, h]
  unfold strip_quotes
  simp only [h1, Option.bind_none]

end ProjModel.M6Datadir
