import ProjProofs.LemmasC
import ProjModel.Gen.datadir.s00
import ProjModel.Gen.datadir.s01
import ProjModel.Gen.datadir.s03
import ProjModel.Gen.grid_file.s02
import ProjModel.Gen.info.s01
import ProjModel.Gen.log_channel
import ProjModel.Gen.network.s02
import ProjModel.Gen.root

/-! # The search path of the data files, the directories made, the messages -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace ProjModel.T5Paths

open ProjModel LotC

variable {α : Type} [Num α]

/-! ## Directories -/

private theorem t5_trim_go (p : Rs.Pattern) : ∀ (n : ℕ) (s : String), (Rs.trimEndMatches.go p n s).length ≤ s.length := by
  intro n
  induction n with
  | zero => intro s; simp [Rs.trimEndMatches.go]
  | succ n ih =>
    intro s
    rw [Rs.trimEndMatches.go]
    split
    · split
      · have := ih (by assumption); omega
      · exact le_rfl
    · exact le_rfl

private theorem t5_trim (p : Rs.Pattern) (s : String) : (Rs.trimEndMatches s p).length ≤ s.length := t5_trim_go p _ s

private theorem t5_split_front (s a b : String) (h : Rs.rsplitOnce s (Rs.pChar '/') = some (a, b)) : a.length < s.length := by
  unfold Rs.rsplitOnce at h
  obtain ⟨⟨k, n⟩, hk, e⟩ := Option.map_eq_some_iff.1 h
  unfold Rs.locateLast at hk
  obtain ⟨j, hj, e'⟩ := List.exists_of_findSome?_eq_some hk
  obtain ⟨m, hm, e''⟩ := Option.map_eq_some_iff.1 e'
  cases e''
  have : k < s.toList.length := by
    by_contra c
    rw [List.drop_eq_nil_of_le (by omega)] at hm
    simp [Rs.pChar, Rs.pFn] at hm
  cases e
  rw [String.length_ofList, List.length_take]
  rw [String.length_toList] at this ⊢
  omega

private def t5_size (s : String) : ℕ := if s = "/" then 0 else s.length + 1

private theorem t5_root : Rs.parent "/" = none := by decide +kernel

private theorem t5_parent (s p : String) (h : Rs.parent s = some p) (hp : p ≠ "") : t5_size p < t5_size s := by
  have hs : s ≠ "/" := by rintro rfl; rw [t5_root] at h; cases h
  unfold Rs.parent at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h; exact absurd rfl hp
    · rename_i a b e
      have h := Option.some.inj h
      have l1 := t5_split_front _ _ _ e
      have l2 := t5_trim (Rs.pChar '/') s
      have l3 := t5_trim (Rs.pChar '/') a
      unfold t5_size
      rw [ite_eq_right (c := s = "/") hs]
      split
      · omega
      · rename_i q
        split at h
        · exact absurd h.symm q
        · rw [← h]; omega

open Gen.network Gen.file_api in
private theorem t5_once (r r' : FileApi α → String → Except Gen.outside.IoError Unit) (api : FileApi α) (path : String)
    (h : ∀ p, Rs.parent path = some p → p ≠ "" → r api p = r' api p) :
    make_directories.once r api path = make_directories.once r' api path := by
  unfold make_directories.once
  split
  · rfl
  · cases hq : Rs.parent path with
    | none => rfl
    | some p =>
      dsimp only
      by_cases e : p.isEmpty = true
      · simp only [e]; rfl
      · rw [h p hq (by simpa [String.isEmpty_iff] using e)]

open Gen.network Gen.file_api in
private theorem t5_deep (api : FileApi α) : ∀ (n m : ℕ) (path : String), t5_size path < n → t5_size path < m →
    make_directories.deep n api path = make_directories.deep m api path := by
  intro n
  induction n with
  | zero => intro m path h; omega
  | succ n ih =>
    intro m path h1 h2
    cases m with
    | zero => omega
    | succ m =>
      change make_directories.once _ api path = make_directories.once _ api path
      refine t5_once _ _ api path fun p hp ne => ?_
      have := t5_parent path p hp ne
      exact ih m p (by omega) (by omega)

open Gen.network Gen.file_api in
/-- Making a directory with the functions of the application, for every path under 999998 characters: nothing is done when it is there; else the
directory above is made first, when the path has one, and it is made itself only if that went well. -/
theorem t5_make_directories (api : FileApi α) (path : String) (short : path.length < 999998) :
    make_directories api path =
      if api.exists' path = true then .ok () else
        match Rs.parent path with
        | none => api.mkdir path
        | some above => if above = "" then api.mkdir path else make_directories api above >>= fun _ => api.mkdir path := by
  have size : ∀ s : String, t5_size s ≤ s.length + 1 := by intro s; unfold t5_size; split <;> omega
  change make_directories.once (make_directories.deep Rs.loopFuel) api path = _
  have e : Rs.loopFuel = 999999 + 1 := rfl
  have a : make_directories.once (make_directories.deep Rs.loopFuel) api path = make_directories.once make_directories api path := by
    refine t5_once _ _ api path fun p hp ne => ?_
    unfold make_directories
    have l := t5_parent path p hp ne
    have s := size path
    rw [t5_deep api Rs.loopFuel (Rs.loopFuel + 1) p (by omega) (by omega)]
    rfl
  rw [a]
  unfold make_directories.once
  by_cases h : api.exists' path = true
  · rw [ite_eq_left h, ite_eq_left h]; rfl
  · rw [ite_eq_right h, ite_eq_right h]
    cases Rs.parent path with
    | none => rfl
    | some p =>
      dsimp only
      by_cases e : p = ""
      · subst e; rfl
      · have : ¬ (p.isEmpty = true) := by simpa [String.isEmpty_iff] using e
        rw [ite_eq_right e, ite_eq_left this]

open Gen.network Gen.file_api in
/-- When making a directory goes well: exactly when it is there, or when it can be made and the one above, if the path has one, could be made
too. -/
theorem t5_make_directories_ok (api : FileApi α) (path : String) (short : path.length < 999998) :
    make_directories api path = .ok () ↔ api.exists' path = true ∨
      (api.mkdir path = .ok () ∧ ∀ above, Rs.parent path = some above → above ≠ "" → make_directories api above = .ok ()) := by
  rw [t5_make_directories api path short]
  by_cases h : api.exists' path = true
  · simp [h]
  · rw [ite_eq_right h]
    cases hp : Rs.parent path with
    | none => simp [h]
    | some p =>
      by_cases e : p = ""
      · subst e; simp [h]
      · dsimp only
        rw [ite_eq_right e]
        constructor
        · intro k
          obtain ⟨u, h1, h2⟩ := bind_eq_ok k
          exact Or.inr ⟨h2, fun a ha _ => by cases ha; exact h1⟩
        · rintro (k | ⟨h2, h1⟩)
          · exact absurd k h
          · rw [h1 p rfl e]; exact h2

open Gen.network in
/-- Making a directory, a file to write, removing and renaming ask the functions of the application when there are some, with these very paths,
and the disk only when there are none. A file to write starts empty on the disk, and with what the application gives otherwise. -/
theorem t5_file_functions (ctx : GridContext α) (path to' : String) :
    (∀ h, ctx.file_api = some h →
      create_directory_all ctx path = make_directories h.f0 path ∧
      create_for_write ctx path = (h.f0.open' path .Create).map (fun f => { bytes := f.bytes, open' := true }) ∧
      remove_file ctx path = h.f0.unlink path ∧
      rename_file ctx path to' = h.f0.rename path to') ∧
    (ctx.file_api = none →
      create_directory_all ctx path = Gen.outside.create_dir_all (α := α) path ∧
      create_for_write ctx path = (Gen.outside.if_writable (α := α) path).map (fun _ => { bytes := #[], open' := true }) ∧
      remove_file ctx path = Gen.outside.remove_file (α := α) path ∧
      rename_file ctx path to' = Gen.outside.rename (α := α) path to') := by
  constructor
  · intro h e
    have a : ctx.file_api' = some h.f0 := by unfold GridContext.file_api'; rw [e]; rfl
    unfold create_directory_all create_for_write remove_file rename_file
    rw [a]
    refine ⟨rfl, ?_, rfl, rfl⟩
    dsimp only
    cases h.f0.open' path .Create <;> rfl
  · intro e
    have a : ctx.file_api' = none := by unfold GridContext.file_api'; rw [e]; rfl
    unfold create_directory_all create_for_write remove_file rename_file
    rw [a]
    refine ⟨rfl, ?_, rfl, rfl⟩
    dsimp only
    unfold Gen.outside.File.create
    cases Gen.outside.if_writable (α := α) path <;> rfl

/-! ## The list of directories -/

private theorem t5_locate (c : Char) (s : List Char) : ∀ k, (c ∉ s ∧ Rs.locate (Rs.pChar c) s k = none) ∨
    ∃ a b, s = a ++ c :: b ∧ c ∉ a ∧ Rs.locate (Rs.pChar c) s k = some (k + a.length, 1) := by
  induction s with
  | nil => intro k; left; simp [Rs.locate, Rs.pChar, Rs.pFn]
  | cons x s ih =>
    intro k
    by_cases h : x = c
    · subst h
      right
      exact ⟨[], s, rfl, by simp, by simp [Rs.locate, Rs.pChar, Rs.pFn]⟩
    · have e : Rs.locate (Rs.pChar c) (x :: s) k = Rs.locate (Rs.pChar c) s (k + 1) := by
        rw [Rs.locate]; simp [Rs.pChar, Rs.pFn, h]
      rw [e]
      rcases ih (k + 1) with ⟨h1, h2⟩ | ⟨a, b, h1, h2, h3⟩
      · left; exact ⟨by simp [h1, Ne.symm h], h2⟩
      · right
        exact ⟨x :: a, b, by simp [h1], by simp [h2, Ne.symm h], by rw [h3]; simp; omega⟩

private theorem t5_split_go (c : Char) : ∀ (n : ℕ) (s : List Char), s.length ≤ n →
    [c].intercalate ((Rs.splitGo (Rs.pChar c) n s).map String.toList) = s ∧
      (∀ e ∈ Rs.splitGo (Rs.pChar c) n s, c ∉ e.toList) ∧ (Rs.splitGo (Rs.pChar c) n s).length = s.count c + 1 := by
  intro n
  induction n with
  | zero => intro s h; have : s = [] := by simpa using h
            subst this; simp [Rs.splitGo, List.intercalate]
  | succ n ih =>
    intro s h
    rw [Rs.splitGo]
    rcases t5_locate c s 0 with ⟨h1, h2⟩ | ⟨a, b, rfl, h2, h3⟩
    · rw [h2]; simp [List.intercalate, h1, List.count_eq_zero.2 h1]
    · rw [h3]
      have d : (a ++ c :: b).drop (0 + a.length + 1) = b := by
        rw [show a ++ c :: b = (a ++ [c]) ++ b by simp]; exact List.drop_left' (by simp)
      have t : (a ++ c :: b).take (0 + a.length) = a := by simp
      dsimp only
      rw [d, t]
      obtain ⟨i1, i2, i3⟩ := ih b (by simp at h; omega)
      refine ⟨?_, ?_, ?_⟩
      · cases q : Rs.splitGo (Rs.pChar c) n b with
        | nil => rw [q] at i3; simp at i3
        | cons x l => rw [q] at i1; simp [List.intercalate] at i1 ⊢; exact i1
      · intro e he
        rcases List.mem_cons.1 he with rfl | he
        · simpa using h2
        · exact i2 e he
      · simp [i3, List.count_eq_zero.2 h2]

/-- The list of directories of `PROJ_DATA` is cut at every `:` and nowhere else: no piece has one, there is one piece more than there are `:`, and
the pieces put back with `:` are the list, byte for byte. It is the list the model of the search uses. -/
theorem t5_split_list_written (list : String) :
    Rs.join (Gen.datadir.split_list_written (α := α) list) ":" = list ∧
      (∀ d ∈ Gen.datadir.split_list_written (α := α) list, ':' ∉ d.toList) ∧
      (Gen.datadir.split_list_written (α := α) list).size = list.toList.count ':' + 1 ∧
      Gen.datadir.split_list_written (α := α) list = Gen.datadir.split_list (α := α) list := by
  have e : Gen.datadir.split_list_written (α := α) list = (Rs.splitGo (Rs.pChar ':') list.length list.toList).toArray := by
    change (Rs.split list (Rs.pChar ':')).map (fun x => x) = _
    simp [Rs.split]
  obtain ⟨h1, h2, h3⟩ := t5_split_go ':' list.length list.toList (by rw [String.length_toList])
  refine ⟨?_, ?_, ?_, rfl⟩
  · rw [e]
    apply String.toList_injective
    unfold Rs.join
    rw [String.toList_intercalate]
    exact h1
  · rw [e]; simpa using h2
  · rw [e]; simpa using h3

/-- When no module path was set before, the one given is kept, by both functions; the directory of the system is the one next to the module, else the one written when the library was built, and here there is neither. -/
theorem t5_module_path (path : String) :
    Gen.datadir.set_module_path (α := α) path = path ∧ Gen.info.set_module_path (α := α) path = path ∧
      Gen.root.system_data_directory (α := α) =
        (Gen.datadir.relative_share_proj (α := α)).or (Gen.datadir.compiled_data_dir (α := α)) ∧
      Gen.root.system_data_directory (α := α) = none := ⟨rfl, rfl, rfl, rfl⟩

/-! ## Messages -/

open Gen.network in
/-- A file that did not open says `Cannot open <address>: <reason>`, the reason as it is, whatever kind of failure it was; the line goes to the
sink of the thread with the owner of this sink, and nowhere when there is none, which is the case in the model. -/
theorem t5_not_opened (url reason line : String) :
    not_opened (α := α) url (.Open reason) = Gen.log_channel.log_error (α := α) ("Cannot open " ++ url ++ ": " ++ reason) ∧
      not_opened (α := α) url (.ReadRange reason) = Gen.log_channel.log_error (α := α) ("Cannot open " ++ url ++ ": " ++ reason) ∧
      Gen.log_channel.log_error (α := α) line = (Gen.log_channel.log_sink (α := α)).map (fun sink => (sink.owner, line)) ∧
      Gen.log_channel.log_error (α := α) line = none := ⟨rfl, rfl, rfl, rfl⟩

/-- A call made silent runs without a sink, answers what the call answers, and leaves the sink that was there before it. -/
theorem t5_muted {T : Type} [Inhabited T] (f : Option Gen.log_channel.LogSink → T) :
    Gen.log_channel.muted_written (α := α) f = (f none, Gen.log_channel.SINK (α := α)) ∧
      (Gen.log_channel.muted_written (α := α) f).1 = Gen.log_channel.muted (α := α) (fun _ => f none) := ⟨rfl, rfl⟩

/-- What the debug texts are: the one of a file on the disk tells its path, in quotes, and its size. They are added to what was written, and never
fail. -/
theorem t5_debug (f : Gen.grid_file.LocalFile α) (g : Gen.network.FileFinder) (before : String) :
    f.fmt before = .ok (before ++ ("LocalFile { path: " ++ Rs.quoted f.path ++ ", size: " ++ toString f.size ++ ", .. }")) ∧
      g.fmt (α := α) before = .ok (before ++ "FileFinder") := ⟨rfl, rfl⟩

open Gen.network in
/-- The name looked up on the disk before a remote grid is opened: none exactly for an address or an explicit path; a name with `.tif` is looked up
as it is; another one under its new name when `proj.db` has one, else as it is. -/
theorem t5_look_up_before_open (name : String) (look : String → Unit) :
    (look_up_before_open (α := α) name look = none ↔ is_http (α := α) name = true ∨ is_explicit_path (α := α) name = true) ∧
    (is_http (α := α) name = false → is_explicit_path (α := α) name = false →
      look_up_before_open (α := α) name look =
        some (if Rs.contains name (Rs.pStr ".tif") = true then name else (proj_grid_filename (α := α) name).getD name)) := by
  unfold look_up_before_open
  by_cases h : is_http (α := α) name = true ∨ is_explicit_path (α := α) name = true
  · refine ⟨iff_of_true (ite_eq_left h) h, fun a b => ?_⟩
    rcases h with h | h
    · rw [a] at h; cases h
    · rw [b] at h; cases h
  · refine ⟨iff_of_false (fun k => ?_) h, fun _ _ => ?_⟩
    · have k := (ite_eq_right (c := is_http (α := α) name = true ∨ is_explicit_path (α := α) name = true) h).symm.trans k
      cases k
    · refine (ite_eq_right (c := is_http (α := α) name = true ∨ is_explicit_path (α := α) name = true) h).trans ?_
      by_cases t : Rs.contains name (Rs.pStr ".tif") = true
      · simp only [t]; rfl
      · simp only [t]; rfl

end ProjModel.T5Paths
