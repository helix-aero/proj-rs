import ProjProofs.Core.TextWords
import ProjProofs.Iso.TxWktNode
import ProjModel.Gen.projections.models.s06
import ProjModel.Gen.projections.models.grid_tiff.s00
import ProjModel.Gen.projections.gridshift.geotiff.gdal.s00

/-! # Texts around the grids: attributes of the GDAL metadata, names of the public server -/

namespace ProjModel.Gen.projections.models.Q5Text

open ProjModel ProjModel.Gen.projections

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

variable {α : Type} [Num α]

/-- The first place a pattern matches. -/
theorem q5_locate (p : Rs.Pattern) (s : List Char) : ∀ k j n, Rs.locate p s k = some (j, n) →
    ∃ pre post, s = pre ++ post ∧ j = k + pre.length ∧ p post = some n ∧ ∀ a b, pre = a ++ b → b ≠ [] → p (b ++ post) = none := by
  induction s with
  | nil =>
    intro k j n h
    rw [Rs.locate.eq_def] at h
    cases e : p [] with
    | none => simp [e] at h
    | some m => simp [e] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨[], [], rfl, rfl, e, fun a b h n => by simp at h; exact absurd h.2 n⟩
  | cons c s ih =>
    intro k j n h
    rw [Rs.locate.eq_def] at h
    cases e : p (c :: s) with
    | some m => simp [e] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨[], c :: s, rfl, rfl, e, fun a b h n => by simp at h; exact absurd h.2 n⟩
    | none =>
      simp only [e] at h
      obtain ⟨pre, post, rfl, hj, hp, no⟩ := ih _ _ _ h
      refine ⟨c :: pre, post, rfl, by simp [hj]; omega, hp, fun a b hab hb => ?_⟩
      cases a with
      | nil => simp at hab; subst hab; exact e
      | cons x a => simp at hab; exact no a b hab.2 hb

theorem q5_pChar (c : Char) (l : List Char) (n : ℕ) (h : Rs.pChar c l = some n) : ∃ t, l = c :: t ∧ n = 1 := by
  cases l with
  | nil => simp [Rs.pChar, Rs.pFn] at h
  | cons x t =>
    simp only [Rs.pChar, Rs.pFn] at h
    split at h
    · rename_i e; cases h; exact ⟨t, by rw [show x = c by simpa using e], rfl⟩
    · cases h

theorem q5_pChar_none (c x : Char) (t : List Char) (h : Rs.pChar c (x :: t) = none) : x ≠ c := by
  rintro rfl
  simp [Rs.pChar, Rs.pFn] at h

theorem q5_no_char (c : Char) (pre post : List Char) (no : ∀ a b, pre = a ++ b → b ≠ [] → Rs.pChar c (b ++ post) = none) : c ∉ pre := by
  intro m
  obtain ⟨a, b, rfl⟩ := List.append_of_mem m
  exact q5_pChar_none c c _ (no a (c :: b) rfl (by simp)) rfl

/-- **An attribute read in a tag of the GDAL metadata is the text between the two quotes that follow `key=`**, with no quote in it; a tag
without the key, or without the closing quote, gives nothing. The two readers of GeoTIFF read it alike. -/
theorem q5_attr (tag key value : String) (h : grid_tiff.attr (α := α) tag key = some value) :
    gridshift.geotiff.gdal.attr (α := α) tag key = some value ∧
      ∃ before after : List Char, tag.toList = before ++ key.toList ++ ['=', '"'] ++ value.toList ++ '"' :: after ∧ '"' ∉ value.toList := by
  refine ⟨h, ?_⟩
  unfold grid_tiff.attr at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨p, hp, q, hq, e⟩ := h
  unfold Rs.find at hp hq
  simp only [Option.map_eq_some_iff] at hp hq
  obtain ⟨⟨j, n⟩, hj, rfl⟩ := hp
  obtain ⟨⟨j', n'⟩, hj', rfl⟩ := hq
  obtain ⟨pre, post, e1, e2, e3, -⟩ := q5_locate _ _ _ _ _ hj
  dsimp only at hj' e
  rw [zero_add] at e2
  subst e2
  rw [e1, List.take_left] at hj' e
  have hn : (key ++ "=\"").toList <+: post := by
    unfold Rs.pStr at e3
    split at e3
    · exact List.isPrefixOf_iff_prefix.mp ‹_›
    · cases e3
  obtain ⟨rest, rfl⟩ := hn
  have st : (Rs.bytesOf pre : Int) + Rs.slen (key ++ "=\"") = (Rs.bytesOf (pre ++ (key ++ "=\"").toList) : Int) := by
    rw [TxWktNode.bytesOf_append, TxWktNode.slen_toList]; push_cast; rfl
  have tail : Rs.sliceStr tag ((Rs.bytesOf pre : Int) + Rs.slen (key ++ "=\"")) (Rs.slen tag) = String.ofList rest :=
    TxWktNode.at_slice ⟨pre ++ (key ++ "=\"").toList, by rw [e1, List.append_assoc], st⟩
  rw [tail] at hj' e
  rw [String.toList_ofList] at hj' e
  obtain ⟨v, post, rfl, e2, e4, no⟩ := q5_locate _ _ _ _ _ hj'
  obtain ⟨after, rfl, -⟩ := q5_pChar _ _ _ e4
  rw [zero_add] at e2
  subst e2
  rw [List.take_left, st, add_comm] at e
  have tg : tag = String.ofList ((pre ++ (key ++ "=\"").toList) ++ v ++ '"' :: after) := by
    rw [← String.ofList_toList (s := tag), e1]; simp
  rw [tg, ProjModel.TextE2.sliceStr_mid] at e
  cases e
  refine ⟨pre, after, ?_, ?_⟩
  · rw [e1]; simp
  · rw [String.toList_ofList]; exact q5_no_char _ _ _ no

/-- **The name of a file of the public server**: an address `https://cdn.proj.org/` and a file name, which is not empty and has no `/`, `\` or `?` in
it, gives this file name; an address of a folder, or with a question, is no such name. -/
theorem q5_cdn_name (name file : String) (h : cdn_name (α := α) name = some file) :
    name.toList = "https://cdn.proj.org/".toList ++ file.toList ∧ file ≠ "" ∧ '/' ∉ file.toList ∧ '\\' ∉ file.toList ∧ '?' ∉ file.toList := by
  have has : ∀ (s : String) (c : Char), ¬ Rs.contains s (Rs.pChar c) = true → c ∉ s.toList := by
    intro s c h m
    apply h
    unfold Rs.contains
    have : ∀ (l : List Char) k, c ∈ l → (Rs.locate (Rs.pChar c) l k).isSome = true := by
      intro l
      induction l with
      | nil => intro k m; simp at m
      | cons x l ih =>
        intro k m
        rw [Rs.locate.eq_def]
        by_cases e : x = c
        · simp [Rs.pChar, Rs.pFn, e]
        · have : c ∈ l := by simpa [Ne.symm e] using m
          simpa [Rs.pChar, Rs.pFn, e] using ih (k + 1) this
    exact this _ _ m
  unfold cdn_name at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨rest, hr, h⟩ := h
  split at h
  · simp at h
  rename_i c
  cases h
  push Not at c
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := c
  refine ⟨?_, by simpa using c1, has _ _ (by simpa using c2), has _ _ (by simpa using c3), has _ _ (by simpa using c4)⟩
  unfold Rs.stripPrefix Rs.pStr at hr
  split at hr
  · rename_i pr
    obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.mp pr
    simp only [Option.map_some, Option.some.injEq] at hr
    have drop : ∀ (a : List Char) n, n = a.length → List.drop n (a ++ t) = t := fun a n e => by rw [e, List.drop_left]
    rw [← hr, ← ht, drop _ _ String.length_toList.symm]
    simp
  · simp at hr

/-- **A file asked for by a model is read from the disk, never from an address**: what is found is a file found under the name given, or
under its last part for an address of the public server; any other `http` address is refused here. -/
theorem q5_resolve (name path : String) (h : resolve (α := α) name = .ok path) :
    ∃ n, gridpath.resolve (α := α) n = some path ∧ (n = name ∨ cdn_name (α := α) name = some n) ∧
      Rs.startsWith n (Rs.pStr "http://") = false ∧ Rs.startsWith n (Rs.pStr "https://") = false := by
  unfold resolve at h
  dsimp only at h
  split at h
  · cases h
  rename_i c
  push Not at c
  refine ⟨(cdn_name (α := α) name).getD name, ?_, ?_, by simpa using c.1, by simpa using c.2⟩
  · cases k : gridpath.resolve (α := α) ((cdn_name (α := α) name).getD name) with
    | none => rw [k] at h; cases h
    | some p => rw [k] at h; cases h; rfl
  · cases cdn_name (α := α) name <;> simp

end ProjModel.Gen.projections.models.Q5Text
