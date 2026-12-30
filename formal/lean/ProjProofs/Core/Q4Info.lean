import ProjProofs.LemmasC
import ProjProofs.Core.TextWords
import ProjModel.Gen.info.s05
import ProjModel.Gen.proj.s05

/-! # `info`: the sections of an init file, the version told -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.Q4Info

open Gen.info LotC

variable {α : Type} [Num α]

theorem q4_bytes_append (a b : String) : Rs.bytes (a ++ b) = Rs.bytes a ++ Rs.bytes b := by
  unfold Rs.bytes
  rw [← Array.map_append]
  congr 1
  show (a ++ b).toByteArray.data = _
  rw [String.toByteArray_append, ByteArray.data_append]; rfl

theorem q4_bytes_size (a : String) : ((Rs.bytes a).toList.length : Int) = Rs.slen a := by
  unfold Rs.bytes Rs.slen; simp

/-- A line opens a section when it starts with `<NAME>`, byte for byte, and only then: a longer name or a missing `>` opens nothing. -/
theorem q4_opens_section (line sec : String) : opens_section (α := α) line sec = true ↔
    (Rs.bytes ("<" ++ sec ++ ">")).toList <+: (Rs.bytes line).toList := by
  have hb : (Rs.bytes ("<" ++ sec ++ ">")).toList = 60 :: ((Rs.bytes sec).toList ++ [62]) := by
    rw [q4_bytes_append, q4_bytes_append, show Rs.bytes "<" = #[60] by decide +kernel, show Rs.bytes ">" = #[62] by decide +kernel]
    simp
  rw [hb]
  unfold opens_section
  rw [← q4_bytes_size]
  generalize Rs.bytes sec = s
  generalize Rs.bytes line = l
  rcases l with ⟨l⟩
  rcases s with ⟨s⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have g : ∀ k : ℕ, Rs.getO (⟨l⟩ : Array Int) ((k : Int) + 1) = l[k + 1]? := by
    intro k; unfold Rs.getO; simp
  have g0 : Rs.getO (⟨l⟩ : Array Int) 0 = l[0]? := by unfold Rs.getO; simp
  rw [g, g0]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    split at h3
    · next hr =>
      have h3 := Option.some.inj h3
      cases l with
      | nil => cases h1
      | cons c t =>
        simp only [List.length_cons, List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ] at h1 h2
        subst h1
        have hs : t.take s.length = s := by
          have := congrArg Array.toList h3
          simp only [Rs.slice] at this
          rw [Array.toList_extract] at this
          simpa [List.extract_eq_take_drop] using this
        obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.1 h2
        refine ⟨t.drop (s.length + 1), ?_⟩
        rw [List.cons_append, List.append_assoc]
        congr 1
        conv_rhs => rw [← List.take_append_drop s.length t, hs, List.drop_eq_getElem_cons hl, he]
        rfl
    · cases h3
  · rintro ⟨r, rfl⟩
    refine ⟨⟨rfl, by simp⟩, ?_⟩
    rw [ite_eq_left (by simp; omega)]
    congr 1
    apply Array.toList_inj.1
    simp only [Rs.slice]
    rw [Array.toList_extract]
    simp [List.extract_eq_take_drop]

theorem q4_loop {σ : Type} (f : ℕ → σ → Option (ForInStep σ)) (Q : σ → Prop) (m : σ → ℕ)
    (step : ∀ i s t, f i s = some t → (match t with | .done s' => Q s' | .yield s' => m s' < m s)) :
    ∀ (l : List ℕ) (s r : σ), m s < l.length → forIn l s f = some r → Q r := by
  intro l
  induction l with
  | nil => intro s _ hl; simp at hl
  | cons a l ih =>
    intro s r hl hr
    rw [List.forIn_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
    obtain ⟨t, ht, hr⟩ := hr
    have st := step a s t ht
    cases t with
    | done s' => cases hr; exact st
    | yield s' => exact ih s' r (by simp at hl; have : m s' < m s := st; omega) hr

theorem q4_find_none (s : String) (c : Char) (h : Rs.find s (Rs.pChar c) = none) : c ∉ s.toList := by
  have key : ∀ (l : List Char) (k : ℕ), c ∈ l → (Rs.locate (Rs.pChar c) l k).isSome = true := by
    intro l
    induction l with
    | nil => intro _ h; simp at h
    | cons a t ih =>
      intro k hc
      unfold Rs.locate
      by_cases ha : a = c
      · subst ha; simp [Rs.pChar, Rs.pFn]
      · simp only [Rs.pChar, Rs.pFn, beq_iff_eq, ha, ite_false]
        exact ih (k + 1) (by simpa [Ne.symm ha] using hc)
  intro hc
  have := key s.toList 0 hc
  unfold Rs.find at h
  rw [Option.map_eq_none_iff] at h
  rw [h] at this; cases this

theorem q4_find_some (s : String) (c : Char) (n : Int) (h : Rs.find s (Rs.pChar c) = some n) : c ∉ (Rs.sliceStr s 0 n).toList ∧ n < Rs.slen s := by
  have key : ∀ (l : List Char) (k j m : ℕ), Rs.locate (Rs.pChar c) l k = some (j, m) → ∃ i, j = k + i ∧ i < l.length ∧ c ∉ l.take i := by
    intro l
    induction l with
    | nil => intro k j m h; simp [Rs.locate, Rs.pChar, Rs.pFn] at h
    | cons a t ih =>
      intro k j m h
      unfold Rs.locate at h
      by_cases ha : a = c
      · subst ha; simp only [Rs.pChar, Rs.pFn, beq_self_eq_true, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨0, by omega, by simp, by simp⟩
      · simp only [Rs.pChar, Rs.pFn, beq_iff_eq, ha, ite_false] at h
        obtain ⟨i, h1, h2, h3⟩ := ih (k + 1) j m h
        exact ⟨i + 1, by omega, by simp; omega, by simpa [Ne.symm ha] using h3⟩
  unfold Rs.find at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨j, m⟩, h1, h2⟩ := h
  obtain ⟨i, e, hi, hc⟩ := key _ _ _ _ h1
  rw [Nat.zero_add] at e; subst e
  dsimp only at h2
  subst h2
  have hs : s = String.ofList (s.toList.take j ++ s.toList.drop j) := by simp
  have hsl := TextE2.sliceStr_mid [] (s.toList.take j) (s.toList.drop j)
  simp only [List.nil_append, Rs.bytesOf, List.map_nil, List.sum_nil, Nat.cast_zero, zero_add] at hsl
  rw [← hs] at hsl
  refine ⟨?_, ?_⟩
  · show c ∉ (Rs.sliceStr s 0 ((Rs.bytesOf (s.toList.take j) : ℕ) : Int)).toList
    unfold Rs.bytesOf; rw [hsl, String.toList_ofList]; exact hc
  · conv_rhs => rw [hs, TextE2.slen_ofList]
    rw [List.drop_eq_getElem_cons hi]
    have := (s.toList[j]).utf8Size_pos
    simp only [Rs.bytesOf, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    omega

/-- The text of a section of an init file never holds a `<`: nothing of the next section comes with it. It is only there when a line of the file, without its
comment, opens it. -/
theorem q4_section_text (bytes : Array Int) (sec t : String) (hn : (Rs.lines (Rs.fromUtf8Lossy bytes)).size < 999999) (h : section_text (α := α) bytes sec = some t) :
    '<' ∉ t.toList ∧ ∃ line ∈ Rs.lines (Rs.fromUtf8Lossy bytes), opens_section (α := α) (chomp (α := α) line) sec = true := by
  unfold section_text at h
  rw [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨header, h1, h⟩ := h
  refine ⟨?_, ?_⟩
  · rw [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨r, h2, h⟩ := h
    cases h
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h2
    refine q4_loop _ (fun s => '<' ∉ s.2.toList) (fun s => s.1.size) ?_ _ _ _ ?_ h2
    · intro i st u hu
      dsimp only at hu
      split at hu
      · next cut hc =>
        cases hu
        obtain ⟨k1, k2⟩ := q4_find_some _ _ _ hc
        dsimp only
        rw [ite_eq_left k2]; exact k1
      · next hc =>
        have hc : Rs.find st.2 (Rs.pChar '<') = none := by
          cases k : Rs.find st.2 (Rs.pChar '<') with
          | none => rfl
          | some c => exact absurd k (hc c)
        split at hu
        · next line hl =>
          cases hu
          have : 0 < st.1.size := by
            unfold Rs.getO at hl
            exact (Array.getElem?_eq_some_iff.1 hl).1
          simp [Rs.slice]; omega
        · cases hu; exact q4_find_none _ _ hc
    · show (Array.map _ _).size < _
      rw [Array.size_map, List.length_range']
      show _ < (1000000 - 0 + 1 - 1) / 1
      omega
  · have := Array.mem_of_find?_eq_some h1
    obtain ⟨line, hl, e⟩ := Array.mem_map.1 this
    exact ⟨line, hl, by rw [e]; exact Array.find?_some (p := fun line => opens_section (α := α) line sec) h1⟩

/-- The numbers of the version and its text agree, whoever is asked. -/
theorem q4_lib_info (p : Gen.proj.Proj α) (b : Gen.proj.ProjBuilder α) (i : Gen.proj.Info)
    (h : p.lib_info = .ok i ∨ b.lib_info = .ok i ∨ library_info (α := α) = i) :
    i.version = toString i.major ++ "." ++ toString i.minor ++ "." ++ toString i.patch ∧ i.release = i.version := by
  have : ∃ s, i = Gen.proj.port_info (α := α) s := by
    rcases h with h | h | h
    · cases h; exact ⟨_, rfl⟩
    · cases h; exact ⟨_, rfl⟩
    · exact ⟨_, h.symm⟩
  obtain ⟨s, rfl⟩ := this
  exact ⟨by show "9.9.1" = toString (9 : Int) ++ "." ++ toString (9 : Int) ++ "." ++ toString (1 : Int); decide +kernel, rfl⟩

end ProjModel.Q4Info
