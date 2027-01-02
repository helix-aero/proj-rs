import ProjProofs.LemmasC
import ProjProofs.Core.PipeText
import ProjModel.Gen.proj_iso.s00

/-! # `proj_iso`: the text of a pair of CRS, with and without its axis swaps and its years

These hold over any `Num`: no real number is involved. A text is the list of its words, `+` taken off. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.M6IsoText

open Gen.proj_iso ProjProofs

variable {α : Type} [Num α]

/-- A word as the crate writes it: not empty, no white space, no `+` in front. -/
def Word (t : String) : Prop := t.toList ≠ [] ∧ PipeText.NoWs t.toList ∧ t.toList.head? ≠ some '+'

theorem inter (a : List Char) (ts : List (List Char)) : [' '].intercalate (a :: ts) = a ++ ts.flatMap (' ' :: ·) := by
  induction ts generalizing a with
  | nil => simp [List.intercalate]
  | cons t ts ih =>
    have := ih t
    simp only [List.intercalate] at this ⊢
    simp [this]

theorem join_eq (a : String) (ts : List String) :
    (Rs.join (a :: ts).toArray " ").toList = a.toList ++ (ts.map String.toList).flatMap (' ' :: ·) := by
  unfold Rs.join
  rw [String.toList_intercalate, List.map_cons]
  exact inter _ _

theorem strip_word (t : String) (h : Word t) : (Rs.stripPrefix t (Rs.pChar '+')).getD t = t := by
  unfold Rs.stripPrefix Rs.pChar
  cases e : t.toList with
  | nil => rfl
  | cons c l =>
    have := h.2.2
    rw [e] at this
    have : (c == '+') = false := by simpa using this
    simp [Rs.pFn, this]

theorem words_raw (ts : List String) (h : ∀ t ∈ ts, Word t) : Rs.words (Rs.join ts.toArray " ") = ts.toArray := by
  cases ts with
  | nil => decide
  | cons a ts =>
    unfold Rs.words Rs.split
    rw [join_eq, ← String.length_toList, join_eq, PipeText.splitGo_join _ _ (h a (by simp)).2.1]
    · rw [List.filter_toArray' (h := by simp)]
      apply congrArg
      rw [← List.map_cons (f := String.toList), List.map_map]
      have : String.ofList ∘ String.toList = id := by funext t; simp
      rw [this, List.map_id, List.filter_eq_self]
      intro t ht
      have := (h t ht).1
      simpa using this
    · intro t ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
      exact (h u (by simp [hu])).2.1
    · have := PipeText.length_join (ts.map String.toList)
      rw [List.length_append]; omega

/-- The words of a text written by the crate are the ones it was written with. -/
theorem words_join (ts : List String) (h : ∀ t ∈ ts, Word t) : bare_tokens (α := α) (Rs.join ts.toArray " ") = ts.toArray := by
  unfold bare_tokens
  rw [words_raw ts h, List.map_toArray]
  apply congrArg
  conv_rhs => rw [← List.map_id ts]
  exact List.map_congr_left fun t ht => strip_word t (h t ht)

theorem drop_leading (r : List String) :
    drop_leading_swap (α := α) ("proj=pipeline" :: "step" :: "proj=axisswap" :: "order=2,1" :: "step" :: r).toArray =
      ("proj=pipeline" :: "step" :: r).toArray := by
  unfold drop_leading_swap
  simp only [LotC.id_run, LotC.id_pure]
  rw [ite_eq_left (by simp [Rs.idx]; omega)]
  have : Rs.slice ("proj=pipeline" :: "step" :: "proj=axisswap" :: "order=2,1" :: "step" :: r).toArray 4
      (Int.ofNat ("proj=pipeline" :: "step" :: "proj=axisswap" :: "order=2,1" :: "step" :: r).toArray.size) = ("step" :: r).toArray := by
    unfold Rs.slice
    rw [show (4 : Int).toNat = 4 from rfl, show ∀ n : Nat, (Int.ofNat n).toNat = n from fun n => rfl]
    simp
  simp only [this]
  simp [Rs.getO]

theorem drop_trailing (l : List String) :
    drop_trailing_swap (α := α) (l ++ ["step", "proj=axisswap", "order=2,1"]).toArray = l.toArray := by
  unfold drop_trailing_swap
  simp only [LotC.id_run, LotC.id_pure]
  have e : (Int.ofNat (l ++ ["step", "proj=axisswap", "order=2,1"]).toArray.size) = (l.length : ℤ) + 3 := by simp
  rw [e]
  rw [ite_eq_left (by
    refine ⟨⟨⟨by omega, ?_⟩, ?_⟩, ?_⟩
    · rw [show (l.length : ℤ) + 3 - 3 = (l.length : ℤ) by ring]; simp [Rs.idx]
    · rw [show (l.length : ℤ) + 3 - 2 = ((l.length + 1 : ℕ) : ℤ) by push_cast; ring]; simp [Rs.idx]
    · rw [show (l.length : ℤ) + 3 - 1 = ((l.length + 2 : ℕ) : ℤ) by push_cast; ring]
      unfold Rs.idx
      rw [Int.toNat_natCast]; simp)]
  simp [Rs.slice]

set_option maxRecDepth 4000 in
theorem word_kw : Word "proj=pipeline" ∧ Word "step" ∧ Word "proj=axisswap" ∧ Word "order=2,1" ∧ Word "proj=set" := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact ⟨by decide, by unfold PipeText.NoWs; simp <;> decide, by decide⟩

private theorem m6_not_noop (r : List String) (h : ∀ t ∈ "proj=pipeline" :: "step" :: r, Word t) :
    Rs.join ("proj=pipeline" :: "step" :: r).toArray " " ≠ LONE_NOOP (α := α) := by
  intro e
  have a := words_join (α := α) _ h
  have b := words_join (α := α) ["proj=noop"] (by
    intro t ht
    rw [List.mem_singleton.1 ht]
    exact ⟨by decide, by unfold PipeText.NoWs; simp <;> decide, by decide⟩)
  have c : Rs.join ["proj=noop"].toArray " " = LONE_NOOP (α := α) := by unfold LONE_NOOP; decide
  rw [e, ← c, b] at a
  simpa using congrArg Array.size a

private theorem m6_not_swap (l : List String) : ("proj=pipeline" :: l).toArray ≠ LONE_SWAP (α := α) := by
  intro e
  have := congrArg (fun a => a[0]?) e
  simp [LONE_SWAP] at this

/-- The text of a pipeline in the authority's order is the one in the normalised order with an axis swap at each end
where the latitude or the northing is first: taking the swaps off gives the normalised text back. -/
theorem m6_swaps_round_trip (r : List String) (h : ∀ t ∈ r, Word t) (s t : Side) :
    visualization_definition (α := α) (with_authority_swaps (α := α) (Rs.join ("proj=pipeline" :: "step" :: r).toArray " ") s t) s t =
      Rs.join ("proj=pipeline" :: "step" :: r).toArray " " := by
  obtain ⟨w1, w2, w3, w4, -⟩ := word_kw
  have hw : ∀ t ∈ "proj=pipeline" :: "step" :: r, Word t := by simpa [w1, w2] using h
  have sw : ∀ t ∈ ["step", "proj=axisswap", "order=2,1"], Word t := by simp [w2, w3, w4]
  have e : with_authority_swaps (α := α) (Rs.join ("proj=pipeline" :: "step" :: r).toArray " ") s t =
      Rs.join ("proj=pipeline" :: ((if s.lead = .LatOrNorthing then ["step", "proj=axisswap", "order=2,1"] else []) ++ "step" :: r) ++
        (if t.lead = .LatOrNorthing then ["step", "proj=axisswap", "order=2,1"] else [])).toArray " " := by
    unfold with_authority_swaps
    rw [ite_eq_right (fun k => m6_not_noop r hw k.1)]
    simp only [LotC.id_run, LotC.id_pure, words_join _ hw]
    rw [ite_eq_right (by simp [Rs.getO])]
    have : Rs.slice ("proj=pipeline" :: "step" :: r).toArray 1 (Int.ofNat ("proj=pipeline" :: "step" :: r).toArray.size) = ("step" :: r).toArray := by
      unfold Rs.slice
      rw [show (1 : Int).toNat = 1 from rfl, show ∀ n : Nat, (Int.ofNat n).toNat = n from fun n => rfl]
      simp
    simp only [this]
    split <;> split <;> simp
  rw [e]
  unfold visualization_definition
  simp only [LotC.id_run, LotC.id_pure]
  rw [words_join _ (by
    intro x hx
    simp only [List.cons_append, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | (hx | hx) | hx
    · exact w1
    · split at hx
      · exact sw _ hx
      · cases hx
    · exact hw _ (by simp [hx])
    · split at hx
      · exact sw _ hx
      · cases hx)]
  rw [ite_eq_right (fun k => m6_not_swap _ k.1)]
  have l1 := drop_leading (α := α)
  have l2 := drop_trailing (α := α)
  by_cases h1 : s.lead = .LatOrNorthing <;> by_cases h2 : t.lead = .LatOrNorthing
  · simp only [h1, h2, ite_true]
    have := l1 (r ++ ["step", "proj=axisswap", "order=2,1"])
    simp only [List.cons_append, List.nil_append] at this ⊢
    rw [this]
    exact congrArg (Rs.join · " ") (l2 ("proj=pipeline" :: "step" :: r))
  · simp only [h1, h2, ite_true, ite_false]
    simp only [List.cons_append, List.nil_append, List.append_nil]
    rw [l1]
  · simp only [h1, h2, ite_true, ite_false]
    exact congrArg (Rs.join · " ") (l2 ("proj=pipeline" :: "step" :: r))
  · simp only [h1, h2, ite_false]
    simp

/-! ## The years -/

theorem loop_push {β γ : Type} (l : List β) (f : β → γ) (out : Array γ) :
    Id.run (forIn l out fun x o => (pure (ForInStep.yield (o.push (f x))) : Id _)) = out ++ (l.map f).toArray := by
  induction l generalizing out with
  | nil => simp
  | cons x l ih =>
    rw [List.forIn_cons]
    exact (ih (out.push (f x))).trans (by simp)

theorem with_steps (r : List String) (h : ∀ t ∈ r, Word t) (first last : String) :
    with_epoch_steps (α := α) (Rs.join ("proj=pipeline" :: r).toArray " ") (first, last) =
      Rs.join ("proj=pipeline" :: "step" :: "proj=set" :: ("v_4=" ++ first) :: (r ++ ["step", "proj=set", "v_4=" ++ last])).toArray " " := by
  have hw : ∀ t ∈ "proj=pipeline" :: r, Word t := by simpa [word_kw.1] using h
  have plus : ((Rs.words (Rs.join ("proj=pipeline" :: r).toArray " ")).any fun token => Rs.startsWith token (Rs.pChar '+')) = false := by
    rw [words_raw _ hw, List.any_toArray, List.any_eq_false]
    intro t ht
    have := (hw t ht).2.2
    unfold Rs.startsWith Rs.pChar
    cases e : t.toList with
    | nil => simp [Rs.pFn]
    | cons c l =>
      rw [e] at this
      have : (c == '+') = false := by simpa using this
      simp [Rs.pFn, this]
  have toks : ((Rs.words (Rs.join ("proj=pipeline" :: r).toArray " ")).map fun token => (Rs.stripPrefix token (Rs.pChar '+')).getD token) =
      ("proj=pipeline" :: r).toArray := words_join (α := α) _ hw
  have sl : Rs.slice ("proj=pipeline" :: r).toArray 1 (Int.ofNat ("proj=pipeline" :: r).toArray.size) = r.toArray := by
    unfold Rs.slice
    rw [show (1 : Int).toNat = 1 from rfl, show ∀ n : Nat, (Int.ofNat n).toNat = n from fun n => rfl]
    simp
  unfold with_epoch_steps
  simp only [plus, toks, LotC.id_run]
  rw [ite_eq_right (by simp [Rs.getO]), ite_eq_left (by simp [Rs.getO])]
  simp only [sl, Bool.false_eq_true, ite_false]
  have lp : ∀ (a out : Array String), Id.run (forIn a out fun x o => (pure (ForInStep.yield (o.push x)) : Id _)) = out ++ a := by
    intro a out
    rw [← Array.forIn_toList]
    have := loop_push a.toList id out
    simpa using this
  simp only [LotC.id_bind]
  refine congrArg (Rs.join · " ") ?_
  rw [lp, lp, lp]
  simp

/-- The `set` steps an epoch adds at both ends of a pipeline are found again, with their years, and the pipeline
without them. -/
theorem m6_epoch_round_trip (r : List String) (h : ∀ t ∈ r, Word t) (hr : r ≠ []) (first last : String)
    (h1 : PipeText.NoWs first.toList) (h2 : PipeText.NoWs last.toList) :
    without_epoch_steps (α := α) (with_epoch_steps (α := α) (Rs.join ("proj=pipeline" :: r).toArray " ") (first, last)) =
      (Rs.join ("proj=pipeline" :: r).toArray " ", some (first, last)) := by
  have wy : ∀ y : String, PipeText.NoWs y.toList → Word ("v_4=" ++ y) := by
    intro y hy
    refine ⟨by simp, ?_, by simp⟩
    intro c hc
    rw [String.toList_append, List.mem_append] at hc
    rcases hc with hc | hc
    · have : ∀ c ∈ "v_4=".toList, Rs.isWs c = false := by simp; decide
      exact this c hc
    · exact hy c hc
  have py : ∀ y : String, Rs.stripPrefix ("v_4=" ++ y) (Rs.pStr "v_4=") = some y := by
    intro y
    unfold Rs.stripPrefix Rs.pStr
    simp [show "v_4=".length = 4 from rfl]
  have hw : ∀ t ∈ "proj=pipeline" :: "step" :: "proj=set" :: ("v_4=" ++ first) :: (r ++ ["step", "proj=set", "v_4=" ++ last]), Word t := by
    obtain ⟨w1, w2, -, -, w5⟩ := word_kw
    intro t ht
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | ht | rfl | rfl | rfl
    exacts [w1, w2, w5, wy _ h1, h t ht, w2, w5, wy _ h2]
  rw [with_steps r h]
  unfold without_epoch_steps
  simp only [LotC.id_run, LotC.id_pure, words_join _ hw, Array.map_id_fun', id_eq]
  generalize hl : ("proj=pipeline" :: "step" :: "proj=set" :: ("v_4=" ++ first) :: (r ++ ["step", "proj=set", "v_4=" ++ last])).toArray = a
  have sz : a.size = r.length + 7 := by rw [← hl]; simp
  have at' : ∀ (i : ℕ) (x : String), a[i]? = some x → Rs.idx a (i : ℤ) = x := by
    intro i x hx; unfold Rs.idx; rw [Int.toNat_natCast, Array.getD_eq_getD_getElem?, hx]; rfl
  have g : ∀ j : ℕ, a[r.length + 4 + j]? = (["step", "proj=set", "v_4=" ++ last])[j]? := by
    intro j; rw [← hl]
    rw [show r.length + 4 + j = (r.length + j) + 1 + 1 + 1 + 1 by ring]
    simp only [List.getElem?_toArray, List.getElem?_cons_succ]
    rw [List.getElem?_append_right (by omega)]
    congr 1; omega
  have i0 : Rs.idx a 0 = "proj=pipeline" := by rw [← hl]; rfl
  have i1 : Rs.idx a 1 = "step" := by rw [← hl]; rfl
  have i2 : Rs.idx a 2 = "proj=set" := by rw [← hl]; rfl
  have i3 : Rs.idx a 3 = "v_4=" ++ first := by rw [← hl]; rfl
  have j0 : Rs.idx a (Int.ofNat a.size - 3) = "step" := by
    rw [show Int.ofNat a.size - 3 = ((r.length + 4 + 0 : ℕ) : ℤ) by rw [sz]; simp; ring]
    exact at' _ _ (by rw [g]; rfl)
  have j1 : Rs.idx a (Int.ofNat a.size - 2) = "proj=set" := by
    rw [show Int.ofNat a.size - 2 = ((r.length + 4 + 1 : ℕ) : ℤ) by rw [sz]; simp; ring]
    exact at' _ _ (by rw [g]; rfl)
  have j2 : Rs.idx a (Int.ofNat a.size - 1) = "v_4=" ++ last := by
    rw [show Int.ofNat a.size - 1 = ((r.length + 4 + 2 : ℕ) : ℤ) by rw [sz]; simp; ring]
    exact at' _ _ (by rw [g]; rfl)
  have sl : Rs.slice a 4 (Int.ofNat a.size - 3) = r.toArray := by
    unfold Rs.slice
    rw [show (4 : ℤ).toNat = 4 from rfl, show (Int.ofNat a.size - 3).toNat = r.length + 4 by rw [sz]; simp; omega, ← hl]
    simp
  rw [ite_eq_left (by exact ⟨by omega, i0, i1, i2, j0, j1⟩)]
  simp only [i3, j2, sl, py]
  refine Prod.ext ?_ rfl
  rw [ite_eq_right (by simpa using hr)]
  apply String.toList_injective
  obtain ⟨x, r, rfl⟩ := List.exists_cons_of_ne_nil hr
  rw [String.toList_append, join_eq, join_eq]
  simp

end ProjModel.M6IsoText
