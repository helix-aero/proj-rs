import ProjProofs.Core.TextShrink
import ProjProofs.Core.TextWords

/-! # `words` on a plain PROJ string: `shrink`, `split` and `unquote` composed -/

namespace ProjModel.TextF2

open ProjModel ProjModel.TextE2 ProjModel.TextE2S

variable {α : Type} [Num α]

/-- A word with no quote in it is left as it is by `unquote`. -/
theorem unquote_plain (w : List Char) (h : '"' ∉ w) :
    Gen.proj_words.unquote (α := α) (String.ofList w) = String.ofList w := by
  have loc : ∀ (w : List Char) (k : Nat), '"' ∉ w → Rs.locate (Rs.pStr "=\"") w k = none := by
    intro w
    induction w with
    | nil =>
      intro k _
      rw [Rs.locate.eq_def]
      rfl
    | cons c r ih =>
      intro k hq
      simp only [List.mem_cons, not_or] at hq
      have : Rs.pStr "=\"" (c :: r) = none := by
        unfold Rs.pStr
        rw [if_neg]
        cases r with
        | nil => simp [List.isPrefixOf]
        | cons d t =>
          simp only [List.mem_cons, not_or] at hq
          simp [List.isPrefixOf, hq.2.1]
      rw [Rs.locate.eq_def]
      simp only [this]
      exact ih _ hq.2
  have f : Rs.find (String.ofList w) (Rs.pStr "=\"") = none := by
    unfold Rs.find
    rw [String.toList_ofList, loc w 0 h]; rfl
  unfold Gen.proj_words.unquote
  simp only [f]
  rfl

private theorem split_joined (ws : List (List Char)) (hws : ∀ w ∈ ws, Word w) (w0 : List Char) (h0 : Word w0)
    (acc : Array String) :
    splitSpec acc "" false (w0 ++ ws.flatMap (fun w => ' ' :: w))
      = acc ++ ((w0 :: ws).map String.ofList).toArray := by
  have plain : ∀ w : List Char, Word w → ∀ c ∈ w, Rs.isWs c = false ∧ c ≠ '"' :=
    fun w h c hc => ⟨(h.plain c hc).1, (h.plain c hc).2.2⟩
  have ne : ∀ w : List Char, Word w → ¬ (String.ofList w).isEmpty = true := by
    intro w h
    rw [String.isEmpty_iff, ← String.toList_inj]; simp [h.ne]
  induction ws generalizing w0 acc with
  | nil =>
    rw [splitSpec_plain w0 _ (plain w0 h0) (by simp)]
    simp only [String.toList_empty, List.nil_append, List.flatMap_nil]
    rw [splitSpec, if_pos (ne w0 h0)]
    apply Array.toList_inj.mp; simp
  | cons w r ih =>
    rw [splitSpec_plain w0 _ (plain w0 h0) (by simp)]
    simp only [String.toList_empty, List.nil_append, List.flatMap_cons, List.cons_append]
    rw [splitSpec, if_neg (by simp), if_neg (by simp), if_pos (by decide), if_pos (ne w0 h0),
      ih (fun x hx => hws x (by simp [hx])) w (hws w (by simp))]
    apply Array.toList_inj.mp; simp

/-- `+a +b +c` gives the words `a`, `b`, `c`: words without blank, `;`, quote, leading `+`, or `=`/`,` at an end,
separated by one blank and one `+`, under `loopFuel` characters. -/
theorem words_plus (w0 : List Char) (ws : List (List Char)) (h0 : Word w0) (hws : ∀ w ∈ ws, Word w)
    (hlen : ('+' :: w0 ++ ws.flatMap (fun w => ' ' :: '+' :: w)).length < Rs.loopFuel) :
    Gen.proj_words.words (α := α) (String.ofList ('+' :: w0 ++ ws.flatMap (fun w => ' ' :: '+' :: w)))
      = ((w0 :: ws).map String.ofList).toArray := by
  have short : (w0 ++ ws.flatMap (fun w => ' ' :: w)).length < Rs.loopFuel := by
    refine lt_of_le_of_lt ?_ hlen
    have : ∀ l : List (List Char), (l.flatMap (fun w => ' ' :: w)).length
        ≤ (l.flatMap (fun w => ' ' :: '+' :: w)).length := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih => simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega
    have := this ws
    simp only [List.length_append, List.length_cons]; omega
  unfold Gen.proj_words.words
  rw [shrink_words w0 ws h0 hws hlen, split_eq _ (by rwa [String.toList_ofList]), String.toList_ofList,
    split_joined ws hws w0 h0]
  rw [show (#[] : Array String) ++ ((w0 :: ws).map String.ofList).toArray = ((w0 :: ws).map String.ofList).toArray by
    simp, List.map_toArray, List.map_map]
  congr 1
  refine List.map_congr_left fun w hw => ?_
  have hw' : Word w := by
    rcases List.mem_cons.mp hw with rfl | h
    · exact h0
    · exact hws w h
  exact unquote_plain w (fun h => (hw'.plain _ h).2.2 rfl)

end ProjModel.TextF2
