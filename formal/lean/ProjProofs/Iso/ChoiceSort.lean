import ProjProofs.Iso.Introsort
import ProjModel.Gen.iso19111.select.s02

/-! # `iso19111::select`: sorting only reorders the candidates, and the ballpark preference is antisymmetric -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.select

open LotC

theorem idx_map_range {β : Type} [Inhabited β] (c : Array β) :
    (Rs.rangeI 0 (Int.ofNat c.size)).toList.map (fun i => Rs.idx c i) = c.toList := by
  apply List.ext_getElem
  · simp [Rs.rangeI]
  · intro k h1 h2
    have hk : k < c.size := by simpa using h2
    have e : (Rs.rangeI 0 (Int.ofNat c.size)).toList[k]'(by simpa using h1) = (k : ℤ) := by simp [Rs.rangeI]
    rw [List.getElem_map, e, idx_eq _ _ (by simpa using hk)]
    rfl

/-- If the sorted indices are the indices of the list, each once, `sort` gives back the same candidates, each as many
times: none is lost, repeated or made up. -/
theorem sort_perm (c : Array (Gen.iso19111.model.CoordinateOperation ℝ × Characteristics ℝ))
    (h : (Gen.iso19111.introsort.sorted_indices (α := ℝ) (Int.ofNat c.size)
      (fun l r => precedes (α := ℝ) (Rs.idx c l).2 (Rs.idx c r).2)).toList.Perm (Rs.rangeI 0 (Int.ofNat c.size)).toList) :
    (sort c).toList.Perm c.toList := by
  have e : (sort c).toList = (Gen.iso19111.introsort.sorted_indices (α := ℝ) (Int.ofNat c.size)
      (fun l r => precedes (α := ℝ) (Rs.idx c l).2 (Rs.idx c r).2)).toList.map (fun i => Rs.idx c i) := by
    unfold sort
    simp only [id_run, id_pure, id_bind]
    generalize Gen.iso19111.introsort.sorted_indices (α := ℝ) _ _ = o
    have key : ∀ (l : List ℤ) (acc : Array (Gen.iso19111.model.CoordinateOperation ℝ × Characteristics ℝ)),
        (Id.run (forIn l acc (fun i s => pure (ForInStep.yield (s.push (Rs.idx c i)))))).toList
          = acc.toList ++ l.map (fun i => Rs.idx c i) := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons a l ih =>
        intro acc
        rw [List.forIn_cons]
        simp only [pure_bind]
        rw [ih]
        simp
    rw [← Array.forIn_toList]
    exact (key o.toList #[]).trans (by simp)
  rw [e]
  refine (h.map _).trans ?_
  rw [idx_map_range]

/-- The same, from what the recursive part of the sort leaves (`introsort_loop` is `partial` in the model). -/
theorem sort_perm_of_loop (c : Array (Gen.iso19111.model.CoordinateOperation ℝ × Characteristics ℝ)) (small : c.size < 1000000)
    (less : ℤ → ℤ → Bool) (hl : less = fun l r => precedes (α := ℝ) (Rs.idx c l).2 (Rs.idx c r).2)
    (loop : ∀ s : Gen.iso19111.introsort.Sorter, s.less = less → s.order.size = Int.ofNat c.size → ∀ depth,
      Gen.iso19111.introsort.Kept s (s.introsort_loop (α := ℝ) 0 (Int.ofNat c.size) depth) 0 (Int.ofNat c.size) ∧
      ∀ i, 16 ≤ i → i < Int.ofNat c.size → ∃ g, 0 ≤ g ∧ g < i ∧
        less (Rs.idx (s.introsort_loop (α := ℝ) 0 (Int.ofNat c.size) depth).order i)
          (Rs.idx (s.introsort_loop (α := ℝ) 0 (Int.ofNat c.size) depth).order g) = false) :
    (sort c).toList.Perm c.toList := by
  subst hl
  exact sort_perm c (Gen.iso19111.introsort.sorted_indices_of_loop _ _ (by simp) (by simpa using by exact_mod_cast small) loop).1

/-- Which of two `(from, to)` pairs is preferred: the one whose ends look alike, when only one does. -/
def prefer (x y : String × String) : Option Bool :=
  match ((Rs.startsWith x.1 (Rs.pStr x.2)) || (Rs.startsWith x.2 (Rs.pStr x.1)),
      (Rs.startsWith y.1 (Rs.pStr y.2)) || (Rs.startsWith y.2 (Rs.pStr y.1))) with
  | (true, false) => some true
  | (false, true) => some false
  | _ => none

theorem prefer_swap (x y : String × String) : prefer y x = (prefer x y).map (!·) := by
  unfold prefer
  generalize ((Rs.startsWith x.1 (Rs.pStr x.2)) || (Rs.startsWith x.2 (Rs.pStr x.1))) = a
  generalize ((Rs.startsWith y.1 (Rs.pStr y.2)) || (Rs.startsWith y.2 (Rs.pStr y.1))) = b
  cases a <;> cases b <;> rfl

theorem pairs_swap (f : String → Option (String × String)) (a b : String) :
    ((f b).bind fun x => (f a).bind fun y => prefer x y)
      = ((f a).bind fun x => (f b).bind fun y => prefer x y).map (!·) := by
  cases f a <;> cases f b <;> simp
  exact prefer_swap _ _

/-- Between two names, the ballpark preference says the opposite when the two are swapped. -/
theorem ballpark_similarity_neg (a b : String) :
    ballpark_similarity (α := ℝ) b a = (ballpark_similarity (α := ℝ) a b).map (!·) := by
  unfold ballpark_similarity
  extract_lets f
  exact pairs_swap f a b

end ProjModel.Gen.iso19111.select
