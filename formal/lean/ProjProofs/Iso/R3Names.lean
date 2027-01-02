import ProjProofs.Reals
import ProjModel.Gen.iso19111.compound.s00
import ProjModel.Gen.iso19111.equiv.s04
import ProjModel.Gen.iso19111.identify.s04
import ProjModel.Gen.iso19111.pipeline.s00

/-! # Names: the EPSG code of a method, the aliases of a datum, the marks 2D and 3D -/

namespace ProjModel.R3Names

open ProjModel Gen.iso19111

variable {α : Type} [Num α]


/-- The two tests of an alias, that of the comparison of datums and that of the identification, are the same one: some name that the
database gives as an alias of the first datum is the second name, with the loose comparison. -/
theorem r3_alias (a b : String) (db : factory.DatabaseContext α) :
    equiv.alias_names_equivalent a b db = identify.alias_from_name a b db
      ∧ (equiv.alias_names_equivalent a b db = true ↔
          ∃ x ∈ db.get_aliases "" "" a "geodetic_datum" "", equiv.equivalent_name_bigger_differences (α := α) b x = true) := by
  refine ⟨rfl, ?_⟩
  unfold equiv.alias_names_equivalent
  rw [Array.any_eq_true']

/-! ## The marks 2D and 3D -/

private theorem r3_locate_none (p : List Char) (hp : '(' ∈ p) (s : List Char) (hs : '(' ∉ s) (k : ℕ) :
    Rs.locate (fun s => if p.isPrefixOf s then some p.length else none) s k = none := by
  induction s generalizing k with
  | nil =>
    unfold Rs.locate
    rw [ite_eq_right]
    rw [List.isPrefixOf_iff_prefix]
    intro h; exact hs (h.subset hp)
  | cons c s ih =>
    unfold Rs.locate
    rw [ite_eq_right]
    · exact ih (fun h => hs (List.mem_cons_of_mem _ h)) _
    · rw [List.isPrefixOf_iff_prefix]
      intro h; exact hs (h.subset hp)

private theorem r3_locate_after (p q : List Char) (s : List Char) (hs : '(' ∉ s) (k : ℕ) :
    Rs.locate (fun s => if (' ' :: '(' :: p).isPrefixOf s then some (' ' :: '(' :: p).length else none) (s ++ ' ' :: q) k
      = Rs.locate (fun s => if (' ' :: '(' :: p).isPrefixOf s then some (' ' :: '(' :: p).length else none) (' ' :: q) (k + s.length) := by
  induction s generalizing k with
  | nil => rfl
  | cons c s ih =>
    rw [List.cons_append, Rs.locate, ite_eq_right]
    · rw [ih (fun h => hs (List.mem_cons_of_mem _ h)), show k + 1 + s.length = k + (c :: s).length by rw [List.length_cons]; omega]
    · rw [List.isPrefixOf_iff_prefix]
      rintro ⟨r, h⟩
      cases s with
      | nil => simp at h
      | cons d s =>
        simp only [List.cons_append, List.cons.injEq] at h
        exact hs (by simp [← h.2.1])

private theorem r3_replace_none (p s : String) (hp : '(' ∈ p.toList) (hs : '(' ∉ s.toList) : Rs.replace s (Rs.pStr p) "" = s := by
  have : Rs.split s (Rs.pStr p) = #[s] := by
    unfold Rs.split Rs.pStr
    have := r3_locate_none p.toList hp s.toList hs 0
    rw [String.length_toList] at this
    cases s.length with
    | zero => simp [Rs.splitGo]
    | succ n => rw [Rs.splitGo, this]; simp
  unfold Rs.replace
  rw [this]; simp

/-- Whatever the name, if it has no parenthesis, each of the four marks after it is taken away, and it is left alone. -/
theorem r3_normalize_2d_3d (n : String) (h : '(' ∉ n.toList) :
    compound.normalize_2d_3d_in_name (α := α) n = n
      ∧ ∀ m ∈ [" (2D)", " (geographic3D horizontal)", " (geog2D)", " (geog3D)"],
        compound.normalize_2d_3d_in_name (α := α) (n ++ m) = n := by
  have none' : ∀ m ∈ [" (2D)", " (geographic3D horizontal)", " (geog2D)", " (geog3D)"], Rs.replace n (Rs.pStr m) "" = n := by
    intro m hm
    refine r3_replace_none m n ?_ h
    fin_cases hm <;> decide
  have hit : ∀ m ∈ [" (2D)", " (geographic3D horizontal)", " (geog2D)", " (geog3D)"],
      ∀ p ∈ [" (2D)", " (geographic3D horizontal)", " (geog2D)", " (geog3D)"],
        Rs.replace (n ++ m) (Rs.pStr p) "" = if p = m then n else n ++ m := by
    intro m hm p hp
    have go : ∃ q r, p.toList = ' ' :: '(' :: q ∧ m.toList = ' ' :: r ∧ ∀ k,
        Rs.locate (fun s => if p.toList.isPrefixOf s then some p.length else none) m.toList k = if p = m then some (k, m.length) else none := by
      fin_cases hm <;> fin_cases hp <;> exact ⟨_, _, rfl, rfl, fun k => rfl⟩
    obtain ⟨q, r, hq, hr, loc⟩ := go
    have l1 : Rs.locate (fun s => if p.toList.isPrefixOf s then some p.length else none) (n ++ m).toList 0
        = if p = m then some (n.toList.length, m.length) else none := by
      have := r3_locate_after q r n.toList h 0
      rw [← hq, ← hr, String.length_toList (s := p), Nat.zero_add, loc] at this
      rw [String.toList_append]; exact this
    have len : ∃ j, (n ++ m).length = j + 1 := by
      refine ⟨n.length + r.length, ?_⟩
      rw [String.length_append, ← String.length_toList (s := m), hr, List.length_cons]; omega
    obtain ⟨j, hj⟩ := len
    unfold Rs.replace Rs.split Rs.pStr
    rw [hj, Rs.splitGo, l1]
    split_ifs with e
    · have d : List.drop (n.toList.length + m.length) (n ++ m).toList = [] := by
        rw [List.drop_eq_nil_iff, String.toList_append, List.length_append, String.length_toList (s := m)]
      have k : List.take n.toList.length (n ++ m).toList = n.toList := by
        rw [String.toList_append]; exact List.take_left
      have z : ∀ j, Rs.splitGo (fun s => if p.toList.isPrefixOf s then some p.length else none) j [] = [""] := by
        intro j
        cases j with
        | zero => rfl
        | succ j => rw [Rs.splitGo, Rs.locate, hq]; rfl
      simp only [d, k, z]
      simp
    · simp
  refine ⟨?_, ?_⟩
  · simp only [compound.normalize_2d_3d_in_name, List.foldl_toArray, List.foldl_cons, List.foldl_nil]
    rw [none' _ (by simp), none' _ (by simp), none' _ (by simp), none' _ (by simp)]
  · intro m hm
    have st : ∀ (b : Prop) [Decidable b], ∀ p ∈ [" (2D)", " (geographic3D horizontal)", " (geog2D)", " (geog3D)"],
        Rs.replace (if b then n else n ++ m) (Rs.pStr p) "" = if b ∨ p = m then n else n ++ m := by
      intro b _ p hp
      by_cases hb : b
      · rw [ite_eq_left hb, ite_eq_left (Or.inl hb), none' p hp]
      · rw [ite_eq_right hb, hit m hm p hp]; simp [hb]
    simp only [compound.normalize_2d_3d_in_name, List.foldl_toArray, List.foldl_cons, List.foldl_nil]
    rw [hit m hm _ (by simp), st _ _ (by simp), st _ _ (by simp), st _ _ (by simp), ite_eq_left]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> simp

/-! ## A flag on a step -/

/-- `add_flag` gives the last step one more parameter, without value, and touches no other step. -/
theorem r3_add_flag (f : pipeline.PipelineFormatter) (k : String) (l : List pipeline.Step) (s : pipeline.Step)
    (h : f.steps.toList = l ++ [s]) :
    (f.add_flag (α := α) k).steps.toList = l ++ [{ s with params := s.params.push { key := k, value := "" } }] := by
  obtain ⟨st, a, b, c, d⟩ := f
  have e : st = (l ++ [s]).toArray := Array.toList_inj.1 (by simpa using h)
  subst e
  simp [pipeline.PipelineFormatter.add_flag, pipeline.PipelineFormatter.push_param, Id.run, pure, Rs.setIdx, Rs.idx]

end ProjModel.R3Names
