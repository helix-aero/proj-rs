import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.select.s01

/-! # `iso19111::select`: the order of the candidate operations -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.select

open LotC

/-- The two answers of `ballpark_similarity` are opposite when the names are swapped. -/
theorem ballpark_similarity_swap (a b : String) :
    ballpark_similarity (α := ℝ) b a = (ballpark_similarity (α := ℝ) a b).map (!·) := by
  unfold ballpark_similarity
  extract_lets f
  clear_value f
  generalize f a = u
  generalize f b = v
  rcases u with _ | ⟨u1, u2⟩ <;> rcases v with _ | ⟨v1, v2⟩ <;> try rfl
  simp only [Option.bind_eq_bind, Option.bind_some]
  generalize (Rs.startsWith u1 (Rs.pStr u2) || Rs.startsWith u2 (Rs.pStr u1)) = p
  generalize (Rs.startsWith v1 (Rs.pStr v2) || Rs.startsWith v2 (Rs.pStr v1)) = q
  cases p <;> cases q <;> rfl

/-- A name that does not hold the two names of one pair of `ntf_preference`: each name of an operation is so. -/
def OneOfPair (n : String) : Prop :=
  ¬ (Rs.contains n (Rs.pStr "NTF (Paris) to NTF (1)") = true ∧ Rs.contains n (Rs.pStr "NTF (Paris) to NTF (2)") = true) ∧
  ¬ (Rs.contains n (Rs.pStr "NTF (Paris) to ETRS89-FRA [RGF93 v1] (1)") = true ∧
    Rs.contains n (Rs.pStr "NTF (Paris) to ETRS89-FRA [RGF93 v1] (2)") = true)

theorem ntf_preference_swap (a b : String) (ha : OneOfPair a) (hb : OneOfPair b) :
    ntf_preference (α := ℝ) b a = (ntf_preference (α := ℝ) a b).map (!·) := by
  have e (a b : String) : ntf_preference (α := ℝ) a b =
      if Rs.contains a (Rs.pStr "NTF (Paris) to NTF (1)") = true ∧ Rs.contains b (Rs.pStr "NTF (Paris) to NTF (2)") = true then some true
      else if Rs.contains a (Rs.pStr "NTF (Paris) to NTF (2)") = true ∧ Rs.contains b (Rs.pStr "NTF (Paris) to NTF (1)") = true then some false
      else if Rs.contains a (Rs.pStr "NTF (Paris) to ETRS89-FRA [RGF93 v1] (1)") = true ∧
        Rs.contains b (Rs.pStr "NTF (Paris) to ETRS89-FRA [RGF93 v1] (2)") = true then some true
      else if Rs.contains a (Rs.pStr "NTF (Paris) to ETRS89-FRA [RGF93 v1] (2)") = true ∧
        Rs.contains b (Rs.pStr "NTF (Paris) to ETRS89-FRA [RGF93 v1] (1)") = true then some false else none := by
    unfold ntf_preference
    simp only [id_run, id_pure, List.forIn_toArray, List.forIn_cons, List.forIn_nil]
    split_ifs <;> rfl
  rw [e, e]
  unfold OneOfPair at ha hb
  generalize Rs.contains a (Rs.pStr "NTF (Paris) to NTF (1)") = a1 at *
  generalize Rs.contains a (Rs.pStr "NTF (Paris) to NTF (2)") = a2 at *
  generalize Rs.contains a (Rs.pStr "NTF (Paris) to ETRS89-FRA [RGF93 v1] (1)") = a3 at *
  generalize Rs.contains a (Rs.pStr "NTF (Paris) to ETRS89-FRA [RGF93 v1] (2)") = a4 at *
  generalize Rs.contains b (Rs.pStr "NTF (Paris) to NTF (1)") = b1 at *
  generalize Rs.contains b (Rs.pStr "NTF (Paris) to NTF (2)") = b2 at *
  generalize Rs.contains b (Rs.pStr "NTF (Paris) to ETRS89-FRA [RGF93 v1] (1)") = b3 at *
  generalize Rs.contains b (Rs.pStr "NTF (Paris) to ETRS89-FRA [RGF93 v1] (2)") = b4 at *
  revert ha hb
  cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> simp

theorem stage_yes {x y r s : Bool} (h : (if x ≠ y then x else r) = true) (k : r = true → s = false) : (if y ≠ x then y else s) = false := by
  cases x <;> cases y <;> simp_all

theorem stage_no {x y r s : Bool} (h : (if x ≠ y then !x else r) = true) (k : r = true → s = false) : (if y ≠ x then !y else s) = false := by
  cases x <;> cases y <;> simp_all

theorem stage_lt {x y : Int} {r s : Bool} (h : (if x ≠ y then decide (x < y) else r) = true) (k : r = true → s = false) :
    (if y ≠ x then decide (y < x) else s) = false := by
  split_ifs at h ⊢ <;> simp_all
  omega

/-- The end of the order: what `precedes` looks at when all the rest is equal. -/
def byName (m n : String) (p q : Option Bool) : Bool :=
  match p with
  | some order => order
  | _ => if Rs.slen m ≠ Rs.slen n then decide (Rs.slen m < Rs.slen n) else
    match q with
    | some order => order
    | _ => decide (m > n)

theorem byName_asymm (m n : String) (p q : Option Bool) (h : byName m n p q = true) : byName n m (p.map (!·)) (q.map (!·)) = false := by
  unfold byName at *
  rcases p with _ | p
  · refine stage_lt h fun h => ?_
    rcases q with _ | q
    · simp only [Option.map_none, decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢
      exact lt_asymm h
    · simp only [Option.map_some] at h ⊢; rw [h]; rfl
  · simp only [Option.map_some] at h ⊢; rw [h]; rfl

def bySteps (a b : Characteristics ℝ) (p q : Option Bool) : Bool :=
  if a.step_count ≠ b.step_count then decide (a.step_count < b.step_count) else
  if (a.proj_step_count ≠ 0 ∧ b.proj_step_count ≠ 0) ∧ a.proj_step_count ≠ b.proj_step_count then decide (a.proj_step_count < b.proj_step_count)
  else byName a.name b.name p q

theorem bySteps_asymm (a b : Characteristics ℝ) (p q : Option Bool) (h : bySteps a b p q = true) :
    bySteps b a (p.map (!·)) (q.map (!·)) = false := by
  unfold bySteps at *
  refine stage_lt h fun h => ?_
  by_cases c : (a.proj_step_count ≠ 0 ∧ b.proj_step_count ≠ 0) ∧ a.proj_step_count ≠ b.proj_step_count
  · rw [if_pos c] at h
    rw [if_pos ⟨⟨c.1.2, c.1.1⟩, c.2.symm⟩]
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢; omega
  · rw [if_neg c] at h
    rw [if_neg (fun d => c ⟨⟨d.1.2, d.1.1⟩, d.2.symm⟩)]
    exact byName_asymm _ _ _ _ h

def byHub (a b : Characteristics ℝ) (p q : Option Bool) : Bool :=
  if a.xyz_gridshift ≠ b.xyz_gridshift then a.xyz_gridshift else
  if a.etrs_pair = true ∧ b.etrs_pair = true then
    if ((a.uses_etrs89_generic = true ∧ ¬ a.uses_etrf2000 = true) ∧ b.uses_etrf2000 = true) ∧ ¬ b.uses_etrs89_generic = true then false
    else bySteps a b p q
  else bySteps a b p q

theorem byHub_asymm (a b : Characteristics ℝ) (p q : Option Bool) (h : byHub a b p q = true) : byHub b a (p.map (!·)) (q.map (!·)) = false := by
  have st := bySteps_asymm a b p q
  unfold byHub at *
  refine stage_yes h fun h => ?_
  revert h st
  generalize bySteps a b p q = u
  generalize bySteps b a (p.map (!·)) (q.map (!·)) = v
  cases a.etrs_pair <;> cases b.etrs_pair <;> cases a.uses_etrs89_generic <;> cases b.uses_etrs89_generic <;> cases a.uses_etrf2000 <;>
    cases b.uses_etrf2000 <;> cases u <;> cases v <;> simp

noncomputable def byAccuracy (a b : Characteristics ℝ) (p q : Option Bool) : Bool :=
  if 0 ≤ a.accuracy ∧ a.accuracy < b.accuracy then true else
  if 0 ≤ b.accuracy ∧ b.accuracy < a.accuracy then false else
  if (0 ≤ a.accuracy ∧ a.accuracy = b.accuracy) ∧ a.has_grids ≠ b.has_grids then !a.has_grids else byHub a b p q

theorem byAccuracy_asymm (a b : Characteristics ℝ) (p q : Option Bool) (h : byAccuracy a b p q = true) :
    byAccuracy b a (p.map (!·)) (q.map (!·)) = false := by
  unfold byAccuracy at *
  by_cases c1 : 0 ≤ a.accuracy ∧ a.accuracy < b.accuracy
  · rw [if_neg (show ¬ (0 ≤ b.accuracy ∧ b.accuracy < a.accuracy) from fun d => by linarith [c1.2, d.2]), if_pos c1]
  rw [if_neg c1] at h
  by_cases c2 : 0 ≤ b.accuracy ∧ b.accuracy < a.accuracy
  · rw [if_pos c2] at h; cases h
  rw [if_neg c2] at h
  rw [if_neg c2, if_neg c1]
  by_cases c3 : (0 ≤ a.accuracy ∧ a.accuracy = b.accuracy) ∧ a.has_grids ≠ b.has_grids
  · rw [if_pos c3] at h
    rw [if_pos ⟨⟨c3.1.2 ▸ c3.1.1, c3.1.2.symm⟩, c3.2.symm⟩]
    have := c3.2
    revert this h
    cases a.has_grids <;> cases b.has_grids <;> simp
  · rw [if_neg c3] at h
    rw [if_neg (show ¬ ((0 ≤ b.accuracy ∧ b.accuracy = a.accuracy) ∧ b.has_grids ≠ a.has_grids) from
      fun d => c3 ⟨⟨d.1.2 ▸ d.1.1, d.1.2.symm⟩, d.2.symm⟩)]
    exact byHub_asymm _ _ _ _ h

/-- Two operations are never each before the other: what `sort_by` and the sort of PROJ need first. -/
theorem precedes_asymm (a b : Characteristics ℝ) (ha : OneOfPair a.name) (hb : OneOfPair b.name) (h : precedes a b = true) :
    precedes b a = false := by
  have hp := ballpark_similarity_swap a.name b.name
  have hn := ntf_preference_swap a.name b.name ha hb
  unfold precedes at h ⊢
  simp only [id_run, id_pure, num_gt, num_lt, num_ge, num_eq, zero_lit] at h ⊢
  rw [hp, hn]
  generalize ballpark_similarity (α := ℝ) a.name b.name = p at *
  generalize ntf_preference (α := ℝ) a.name b.name = q at *
  refine stage_yes h fun h => ?_
  refine stage_no h fun h => ?_
  refine stage_no h fun h => ?_
  refine stage_no h fun h => ?_
  refine stage_yes h fun h => ?_
  refine stage_yes h fun h => ?_
  refine stage_yes h fun h => ?_
  by_cases c : (a.accuracy < 0 ∧ b.accuracy < 0) ∧ a.has_grids ≠ b.has_grids
  · rw [if_pos c] at h
    rw [if_pos ⟨⟨c.1.2, c.1.1⟩, c.2.symm⟩]
    have := c.2
    revert this h
    cases a.has_grids <;> cases b.has_grids <;> simp
  rw [if_neg c] at h
  rw [if_neg (fun d => c ⟨⟨d.1.2, d.1.1⟩, d.2.symm⟩)]
  have fin := byAccuracy_asymm a b p q
  by_cases a0 : 0 < a.area <;> by_cases b0 : 0 < b.area
  · rw [if_pos a0] at h; rw [if_pos b0]
    rcases lt_trichotomy a.area b.area with d | d | d
    · rw [if_neg (not_lt.mpr d.le), if_pos d] at h; cases h
    · rw [if_neg (by rw [d]; exact lt_irrefl _), if_neg (by rw [d]; exact lt_irrefl _)] at h ⊢
      exact fin h
    · rw [if_neg (not_lt.mpr d.le), if_pos d]
  · rw [if_neg b0, if_pos a0]
  · rw [if_neg a0, if_pos b0] at h; cases h
  · rw [if_neg a0, if_neg b0] at h; rw [if_neg b0, if_neg a0]
    exact fin h

/-- `precedes` is not an order: there are three operations, each before the next one, in a circle. The number of `+proj=` steps
only compares the pairs that both have one, the length of the names the others. `SortFunction` of PROJ 9.9.1 has the same
rules: what the sort gives then depends on the order at the start. -/
theorem precedes_circle : ∃ a b c : Characteristics ℝ, precedes a b = true ∧ precedes b c = true ∧ precedes c a = true := by
  obtain ⟨o, ho⟩ : ∃ o : String → Int → Characteristics ℝ, o = fun n k => ⟨n, 0, 0, true, false, true, true, 1, k, false, false, false, false, false, false, false⟩ :=
    ⟨_, rfl⟩
  have b1 (m n : String) (h : Rs.find m (Rs.pStr (BALLPARK_GEOGRAPHIC_OFFSET (α := ℝ))) = none) : ballpark_similarity (α := ℝ) m n = none := by
    unfold ballpark_similarity; simp [h]
  have f1 : ballpark_similarity (α := ℝ) "a" "aa" = none := b1 _ _ (by decide)
  have f2 : ballpark_similarity (α := ℝ) "aa" "aaa" = none := b1 _ _ (by decide)
  have l1 : Rs.slen "a" = 1 := by decide
  have l2 : Rs.slen "aa" = 2 := by decide
  have l3 : Rs.slen "aaa" = 3 := by decide
  refine ⟨o "aaa" 1, o "a" 2, o "aa" 0, ?_, ?_, ?_⟩ <;> simp [precedes, ho, f1, f2, l1, l2, l3]

/-- Nor is it transitive around the ETRF2000 hub, with no name in play: the first of two operations goes before a third one, which goes
before the second, and the two are a tie. -/
theorem precedes_not_transitive : ∃ a b c : Characteristics ℝ, precedes a c = true ∧ precedes c b = true ∧ precedes a b = false ∧ precedes b a = false := by
  obtain ⟨o, ho⟩ : ∃ o : Bool → Bool → Int → Characteristics ℝ, o = fun e g n => ⟨"", 0, 0, true, false, true, true, n, 1, false, false, false, false, true, e, g⟩ :=
    ⟨_, rfl⟩
  refine ⟨o false true 1, o true false 3, o false false 2, ?_, ?_, ?_, ?_⟩ <;> simp [precedes, ho]

end ProjModel.Gen.iso19111.select
