import ProjProofs.Core.PipelineRules

/-! # `iso19111::pipeline`: the pattern rewrites (`rewrite_once`) -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.pipeline.rules

open LotC

theorem run_mid (act : Step → Pt → Pt) (pre l l' post : List Step) (h : ∀ q, l'.foldl (fun p s => act s p) q = l.foldl (fun p s => act s p) q)
    (q : Pt) : run act (pre ++ (l' ++ post)).toArray q = run act (pre ++ (l ++ post)).toArray q := by
  simp only [run, List.foldl_append, h]

theorem south_west_twice (p : ℝ × ℝ × ℝ) : axis "-2,-1" (axis "-2,-1" p) = p := by simp [axis]

theorem zip_tail_eq (x y : Array Param) (h : Int.ofNat y.size = Int.ofNat x.size + 1)
    (hz : ((x.zip (Rs.slice y 1 (Int.ofNat y.size))).any fun p => decide (p.1 ≠ p.2)) = false) (a : Param) (ha : Rs.getO y 0 = some a) :
    y = #[a] ++ x := by
  obtain ⟨x⟩ := x
  obtain ⟨y⟩ := y
  have hs : y.length = x.length + 1 := by have := h; simp at this; omega
  match y, hs with
  | b :: y, hs =>
    simp [Rs.getO] at ha
    subst ha
    have hs : y.length = x.length := by simpa using hs
    have e : x = y := by
      apply List.ext_getElem hs.symm
      intro i h1 h2
      have := (Array.any_eq_false.mp hz) i (by simp [Rs.slice]; omega)
      simpa [Rs.slice] using this
    rw [e]; simp

/-- `+axis=swu` first in the parameters gives the south and the west: the point of the same projection without it, turned. -/
def SouthWest (act : Step → Pt → Pt) (n : String) : Prop :=
  ∀ ps q, act ⟨n, false, #[⟨"axis", "swu"⟩] ++ ps⟩ q = (axis "-2,-1" (act ⟨n, false, ps⟩ q).1, (act ⟨n, false, ps⟩ q).2)

variable {u e : String → ℝ} {act : Step → Pt → Pt}

/-- From a projection to the same one with `+axis=swu`, or back: one `axisswap`. The rule asks that the first of the two
steps be the inverse one, so that the pair goes from plane to plane; PROJ 9.9.1 does not ask. -/
theorem krovak_swu_sound (M : Meaning u e act) (pre post : List Step) (a b : Step) (S : SouthWest act a.name)
    (hn : a.name ≠ "push" ∧ a.name ≠ "pop" ∧ a.name ≠ "set") (q : Pt) :
    run act (rewrite_krovak_swu (α := ℝ) (pre ++ a :: b :: post).toArray ((pre.length : ℤ) + 1)).2 q = run act (pre ++ a :: b :: post).toArray q := by
  unfold rewrite_krovak_swu
  simp only [add_sub_cancel_right, at0, at1]
  simp only [id_run, id_pure]
  by_cases c0 : (¬ (a.inverted = true) ∨ b.inverted = true) ∨ a.name ≠ b.name
  · rw [ite_eq_left c0]
  rw [ite_eq_right c0]
  push Not at c0
  obtain ⟨⟨hi, c1⟩, c2⟩ := c0
  obtain ⟨an, ai, ap⟩ := a
  obtain ⟨bn, bi, bp⟩ := b
  simp only at hi c1 c2 hn S ⊢
  subst hi c2
  have hb : bi = false := by cases bi <;> simp_all
  subst hb
  have ax (q : Pt) : act ⟨"axisswap", false, #[⟨"order", "-2,-1"⟩]⟩ q = (axis "-2,-1" q.1, q.2) := by
    rw [M.axes _ "-2,-1" rfl rfl (by simp [knownOrder])]; rfl
  have fin (h : ∀ q, act ⟨an, false, bp⟩ (act ⟨an, true, ap⟩ q) = (axis "-2,-1" q.1, q.2)) :
      run act (pre ++ ⟨"axisswap", false, #[⟨"order", "-2,-1"⟩]⟩ :: post).toArray q =
        run act (pre ++ ⟨an, true, ap⟩ :: ⟨an, false, bp⟩ :: post).toArray q :=
    run_mid act pre [⟨an, true, ap⟩, ⟨an, false, bp⟩] [⟨"axisswap", false, #[⟨"order", "-2,-1"⟩]⟩] post (fun q => by simp [ax, h]) q
  have back (ps : Array Param) (q : Pt) : act ⟨an, false, ps⟩ (act ⟨an, true, ps⟩ q) = q :=
    M.undo ⟨an, true, ps⟩ ⟨an, false, ps⟩ rfl rfl (by simp) hn.1 hn.2.1 hn.2.2 q
  have lead (ps : Array Param) (h : ((Option.map (fun param => Param.is (α := ℝ) param "axis" "swu") (Rs.getO ps 0)).getD false) = true) :
      Rs.getO ps 0 = some ⟨"axis", "swu"⟩ := by
    cases h0 : Rs.getO ps 0 with
    | none => rw [h0] at h; simp at h
    | some p =>
      rw [h0] at h
      obtain ⟨k, v⟩ := p
      simp only [Option.map_some, Option.getD_some, Param.is, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [h.1, h.2]
  by_cases s1 : Int.ofNat ap.size = Int.ofNat bp.size + 1
  · simp only [s1, ite_true]
    split_ifs with g
    · rfl
    · rw [not_or, not_not] at g
      obtain ⟨g1, g2⟩ := g
      rw [set1, er0]
      refine fin fun q => ?_
      have e1 := zip_tail_eq bp ap s1 (by rw [← s1] at g2; simpa using g2) _ (lead ap g1)
      have h1 := back ap q
      rw [e1] at h1 ⊢
      rw [S] at h1
      generalize act ⟨an, true, #[⟨"axis", "swu"⟩] ++ bp⟩ q = r at h1 ⊢
      rw [← h1, south_west_twice]
  · by_cases s2 : Int.ofNat bp.size = Int.ofNat ap.size + 1
    · have ne : ¬ (Int.ofNat ap.size = Int.ofNat ap.size + 1 + 1) := by omega
      simp only [s2, ne, ite_true, ite_false]
      split_ifs with g
      · rfl
      · rw [not_or, not_not] at g
        obtain ⟨g1, g2⟩ := g
        rw [set1, er0]
        refine fin fun q => ?_
        have e1 := zip_tail_eq ap bp s2 (by rw [← s2] at g2; simpa using g2) _ (lead bp g1)
        rw [e1, S, back ap q]
    · simp only [s1, s2, ite_false]

/-- With the direct step first, the pair goes from longitude and latitude to longitude and latitude, and the rule leaves it alone.
PROJ 9.9.1 swaps the two there, and its `cct` sends (10, 50) to (-50, -10). -/
theorem krovak_swu_keeps_angles : rewrite_krovak_swu (α := ℝ) #[⟨"tmerc", false, #[⟨"axis", "swu"⟩, ⟨"lon_0", "9"⟩]⟩, ⟨"tmerc", true, #[⟨"lon_0", "9"⟩]⟩] 1 =
    (false, #[⟨"tmerc", false, #[⟨"axis", "swu"⟩, ⟨"lon_0", "9"⟩]⟩, ⟨"tmerc", true, #[⟨"lon_0", "9"⟩]⟩]) := by
  simp [rewrite_krovak_swu, Param.is, Rs.idx, Rs.getO, Rs.slice, Rs.setIdx]

end ProjModel.Gen.iso19111.pipeline.rules
