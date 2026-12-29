import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.convmethod.s04

/-! # `iso19111::convmethod`: the bisection for the standard parallels of LCC 2SP, and the refusals of 1SP to 2SP -/

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace ProjModel.Gen.iso19111.convmethod

open LotC

/-- A loop that only halves its interval keeps its ends and its answer between `lo` and `hi`. -/
theorem bisection_inv (lo hi : ℝ) (l : List ℤ) (init : Option ℝ × ℝ × ℝ × ℝ)
    (f : ℤ → Option ℝ × ℝ × ℝ × ℝ → Id (ForInStep (Option ℝ × ℝ × ℝ × ℝ)))
    (P : Option ℝ × ℝ × ℝ × ℝ → Prop) (h0 : P init)
    (step : ∀ x s, P s → (∀ s', f x s = .done s' → P s') ∧ (∀ s', f x s = .yield s' → P s')) : P (Id.run (forIn l init f)) := by
  refine list_inv l init f (fun _ s => P s) P h0 (fun s h => h) (fun i hi s hs => ?_)
  obtain ⟨d, y⟩ := step l[i] s hs
  cases e : (f l[i] s : ForInStep _) with
  | done s' => exact Or.inl ⟨s', rfl, d s' e⟩
  | yield s' => exact Or.inr ⟨s', rfl, y s' e⟩

/-- One turn of the search: the state is the answer if any, the two ends, and the value at the low end. -/
noncomputable def halve (sinphi0 big_k ec : ℝ) (_ : ℤ) (s : Option ℝ × ℝ × ℝ × ℝ) : Id (ForInStep (Option ℝ × ℝ × ℝ × ℝ)) :=
  if Num.eq (lcc_1sp_to_2sp_f ((s.2.1 + s.2.2.1) / 2.0) big_k ec sinphi0) 0.0 ∨ s.2.2.1 - s.2.1 < 1.0e-18 then
    (pure (ForInStep.done (some ((s.2.1 + s.2.2.1) / 2.0), s.2.1, s.2.2.1, s.2.2.2)) : Id _)
  else
    if lcc_1sp_to_2sp_f ((s.2.1 + s.2.2.1) / 2.0) big_k ec sinphi0 > 0.0 ∧ s.2.2.2 > 0.0 ∨
        lcc_1sp_to_2sp_f ((s.2.1 + s.2.2.1) / 2.0) big_k ec sinphi0 < 0.0 ∧ s.2.2.2 < 0.0 then
      pure (ForInStep.yield (none, (s.2.1 + s.2.2.1) / 2.0, s.2.2.1,
        lcc_1sp_to_2sp_f ((s.2.1 + s.2.2.1) / 2.0) big_k ec sinphi0))
    else pure (ForInStep.yield (none, s.2.1, (s.2.1 + s.2.2.1) / 2.0, s.2.2.2))

theorem halve_inv (sinphi0 big_k ec lo hi a b fa : ℝ) (la : lo ≤ a) (ab : a ≤ b) (bh : b ≤ hi) :
    let x := Id.run (forIn (Rs.rangeI 0 100) (none, a, b, fa) (halve sinphi0 big_k ec))
    (lo ≤ x.2.1 ∧ x.2.1 ≤ x.2.2.1 ∧ x.2.2.1 ≤ hi) ∧ ∀ r, x.1 = some r → lo ≤ r ∧ r ≤ hi := by
  have two : (2.0 : ℝ) = 2 := by norm_num
  rw [← Array.forIn_toList]
  refine bisection_inv lo hi _ _ (halve sinphi0 big_k ec)
    (fun s => (lo ≤ s.2.1 ∧ s.2.1 ≤ s.2.2.1 ∧ s.2.2.1 ≤ hi) ∧ ∀ r, s.1 = some r → lo ≤ r ∧ r ≤ hi)
    ⟨⟨la, ab, bh⟩, fun r h => by cases h⟩ (fun _ s ⟨⟨p, q, t⟩, _⟩ => ?_)
  have m1 : s.2.1 ≤ (s.2.1 + s.2.2.1) / 2 := by linarith
  have m2 : (s.2.1 + s.2.2.1) / 2 ≤ s.2.2.1 := by linarith
  constructor <;> intro s' e <;> unfold halve at e <;> split_ifs at e <;> cases e <;> simp only [two]
  · exact ⟨⟨p, q, t⟩, fun r h => by cases h; exact ⟨p.trans m1, m2.trans t⟩⟩
  · exact ⟨⟨p.trans m1, m2, t⟩, fun r h => by cases h⟩
  · exact ⟨⟨p, m1, m2.trans t⟩, fun r h => by cases h⟩

/-- The answer of the search, from the state the loop ends in. -/
theorem find_zero_eq (sinphi0 big_k ec : ℝ) (side : Parallel) :
    find_zero_lcc_1sp_to_2sp sinphi0 side big_k ec =
      let i : ℝ × ℝ × ℝ := match side with | .North => (sinphi0, 1.0, 1.0) | .South => (-1.0, sinphi0, -1.0)
      let x := Id.run (forIn (Rs.rangeI 0 100) (none, i.1, i.2.1, i.2.2) (halve sinphi0 big_k ec))
      match x.1 with
      | some r => r
      | none => (x.2.1 + x.2.2.1) / 2.0 := by
  unfold find_zero_lcc_1sp_to_2sp
  cases side <;> simp only [id_run, bind, id_pure] <;> unfold halve <;> split <;> rename_i h <;> simp only [h, id_pure]

/-- Whatever the cone, the sine that the search returns for the northern parallel is between the sine of the origin and
1, and for the southern one between -1 and the sine of the origin. -/
theorem find_zero_range (sinphi0 big_k ec : ℝ) (side : Parallel) (h0 : -1 ≤ sinphi0) (h1 : sinphi0 ≤ 1) :
    (side = .North → sinphi0 ≤ find_zero_lcc_1sp_to_2sp sinphi0 side big_k ec ∧ find_zero_lcc_1sp_to_2sp sinphi0 side big_k ec ≤ 1) ∧
    (side = .South → -1 ≤ find_zero_lcc_1sp_to_2sp sinphi0 side big_k ec ∧ find_zero_lcc_1sp_to_2sp sinphi0 side big_k ec ≤ sinphi0) := by
  have two : (2.0 : ℝ) = 2 := by norm_num
  have one : (1.0 : ℝ) = 1 := by norm_num
  have neg : (-1.0 : ℝ) = -1 := by norm_num
  have key : ∀ lo hi a b fa : ℝ, lo ≤ a → a ≤ b → b ≤ hi →
      let x := Id.run (forIn (Rs.rangeI 0 100) (none, a, b, fa) (halve sinphi0 big_k ec))
      let r := match x.1 with
        | some r => r
        | none => (x.2.1 + x.2.2.1) / 2.0
      lo ≤ r ∧ r ≤ hi := by
    intro lo hi a b fa la ab bh x r
    obtain ⟨⟨p, q, t⟩, ret⟩ := halve_inv sinphi0 big_k ec lo hi a b fa la ab bh
    change lo ≤ x.2.1 at p
    change x.2.1 ≤ x.2.2.1 at q
    change x.2.2.1 ≤ hi at t
    change ∀ r, x.1 = some r → lo ≤ r ∧ r ≤ hi at ret
    cases e : x.1 with
    | some v => simp only [r, e]; exact ret v e
    | none =>
      simp only [r, e, two]
      exact ⟨show lo ≤ (x.2.1 + x.2.2.1) / 2 by linarith, show (x.2.1 + x.2.2.1) / 2 ≤ hi by linarith⟩
  constructor <;> rintro rfl <;> rw [find_zero_eq]
  · exact key sinphi0 1 sinphi0 1.0 1.0 le_rfl (by rw [one]; exact h1) (le_of_eq one)
  · exact key (-1) sinphi0 (-1.0) sinphi0 (-1.0) (le_of_eq neg.symm) (by rw [neg]; exact h0) le_rfl

/-- The two parallels that the search gives stand on either side of the latitude of origin. -/
theorem parallels_around_origin (φ0 big_k ec : ℝ) (h : |φ0| ≤ Real.pi / 2) :
    Real.arcsin (find_zero_lcc_1sp_to_2sp (Real.sin φ0) .South big_k ec) ≤ φ0 ∧
      φ0 ≤ Real.arcsin (find_zero_lcc_1sp_to_2sp (Real.sin φ0) .North big_k ec) := by
  obtain ⟨a, b⟩ := abs_le.mp h
  have e : Real.arcsin (Real.sin φ0) = φ0 := Real.arcsin_sin a b
  have n := (find_zero_range (Real.sin φ0) big_k ec .North (Real.neg_one_le_sin _) (Real.sin_le_one _)).1 rfl
  have s := (find_zero_range (Real.sin φ0) big_k ec .South (Real.neg_one_le_sin _) (Real.sin_le_one _)).2 rfl
  exact ⟨(Real.monotone_arcsin s.2).trans_eq e, e.symm.trans_le (Real.monotone_arcsin n.1)⟩

end ProjModel.Gen.iso19111.convmethod
