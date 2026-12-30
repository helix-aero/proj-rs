import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.proj_crs.s01

/-! # `+proj=merc` strings that are web Mercator -/

namespace ProjModel.N8Merc

open ProjModel Gen.iso19111

/-- A PROJ string is a pseudo Mercator only for `+proj=merc` with the same text for `+a` and `+b` and `+nadgrids=@null`, and
it is the web one only when `+a` is 6378137. -/
theorem n8_pseudo_mercator (tokens : Array (String × String)) (k : proj_crs.PseudoMercator)
    (h : proj_crs.pseudo_mercator (α := ℝ) tokens = some k) :
    projstring.token (α := ℝ) tokens "proj" = "merc" ∧ projstring.token (α := ℝ) tokens "a" ≠ "" ∧
      projstring.token (α := ℝ) tokens "a" = projstring.token (α := ℝ) tokens "b" ∧
      projstring.token (α := ℝ) tokens "nadgrids" = "@null" ∧
      (k = .Web → (Rs.parseF (projstring.token (α := ℝ) tokens "a") : Except Unit ℝ) = .ok 6378137) := by
  unfold proj_crs.pseudo_mercator at h
  extract_lets number a same scale ts grids zero web at h
  rcases ite_eq_iff.1 h with ⟨_, h⟩ | ⟨g, h⟩
  · exact absurd h (by simp)
  have hs : same = true := by by_contra q; exact g (Or.inl (Or.inl (Or.inl (Or.inr q))))
  have hg : grids = true := by by_contra q; exact g (Or.inr q)
  have hp : projstring.token (α := ℝ) tokens "proj" = "merc" := by by_contra q; exact g (Or.inl (Or.inl (Or.inl (Or.inl q))))
  simp only [same, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', String.isEmpty_eq_false_iff] at hs
  refine ⟨hp, hs.1, hs.2, of_decide_eq_true hg, ?_⟩
  clear g hs hg hp
  intro hk
  have h : (if web = true then proj_crs.PseudoMercator.Web else proj_crs.PseudoMercator.Other) = k := Option.some.inj h
  rw [hk] at h
  have hw : web = true := by
    by_contra q
    rw [ite_eq_right q] at h
    exact absurd h (by decide)
  simp only [web, Bool.and_eq_true, decide_eq_true_eq] at hw
  have hw := hw.1.1.1.1
  cases hn : number "a" with
  | none => rw [hn] at hw; exact absurd hw (by simp)
  | some x =>
    rw [hn] at hw
    have hw : x = (6378137.0 : ℝ) := of_decide_eq_true hw
    have hx : x = 6378137 := by rw [hw]; norm_num
    subst hx
    clear hw
    simp only [number] at hn
    revert hn
    cases (Rs.parseF (projstring.token (α := ℝ) tokens "a") : Except Unit ℝ) with
    | error e => intro hn; exact absurd hn (by simp [Except.toOption])
    | ok y => intro hn; exact congrArg _ (Option.some.inj hn)

end ProjModel.N8Merc
