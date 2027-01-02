import ProjProofs.Reals
import ProjModel.Gen.projections.som.s01

/-! # `som`: the space oblique Mercator -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.projections.som

open Real ProjModel.Gen.engine

/-- The five sums of the series are only added to: what one longitude adds does not depend on what they hold. -/
theorem pb_seraz0_add (s : Series ℝ) (lam mult p22 sa ca t w q xj : ℝ) :
    let d := seraz0 ⟨0, 0, 0, 0, 0⟩ lam mult p22 sa ca t w q xj
    seraz0 s lam mult p22 sa ca t w q xj = ⟨s.a2 + d.a2, s.a4 + d.a4, s.b + d.b, s.c1 + d.c1, s.c3 + d.c3⟩ := by
  unfold seraz0
  simp only [Id.run, pure, zero_add]

private theorem ones : (1.0 : ℝ) = 1 := by norm_num

/-- What one longitude adds is proportional to its weight. -/
theorem pb_seraz0_mult (lam k mult p22 sa ca t w q xj : ℝ) :
    let d := seraz0 ⟨0, 0, 0, 0, 0⟩ lam mult p22 sa ca t w q xj
    seraz0 ⟨0, 0, 0, 0, 0⟩ lam (k * mult) p22 sa ca t w q xj = ⟨k * d.a2, k * d.a4, k * d.b, k * d.c1, k * d.c3⟩ := by
  unfold seraz0
  simp only [Id.run, pure, zero_add, Series.mk.injEq, num_sin, num_cos, num_sqrt, ones]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- The series are even in the longitude: a quarter of the orbit is enough. -/
theorem pb_seraz0_neg (s : Series ℝ) (lam mult p22 sa ca t w q xj : ℝ) :
    seraz0 s (-lam) mult p22 sa ca t w q xj = seraz0 s lam mult p22 sa ca t w q xj := by
  unfold seraz0
  rw [neg_mul lam]
  generalize lam * (DEG : ℝ) = a
  simp only [Id.run, pure, num_sin, num_cos, sin_neg, cos_neg, neg_mul_neg, ← neg_add, neg_mul a]

/-- Beyond a pole the forward direction answers for the pole. -/
theorem Som.pb_forward_clamp (self : Som ℝ) (lam phi : ℝ) :
    (π / 2 ≤ phi → self.forward lam phi = self.forward lam (π / 2)) ∧
      (phi ≤ -(π / 2) → self.forward lam phi = self.forward lam (-(π / 2))) := by
  have hp := pi_pos
  constructor
  · intro h
    rcases h.eq_or_lt with rfl | h
    · rfl
    · unfold Som.forward
      simp only [fracPi2_real, gt_iff_lt, lt_irrefl, ite_false, ite_eq_left h, ite_eq_right (show ¬ π / 2 < -(π / 2) by linarith)]
  · intro h
    rcases h.eq_or_lt with rfl | h
    · rfl
    · unfold Som.forward
      simp only [fracPi2_real, gt_iff_lt, lt_irrefl, ite_false, ite_eq_left h, ite_eq_right (show ¬ π / 2 < phi by linarith),
        ite_eq_right (show ¬ π / 2 < -(π / 2) by linarith)]

private def Near (self : Som ℝ) (x y lam phi : ℝ) : Prop :=
  ∃ bx b_y, √((bx - x) ^ 2 + (b_y - y) ^ 2) ≤ 1.0e-5 ∧
    (self.forward lam phi = .ok (bx, b_y) ∨ ∃ lamt lamdp, self.place phi lamt lamdp = .ok (bx, b_y))

private def Out (self : Som ℝ) (x y : ℝ) (r : Except TransformError (ℝ × ℝ)) : Prop :=
  ∀ lam phi, r = .ok (lam, phi) → Near self x y lam phi

private theorem Out.err {self : Som ℝ} {x y : ℝ} {e : TransformError} : Out self x y (.error e) := fun _ _ h => by cases h

private theorem Out.bind {β : Type} {self : Som ℝ} {x y : ℝ} {a : Except TransformError β} {f : β → Except TransformError (ℝ × ℝ)}
    (h : ∀ b, a = .ok b → Out self x y (f b)) : Out self x y (a >>= f) := by
  cases a with
  | error e => exact Out.err
  | ok b => exact h b rfl

private theorem Out.ite {self : Som ℝ} {x y : ℝ} {c : Prop} [Decidable c] {a b : Except TransformError (ℝ × ℝ)}
    (h : Out self x y a) (k : Out self x y b) : Out self x y (if c then a else b) := by
  split_ifs <;> assumption

private theorem Out.last {self : Som ℝ} {x y lam phi : ℝ} {b : ℝ × ℝ}
    (h : self.forward lam phi = .ok b ∨ ∃ lamt lamdp, self.place phi lamt lamdp = .ok b) :
    Out self x y (if Num.hypot (b.1 - x) (b.2 - y) > SAME_POINT then .error .OutsideDomain else .ok (lam, phi)) := by
  intro l p e
  split_ifs at e with c
  cases e
  exact ⟨b.1, b.2, not_lt.mp c, h⟩

/-- An answer of the inverse was checked: the forward formulas put it within `1e-5` (in units of the semi-major axis) of the
point asked for. -/
theorem Som.pb_inverse_checked (self : Som ℝ) (x y lam phi : ℝ) (h : self.inverse x y = .ok (lam, phi)) :
    ∃ bx b_y, √((bx - x) ^ 2 + (b_y - y) ^ 2) ≤ 1.0e-5 ∧
      (self.forward lam phi = .ok (bx, b_y) ∨ ∃ lamt lamdp, self.place phi lamt lamdp = .ok (bx, b_y)) := by
  suffices k : Out self x y (self.inverse x y) from k lam phi h
  clear h
  unfold Som.inverse
  extract_lets
  refine Out.bind fun s _ => ?_
  extract_lets _ _ _ _ _ _ _ _ _ _ jp l'
  have all : ∀ u l, Out self x y (jp u l) := by
    intro u l
    subst jp
    dsimp only
    refine Out.ite (Out.bind fun _ _ => ?_) ?_ <;>
    · refine Out.ite (Out.bind fun _ _ => ?_) ?_ <;>
      · refine Out.ite (Out.bind fun b e => ?_) (Out.bind fun b e => ?_)
        · exact Out.last (b := (b.1, b.2)) (.inl e)
        · exact Out.last (b := (b.1, b.2)) (.inr ⟨_, _, e⟩)
  exact Out.ite (all () _) (all () _)

end ProjModel.Gen.projections.som
