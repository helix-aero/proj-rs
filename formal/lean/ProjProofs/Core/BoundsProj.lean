import ProjProofs.LemmasC
import ProjModel.Gen.proj.s18

/-! # `proj_trans_bounds`: what is refused, what is answered unchanged, the box walk -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.all false

namespace ProjModel.Gen.proj

open LotC

/-- `densify_pts` outside `0..=10000` is refused before anything else. -/
theorem BoundsP.densify_refused (p : Proj ℝ) (d : Direction) (mn mx : Array ℝ) (n : ℤ) (dims : bounds.Dims)
    (h : n < 0 ∨ 10000 < n) :
    Proj.bounds p d mn mx n dims = .error (ProjError.Conversion "densify_pts must be between 0-10000.") := by
  have c : ¬ ((decide ((0 : ℤ) ≤ n) && decide (n ≤ (10000 : ℤ))) = true) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]; omega
  unfold Proj.bounds
  rw [if_pos c]
  rfl

/-- A transform that does nothing gives the box back unchanged. -/
theorem BoundsP.noop_box (p : Proj ℝ) (d : Direction) (mn mx : Array ℝ) (n : ℤ) (dims : bounds.Dims)
    (h0 : 0 ≤ n) (h1 : n ≤ 10000) (hb : ∀ b, p.body = b → b ≠ Body.Single) (hn : Proj.is_noop p = true) :
    Proj.bounds p d mn mx n dims = .ok (mn, mx) := by
  have c : (decide ((0 : ℤ) ≤ n) && decide (n ≤ (10000 : ℤ))) = true := by simp [h0, h1]
  unfold Proj.bounds
  cases h : p.body with
  | Single => exact absurd rfl (hb _ h)
  | Native _ =>
    simp only [c, not_true, if_false, Bool.false_eq_true, hn, if_true, bind, Except.bind, pure, Except.pure]
  | Iso _ =>
    simp only [c, not_true, if_false, Bool.false_eq_true, hn, if_true, bind, Except.bind, pure, Except.pure]

/-- A single CRS has no transform: refused. -/
theorem BoundsP.single_refused (p : Proj ℝ) (d : Direction) (mn mx : Array ℝ) (n : ℤ) (dims : bounds.Dims)
    (h0 : 0 ≤ n) (h1 : n ≤ 10000) (hb : p.body = Body.Single) :
    Proj.bounds p d mn mx n dims = .error (ProjError.Conversion "NULL transformation not allowed.") := by
  have c : (decide ((0 : ℤ) ≤ n) && decide (n ≤ (10000 : ℤ))) = true := by simp [h0, h1]
  unfold Proj.bounds
  simp only [c, not_true, if_false, hb, if_true, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw]

/-- A geographic output asks for at least two points per edge. -/
theorem BoundsP.geographic_densify_refused (p : Proj ℝ) (d : Direction) (mn mx : Array ℝ) (n : ℤ)
    (dims : bounds.Dims) (h0 : 0 ≤ n) (h1 : n < 2) (hb : p.body ≠ Body.Single) (hn : Proj.is_noop p = false)
    (hd : Proj.degree_output p d = true) :
    Proj.bounds p d mn mx n dims
      = .error (ProjError.Conversion "densify_pts must be at least 2 if the output is geographic.") := by
  have c : (decide ((0 : ℤ) ≤ n) && decide (n ≤ (10000 : ℤ))) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have u : 0 ≤ n ∧ n ≤ (2 ^ 64 - 1 : ℤ) := ⟨h0, by omega⟩
  unfold Proj.bounds
  cases h : p.body with
  | Single => exact absurd h hb
  | Native _ =>
    simp only [c, not_true, if_false, Bool.false_eq_true, hn, u, and_self, if_true, hd, h1,
      true_and, (show n ≤ 10000 by omega), decide_true, Bool.and_self, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, Except.mapError]
  | Iso _ =>
    simp only [c, not_true, if_false, Bool.false_eq_true, hn, u, and_self, if_true, hd, h1,
      true_and, (show n ≤ 10000 by omega), decide_true, Bool.and_self, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, Except.mapError]

/-- Outside the refused cases and with a projected (not in degrees) box on both sides, `Proj::bounds` is the box
walk of this transform and its opposite, longitude-first on both sides and never geocentric. -/
theorem BoundsP.bounds_is_walk (p : Proj ℝ) (d : Direction) (mn mx : Array ℝ) (n : ℤ) (dims : bounds.Dims)
    (h0 : 0 ≤ n) (h1 : n ≤ 10000) (hb : p.body ≠ Body.Single) (hn : Proj.is_noop p = false)
    (ho : Proj.degree_output p d = false) (hi : Proj.degree_output p (Direction.opposite (α := ℝ) d) = false) :
    Proj.bounds p d mn mx n dims
      = bounds.walk (fun x y z => Proj.map_or_inf p x y z d)
          (fun x y z => Proj.map_or_inf p x y z (Direction.opposite (α := ℝ) d))
          ⟨false, false, bounds.Order.LonLat, bounds.Order.LonLat, false⟩ mn mx n dims := by
  have c : (decide ((0 : ℤ) ≤ n) && decide (n ≤ (10000 : ℤ))) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have u : 0 ≤ n ∧ n ≤ (2 ^ 64 - 1 : ℤ) := ⟨h0, by omega⟩
  unfold Proj.bounds
  cases h : p.body with
  | Single => exact absurd h hb
  | Native _ =>
    simp only [c, not_true, if_false, Bool.false_eq_true, hn, u, and_self, if_true, ho, hi, false_and,
      (show n ≤ 10000 by omega), h0, decide_true, Bool.and_self, bind, Except.bind, pure, Except.pure,
      Except.mapError]
  | Iso _ =>
    simp only [c, not_true, if_false, Bool.false_eq_true, hn, u, and_self, if_true, ho, hi, false_and,
      (show n ≤ 10000 by omega), h0, decide_true, Bool.and_self, bind, Except.bind, pure, Except.pure,
      Except.mapError]

end ProjModel.Gen.proj

namespace ProjModel.Gen.proj.bounds

open ProjModel.Gen.proj (ProjError)

/-- A box with its longitudes reversed is read across the antimeridian only for the longitude axis: reversed
bounds on the latitude axis of a geographic input are refused, in either axis order. -/
theorem BoundsP.walk_latitude_refused (f b : ℝ → ℝ → ℝ → ℝ × ℝ × ℝ) (s : Sides) (x0 y0 z0 x1 y1 z1 : ℝ)
    (n : ℤ) (dims : Dims) (hd : s.degree_input = true)
    (h : (s.input_order = Order.LatLon ∧ x1 < x0) ∨ (s.input_order = Order.LonLat ∧ y1 < y0)) :
    walk f b s #[x0, y0, z0] #[x1, y1, z1] n dims
      = .error (ProjError.Conversion "latitude max < latitude min.") := by
  unfold walk latitude_error
  rcases h with ⟨o, h⟩ | ⟨o, h⟩
  · have o' : s.input_order ≠ Order.LonLat := by rw [o]; decide
    simp only [ProjModel.LotC.idx0, ProjModel.LotC.idx1, ProjModel.LotC.idx2, hd, h, o', ne_eq, not_false_eq_true,
      ProjModel.LotC.num_lt, and_self, if_true, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw]
  · have o' : ¬ s.input_order ≠ Order.LonLat := not_not_intro o
    simp only [ProjModel.LotC.idx0, ProjModel.LotC.idx1, ProjModel.LotC.idx2, hd, o, h, o', ne_eq,
      ProjModel.LotC.num_lt, true_and, if_true, not_true, if_false, bind, Except.bind, pure, Except.pure, throw,
      throwThe, MonadExceptOf.throw]
    split_ifs <;> rfl

end ProjModel.Gen.proj.bounds
