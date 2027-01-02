import ProjProofs.Reals
import ProjModel.Gen.geodesic.s00

/-! # `geodesic`: the end of a line -/

namespace ProjModel.Gen.geodesic

open Real

/-- Over the reals the rounding of small angles changes nothing. -/
theorem pb_ang_round (x : ℝ) : ang_round x = x := by
  unfold ang_round
  simp only [Id.run, pure, num_abs, num_copysign]
  generalize (1.0 : ℝ) / 16.0 = z
  have e : (if z - |x| > 0.0 then z - (z - |x|) else |x|) = |x| := by
    split_ifs
    · exact sub_sub_cancel _ _
    · rfl
  rw [e, abs_abs]
  split_ifs with h
  · rw [abs_of_neg h, neg_neg]
  · rw [abs_of_nonneg (not_lt.mp h)]

/-- `genposition` does not read the end of the line. -/
theorem GeodesicLine.pb_genposition_end (self : GeodesicLine ℝ) (u v x : ℝ) (flags want : ℤ) :
    ({ self with a13 := u, s13 := v } : GeodesicLine ℝ).genposition flags x want = self.genposition flags x want := by
  unfold GeodesicLine.genposition
  dsimp only

/-- `set_distance` stores the distance and the arc `genposition` gives for it, and leaves everything else of the line alone. -/
theorem GeodesicLine.pb_set_distance (self : GeodesicLine ℝ) (s : ℝ) :
    self.set_distance s = { self with s13 := s, a13 := (self.genposition 0 s 0).a12 } := by
  have g := self.pb_genposition_end self.a13 s s 0 0
  unfold GeodesicLine.set_distance
  simp only [Id.run, pure]
  rw [← g]

/-- `set_arc` stores the arc, and the distance `genposition` gives for it when the line can compute one; it leaves everything
else of the line alone. -/
theorem GeodesicLine.pb_set_arc (self : GeodesicLine ℝ) (a : ℝ) :
    self.set_arc a = { self with a13 := a, s13 := (self.set_arc a).s13 } ∧
      (Rs.bitAnd (self.genposition (GEOD_ARCMODE (α := ℝ)) a (GEOD_DISTANCE (α := ℝ))).computed (GEOD_DISTANCE (α := ℝ)) ≠ 0 →
        (self.set_arc a).s13 = (self.genposition (GEOD_ARCMODE (α := ℝ)) a (GEOD_DISTANCE (α := ℝ))).s12) := by
  have g := self.pb_genposition_end a Num.nan a (GEOD_ARCMODE (α := ℝ)) (GEOD_DISTANCE (α := ℝ))
  unfold GeodesicLine.set_arc
  simp only [Id.run, pure, g]
  generalize GeodesicLine.genposition self (GEOD_ARCMODE (α := ℝ)) a (GEOD_DISTANCE (α := ℝ)) = p
  constructor
  · split_ifs <;> rfl
  · intro h
    rw [ite_eq_left h]

/-- Setting the end of a line again forgets the first end. -/
theorem GeodesicLine.pb_set_last (self : GeodesicLine ℝ) (s t a : ℝ) :
    (self.set_distance s).set_distance t = self.set_distance t ∧ (self.set_arc a).set_distance t = self.set_distance t := by
  constructor
  · rw [pb_set_distance self s, pb_set_distance, pb_genposition_end self (self.genposition 0 s 0).a12 s t 0 0, pb_set_distance self t]
  · rw [(self.pb_set_arc a).1, pb_set_distance, pb_genposition_end self a (self.set_arc a).s13 t 0 0, pb_set_distance self t]

/-- `gen_set_distance` is `set_arc` when the arc flag is up, `set_distance` otherwise, whatever the other flags. -/
theorem GeodesicLine.pb_gen_set_distance (self : GeodesicLine ℝ) (flags : ℤ) (x : ℝ) :
    (Rs.bitAnd flags (GEOD_ARCMODE (α := ℝ)) ≠ 0 → self.gen_set_distance flags x = self.set_arc x) ∧
      (Rs.bitAnd flags (GEOD_ARCMODE (α := ℝ)) = 0 → self.gen_set_distance flags x = self.set_distance x) := by
  unfold GeodesicLine.gen_set_distance
  simp only [Id.run, pure]
  constructor <;> intro h
  · rw [ite_eq_left h]
  · rw [ite_eq_right (not_not.mpr h)]

/-- A line drawn between two points ends at the arc the inverse problem found. -/
theorem Geodesic.pb_inverse_line_arc (self : Geodesic ℝ) (lat1 lon1 lat2 lon2 : ℝ) (caps : ℤ) :
    (self.inverse_line lat1 lon1 lat2 lon2 caps).arc = (self.inverse_solution lat1 lon1 lat2 lon2 0).a12 := by
  unfold Geodesic.inverse_line GeodesicLine.arc
  simp only [Id.run, pure]
  have arc : ∀ (l : GeodesicLine ℝ) (a : ℝ), (l.set_arc a).a13 = a := fun l a => by rw [(l.pb_set_arc a).1]
  split_ifs <;> exact arc _ _

end ProjModel.Gen.geodesic
