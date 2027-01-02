import ProjProofs.Reals
import ProjModel.Gen.projections.calcofi.s02
import ProjModel.Gen.engine.datum_ops.s00

/-! # `calcofi`: the Mercator ordinate. `datum_ops`: a rotation keeps lengths -/

namespace ProjModel.Gen

open Real

namespace projections.calcofi

private theorem fracPi4_real : (Rs.fracPi4 : ℝ) = π / 4 := by
  show π / (4.0 : ℝ) = π / 4
  norm_num

/-- On a sphere the Mercator ordinate is odd. -/
theorem pb_mercator_neg (phi e : ℝ) : mercator (-phi) e true = -mercator phi e true := by
  unfold mercator
  simp only [ite_true, num_ln, num_tan, fracPi4_real]
  rw [show π / 4 + 0.5 * -phi = π / 2 - (π / 4 + 0.5 * phi) by ring, tan_pi_div_two_sub, log_inv]

end projections.calcofi

namespace engine.datum_ops

/-- The matrix of `+exact` keeps the scalar product of two vectors, so distances and angles, for the two conventions. -/
theorem pb_matvec_exact (rx ry rz : ℝ) (c : Convention) (x y z u v w : ℝ) :
    let m := rotation_matrix rx ry rz .Exact c
    let p := matvec m x y z
    let q := matvec m u v w
    p.1 * q.1 + p.2.1 * q.2.1 + p.2.2 * q.2.2 = x * u + y * v + z * w := by
  have hx := sin_sq_add_cos_sq rx
  have hy := sin_sq_add_cos_sq ry
  have hz := sin_sq_add_cos_sq rz
  have cf : ∀ x y z : ℝ, matvec (rotation_matrix rx ry rz .Exact .CoordinateFrame) x y z =
    (cos ry * cos rz * x + (cos rx * sin rz + sin rx * sin ry * cos rz) * y + (sin rx * sin rz - cos rx * sin ry * cos rz) * z,
      -cos ry * sin rz * x + (cos rx * cos rz - sin rx * sin ry * sin rz) * y + (sin rx * cos rz + cos rx * sin ry * sin rz) * z,
      sin ry * x + -sin rx * cos ry * y + cos rx * cos ry * z) := fun _ _ _ => rfl
  have pv : ∀ x y z : ℝ, matvec (rotation_matrix rx ry rz .Exact .PositionVector) x y z =
    (cos ry * cos rz * x + -cos ry * sin rz * y + sin ry * z,
      (cos rx * sin rz + sin rx * sin ry * cos rz) * x + (cos rx * cos rz - sin rx * sin ry * sin rz) * y + -sin rx * cos ry * z,
      (sin rx * sin rz - cos rx * sin ry * cos rz) * x + (sin rx * cos rz + cos rx * sin ry * sin rz) * y + cos rx * cos ry * z) :=
    fun _ _ _ => rfl
  generalize sin rx = a at *
  generalize cos rx = b at *
  generalize sin ry = c' at *
  generalize cos ry = d at *
  generalize sin rz = e at *
  generalize cos rz = f at *
  cases c
  · dsimp only
    rw [pv, pv]
    dsimp only
    linear_combination (x * u * (e ^ 2 + c' ^ 2 * f ^ 2) + y * v * (f ^ 2 + c' ^ 2 * e ^ 2) + z * w * (d ^ 2) + (x * v + y * u) * (e * f * (1 - c' ^ 2)) + (x * w + z * u) * (-(c' * d * f)) + (y * w + z * v) * (c' * d * e)) * hx +
      (x * u * (f ^ 2) + y * v * (e ^ 2) + z * w * (1) + (x * v + y * u) * (-(e * f))) * hy +
      (x * u * (1) + y * v * (1)) * hz
  · dsimp only
    rw [cf, cf]
    dsimp only
    linear_combination (y * v * (1) + z * w * (1)) * hx +
      (x * u * (1) + y * v * (a ^ 2) + z * w * (b ^ 2) + (y * w + z * v) * (-(a * b))) * hy +
      (x * u * (d ^ 2) + y * v * (b ^ 2 + a ^ 2 * c' ^ 2) + z * w * (a ^ 2 + b ^ 2 * c' ^ 2) + (x * v + y * u) * (a * c' * d) + (x * w + z * u) * (-(b * c' * d)) + (y * w + z * v) * (a * b * (1 - c' ^ 2))) * hz

end engine.datum_ops

end ProjModel.Gen
