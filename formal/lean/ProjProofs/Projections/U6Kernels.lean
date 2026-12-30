import ProjProofs.Reals
import ProjModel.Gen.engine.datum_ops.s01
import ProjModel.Gen.engine.plan.s01
import ProjModel.Gen.lcc.s01
import ProjModel.Gen.merc.s01
import ProjModel.Gen.proj.s01
import ProjModel.Gen.tmerc.s01

/-! # What each projection gives to the GPU, and the numbers at the door of the crate -/

set_option linter.unusedSectionVars false

namespace ProjModel.U6Kernels

open Gen.gpu.program Gen.proj

variable {α : Type} [Num α]

/-- Lambert's conformal conic: the operation of the direction asked, with the constants at the places where the shader reads them: `e`, `n`, `c`, `rho0`, `k0`. It always has one. -/
theorem u6_lcc (l : Gen.lcc.Lcc α) (way : Direction) :
    l.gpu_op way = ⟨if way = .Inverse then .LccInv else .LccFwd, .No, #[l.e, l.n, l.c, l.rho0, l.k0]⟩ ∧ l.gpu_kernel way = some (l.gpu_op way) := by
  cases way <;> exact ⟨rfl, rfl⟩

/-- Mercator: an operation exactly when the model is the sphere, that of the direction asked, with the scale alone; an ellipsoid stays on the processor.
The Mercator of the web is that of a sphere of scale 1. -/
theorem u6_merc (m : Gen.merc.Mercator α) (way : Direction) (web : Gen.engine.datum_ops.WebMerc) :
    (m.model = .Sphere → m.gpu_op way = some ⟨if way = .Inverse then .MercInv else .MercFwd, .No, #[m.k0]⟩) ∧ (m.gpu_op way = none ↔ m.model ≠ .Sphere) ∧
      m.gpu_kernel way = m.gpu_op way ∧
      (m.model = .Sphere → Gen.engine.datum_ops.WebMerc.gpu_kernel web way = ({ m with k0 := 1.0 } : Gen.merc.Mercator α).gpu_op way) := by
  rcases m with ⟨a, k0, lam0, x0, y0, _ | e⟩
  · cases way <;> exact ⟨fun _ => rfl, ⟨fun h => (by cases h), fun h => absurd rfl h⟩, rfl, fun _ => rfl⟩
  · refine ⟨fun h => (by cases h), ⟨fun _ h => (by cases h), fun _ => rfl⟩, rfl, fun h => (by cases h)⟩

/-- Transverse Mercator: the operation of the direction asked, always there. Its constants are `qn`, `zb`, then the four series one after the other; when each has six terms, as the crate makes them,
they start at 2, 8, 14 and 20, where the shader reads them. -/
theorem u6_tmerc (t : Gen.tmerc.Tmerc α) (way : Direction) :
    t.gpu_op way = ⟨if way = .Inverse then .TmercInv else .TmercFwd, .No, #[t.qn, t.zb] ++ t.cbg ++ t.cgb ++ t.gtu ++ t.utg⟩ ∧ t.gpu_kernel way = some (t.gpu_op way) ∧
      (t.cbg.size = 6 → t.cgb.size = 6 → t.gtu.size = 6 → t.utg.size = 6 → (t.gpu_op way).constants.size = 26 ∧ ∀ i < 6,
        (t.gpu_op way).constants[2 + i]? = t.cbg[i]? ∧ (t.gpu_op way).constants[8 + i]? = t.cgb[i]? ∧
          (t.gpu_op way).constants[14 + i]? = t.gtu[i]? ∧ (t.gpu_op way).constants[20 + i]? = t.utg[i]?) := by
  have e : t.gpu_op way = ⟨if way = .Inverse then .TmercInv else .TmercFwd, .No, #[t.qn, t.zb] ++ t.cbg ++ t.cgb ++ t.gtu ++ t.utg⟩ := by
    unfold Gen.tmerc.Tmerc.gpu_op
    dsimp only
    rw [← Array.forIn_toList]
    simp only [List.forIn_cons, List.forIn_nil]
    rfl
  refine ⟨e, rfl, fun h1 h2 h3 h4 => ?_⟩
  rw [e]
  dsimp only
  refine ⟨by simp [h1, h2, h3, h4], fun i hi => ⟨?_, ?_, ?_, ?_⟩⟩
  · simp only [Array.getElem?_append, Array.size_append, h1, h2, h3, List.size_toArray, List.length_cons, List.length_nil]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
    congr 1; omega
  · simp only [Array.getElem?_append, Array.size_append, h1, h2, h3, List.size_toArray, List.length_cons, List.length_nil]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
    congr 1; omega
  · simp only [Array.getElem?_append, Array.size_append, h1, h2, h3, List.size_toArray, List.length_cons, List.length_nil]
    rw [ite_eq_left (by omega), ite_eq_right (by omega)]
    congr 1; omega
  · simp only [Array.getElem?_append, Array.size_append, h1, h2, h3, List.size_toArray, List.length_cons, List.length_nil]
    rw [ite_eq_right (by omega)]
    congr 1; omega

/-- A step that only moves and scales the axes becomes an operation exactly when its first two rows read `x` and `y`, in this order or the other: it is then added at the end of the program,
with the exchange said and the two factors. Otherwise the answer is no and the program is as it was. What the shader does with it, factor times axis after the exchange, is `x` and `y` of the step. -/
theorem u6_lower (a : Gen.engine.plan.Affine α) (program : GpuProgram α) :
    (Rs.idx a.src 0 = 0 → Rs.idx a.src 1 = 1 → a.lower_gpu program = (true, ⟨program.ops.push ⟨.Affine, .No, #[Rs.idx a.mul 0, Rs.idx a.mul 1]⟩⟩)) ∧
      (Rs.idx a.src 0 = 1 → Rs.idx a.src 1 = 0 → a.lower_gpu program = (true, ⟨program.ops.push ⟨.Affine, .Yes, #[Rs.idx a.mul 0, Rs.idx a.mul 1]⟩⟩)) ∧
      ((a.lower_gpu program).1 = false ↔ ¬ (Rs.idx a.src 0 = 0 ∧ Rs.idx a.src 1 = 1) ∧ ¬ (Rs.idx a.src 0 = 1 ∧ Rs.idx a.src 1 = 0)) ∧
      ((a.lower_gpu program).1 = false → (a.lower_gpu program).2 = program) := by
  have i0 : Rs.idx #[Rs.idx a.src (0 : ℤ), Rs.idx a.src (1 : ℤ)] 0 = Rs.idx a.src 0 := rfl
  have i1 : Rs.idx #[Rs.idx a.src (0 : ℤ), Rs.idx a.src (1 : ℤ)] 1 = Rs.idx a.src 1 := rfl
  have sz : #[Rs.idx a.src (0 : ℤ), Rs.idx a.src (1 : ℤ)].size = 2 := rfl
  unfold Gen.engine.plan.Affine.lower_gpu
  dsimp only
  simp only [i0, i1, sz, true_and]
  by_cases h : Rs.idx a.src 0 = 0 ∧ Rs.idx a.src 1 = 1
  · rw [ite_eq_left h]
    refine ⟨fun _ _ => rfl, fun c => absurd (h.1.symm.trans c) (by norm_num), ⟨fun c => (by cases c), fun c => absurd h c.1⟩, fun c => (by cases c)⟩
  · rw [ite_eq_right h]
    by_cases k : Rs.idx a.src 0 = 1 ∧ Rs.idx a.src 1 = 0
    · rw [ite_eq_left k]
      refine ⟨fun c d => absurd ⟨c, d⟩ h, fun _ _ => rfl, ⟨fun c => (by cases c), fun c => absurd k c.2⟩, fun c => (by cases c)⟩
    · rw [ite_eq_right k]
      exact ⟨fun c d => absurd ⟨c, d⟩ h, fun c d => absurd ⟨c, d⟩ k, ⟨fun _ => ⟨h, k⟩, fun _ => rfl⟩, fun _ => rfl⟩

/-- By definition: a pair holds its two numbers in order; an `f64` goes in and out as it is, and an `f32` goes in as it is and comes out rounded to 32 bits. None is ever refused. -/
theorem u6_numbers (x y : α) (p : α × α) :
    TT_x (TT_from_xy x y) = x ∧ TT_y (TT_from_xy x y) = y ∧ TT_from_xy (TT_x p) (TT_y p) = p ∧
      f64_into_f64 x = .ok x ∧ f64_from_f64 x = .ok x ∧ f32_into_f64 x = .ok x ∧ f32_from_f64 x = .ok (Num.toF32 x) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end ProjModel.U6Kernels
