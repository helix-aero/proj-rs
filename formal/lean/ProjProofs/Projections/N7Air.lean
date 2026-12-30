import ProjProofs.LemmasC
import ProjModel.Gen.projections.airocean.s01

/-! # `airocean`: which face is taken, and where the point goes -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace ProjModel.Gen.projections.airocean

open LotC

theorem n7_first {ε : Type} (l : List ℤ) (p : ℤ → Bool) (f : ℤ → ℤ → Except ε (ForInStep ℤ))
    (hf : ∀ i r, f i r = if p i = true then .ok (.done i) else .ok (.yield r)) (d : ℤ) :
    forIn l d f = .ok ((l.find? p).getD d) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons, hf, List.find?_cons]
    cases p a with
    | true => rfl
    | false => exact ih

theorem n7_find (p : ℤ → Bool) : ((Rs.rangeI 0 23).toList.find? p = none ∧ ∀ i : ℤ, 0 ≤ i → i < 23 → p i = false) ∨
    ∃ i : ℤ, (Rs.rangeI 0 23).toList.find? p = some i ∧ 0 ≤ i ∧ i < 23 ∧ p i = true ∧ ∀ j, 0 ≤ j → j < i → p j = false := by
  have e : (Rs.rangeI 0 23).toList = (List.range 23).map (fun n : ℕ => (n : ℤ)) := by simp [Rs.rangeI]
  rw [e, List.find?_map]
  cases h : (List.range 23).find? (p ∘ fun n : ℕ => (n : ℤ)) with
  | none =>
    left
    refine ⟨rfl, fun i h0 h1 => ?_⟩
    have := List.find?_eq_none.mp h i.toNat (List.mem_range.mpr (by omega))
    simpa [Int.toNat_of_nonneg h0] using this
  | some n =>
    right
    obtain ⟨h1, h2, h3⟩ := List.find?_range_eq_some.mp h
    refine ⟨n, rfl, by omega, by have := List.mem_range.mp h2; omega, h1, fun j j0 j1 => ?_⟩
    have := h3 j.toNat (by omega)
    simpa [Int.toNat_of_nonneg j0] using this

noncomputable def n7_point (self : Airocean ℝ) (lam phi : ℝ) : Xyz ℝ :=
  ⟨Real.cos (self.to_geocentric phi) * Real.cos lam, Real.cos (self.to_geocentric phi) * Real.sin lam, Real.sin (self.to_geocentric phi)⟩

/-- `Airocean::forward` refuses a point exactly when none of the 23 faces holds it. Else it takes the first face that holds it, goes along
the ray of the point to the plane of that face, and lays the face flat with its matrix. -/
theorem n7_air_forward (self : Airocean ℝ) (lam phi : ℝ) :
    ((∀ i : ℤ, 0 ≤ i → i < 23 → in_face (n7_point self lam phi) (Rs.idx ICO_FACES i) = false) ∧ self.forward lam phi = .error .OutsideDomain) ∨
      ∃ i : ℤ, 0 ≤ i ∧ i < 23 ∧ in_face (n7_point self lam phi) (Rs.idx ICO_FACES i) = true ∧
        (∀ j, 0 ≤ j → j < i → in_face (n7_point self lam phi) (Rs.idx ICO_FACES j) = false) ∧
        ∃ k : ℝ, ∃ q : Xyz ℝ, q = ⟨k * (n7_point self lam phi).x, k * (n7_point self lam phi).y, k * (n7_point self lam phi).z⟩ ∧
          (dot (n7_point self lam phi) (Rs.idx ICO_NORMALS i) ≠ 0 → dot q (Rs.idx ICO_NORMALS i) = dot (Rs.idx ICO_CENTERS i) (Rs.idx ICO_NORMALS i)) ∧
          self.forward lam phi = .ok ((apply (Rs.idx self.ico_air i) q).x, (apply (Rs.idx self.ico_air i) q).y) := by
  have run := n7_first (ε := Gen.engine.TransformError) (Rs.rangeI 0 23).toList (fun i => in_face (n7_point self lam phi) (Rs.idx ICO_FACES i)) _ (fun i r => rfl) 23
  rw [Array.forIn_toList] at run
  unfold Airocean.forward
  rcases n7_find (fun i => in_face (n7_point self lam phi) (Rs.idx ICO_FACES i)) with ⟨h1, h2⟩ | ⟨i, h1, i0, i1, h2, h3⟩
  · refine Or.inl ⟨h2, ?_⟩
    rw [h1] at run
    refine (congrArg (· >>= _) run).trans ?_
    rfl
  · refine Or.inr ⟨i, i0, i1, h2, h3, dot (Rs.idx ICO_CENTERS i) (Rs.idx ICO_NORMALS i) / dot (n7_point self lam phi) (Rs.idx ICO_NORMALS i), _, rfl, ?_, ?_⟩
    · intro h
      have : ∀ (k : ℝ) (p n : Xyz ℝ), dot (⟨k * p.x, k * p.y, k * p.z⟩ : Xyz ℝ) n = k * dot p n := by intro k p n; simp only [dot]; ring
      rw [this, div_mul_cancel₀ _ h]
    · rw [h1] at run
      refine (congrArg (· >>= _) run).trans ?_
      simp only [Option.getD_some, except_bind_ok]
      rw [if_neg (by omega)]
      simp only [except_pure, except_bind_ok]
      have : ∀ x k : ℝ, x - ((1.0 : ℝ) - k) * x = k * x := by intro x k; norm_num; ring
      simp only [apply, this]
      rfl

/-- The angles that `inverse` reads off a direction are those of the direction. -/
theorem n7_angles (x y z N : ℝ) (hN : N = Real.sqrt (x * x + y * y + z * z)) (h : N ≠ 0) :
    ∃ g lam : ℝ, g = Real.arccos (-(z / N)) - Real.pi / 2 ∧ lam = Complex.arg ⟨x / N, y / N⟩ ∧ |g| ≤ Real.pi / 2 ∧
      N * (Real.cos g * Real.cos lam) = x ∧ N * (Real.cos g * Real.sin lam) = y ∧ N * Real.sin g = z := by
  have sq : N * N = x * x + y * y + z * z := by rw [hN]; exact Real.mul_self_sqrt (by nlinarith [mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z])
  have one : (x / N) ^ 2 + (y / N) ^ 2 + (z / N) ^ 2 = 1 := by field_simp; nlinarith [sq]
  have w1 : -1 ≤ -(z / N) := by nlinarith [sq_nonneg (x / N), sq_nonneg (y / N)]
  have w2 : -(z / N) ≤ 1 := by nlinarith [sq_nonneg (x / N), sq_nonneg (y / N)]
  have cg : Real.cos (Real.arccos (-(z / N)) - Real.pi / 2) = ‖(⟨x / N, y / N⟩ : ℂ)‖ := by
    rw [Real.cos_sub_pi_div_two, Real.sin_arccos, Complex.norm_def, Complex.normSq_mk]
    congr 1; nlinarith [one]
  refine ⟨_, _, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rw [abs_le]
    constructor
    · linarith [Real.arccos_nonneg (-(z / N))]
    · linarith [Real.arccos_le_pi (-(z / N))]
  · rw [cg, Complex.norm_mul_cos_arg]; simp only; field_simp
  · rw [cg, Complex.norm_mul_sin_arg]; simp only; field_simp
  · rw [Real.sin_sub_pi_div_two, Real.cos_arccos w1 w2]; field_simp

/-- `Airocean::inverse` refuses a place of the map exactly when none of the 23 flat faces holds it. Else the first face that holds it gives
the point of the solid, by its matrix, and the answer is the longitude and the geocentric latitude of the direction of that point, the
latitude then made geodetic. -/
theorem n7_air_inverse (self : Airocean ℝ) (x y : ℝ) :
    ((∀ i : ℤ, 0 ≤ i → i < 23 → in_face ⟨x, y, 1⟩ (Rs.idx self.air_faces i) = false) ∧ self.inverse x y = .error .OutsideDomain) ∨
      ∃ i : ℤ, 0 ≤ i ∧ i < 23 ∧ in_face ⟨x, y, 1⟩ (Rs.idx self.air_faces i) = true ∧
        (∀ j, 0 ≤ j → j < i → in_face ⟨x, y, 1⟩ (Rs.idx self.air_faces j) = false) ∧
        ∃ s : Xyz ℝ, s = apply (Rs.idx self.air_ico i) ⟨x, y, 0⟩ ∧
          ∃ lam g : ℝ, self.inverse x y = .ok (lam, self.to_geodetic g) ∧
            (Real.sqrt (s.x * s.x + s.y * s.y + s.z * s.z) ≠ 0 → |g| ≤ Real.pi / 2 ∧
              ∃ N : ℝ, 0 < N ∧ N * (Real.cos g * Real.cos lam) = s.x ∧ N * (Real.cos g * Real.sin lam) = s.y ∧ N * Real.sin g = s.z) := by
  have o : (1.0 : ℝ) = 1 := by norm_num
  have run := n7_first (ε := Gen.engine.TransformError) (Rs.rangeI 0 23).toList (fun i => in_face (⟨x, y, 1.0⟩ : Xyz ℝ) (Rs.idx self.air_faces i)) _ (fun i r => rfl) 23
  rw [Array.forIn_toList] at run
  have find := n7_find (fun i => in_face (⟨x, y, 1.0⟩ : Xyz ℝ) (Rs.idx self.air_faces i))
  rw [← o]
  unfold Airocean.inverse
  rcases find with ⟨h1, h2⟩ | ⟨i, h1, i0, i1, h2, h3⟩
  · refine Or.inl ⟨h2, ?_⟩
    rw [h1] at run
    refine (congrArg (· >>= _) run).trans ?_
    rfl
  · refine Or.inr ⟨i, i0, i1, h2, h3, _, rfl, ?_⟩
    rw [h1] at run
    generalize hs : apply (Rs.idx self.air_ico i) ⟨x, y, 0⟩ = s
    refine ⟨Complex.arg ⟨s.x / Real.sqrt (s.x * s.x + s.y * s.y + s.z * s.z), s.y / Real.sqrt (s.x * s.x + s.y * s.y + s.z * s.z)⟩,
      Real.arccos (-(s.z / Real.sqrt (s.x * s.x + s.y * s.y + s.z * s.z))) - Real.pi / 2, ?_, ?_⟩
    · refine (congrArg (· >>= _) run).trans ?_
      simp only [Option.getD_some, except_bind_ok]
      rw [if_neg (by omega)]
      simp only [except_pure, except_bind_ok]
      subst hs
      simp only [apply, mul_zero, add_zero, fracPi2_real]
      rfl
    · intro h
      obtain ⟨g, lam, rfl, rfl, k1, k2, k3, k4⟩ := n7_angles s.x s.y s.z _ rfl h
      exact ⟨k1, _, lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h), k2, k3, k4⟩

end ProjModel.Gen.projections.airocean
