import ProjProofs.LemmasC
import ProjProofs.Projections.Chamb
import ProjModel.Gen.projections.chamb.s02

/-! # `chamb`: `build` draws the control triangle on the plane with its spherical side lengths -/

namespace ProjModel.Gen.projections.chamb

open Real LemmasB

theorem range3 : Rs.rangeI 0 3 = #[0, 1, 2] := by
  rw [ProjModel.LotC.rangeI_cons 0 3 (by norm_num), ProjModel.LotC.rangeI_cons (0 + 1) 3 (by norm_num),
    ProjModel.LotC.rangeI_cons (0 + 1 + 1) 3 (by norm_num), ProjModel.LotC.rangeI_nil (0 + 1 + 1 + 1) 3 (by norm_num)]
  rfl

theorem planar {d0 d1 d2 : ℝ} (h0 : d0 ≠ 0) (h2 : d2 ≠ 0) (hv : |1 / 2 * (d0 * d0 + d2 * d2 - d1 * d1) / (d0 * d2)| ≤ 1) :
    (-(1 / 2 * d0) - 1 / 2 * d0) ^ 2 = d0 ^ 2 ∧
    (-(1 / 2 * d0) - (-(1 / 2 * d0) + d2 * cos (arccos (1 / 2 * (d0 * d0 + d2 * d2 - d1 * d1) / (d0 * d2))))) ^ 2 +
      (d2 * sin (arccos (1 / 2 * (d0 * d0 + d2 * d2 - d1 * d1) / (d0 * d2)))) ^ 2 = d2 ^ 2 ∧
    (1 / 2 * d0 - (-(1 / 2 * d0) + d2 * cos (arccos (1 / 2 * (d0 * d0 + d2 * d2 - d1 * d1) / (d0 * d2))))) ^ 2 +
      (d2 * sin (arccos (1 / 2 * (d0 * d0 + d2 * d2 - d1 * d1) / (d0 * d2)))) ^ 2 = d1 ^ 2 := by
  set v := 1 / 2 * (d0 * d0 + d2 * d2 - d1 * d1) / (d0 * d2) with hvd
  obtain ⟨a, b⟩ := abs_le.mp hv
  have c : cos (arccos v) = v := cos_arccos a b
  have s := sin_sq_add_cos_sq (arccos v)
  rw [c] at s ⊢
  have e : 2 * d0 * d2 * v = d0 * d0 + d2 * d2 - d1 * d1 := by rw [hvd]; field_simp
  refine ⟨by ring, by linear_combination d2 ^ 2 * s, by linear_combination d2 ^ 2 * s - e⟩

/-- Every built `chamb` has three stations whose plane positions are a triangle with their stored leg distances as
side lengths (when those satisfy the triangle inequality of the plane), none of them 0. -/
theorem build_triangle (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (h : build (α := ℝ) "chamb" params frame = .ok (some st)) :
    ∃ (self : Chamb ℝ) (a b c : Station ℝ), st = Gen.engine.classic_step frame self.toKernel ∧
      self.station = #[a, b, c] ∧ a.distance ≠ 0 ∧ b.distance ≠ 0 ∧ c.distance ≠ 0 ∧
      (|1 / 2 * (a.distance * a.distance + c.distance * c.distance - b.distance * b.distance) /
          (a.distance * c.distance)| ≤ 1 →
        (a.x - b.x) ^ 2 + (a.y - b.y) ^ 2 = a.distance ^ 2 ∧ (a.x - c.x) ^ 2 + (a.y - c.y) ^ 2 = c.distance ^ 2 ∧
        (b.x - c.x) ^ 2 + (b.y - c.y) ^ 2 = b.distance ^ 2) := by
  unfold build at h
  rw [ite_eq_right (by simp)] at h
  have s0 : ∀ a b c v : Station ℝ, Rs.setIdx #[a, b, c] 0 v = #[v, b, c] := fun _ _ _ _ => rfl
  have s1 : ∀ a b c v : Station ℝ, Rs.setIdx #[a, b, c] 1 v = #[a, v, c] := fun _ _ _ _ => rfl
  have s2 : ∀ a b c v : Station ℝ, Rs.setIdx #[a, b, c] 2 v = #[a, b, v] := fun _ _ _ _ => rfl
  have i0 : ∀ a b c : Station ℝ, Rs.idx #[a, b, c] 0 = a := fun _ _ _ => rfl
  have i1 : ∀ a b c : Station ℝ, Rs.idx #[a, b, c] 1 = b := fun _ _ _ => rfl
  have i2 : ∀ a b c : Station ℝ, Rs.idx #[a, b, c] 2 = c := fun _ _ _ => rfl
  simp only [pure_bind, ProjModel.LotC.except_pure] at h
  obtain ⟨u, hu, h⟩ := ProjModel.LotC.bind_eq_ok h
  have size_u : u.size = 3 := by
    refine ProjModel.LotC.array_inv_e _ _ u _ (fun _ s => s.size = 3) (fun s => s.size = 3)
      (by rw [Array.size_replicate]; rfl) (fun _ h => h) ?_ hu
    intro i hi s t hs ht
    obtain ⟨p, -, ht⟩ := ProjModel.LotC.bind_eq_ok ht
    obtain ⟨q, -, ht⟩ := ProjModel.LotC.bind_eq_ok ht
    cases ht
    simp only [ProjModel.LotC.setIdx_size, hs]
  obtain ⟨w, hw, h⟩ := ProjModel.LotC.bind_eq_ok h
  have inv : w.size = 3 ∧ ∀ j : Int, 0 ≤ j → j < 3 → (Rs.idx w j).distance ≠ 0 := by
    refine ProjModel.LotC.range_inv_e 0 3 (by norm_num) u w _
      (fun i s => s.size = 3 ∧ ∀ j : Int, 0 ≤ j → j < i → (Rs.idx s j).distance ≠ 0)
      (fun s => s.size = 3 ∧ ∀ j : Int, 0 ≤ j → j < 3 → (Rs.idx s j).distance ≠ 0)
      ⟨size_u, fun j a b => by omega⟩ (fun _ h => h) ?_ hw
    rintro i s t i0 i3 ⟨sz, nz⟩ ht
    obtain ⟨leg, -, ht⟩ := ProjModel.LotC.bind_eq_ok ht
    split at ht
    · cases ht
    rename_i ne
    cases ht
    refine ⟨by simp only [ProjModel.LotC.setIdx_size, sz], fun j j0 j1 => ?_⟩
    have hi : i.toNat < s.size := by rw [sz]; omega
    have ne' : leg.1 ≠ 0 := by
      intro e; apply ne; rw [lit0]; exact e
    rw [ProjModel.LotC.idx_setIdx _ _ _ _ i0 j0 (by rw [ProjModel.LotC.setIdx_size]; exact hi)]
    split
    · rename_i e
      rw [ProjModel.LotC.idx_setIdx _ _ _ _ i0 i0 hi, ite_eq_left rfl]
      exact ne'
    · rename_i e
      rw [ProjModel.LotC.idx_setIdx _ _ _ _ i0 j0 hi, ite_eq_right e]
      exact nz j j0 (by omega)
  obtain ⟨szw, nz⟩ := inv
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c : Station ℝ, w = #[a, b, c] := by
    obtain ⟨l⟩ := w
    match l, szw with
    | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
  have na : a.distance ≠ 0 := nz 0 (by norm_num) (by norm_num)
  have nb : b.distance ≠ 0 := nz 1 (by norm_num) (by norm_num)
  have nc : c.distance ≠ 0 := nz 2 (by norm_num) (by norm_num)
  obtain ⟨β, hβ, h⟩ := ProjModel.LotC.bind_eq_ok h
  obtain ⟨β1, -, h⟩ := ProjModel.LotC.bind_eq_ok h
  simp only [i0, i1, i2, s0, s1, s2, num_eq, ProjModel.LotC.except_pure] at h hβ
  injection h with h
  injection h with h
  have bv : β = arccos (1 / 2 * (a.distance * a.distance + c.distance * c.distance - b.distance * b.distance) /
      (a.distance * c.distance)) := by
    match e : lc (α := ℝ) a.distance c.distance b.distance with
    | .error x => rw [e] at hβ; cases hβ
    | .ok r =>
      rw [e] at hβ
      cases hβ
      unfold lc at e
      have := (aacos_spec _ _ e).2
      rw [this]; congr 1
      num_goal
  refine ⟨_, _, _, _, h.symm, rfl, na, nb, nc, fun hv => ?_⟩
  obtain ⟨p1, p2, p3⟩ := planar (d1 := b.distance) na nc hv
  rw [← bv] at p2 p3
  simp only [lit05, lit0]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination p1
  · linear_combination p2
  · linear_combination p3

end ProjModel.Gen.projections.chamb
