import ProjProofs.Reals
import ProjModel.Gen.projections.rouss.s00

/-! # `rouss`: the meridian distance of the Roussilhe projection -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.projections.rouss

open Real

private theorem while_inv {σ : Type} (n : Nat) (init : σ) (f : Nat → σ → Id (ForInStep σ)) (P Q : σ → Prop) (m : σ → Nat)
    (h0 : P init) (hm : m init < n)
    (step : ∀ i s, P s → (∃ s', f i s = .done s' ∧ Q s') ∨ (∃ s', f i s = .yield s' ∧ P s' ∧ m s' < m s)) :
    Q (Id.run (forIn [0:n] init f)) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size]
  have : ∀ (l : List Nat) (s : σ), P s → m s < l.length → Q (Id.run (forIn l s f)) := by
    intro l
    induction l with
    | nil => intro s _ h; simp at h
    | cons a l ih =>
      intro s hs hl
      rw [List.forIn_cons]
      rcases step a s hs with ⟨s', h, hq⟩ | ⟨s', h, hp, hlt⟩
      · rw [h]; exact hq
      · rw [h]; exact ih s' hp (by simp at hl; omega)
  exact this _ _ h0 (by simpa using hm)

/-- The distance in closed form: the series of the table in `sin² phi`, and the term that the ellipsoid adds. -/
theorem Mdist.pb_forward_eq (self : Mdist ℝ) (n : ℕ) (hn : self.coeff.size = n + 1) (hs : n ≤ 1000) (phi : ℝ) :
    self.forward phi = phi * self.big_e - self.es * (sin phi * cos phi) / √(1 - self.es * (sin phi * sin phi)) +
      sin phi * cos phi * ∑ j ∈ Finset.range (n + 1), Rs.idx self.coeff j * (sin phi * sin phi) ^ j := by
  unfold Mdist.forward
  simp only [num_sin, num_cos, num_sqrt, hn]
  rw [show (Int.ofNat (n + 1) - 1 : ℤ) = n by simp]
  rw [show (1.0 : ℝ) = 1 by norm_num]
  refine while_inv Rs.loopFuel _ _
    (fun s : ℤ × ℝ => ∃ k : ℕ, k ≤ n ∧ s.1 = k ∧
      s.2 = ∑ j ∈ Finset.range (n + 1 - k), Rs.idx self.coeff (k + j : ℤ) * (sin phi * sin phi) ^ j)
    (fun s : ℤ × ℝ => phi * self.big_e - self.es * (sin phi * cos phi) / √(1 - self.es * (sin phi * sin phi)) +
        sin phi * cos phi * s.2 = _)
    (fun s : ℤ × ℝ => s.1.toNat) ?_ ?_ ?_
  · exact ⟨n, le_rfl, rfl, by simp⟩
  · simp only [Rs.loopFuel]; omega
  · rintro - ⟨i, u⟩ ⟨k, h1, h2, h3⟩
    dsimp only at h2 h3 ⊢
    subst h2
    by_cases hc : (k : ℤ) > 0
    · right
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      refine ⟨_, by rw [ite_eq_right (not_not.mpr hc)]; rfl, ⟨k, by omega, by push_cast; ring, ?_⟩, by dsimp only; omega⟩
      dsimp only
      rw [show n + 1 - k = (n + 1 - (k + 1)) + 1 by omega, Finset.sum_range_succ', h3, Finset.mul_sum, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [show ((k + 1 : ℕ) : ℤ) + j = k + (j + 1 : ℕ) by push_cast; ring]; ring
      · simp
    · left
      obtain rfl : k = 0 := by omega
      refine ⟨_, by rw [ite_eq_left hc]; rfl, ?_⟩
      rw [h3]
      simp

/-- What the distance adds to `phi E` depends on `sin phi cos phi` and `sin² phi` alone. -/
private theorem forward_form (self : Mdist ℝ) :
    ∃ g : ℝ → ℝ → ℝ, (∀ p s, g (-p) s = -g p s) ∧ (∀ s, g 0 s = 0) ∧
      ∀ phi, self.forward phi = phi * self.big_e + g (sin phi * cos phi) (sin phi * sin phi) := by
  refine ⟨fun p s => -(self.es * p / √(1.0 - self.es * s)) + p * (Id.run (forIn [0:Rs.loopFuel]
    ((Int.ofNat self.coeff.size - 1 : ℤ), Rs.idx self.coeff (Int.ofNat self.coeff.size - 1)) fun _ (r : ℤ × ℝ) =>
      if ¬r.1 > 0 then pure (ForInStep.done (r.1, r.2))
      else pure (ForInStep.yield (r.1 - 1, Rs.idx self.coeff (r.1 - 1) + s * r.2)))).2, ?_, ?_, ?_⟩
  · intro p s; dsimp only; ring
  · intro s; dsimp only; ring
  · intro phi
    unfold Mdist.forward
    simp only [num_sin, num_cos, num_sqrt, Id.run, pure, bind]
    ring

/-- The south mirrors the north. -/
theorem Mdist.pb_forward_neg (self : Mdist ℝ) (phi : ℝ) : self.forward (-phi) = -self.forward phi := by
  obtain ⟨g, h1, -, h⟩ := forward_form self
  rw [h, h, sin_neg, cos_neg, neg_mul (sin phi), h1, neg_mul_neg]
  ring

/-- Half a turn adds `π E`: `E` is the length of the quarter of meridian over `π/2`. -/
theorem Mdist.pb_forward_add_pi (self : Mdist ℝ) (phi : ℝ) : self.forward (phi + π) = self.forward phi + π * self.big_e := by
  obtain ⟨g, -, -, h⟩ := forward_form self
  rw [h, h, sin_add_pi, cos_add_pi, neg_mul_neg, neg_mul_neg]
  ring

/-- The equator is the origin, and the pole is at `π/2 E`, whatever the series. -/
theorem Mdist.pb_forward_pole (self : Mdist ℝ) : self.forward 0 = 0 ∧ self.forward (π / 2) = π / 2 * self.big_e := by
  obtain ⟨g, -, h0, h⟩ := forward_form self
  constructor
  · rw [h, sin_zero, zero_mul, zero_mul, h0, add_zero]
  · rw [h, cos_pi_div_two, mul_zero, h0, add_zero]

/-- On a sphere of radius 1 the distance is the latitude. -/
theorem Mdist.pb_sphere (phi : ℝ) : (Mdist.new (0 : ℝ)).forward phi = phi := by
  have key : (Mdist.new (0 : ℝ)).es = 0 ∧ (Mdist.new (0 : ℝ)).big_e = 1 ∧ (Mdist.new (0 : ℝ)).coeff = #[0] := by
    unfold Mdist.new
    dsimp only
    generalize hs : forIn (m := Id) [0:Rs.loopFuel] _ _ = s
    have hq : s.2.2.2.2.2.2.2.1 = 1 ∧ s.2.2.2.2.2.2.2.2.2 = 1 := by
      rw [← hs]
      refine while_inv Rs.loopFuel _ _ (fun s : Array ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℤ => s.1 = Rs.setIdx (Array.replicate (Int.toNat 20) 0) 0 1 ∧ s.2.1 = 0 ∧
        s.2.2.2.2.2.2.2.1 = 1 ∧ s.2.2.2.2.2.2.2.2.1 = 1 ∧ s.2.2.2.2.2.2.2.2.2 = 1)
        (fun s : Array ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℤ => s.2.2.2.2.2.2.2.1 = 1 ∧ s.2.2.2.2.2.2.2.2.2 = 1) (fun _ => 0) ?_ ?_ ?_
      · dsimp only
        norm_num
      · simp [Rs.loopFuel]
      · rintro - ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ ⟨h1, h2, h3, h4, h5⟩
        dsimp only at h1 h2 h3 h4 h5 ⊢
        subst h1 h2 h3 h4 h5
        left
        have e : (1 : ℝ) - Rs.idx (Rs.setIdx (Rs.setIdx (Array.replicate (Int.toNat 20) (0 : ℝ)) 0 1) 1 0) 1 = 1 := by
          simp [Rs.idx, Rs.setIdx]
        refine ⟨_, by rw [ite_eq_right (by norm_num)]; simp only [mul_zero, zero_mul, e, num_eq, ite_true]; rfl, ?_⟩
        exact ⟨rfl, rfl⟩
    obtain ⟨p, q⟩ := hq
    simp only [Id.run, pure, bind, p, q]
    clear hs
    have r : Rs.rangeI 1 1 = #[] := by simp [Rs.rangeI]
    refine ⟨trivial, by norm_num, ?_⟩
    rw [r]
    simp only [← Array.forIn_toList, List.forIn_nil, pure]
    norm_num [Rs.setIdx]
  obtain ⟨a, b, c⟩ := key
  rw [Mdist.pb_forward_eq _ 0 (by rw [c]; rfl) (by norm_num), a, b, c]
  simp [Rs.idx]

end ProjModel.Gen.projections.rouss
