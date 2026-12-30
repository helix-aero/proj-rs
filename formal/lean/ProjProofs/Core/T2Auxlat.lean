import ProjProofs.Core.T2KernelsNewton
import ProjModel.Gen.projmath

/-!
# `auxlat_convert` and the scalar series
-/

namespace ProjModel.T2Kernels
open Gen.outside Gen.simd.kernels

/-- The scalar loop, from any point: `k` coefficients left, at least as many rounds. -/
theorem t2_clenshaw_loop (x : ℝ) (f : Array ℝ) : ∀ (m s n : ℕ) (u v : ℝ), n ≤ m → n ≤ f.size →
    (Id.run (forIn (List.range' s m) (u, v, (n : Int)) fun _ st =>
      if ¬ st.2.2 > 0 then pure (ForInStep.done st)
      else pure (ForInStep.yield (x * st.1 - st.2.1 + Rs.idx f (st.2.2 - 1), st.1, st.2.2 - 1)))).1 =
    ((f.toList.take n).reverse.foldl (fun u k => (x * u.1 + (k - u.2), u.1)) (u, v)).1 := by
  intro m
  induction m with
  | zero =>
    intro s n u v h _
    obtain rfl : n = 0 := by omega
    simp
  | succ m ih =>
    intro s n u v h hf
    rcases n with _ | n
    · rw [List.range'_succ, List.forIn_cons]
      simp
      rfl
    · rw [List.range'_succ, List.forIn_cons]
      have hc : ¬ ¬ ((n + 1 : ℕ) : Int) > 0 := by omega
      have hk : ((n + 1 : ℕ) : Int) - 1 = (n : Int) := by omega
      have hi : Rs.idx f (n : Int) = f.toList[n]'(by simpa using hf) := by
        have : n < f.size := by omega
        simp [Rs.idx, this]
      simp only [ite_eq_right hc, hk, hi]
      have := ih (s + 1) n (x * u - v + f.toList[n]'(by simpa using hf)) u (by omega) (by omega)
      refine this.trans ?_
      rw [List.take_succ_eq_append_getElem (by simpa using hf), List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.foldl_cons]
      congr 3
      ring

theorem t2_clenshaw_rounds (s c : ℝ) (f : Array ℝ) (N : ℕ) (hf : f.size ≤ N) :
    (Id.run do
      let mut u0 := (0.0 : ℝ)
      let mut u1 := (0.0 : ℝ)
      let x := ((2.0 : ℝ) * (c - s)) * (c + s)
      let mut k := Int.ofNat f.size
      for _ in [0:N] do
        if ¬ (k > (0 : Int)) then break
        k := k - (1 : Int)
        let t := ((x * u0) - u1) + (Rs.idx f k)
        u1 := u0
        u0 := t
      return (((2.0 : ℝ) * s) * c) * u0) = 2.0 * s * c *
      (f.toList.reverse.foldl (fun u k => (2.0 * (c - s) * (c + s) * u.1 + (k - u.2), u.1)) (0.0, 0.0)).1 := by
  have := t2_clenshaw_loop (2.0 * (c - s) * (c + s)) f N 0 f.size 0.0 0.0 hf le_rfl
  rw [show f.toList.take f.size = f.toList from List.take_of_length_le (by simp)] at this
  rw [← this]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  rw [show (N - 0 + 1 - 1) / 1 = N by simp]
  rfl

theorem t2_clenshaw (s c : ℝ) (f : Array ℝ) (hf : f.size ≤ Rs.loopFuel) :
    Gen.projmath.clenshaw s c f = 2.0 * s * c *
      (f.toList.reverse.foldl (fun u k => (2.0 * (c - s) * (c + s) * u.1 + (k - u.2), u.1)) (0.0, 0.0)).1 :=
  t2_clenshaw_rounds s c f Rs.loopFuel hf

/-- **`auxlat_convert` is the scalar `auxlat_convert_sincos` on each lane**, over the reals. -/
theorem t2_auxlat_scalar (tok : PacketToken) (z s c f : Array ℝ) (hz : (z.size : Int) = tok.width)
    (hs : s.size = z.size) (hc : c.size = z.size) (hf : f.size ≤ Rs.loopFuel) :
    auxlat_convert tok ⟨z⟩ ⟨s⟩ ⟨c⟩ f =
      ⟨((z.zip s).zip c).map fun p => Gen.projmath.auxlat_convert_sincos p.1.1 p.1.2 p.2 f⟩ := by
  rw [t2_auxlat_convert tok z s c f hz hs hc]
  congr 2
  funext p
  simp only [Gen.projmath.auxlat_convert_sincos, t2_clenshaw _ _ f hf]
  rfl

/-- Over the reals the domain tests mark the lanes within `π / 2 + 1e-12`, and those within 0.97. -/
theorem t2_domains_real (tok : PacketToken) (x : Array ℝ) (h : (x.size : Int) = tok.width) :
    latitude_in_domain tok ⟨x⟩ = ⟨x.map fun y => decide (|y| ≤ Real.pi / 2 + 1.0e-12)⟩ ∧
    asin_in_domain tok ⟨x⟩ = ⟨x.map fun y => decide (|y| ≤ 0.97)⟩ := by
  obtain ⟨h1, h2⟩ := t2_domains tok x h
  refine ⟨?_, h2⟩
  rw [h1]
  congr 2
  funext y
  simp only [num_abs, fracPi2_real]
  rw [← Bool.decide_and]
  congr 1
  apply propext
  refine ⟨fun t => t.2, fun t => ⟨?_, t⟩⟩
  have t' : |y| ≤ Real.pi / 2 + 1.0e-12 := t
  have hp := Real.pi_le_four
  refine t'.trans ?_
  have : Real.pi / 2 + 1.0e-12 ≤ (3 : ℝ) := by norm_num; linarith
  exact this.trans (by norm_num)

end ProjModel.T2Kernels
