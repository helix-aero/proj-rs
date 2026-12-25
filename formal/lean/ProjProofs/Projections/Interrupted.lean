import ProjProofs.LemmasA
import ProjModel.Gen.projections.interrupted.s02
import ProjModel.Gen.projections.interrupted.s03

/-! # `interrupted`: the gores -/

namespace ProjModel.Gen.projections.interrupted

open Real ProjModel.LotA

/-- The gore that is found is the first whose eastern border is not west of the point, and it is a gore of the list. -/
theorem gore_index_spec (borders : Array ℝ) (v : ℝ) (i : ℤ) (h : gore_index borders v = some i) :
    ∃ k : ℕ, i = k ∧ ∃ hk : k < borders.size, v ≤ borders[k] ∧ ∀ j (hj : j < k), borders[j]'(hj.trans hk) < v := by
  unfold gore_index at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨k, h1, rfl⟩ := h
  rw [Array.findIdx?_eq_some_iff_getElem] at h1
  obtain ⟨hk, h2, h3⟩ := h1
  refine ⟨k, rfl, hk, by simpa using h2, fun j hj => ?_⟩
  have := h3 j hj
  simpa using this

/-- Past the last border there is no gore. -/
theorem gore_index_none (borders : Array ℝ) (v : ℝ) (h : gore_index borders v = none) :
    ∀ k (hk : k < borders.size), borders[k] < v := by
  unfold gore_index at h
  rw [Option.map_eq_none_iff, Array.findIdx?_eq_none_iff] at h
  intro k hk
  have := h borders[k] (Array.getElem_mem hk)
  simpa using this

/-- With borders on the sphere, no longitude past 180 degrees comes out. -/
theorem Interrupted.inverse_range (self : Interrupted ℝ) (x y lam phi : ℝ)
    (hb : ∀ i : ℤ, |Rs.idx self.lam_borders i| ≤ π) (h : Interrupted.inverse self x y = .ok (lam, phi)) : |lam| ≤ π := by
  have hpi := pi_pos
  unfold Interrupted.inverse at h
  match hg : gore_index self.x_borders x with
  | none =>
    simp only [hg, pure_ok, throw_error, ok_bind, lit0] at h
    match hs : self.base.inverse (Gen.engine.Coord.xy ((x - 0) * self.a) (y * self.a)) with
    | .error e => rw [hs] at h; cases h
    | .ok g =>
      rw [hs] at h
      simp only [ok_bind] at h
      split at h
      · cases h
      · next hr =>
        cases h
        rw [not_or, not_lt, not_lt] at hr
        rw [abs_le]; constructor <;> linarith [hr.1, hr.2]
  | some i =>
    simp only [hg, pure_ok, throw_error, ok_bind, lit0, num_pi] at h
    have h1 := abs_le.mp (hb i)
    have h2 := abs_le.mp (hb (i - 1))
    have u1 : (if decide (i + 1 = Int.ofNat self.x_borders.size) = true then π else Rs.idx self.lam_borders i) ≤ π := by
      split
      · exact le_rfl
      · exact h1.2
    have u2 : -π ≤ (if i = 0 then -π else Rs.idx self.lam_borders (i - 1)) := by
      split
      · exact le_rfl
      · exact h2.1
    generalize (if decide (i + 1 = Int.ofNat self.x_borders.size) = true then π else Rs.idx self.lam_borders i) = E at h u1
    generalize (if i = 0 then -π else Rs.idx self.lam_borders (i - 1)) = S at h u2
    match hs : self.base.inverse (Gen.engine.Coord.xy ((x - Rs.idx self.x_centers i) * self.a) (y * self.a)) with
    | .error e => rw [hs] at h; cases h
    | .ok g =>
      rw [hs] at h
      simp only [ok_bind] at h
      split at h
      · cases h
      · next hr =>
        cases h
        rw [not_or, not_lt, not_lt] at hr
        exact abs_le.mpr ⟨u2.trans hr.2, hr.1.trans u1⟩

end ProjModel.Gen.projections.interrupted
