import ProjProofs.LemmasB
import ProjProofs.LemmasC
import ProjModel.Gen.projections.interrupt.s02

/-! # `imoll`, `imoll_o`: the lobes `new` stores have no gap along their seams -/

namespace ProjModel.Gen.projections.interrupt

open Real LemmasB ProjModel.LotC

/-- Easting of lobe `k` of `zs` at `(lam, phi)`. -/
noncomputable def eastE7 (zs : Array (Zone ℝ)) (k : ℤ) (lam phi : ℝ) : ℝ := (zone_forward (Rs.idx zs k) lam phi).1

theorem idx_shiftE7 (zs : Array (Zone ℝ)) (from' onto k : ℤ) (lam pf po : ℝ) (hf : 0 ≤ from') (hk : 0 ≤ k)
    (h : from'.toNat < zs.size) (ne : from' ≠ k) :
    Rs.idx (shift_to zs from' onto lam pf po) k = Rs.idx zs k := by
  show Rs.idx (Rs.setIdx zs from' _) k = _
  rw [idx_setIdx _ _ _ _ hf hk h, if_neg ne]

theorem size_shiftE7 (zs : Array (Zone ℝ)) (from' onto : ℤ) (lam pf po : ℝ) :
    (shift_to zs from' onto lam pf po).size = zs.size := by
  show (Rs.setIdx zs from' _).size = _
  rw [setIdx_size]

theorem east_shift_keepE7 (zs : Array (Zone ℝ)) (from' onto k : ℤ) (lam pf po l p : ℝ) (hf : 0 ≤ from') (hk : 0 ≤ k)
    (h : from'.toNat < zs.size) (ne : from' ≠ k) :
    eastE7 (shift_to zs from' onto lam pf po) k l p = eastE7 zs k l p := by
  unfold eastE7; rw [idx_shiftE7 _ _ _ _ _ _ _ hf hk h ne]

/-- The lobe just shifted meets the one it was shifted onto. -/
theorem east_shift_meetsE7 (zs : Array (Zone ℝ)) (from' onto : ℤ) (lam pf po : ℝ) (hf : 0 ≤ from')
    (h : from'.toNat < zs.size) :
    eastE7 (shift_to zs from' onto lam pf po) from' lam pf = eastE7 zs onto lam po := by
  have key : ∀ (z : Zone ℝ) (d : ℝ), (zone_forward { z with x0 := z.x0 + d } lam pf).1 = (zone_forward z lam pf).1 + d := by
    intro z d
    have e : ∀ z : Zone ℝ, (zone_forward z lam pf).1 =
        (if z.moll = true then sphere2.mollweide_forward (lam - z.lam0) pf
          else ((lam - z.lam0) * Num.cos pf, pf)).1 + z.x0 := fun _ => rfl
    rw [e, e]
    exact (add_assoc _ _ _).symm
  unfold eastE7
  have s : Rs.idx (shift_to zs from' onto lam pf po) from' =
      { Rs.idx zs from' with x0 := (Rs.idx zs from').x0 +
        ((zone_forward (Rs.idx zs onto) lam po).1 - (zone_forward (Rs.idx zs from') lam pf).1) } := by
    show Rs.idx (Rs.setIdx zs from' _) from' = _
    rw [idx_setIdx _ _ _ _ hf hf h, if_pos rfl]
    rfl
  rw [s, key]
  exact add_sub_cancel _ _

/-- The five seams of `igh`-style Mollweide `imoll`: at each cut meridian the two lobes give the same easting, `1e-10`
rad on each side of the equator. -/
theorem Imoll.new_seamsE7 :
    let z := (Imoll.new : Imoll ℝ).zones
    eastE7 z 2 (deg (-160.0)) (-EPS) = eastE7 z 0 (deg (-160.0)) EPS ∧
    eastE7 z 1 (deg (-40.0)) EPS = eastE7 z 0 (deg (-40.0)) EPS ∧
    eastE7 z 3 (deg (-100.0)) (-EPS) = eastE7 z 0 (deg (-100.0)) EPS ∧
    eastE7 z 4 (deg (-20.0)) (-EPS) = eastE7 z 1 (deg (-20.0)) EPS ∧
    eastE7 z 5 (deg 80.0) (-EPS) = eastE7 z 1 (deg 80.0) EPS := by
  intro z
  have hz' : z = (shift_to (shift_to (shift_to (shift_to (shift_to (#[lobe true (-100.0) 0.0, lobe true 30.0 0.0, lobe true (-160.0) 0.0,
    lobe true (-60.0) 0.0, lobe true 20.0 0.0, lobe true 140.0 0.0] : Array (Zone ℝ)) 2 0 (deg (-160.0)) (-EPS) EPS) 1 0 (deg (-40.0)) EPS EPS) 3 0 (deg (-100.0)) (-EPS) EPS) 4 1 (deg (-20.0)) (-EPS) EPS) 5 1 (deg 80.0) (-EPS) EPS) := by
    show (Imoll.new : Imoll ℝ).zones = _
    unfold Imoll.new
    rfl
  obtain ⟨z0, h0⟩ : ∃ z0 : Array (Zone ℝ), z0 = #[lobe true (-100.0) 0.0, lobe true 30.0 0.0, lobe true (-160.0) 0.0,
    lobe true (-60.0) 0.0, lobe true 20.0 0.0, lobe true 140.0 0.0] := ⟨_, rfl⟩
  rw [← h0] at hz'
  obtain ⟨z1, h1⟩ : ∃ y, y = shift_to z0 2 0 (deg (-160.0)) (-EPS) EPS := ⟨_, rfl⟩
  rw [← h1] at hz'
  obtain ⟨z2, h2⟩ : ∃ y, y = shift_to z1 1 0 (deg (-40.0)) EPS EPS := ⟨_, rfl⟩
  rw [← h2] at hz'
  obtain ⟨z3, h3⟩ : ∃ y, y = shift_to z2 3 0 (deg (-100.0)) (-EPS) EPS := ⟨_, rfl⟩
  rw [← h3] at hz'
  obtain ⟨z4, h4⟩ : ∃ y, y = shift_to z3 4 1 (deg (-20.0)) (-EPS) EPS := ⟨_, rfl⟩
  rw [← h4] at hz'
  obtain ⟨z5, h5⟩ : ∃ y, y = shift_to z4 5 1 (deg 80.0) (-EPS) EPS := ⟨_, rfl⟩
  rw [← h5] at hz'
  have n0 : z0.size = 6 := by rw [h0]; rfl
  have n1 : z1.size = 6 := by rw [h1, size_shiftE7, n0]
  have n2 : z2.size = 6 := by rw [h2, size_shiftE7, n1]
  have n3 : z3.size = 6 := by rw [h3, size_shiftE7, n2]
  have n4 : z4.size = 6 := by rw [h4, size_shiftE7, n3]
  have keep : ∀ (zs : Array (Zone ℝ)) (f o k : ℤ) (lam pf po l p : ℝ), zs.size = 6 → 0 ≤ f → f < 6 → 0 ≤ k → f ≠ k →
      eastE7 (shift_to zs f o lam pf po) k l p = eastE7 zs k l p := fun zs f o k lam pf po l p hs a b c d =>
    east_shift_keepE7 zs f o k lam pf po l p a c (by omega) d
  have meet : ∀ (zs : Array (Zone ℝ)) (f o : ℤ) (lam pf po : ℝ), zs.size = 6 → 0 ≤ f → f < 6 →
      eastE7 (shift_to zs f o lam pf po) f lam pf = eastE7 zs o lam po := fun zs f o lam pf po hs a b =>
    east_shift_meetsE7 zs f o lam pf po a (by omega)
  rw [hz']
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals simp (disch := first | omega | (simp only [size_shiftE7]; exact n0)) only [h5, h4, h3, h2, h1, keep, meet]

/-- The five seams of `imoll_o`, the ocean layout. -/
theorem ImollO.new_seamsE7 :
    let z := (ImollO.new : ImollO ℝ).zones
    eastE7 z 1 (deg (-90.0)) EPS = eastE7 z 0 (deg (-90.0)) EPS ∧
    eastE7 z 2 (deg 60.0) EPS = eastE7 z 1 (deg 60.0) EPS ∧
    eastE7 z 3 (deg (-180.0)) (-EPS) = eastE7 z 0 (deg (-180.0)) EPS ∧
    eastE7 z 4 (deg (-60.0)) (-EPS) = eastE7 z 1 (deg (-60.0)) EPS ∧
    eastE7 z 5 (deg 90.0) (-EPS) = eastE7 z 2 (deg 90.0) EPS := by
  intro z
  have hz' : z = (shift_to (shift_to (shift_to (shift_to (shift_to (#[lobe true (-140.0) 0.0, lobe true (-10.0) 0.0, lobe true 130.0 0.0,
    lobe true (-110.0) 0.0, lobe true 20.0 0.0, lobe true 150.0 0.0] : Array (Zone ℝ)) 1 0 (deg (-90.0)) EPS EPS) 2 1 (deg 60.0) EPS EPS) 3 0 (deg (-180.0)) (-EPS) EPS) 4 1 (deg (-60.0)) (-EPS) EPS) 5 2 (deg 90.0) (-EPS) EPS) := by
    show (ImollO.new : ImollO ℝ).zones = _
    unfold ImollO.new
    rfl
  obtain ⟨z0, h0⟩ : ∃ z0 : Array (Zone ℝ), z0 = #[lobe true (-140.0) 0.0, lobe true (-10.0) 0.0, lobe true 130.0 0.0,
    lobe true (-110.0) 0.0, lobe true 20.0 0.0, lobe true 150.0 0.0] := ⟨_, rfl⟩
  rw [← h0] at hz'
  obtain ⟨z1, h1⟩ : ∃ y, y = shift_to z0 1 0 (deg (-90.0)) EPS EPS := ⟨_, rfl⟩
  rw [← h1] at hz'
  obtain ⟨z2, h2⟩ : ∃ y, y = shift_to z1 2 1 (deg 60.0) EPS EPS := ⟨_, rfl⟩
  rw [← h2] at hz'
  obtain ⟨z3, h3⟩ : ∃ y, y = shift_to z2 3 0 (deg (-180.0)) (-EPS) EPS := ⟨_, rfl⟩
  rw [← h3] at hz'
  obtain ⟨z4, h4⟩ : ∃ y, y = shift_to z3 4 1 (deg (-60.0)) (-EPS) EPS := ⟨_, rfl⟩
  rw [← h4] at hz'
  obtain ⟨z5, h5⟩ : ∃ y, y = shift_to z4 5 2 (deg 90.0) (-EPS) EPS := ⟨_, rfl⟩
  rw [← h5] at hz'
  have n0 : z0.size = 6 := by rw [h0]; rfl
  have n1 : z1.size = 6 := by rw [h1, size_shiftE7, n0]
  have n2 : z2.size = 6 := by rw [h2, size_shiftE7, n1]
  have n3 : z3.size = 6 := by rw [h3, size_shiftE7, n2]
  have n4 : z4.size = 6 := by rw [h4, size_shiftE7, n3]
  have keep : ∀ (zs : Array (Zone ℝ)) (f o k : ℤ) (lam pf po l p : ℝ), zs.size = 6 → 0 ≤ f → f < 6 → 0 ≤ k → f ≠ k →
      eastE7 (shift_to zs f o lam pf po) k l p = eastE7 zs k l p := fun zs f o k lam pf po l p hs a b c d =>
    east_shift_keepE7 zs f o k lam pf po l p a c (by omega) d
  have meet : ∀ (zs : Array (Zone ℝ)) (f o : ℤ) (lam pf po : ℝ), zs.size = 6 → 0 ≤ f → f < 6 →
      eastE7 (shift_to zs f o lam pf po) f lam pf = eastE7 zs o lam po := fun zs f o lam pf po hs a b =>
    east_shift_meetsE7 zs f o lam pf po a (by omega)
  rw [hz']
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals simp (disch := first | omega | (simp only [size_shiftE7]; exact n0)) only [h5, h4, h3, h2, h1, keep, meet]

end ProjModel.Gen.projections.interrupt
