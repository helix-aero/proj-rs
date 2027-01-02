import ProjProofs.Core.T3Phi2
import ProjModel.Gen.merc.batch.s05
import ProjModel.Gen.merc.batch.s07
import ProjModel.Gen.lcc.batch.s05
import ProjModel.Gen.lcc.batch.s07
import ProjModel.Gen.engine.cart_batch.s04

namespace ProjModel

open Gen.outside

noncomputable section

variable {w : Nat}

theorem t3_wise_congr {o : Option (Packet ℝ × Packet ℝ)} {os ot : Nat → Option (Packet ℝ × Packet ℝ)}
    (h : t3LaneWise w o os) (e1 : ∀ i < w, os i = ot i) : t3LaneWise w o ot := by
  refine ⟨h.1.trans ⟨?_, ?_⟩, fun u v huv => ?_⟩
  · rintro ⟨i, hi, a⟩; exact ⟨i, hi, (e1 i hi).symm.trans a⟩
  · rintro ⟨i, hi, a⟩; exact ⟨i, hi, (e1 i hi).trans a⟩
  · obtain ⟨a, b, c⟩ := h.2 u v huv
    exact ⟨a, b, fun i hi => (e1 i hi).symm.trans (c i hi)⟩

/-- Over `ℝ`, on an ellipsoid whose eccentricity is at most 0.13, the packet kernel of the forward `merc` is its one-lane
kernel, lane by lane; it refuses the packet when it refuses a lane. -/
theorem t3_merc_forward_rad (l : Gen.merc.Mercator ℝ) (e : ℝ) (hm : l.model = .Ellipsoid e) (he : |e| ≤ 0.13)
    (x y : Packet ℝ) (hx : x.lanes.size = w) (hy : y.lanes.size = w) :
    t3LaneWise w (Gen.merc.batch.vector.forward_rad l ⟨(w : Int)⟩ x y)
      (fun i => Gen.merc.batch.vector.forward_rad l ⟨((1 : Nat) : Int)⟩ (t3Cut i 1 x) (t3Cut i 1 y)) := by
  unfold Gen.merc.batch.vector.forward_rad
  simp only [Id.run, bind, pure, hm]
  have hw : ∀ i < w, i + 1 ≤ w := fun i hi => hi
  refine t3_wise_guard _ _ _ _ (by t3_ksizes [hx, hy]) (fun i hi => by t3_kcuts [(hw i hi),]) (fun _ => ?_)
  exact t3_wise_some _ _ _ _ (by t3_ksizes [hx, hy]) (by t3_ksizes [hx, hy])
    (fun i hi => ⟨by t3_kcuts [(hw i hi), t3_cut_tsfn_real i (hw i hi) e he],
      by t3_kcuts [(hw i hi), t3_cut_tsfn_real i (hw i hi) e he]⟩)

theorem t3_merc_forward (l : Gen.merc.Mercator ℝ) (e : ℝ) (hm : l.model = .Ellipsoid e) (he : |e| ≤ 0.13)
    (x y : Packet ℝ) (hx : x.lanes.size = w) (hy : y.lanes.size = w) :
    t3LaneWise w (Gen.merc.batch.vector.forward l ⟨(w : Int)⟩ x y)
      (fun i => Gen.merc.batch.vector.forward l ⟨((1 : Nat) : Int)⟩ (t3Cut i 1 x) (t3Cut i 1 y)) := by
  have h := t3_merc_forward_rad (w := w) l e hm he (x.mul (Packet.splat ⟨(w : Int)⟩ Gen.simd.kernels.DEG_TO_RAD))
    (y.mul (Packet.splat ⟨(w : Int)⟩ Gen.simd.kernels.DEG_TO_RAD)) (by t3_sizes [hx]) (by t3_sizes [hy])
  have e1 : ∀ i < w, Gen.merc.batch.vector.forward_rad l ⟨((1 : Nat) : Int)⟩
        (t3Cut i 1 (x.mul (Packet.splat ⟨(w : Int)⟩ Gen.simd.kernels.DEG_TO_RAD)))
        (t3Cut i 1 (y.mul (Packet.splat ⟨(w : Int)⟩ Gen.simd.kernels.DEG_TO_RAD)))
      = Gen.merc.batch.vector.forward l ⟨((1 : Nat) : Int)⟩ (t3Cut i 1 x) (t3Cut i 1 y) := by
    intro i hi
    unfold Gen.merc.batch.vector.forward
    t3_cuts [t3_cut_splat i 1 hi]
  exact t3_wise_congr h e1

/-- The spherical forward `merc`, on a window of any width: as the ellipsoidal one, when `asinh` makes the same choice
for the lane as for the whole packet (its series serves only a packet whose lanes are all below 0.15). -/
theorem t3_merc_forward_sphere (l : Gen.merc.Mercator ℝ) (hm : l.model = .Sphere)
    (x y : Packet ℝ) (hx : x.lanes.size = w) (hy : y.lanes.size = w)
    (hb : ∀ i < w, t3AllBelow Gen.simd.math.SERIES_LIMIT (t3Cut i 1 ((y.max' (Packet.splat ⟨(w : Int)⟩ (-Rs.fracPi2))).min'
        (Packet.splat ⟨(w : Int)⟩ Rs.fracPi2)).tan)
      = t3AllBelow Gen.simd.math.SERIES_LIMIT ((y.max' (Packet.splat ⟨(w : Int)⟩ (-Rs.fracPi2))).min'
        (Packet.splat ⟨(w : Int)⟩ Rs.fracPi2)).tan) :
    t3LaneWise w (Gen.merc.batch.vector.forward_rad l ⟨(w : Int)⟩ x y)
      (fun i => Gen.merc.batch.vector.forward_rad l ⟨((1 : Nat) : Int)⟩ (t3Cut i 1 x) (t3Cut i 1 y)) := by
  unfold Gen.merc.batch.vector.forward_rad
  simp only [Id.run, bind, pure, hm]
  have hw : ∀ i < w, i + 1 ≤ w := fun i hi => hi
  refine t3_wise_guard _ _ _ _ (by t3_ksizes [hx, hy]) (fun i hi => by t3_kcuts [(hw i hi),]) (fun _ => ?_)
  refine t3_wise_some _ _ _ _ (by t3_ksizes [hx, hy]) (by t3_ksizes [hx, hy])
    (fun i hi => ?_)
  have ha := t3_cut_asinh i 1 _ (hb i hi)
  rw [t3_cut_tan] at ha
  constructor <;> t3_kcuts [(hw i hi), ha]

/-- Over `ℝ`, on a sphere or an ellipsoid of eccentricity below 0.15, the packet kernel of the inverse `merc` on the unit
sphere is its one-lane kernel, lane by lane. -/
theorem t3_merc_inverse_unit (l : Gen.merc.Mercator ℝ) (hm : ∀ e, l.model = .Ellipsoid e → |e| < 0.15)
    (x y : Packet ℝ) (hx : x.lanes.size = w) (hy : y.lanes.size = w) :
    t3LaneWise w (Gen.merc.batch.vector.inverse_unit l ⟨(w : Int)⟩ x y)
      (fun i => Gen.merc.batch.vector.inverse_unit l ⟨((1 : Nat) : Int)⟩ (t3Cut i 1 x) (t3Cut i 1 y)) := by
  unfold Gen.merc.batch.vector.inverse_unit
  simp only [Id.run, bind, pure]
  have hw : ∀ i < w, i + 1 ≤ w := fun i hi => hi
  refine t3_wise_guard _ _ _ _ (by t3_ksizes [hx, hy]) (fun i hi => by t3_kcuts [(hw i hi),]) (fun _ => ?_)
  cases h : l.model with
  | Sphere =>
    exact t3_wise_some _ _ _ _ (by t3_ksizes [hx, hy]) (by t3_ksizes [hx, hy])
      (fun i hi => ⟨by t3_kcuts [(hw i hi), t3_cut_atan_real], by t3_kcuts [(hw i hi), t3_cut_atan_real]⟩)
  | Ellipsoid e =>
    refine t3_wise_some _ _ _ _ (by t3_ksizes [hx, hy]) ?_ (fun i hi => ⟨by t3_kcuts [(hw i hi),], ?_⟩)
    · exact t3_size_phi2 w _ e (by t3_ksizes [hy])
    · dsimp only
      rw [t3_cut_phi2 i (hw i hi) _ e (hm e h) (by t3_ksizes [hy])]
      t3_kcuts [(hw i hi),]

/-- Over `ℝ` the packet kernel of the inverse `cart` is its one-lane kernel, lane by lane; it refuses the packet when it
refuses a lane. -/
theorem t3_cart_inverse (l : Gen.ellipsoid.Ellipsoid ℝ) (x y z : Packet ℝ) (hx : x.lanes.size = w)
    (hy : y.lanes.size = w) (hz : z.lanes.size = w) :
    t3LaneWise3 w (Gen.engine.cart_batch.vector.inverse l ⟨(w : Int)⟩ x y z)
      (fun i => Gen.engine.cart_batch.vector.inverse l ⟨((1 : Nat) : Int)⟩ (t3Cut i 1 x) (t3Cut i 1 y) (t3Cut i 1 z)) := by
  unfold Gen.engine.cart_batch.vector.inverse
  have hw : ∀ i < w, i + 1 ≤ w := fun i hi => hi
  simp only [t3_ite_flip (PacketMask.all (α := ℝ) _ = true) (some _) none]
  refine t3_wise3_guard _ _ _ _ (by t3_ksizes [hx, hy, hz]) (fun i hi => by t3_kcuts [(hw i hi),]) (fun _ => ?_)
  by_cases he : Num.eq (Gen.ellipsoid.Ellipsoid.es' l) (0.0 : ℝ) <;> simp only [he, ite_true, ite_false]
  all_goals
    exact t3_wise3_some _ _ _ _ _ _ (by t3_ksizes [hx, hy, hz]) (by t3_ksizes [hx, hy, hz]) (by t3_ksizes [hx, hy, hz])
      (fun i hi => ⟨by t3_kcuts [(hw i hi), t3_cut_atan_real], by t3_kcuts [(hw i hi), t3_cut_atan_real],
        by t3_kcuts [(hw i hi), t3_cut_atan_real]⟩)

theorem t3_wise_bind {o : Option (Packet ℝ × Packet ℝ)} {os : Nat → Option (Packet ℝ × Packet ℝ)}
    (h : t3LaneWise w o os) (F G : Packet ℝ × Packet ℝ → Packet ℝ × Packet ℝ)
    (hs : ∀ u v, u.lanes.size = w → v.lanes.size = w → (F (u, v)).1.lanes.size = w ∧ (F (u, v)).2.lanes.size = w)
    (hc : ∀ i < w, ∀ u v, u.lanes.size = w → v.lanes.size = w →
      (t3Cut i 1 (F (u, v)).1, t3Cut i 1 (F (u, v)).2) = G (t3Cut i 1 u, t3Cut i 1 v)) :
    t3LaneWise w (o.bind fun r => some (F r)) (fun i => (os i).bind fun r => some (G r)) := by
  obtain ⟨h1, h2⟩ := h
  cases o with
  | none =>
    obtain ⟨i, hi, e⟩ := h1.mp rfl
    refine ⟨⟨fun _ => ⟨i, hi, ?_⟩, fun _ => rfl⟩, by simp⟩
    show (os i).bind _ = none
    rw [e]; rfl
  | some r =>
    obtain ⟨u, v⟩ := r
    obtain ⟨a, b, c⟩ := h2 u v rfl
    have key : ∀ i < w, ((os i).bind fun r => some (G r)) = some (t3Cut i 1 (F (u, v)).1, t3Cut i 1 (F (u, v)).2) := by
      intro i hi; rw [c i hi, hc i hi u v a b]; rfl
    refine ⟨⟨by simp, ?_⟩, ?_⟩
    · rintro ⟨i, hi, e⟩
      have := (key i hi).symm.trans e
      simp at this
    · intro u' v' huv
      have e : F (u, v) = (u', v') := Option.some.inj huv
      have hz := hs u v a b
      rw [e] at hz key
      exact ⟨hz.1, hz.2, key⟩

/-- Over `ℝ` the packet kernel of the inverse `merc` is its one-lane kernel, lane by lane. -/
theorem t3_merc_inverse (l : Gen.merc.Mercator ℝ) (hm : ∀ e, l.model = .Ellipsoid e → |e| < 0.15)
    (x y : Packet ℝ) (hx : x.lanes.size = w) (hy : y.lanes.size = w) :
    t3LaneWise w (Gen.merc.batch.vector.inverse l ⟨(w : Int)⟩ x y)
      (fun i => Gen.merc.batch.vector.inverse l ⟨((1 : Nat) : Int)⟩ (t3Cut i 1 x) (t3Cut i 1 y)) := by
  have h := t3_merc_inverse_unit (w := w) l hm
    ((x.sub (Packet.splat ⟨(w : Int)⟩ l.x0)).div (Packet.splat ⟨(w : Int)⟩ l.a))
    ((y.sub (Packet.splat ⟨(w : Int)⟩ l.y0)).div (Packet.splat ⟨(w : Int)⟩ l.a)) (by t3_sizes [hx]) (by t3_sizes [hy])
  have h2 := t3_wise_bind h
    (fun r => ((Gen.simd.kernels.adjlon ⟨(w : Int)⟩ (r.1.add (Packet.splat ⟨(w : Int)⟩ l.lam0))).mul
      (Packet.splat ⟨(w : Int)⟩ Gen.simd.kernels.RAD_TO_DEG), r.2.mul (Packet.splat ⟨(w : Int)⟩ Gen.simd.kernels.RAD_TO_DEG)))
    (fun r => ((Gen.simd.kernels.adjlon ⟨((1 : Nat) : Int)⟩ (r.1.add (Packet.splat ⟨((1 : Nat) : Int)⟩ l.lam0))).mul
      (Packet.splat ⟨((1 : Nat) : Int)⟩ Gen.simd.kernels.RAD_TO_DEG),
        r.2.mul (Packet.splat ⟨((1 : Nat) : Int)⟩ Gen.simd.kernels.RAD_TO_DEG)))
    (fun u v hu hv => by constructor <;> t3_ksizes [hu, hv])
    (fun i hi u v hu hv => by t3_kcuts [(show i + 1 ≤ w from hi),])
  refine t3_wise_congr h2 (fun i hi => ?_)
  unfold Gen.merc.batch.vector.inverse
  t3_cuts [t3_cut_splat i 1 hi]
  rfl

/-- Over `ℝ`, with an eccentricity of at most 0.13, the packet kernel of the forward `lcc` is its one-lane kernel, lane by
lane; it refuses the packet when it refuses a lane. -/
theorem t3_lcc_forward (l : Gen.lcc.Lcc ℝ) (he : |l.e| ≤ 0.13) (x y : Packet ℝ) (hx : x.lanes.size = w)
    (hy : y.lanes.size = w) :
    t3LaneWise w (Gen.lcc.batch.vector.forward l ⟨(w : Int)⟩ x y)
      (fun i => Gen.lcc.batch.vector.forward l ⟨((1 : Nat) : Int)⟩ (t3Cut i 1 x) (t3Cut i 1 y)) := by
  unfold Gen.lcc.batch.vector.forward
  simp only [Id.run, bind, pure]
  have hw : ∀ i < w, i + 1 ≤ w := fun i hi => hi
  refine t3_wise_guard _ _ _ _ (by t3_ksizes [hx, hy]) (fun i hi => by t3_kcuts [(hw i hi),]) (fun _ => ?_)
  exact t3_wise_some _ _ _ _ (by t3_ksizes [hx, hy]) (by t3_ksizes [hx, hy])
    (fun i hi => ⟨by t3_kcuts [(hw i hi), t3_cut_tsfn_real i (hw i hi) l.e he],
      by t3_kcuts [(hw i hi), t3_cut_tsfn_real i (hw i hi) l.e he]⟩)

/-- Over `ℝ`, with an eccentricity below 0.15, the packet kernel of the inverse `lcc` is its one-lane kernel, lane by
lane; it refuses the packet when it refuses a lane. -/
theorem t3_lcc_inverse (l : Gen.lcc.Lcc ℝ) (he : |l.e| < 0.15) (x y : Packet ℝ) (hx : x.lanes.size = w)
    (hy : y.lanes.size = w) :
    t3LaneWise w (Gen.lcc.batch.vector.inverse l ⟨(w : Int)⟩ x y)
      (fun i => Gen.lcc.batch.vector.inverse l ⟨((1 : Nat) : Int)⟩ (t3Cut i 1 x) (t3Cut i 1 y)) := by
  unfold Gen.lcc.batch.vector.inverse
  simp only [Id.run, bind, pure]
  have hw : ∀ i < w, i + 1 ≤ w := fun i hi => hi
  refine t3_wise_guard _ _ _ _ (by t3_ksizes [hx, hy]) (fun i hi => by t3_kcuts [(hw i hi),]) (fun _ => ?_)
  by_cases hn : l.n < (0.0 : ℝ) <;> simp only [hn, ite_true, ite_false]
  all_goals
    refine t3_wise_guard _ _ _ _ (by rw [t3_size_finite]; exact t3_size_phi2 w _ _ (by t3_ksizes [hx, hy]))
      (fun i hi => by
        rw [t3_cut_finite, t3_cut_phi2 i (hw i hi) _ _ he (by t3_ksizes [hx, hy])]
        t3_kcuts [(hw i hi),]) (fun _ => ?_)
    refine t3_wise_some _ _ _ _ (by t3_ksizes [hx, hy]) ?_ (fun i hi => ⟨by t3_kcuts [(hw i hi),], ?_⟩)
    · rw [t3_size_mul, t3_size_phi2 w _ _ (by t3_ksizes [hx, hy]), t3_size_splat, min_self]
    · rw [t3_cut_mul, t3_cut_phi2 i (hw i hi) _ _ he (by t3_ksizes [hx, hy])]
      t3_kcuts [(hw i hi),]

end
end ProjModel
