import ProjProofs.Projections.T3TmercInv
import ProjModel.Gen.tmerc.batch.s04

namespace ProjModel

open Gen.outside

macro "t3_deep" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp (config := { maxDischargeDepth := 12 }) only [
  t3_size_add, t3_size_sub, t3_size_mul, t3_size_div, t3_size_max, t3_size_min, t3_size_neg, t3_size_abs, t3_size_fma,
  t3_size_select, t3_size_splat, t3_size_zero, t3_size_le, t3_size_sin_cos, t3_size_hypot, t3_size_atan2, t3_size_asinh,
  t3_size_adjlon, t3_size_clenshaw, t3_size_gatg, min_self, $ts,*])

section
variable {α : Type} [Num α] {w : Nat}

theorem t3_wise_congr_any {o : Option (Packet α × Packet α)} {os ot : Nat → Option (Packet α × Packet α)}
    (h : t3LaneWise w o os) (e1 : ∀ i < w, os i = ot i) : t3LaneWise w o ot := by
  refine ⟨h.1.trans ⟨?_, ?_⟩, fun u v huv => ?_⟩
  · rintro ⟨i, hi, a⟩; exact ⟨i, hi, (e1 i hi).symm.trans a⟩
  · rintro ⟨i, hi, a⟩; exact ⟨i, hi, (e1 i hi).trans a⟩
  · obtain ⟨a, b, c⟩ := h.2 u v huv
    exact ⟨a, b, fun i hi => (e1 i hi).symm.trans (c i hi)⟩

/-- `tan_ce` of the forward `tmerc`: the number whose `asinh` it takes. -/
def t3TmercTan (t : Gen.tmerc.Tmerc α) (w : Nat) (x y : Packet α) : Packet α :=
  let k := fun v : α => Packet.splat ⟨(w : Int)⟩ v
  let phi := (y.max' (k (-Rs.fracPi2))).min' (k Rs.fracPi2)
  let lam := Gen.simd.kernels.adjlon ⟨(w : Int)⟩ ((Gen.simd.kernels.adjlon ⟨(w : Int)⟩ x).sub (k t.lam0))
  let cn := Gen.tmerc.batch.vector.gatg ⟨(w : Int)⟩ t.cbg phi (phi.add phi).sin_cos.2 (phi.add phi).sin_cos.1
  (lam.sin_cos.1.mul cn.sin_cos.2).mul ((k 1.0).div (cn.sin_cos.1.hypot (cn.sin_cos.2.mul lam.sin_cos.2)))

/-- The packet kernel of the forward `tmerc` is its one-lane kernel, lane by lane, when `asinh` makes the same choice for
the lane as for the whole packet (its series serves only a packet whose lanes are all below 0.15); it refuses the packet
when it refuses a lane. -/
theorem t3_tmerc_forward_rad (t : Gen.tmerc.Tmerc α) (x y : Packet α) (hx : x.lanes.size = w) (hy : y.lanes.size = w)
    (hb : ∀ i < w, t3AllBelow Gen.simd.math.SERIES_LIMIT (t3Cut i 1 (t3TmercTan t w x y))
      = t3AllBelow Gen.simd.math.SERIES_LIMIT (t3TmercTan t w x y)) :
    t3LaneWise w (Gen.tmerc.batch.vector.forward_rad t ⟨(w : Int)⟩ x y)
      (fun i => Gen.tmerc.batch.vector.forward_rad t ⟨((1 : Nat) : Int)⟩ (t3Cut i 1 x) (t3Cut i 1 y)) := by
  unfold Gen.tmerc.batch.vector.forward_rad
  simp only [Id.run, bind, pure]
  have hw : ∀ i < w, i + 1 ≤ w := fun i hi => hi
  refine t3_wise_guard _ _ _ _ (by t3_ksizes [hx, hy]) (fun i hi => by t3_kcuts [(hw i hi),]) (fun _ => ?_)
  refine t3_wise_some _ _ _ _ (by t3_deep [hx, hy]) (by t3_deep [hx, hy]) (fun i hi => ?_)
  have ha := t3_cut_asinh i 1 _ (hb i hi)
  unfold t3TmercTan at ha
  constructor <;>
  t3_kcuts [(hw i hi), ha, t3_cut_gatg _ _ (hw i hi), t3_cut_clenshaw1 _ _ (hw i hi), t3_cut_clenshaw2 _ _ (hw i hi)]

/-- The forward `tmerc` in degrees, lane by lane, under the same hypothesis on `asinh`. -/
theorem t3_tmerc_forward (t : Gen.tmerc.Tmerc α) (x y : Packet α) (hx : x.lanes.size = w) (hy : y.lanes.size = w)
    (hb : ∀ i < w, t3AllBelow Gen.simd.math.SERIES_LIMIT (t3Cut i 1 (t3TmercTan t w
        (x.mul (Packet.splat ⟨(w : Int)⟩ Gen.simd.kernels.DEG_TO_RAD))
        (y.mul (Packet.splat ⟨(w : Int)⟩ Gen.simd.kernels.DEG_TO_RAD))))
      = t3AllBelow Gen.simd.math.SERIES_LIMIT (t3TmercTan t w
        (x.mul (Packet.splat ⟨(w : Int)⟩ Gen.simd.kernels.DEG_TO_RAD))
        (y.mul (Packet.splat ⟨(w : Int)⟩ Gen.simd.kernels.DEG_TO_RAD)))) :
    t3LaneWise w (Gen.tmerc.batch.vector.forward t ⟨(w : Int)⟩ x y)
      (fun i => Gen.tmerc.batch.vector.forward t ⟨((1 : Nat) : Int)⟩ (t3Cut i 1 x) (t3Cut i 1 y)) := by
  refine t3_wise_congr_any (t3_tmerc_forward_rad t _ _ (by t3_sizes [hx]) (by t3_sizes [hy]) hb) (fun i hi => ?_)
  unfold Gen.tmerc.batch.vector.forward
  t3_cuts [t3_cut_splat i 1 hi]

end
end ProjModel
