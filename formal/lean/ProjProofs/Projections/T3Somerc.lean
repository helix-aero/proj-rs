import ProjProofs.Core.T3SinReal
import ProjProofs.Core.T3Kernels
import ProjModel.Gen.projections.ellip.s04
import ProjModel.Gen.projections.sterea.s04

namespace ProjModel

open Gen.outside

section
variable {α : Type} [Num α] {w : Nat} (i n : Nat)

theorem t3_cut_isometric (h : i + n ≤ w) (p : Packet α) :
    t3Cut i n (Gen.projections.ellip.somerc_batch.vector.isometric ⟨(w : Int)⟩ p)
      = Gen.projections.ellip.somerc_batch.vector.isometric ⟨(n : Int)⟩ (t3Cut i n p) := by
  unfold Gen.projections.ellip.somerc_batch.vector.isometric; t3_kcuts [h,]
theorem t3_size_isometric (p : Packet α) :
    (Gen.projections.ellip.somerc_batch.vector.isometric ⟨(w : Int)⟩ p).lanes.size = min w p.lanes.size := by
  unfold Gen.projections.ellip.somerc_batch.vector.isometric; t3_ksizes [t3_min_idem]

theorem t3_cut_log_ratio (h : i + n ≤ w) (p : Packet α) :
    t3Cut i n (Gen.projections.ellip.somerc_batch.vector.log_ratio ⟨(w : Int)⟩ p)
      = Gen.projections.ellip.somerc_batch.vector.log_ratio ⟨(n : Int)⟩ (t3Cut i n p) := by
  unfold Gen.projections.ellip.somerc_batch.vector.log_ratio; t3_kcuts [h,]
theorem t3_size_log_ratio (p : Packet α) :
    (Gen.projections.ellip.somerc_batch.vector.log_ratio ⟨(w : Int)⟩ p).lanes.size = min w p.lanes.size := by
  unfold Gen.projections.ellip.somerc_batch.vector.log_ratio; t3_ksizes [t3_min_idem]

theorem t3_cut_srat (h : i + n ≤ w) (p : Packet α) (r : α) :
    t3Cut i n (Gen.projections.sterea.sterea_batch.vector.srat ⟨(w : Int)⟩ p r)
      = Gen.projections.sterea.sterea_batch.vector.srat ⟨(n : Int)⟩ (t3Cut i n p) r := by
  unfold Gen.projections.sterea.sterea_batch.vector.srat; t3_kcuts [h,]
theorem t3_size_srat (p : Packet α) (r : α) :
    (Gen.projections.sterea.sterea_batch.vector.srat ⟨(w : Int)⟩ p r).lanes.size = min p.lanes.size w := by
  unfold Gen.projections.sterea.sterea_batch.vector.srat; t3_ksizes []; omega

end

noncomputable section

variable {w : Nat}

/-- Over `ℝ` the packet kernel of the forward `sterea` is its one-lane kernel, lane by lane; it refuses the packet when it
refuses a lane. -/
theorem t3_sterea_forward (l : Gen.projections.sterea.Sterea ℝ) (x y : Packet ℝ) (hx : x.lanes.size = w)
    (hy : y.lanes.size = w) :
    t3LaneWise w (Gen.projections.sterea.Sterea.forward_lanes l ⟨(w : Int)⟩ x y)
      (fun i => Gen.projections.sterea.Sterea.forward_lanes l ⟨((1 : Nat) : Int)⟩ (t3Cut i 1 x) (t3Cut i 1 y)) := by
  unfold Gen.projections.sterea.Sterea.forward_lanes
  simp only [Id.run, bind, pure]
  have hw : ∀ i < w, i + 1 ≤ w := fun i hi => hi
  refine t3_wise_guard _ _ _ _ (by t3_ksizes [hx, hy]) (fun i hi => by t3_kcuts [(hw i hi),]) (fun _ => ?_)
  simp only [t3_ite_flip (PacketMask.all (α := ℝ) _ = true) (some _) none]
  refine t3_wise_guard _ _ _ _ (by t3_ksizes [hx, hy, t3_size_srat])
    (fun i hi => by t3_kcuts [(hw i hi), t3_cut_srat _ _ (hw i hi), t3_cut_atan_real]) (fun _ => ?_)
  exact t3_wise_some _ _ _ _ (by t3_ksizes [hx, hy, t3_size_srat]) (by t3_ksizes [hx, hy, t3_size_srat])
    (fun i hi => ⟨by t3_kcuts [(hw i hi), t3_cut_srat _ _ (hw i hi), t3_cut_atan_real],
      by t3_kcuts [(hw i hi), t3_cut_srat _ _ (hw i hi), t3_cut_atan_real]⟩)

/-- Over `ℝ` the packet kernel of the forward `somerc` is its one-lane kernel, lane by lane; it refuses the packet when it
refuses a lane. -/
theorem t3_somerc_forward (l : Gen.projections.ellip.Somerc ℝ) (x y : Packet ℝ) (hx : x.lanes.size = w)
    (hy : y.lanes.size = w) :
    t3LaneWise w (Gen.projections.ellip.Somerc.forward_lanes l ⟨(w : Int)⟩ x y)
      (fun i => Gen.projections.ellip.Somerc.forward_lanes l ⟨((1 : Nat) : Int)⟩ (t3Cut i 1 x) (t3Cut i 1 y)) := by
  unfold Gen.projections.ellip.Somerc.forward_lanes
  simp only [Id.run, bind, pure]
  have hw : ∀ i < w, i + 1 ≤ w := fun i hi => hi
  refine t3_wise_guard _ _ _ _ (by t3_ksizes [hx, hy]) (fun i hi => by t3_kcuts [(hw i hi),]) (fun _ => ?_)
  refine t3_wise_guard _ _ _ _ (by t3_ksizes [hx, hy, t3_size_isometric, t3_size_log_ratio]) (fun i hi => by
    t3_kcuts [(hw i hi), t3_cut_isometric _ _ (hw i hi), t3_cut_log_ratio _ _ (hw i hi), t3_cut_atan_real]) (fun _ => ?_)
  refine t3_wise_guard _ _ _ _ (by t3_ksizes [hx, hy, t3_size_isometric, t3_size_log_ratio]) (fun i hi => by
    t3_kcuts [(hw i hi), t3_cut_isometric _ _ (hw i hi), t3_cut_log_ratio _ _ (hw i hi), t3_cut_atan_real]) (fun _ => ?_)
  refine t3_wise_guard _ _ _ _ (by t3_ksizes [hx, hy, t3_size_isometric, t3_size_log_ratio]) (fun i hi => by
    t3_kcuts [(hw i hi), t3_cut_isometric _ _ (hw i hi), t3_cut_log_ratio _ _ (hw i hi), t3_cut_atan_real]) (fun _ => ?_)
  simp only [t3_ite_flip (PacketMask.all (α := ℝ) _ = true) (some _) none]
  refine t3_wise_guard _ _ _ _ (by t3_ksizes [hx, hy, t3_size_isometric, t3_size_log_ratio]) (fun i hi => by
    t3_kcuts [(hw i hi), t3_cut_isometric _ _ (hw i hi), t3_cut_log_ratio _ _ (hw i hi), t3_cut_atan_real]) (fun _ => ?_)
  exact t3_wise_some _ _ _ _ (by t3_ksizes [hx, hy, t3_size_isometric, t3_size_log_ratio])
    (by t3_ksizes [hx, hy, t3_size_isometric, t3_size_log_ratio]) (fun i hi => ⟨by
    t3_kcuts [(hw i hi), t3_cut_isometric _ _ (hw i hi), t3_cut_log_ratio _ _ (hw i hi), t3_cut_atan_real], by
    t3_kcuts [(hw i hi), t3_cut_isometric _ _ (hw i hi), t3_cut_log_ratio _ _ (hw i hi), t3_cut_atan_real]⟩)

end
end ProjModel
