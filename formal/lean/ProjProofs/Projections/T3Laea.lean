import ProjProofs.Core.T3Kernels
import ProjModel.Gen.projections.laea.s04
import ProjModel.Gen.projections.laea.s03
import ProjModel.Gen.engine.datum_ops.helmert_batch.s01
import ProjModel.Gen.engine.cart_batch.s04

namespace ProjModel

open Gen.outside

section
variable {α : Type} [Num α] {w : Nat}

/-- The packet kernel of the forward `laea` is its one-lane kernel, lane by lane; it refuses the packet when it refuses a lane. -/
theorem t3_laea_forward (l : Gen.projections.laea.Laea α) (x y : Packet α) (hx : x.lanes.size = w) (hy : y.lanes.size = w) :
    t3LaneWise w (Gen.projections.laea.Laea.forward_lanes l ⟨(w : Int)⟩ x y)
      (fun i => Gen.projections.laea.Laea.forward_lanes l ⟨((1 : Nat) : Int)⟩ (t3Cut i 1 x) (t3Cut i 1 y)) := by
  unfold Gen.projections.laea.Laea.forward_lanes
  simp only [Id.run, bind, pure]
  have hw : ∀ i < w, i + 1 ≤ w := fun i hi => hi
  cases l.mode <;>
  · refine t3_wise_guard _ _ _ _ (by t3_ksizes [hx, hy]) (fun i hi => by t3_kcuts [(hw i hi),]) (fun _ => ?_)
    refine t3_wise_guard _ _ _ _ (by t3_ksizes [hx, hy]) (fun i hi => by t3_kcuts [(hw i hi),]) (fun _ => ?_)
    simp only [t3_ite_flip (PacketMask.all (α := α) _ = true) (some _) none]
    refine t3_wise_guard _ _ _ _ (by t3_ksizes [hx, hy]) (fun i hi => by t3_kcuts [(hw i hi),]) (fun _ => ?_)
    exact t3_wise_some _ _ _ _ (by t3_ksizes [hx, hy]) (by t3_ksizes [hx, hy])
      (fun i hi => ⟨by t3_kcuts [(hw i hi),], by t3_kcuts [(hw i hi),]⟩)

/-- The packet kernel of the inverse `laea` is its one-lane kernel, lane by lane; it refuses the packet when it refuses a lane. -/
theorem t3_laea_inverse (l : Gen.projections.laea.Laea α) (x y : Packet α) (hx : x.lanes.size = w) (hy : y.lanes.size = w) :
    t3LaneWise w (Gen.projections.laea.Laea.inverse_lanes l ⟨(w : Int)⟩ x y)
      (fun i => Gen.projections.laea.Laea.inverse_lanes l ⟨((1 : Nat) : Int)⟩ (t3Cut i 1 x) (t3Cut i 1 y)) := by
  unfold Gen.projections.laea.Laea.inverse_lanes
  simp only [Id.run, bind, pure]
  have hw : ∀ i < w, i + 1 ≤ w := fun i hi => hi
  cases l.mode <;>
  · refine t3_wise_guard _ _ _ _ (by t3_ksizes [hx, hy]) (fun i hi => by t3_kcuts [(hw i hi),]) (fun _ => ?_)
    refine t3_wise_guard _ _ _ _ (by t3_ksizes [hx, hy]) (fun i hi => by t3_kcuts [(hw i hi),]) (fun _ => ?_)
    simp only [t3_ite_flip (PacketMask.all (α := α) _ = true) (some _) none]
    refine t3_wise_guard _ _ _ _ (by t3_ksizes [hx, hy]) (fun i hi => by t3_kcuts [(hw i hi),]) (fun _ => ?_)
    exact t3_wise_some _ _ _ _ (by t3_ksizes [hx, hy]) (by t3_ksizes [hx, hy])
      (fun i hi => ⟨by t3_kcuts [(hw i hi),], by t3_kcuts [(hw i hi),]⟩)

/-- The packet kernel of `cart` is its one-lane kernel, lane by lane; it refuses the packet when it refuses a lane. -/
theorem t3_cart_forward (l : Gen.ellipsoid.Ellipsoid α) (x y z : Packet α) (hx : x.lanes.size = w)
    (hy : y.lanes.size = w) (hz : z.lanes.size = w) :
    t3LaneWise3 w (Gen.engine.cart_batch.vector.forward l ⟨(w : Int)⟩ x y z)
      (fun i => Gen.engine.cart_batch.vector.forward l ⟨((1 : Nat) : Int)⟩ (t3Cut i 1 x) (t3Cut i 1 y) (t3Cut i 1 z)) := by
  unfold Gen.engine.cart_batch.vector.forward
  simp only [Id.run, bind, pure]
  have hw : ∀ i < w, i + 1 ≤ w := fun i hi => hi
  refine t3_wise3_guard _ _ _ _ (by t3_ksizes [hx, hy, hz]) (fun i hi => by t3_kcuts [(hw i hi),]) (fun _ => ?_)
  by_cases he : Num.eq (Gen.ellipsoid.Ellipsoid.es' l) (0.0 : α) <;> simp only [he, ite_true, ite_false]
  all_goals
    exact t3_wise3_some _ _ _ _ _ _ (by t3_ksizes [hx, hy, hz]) (by t3_ksizes [hx, hy, hz]) (by t3_ksizes [hx, hy, hz])
      (fun i hi => ⟨by t3_kcuts [(hw i hi),], by t3_kcuts [(hw i hi),], by t3_kcuts [(hw i hi),]⟩)

theorem t3_helmert_forward (l : Gen.engine.datum_ops.helmert_batch.Forward α) (x y z : Packet α) (hx : x.lanes.size = w)
    (hy : y.lanes.size = w) (hz : z.lanes.size = w) :
    t3LaneWise3 w (Gen.engine.datum_ops.helmert_batch.Forward.lanes l ⟨(w : Int)⟩ x y z)
      (fun i => Gen.engine.datum_ops.helmert_batch.Forward.lanes l ⟨((1 : Nat) : Int)⟩ (t3Cut i 1 x) (t3Cut i 1 y)
        (t3Cut i 1 z)) := by
  unfold Gen.engine.datum_ops.helmert_batch.Forward.lanes
  have hw : ∀ i < w, i + 1 ≤ w := fun i hi => hi
  exact t3_wise3_some _ _ _ _ _ _ (by t3_ksizes [hx, hy, hz]) (by t3_ksizes [hx, hy, hz]) (by t3_ksizes [hx, hy, hz])
      (fun i hi => ⟨by t3_kcuts [(hw i hi),], by t3_kcuts [(hw i hi),], by t3_kcuts [(hw i hi),]⟩)

theorem t3_helmert_inverse (l : Gen.engine.datum_ops.helmert_batch.Inverse α) (x y z : Packet α) (hx : x.lanes.size = w)
    (hy : y.lanes.size = w) (hz : z.lanes.size = w) :
    t3LaneWise3 w (Gen.engine.datum_ops.helmert_batch.Inverse.lanes l ⟨(w : Int)⟩ x y z)
      (fun i => Gen.engine.datum_ops.helmert_batch.Inverse.lanes l ⟨((1 : Nat) : Int)⟩ (t3Cut i 1 x) (t3Cut i 1 y)
        (t3Cut i 1 z)) := by
  unfold Gen.engine.datum_ops.helmert_batch.Inverse.lanes
  have hw : ∀ i < w, i + 1 ≤ w := fun i hi => hi
  exact t3_wise3_some _ _ _ _ _ _ (by t3_ksizes [hx, hy, hz]) (by t3_ksizes [hx, hy, hz]) (by t3_ksizes [hx, hy, hz])
      (fun i hi => ⟨by t3_kcuts [(hw i hi),], by t3_kcuts [(hw i hi),], by t3_kcuts [(hw i hi),]⟩)

end
end ProjModel
