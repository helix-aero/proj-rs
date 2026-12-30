import ProjProofs.Core.T2Drive
import ProjProofs.Projections.T3Laea
import ProjProofs.Projections.T3Merc
import ProjProofs.Projections.T3TmercFwd
import ProjModel.Gen.projections.unit_batch.s04

namespace ProjModel

open Gen.outside

/-! ## The kernels as `Lanes` -/

section any
variable {α : Type} [Num α] {w : Nat}

/-- The inverse `tmerc` as a `Lanes` kernel. -/
theorem t3_tmerc_inverse_lanes (k : Gen.tmerc.batch.Inverse α) (x y : Packet α) (hx : x.lanes.size = w)
    (hy : y.lanes.size = w) :
    t3LaneWise w (Gen.tmerc.batch.Inverse.lanes k ⟨(w : Int)⟩ x y)
      (fun i => Gen.tmerc.batch.Inverse.lanes k ⟨((1 : Nat) : Int)⟩ (t3Cut i 1 x) (t3Cut i 1 y)) :=
  t3_tmerc_inverse k.f0 x y hx hy

/-- The forward `tmerc` in radians as a `Lanes` kernel. -/
theorem t3_tmerc_forward_rad_lanes (k : Gen.tmerc.batch.ForwardRad α) (x y : Packet α) (hx : x.lanes.size = w)
    (hy : y.lanes.size = w) (hb : ∀ i < w, t3AllBelow Gen.simd.math.SERIES_LIMIT (t3Cut i 1 (t3TmercTan k.f0 w x y))
      = t3AllBelow Gen.simd.math.SERIES_LIMIT (t3TmercTan k.f0 w x y)) :
    t3LaneWise w (Gen.tmerc.batch.ForwardRad.lanes k ⟨(w : Int)⟩ x y)
      (fun i => Gen.tmerc.batch.ForwardRad.lanes k ⟨((1 : Nat) : Int)⟩ (t3Cut i 1 x) (t3Cut i 1 y)) :=
  t3_tmerc_forward_rad k.f0 x y hx hy hb

/-- The forward `tmerc` in degrees as a `Lanes` kernel: the kernel in radians on the product by π/180. -/
theorem t3_tmerc_forward_lanes (k : Gen.tmerc.batch.Forward α) (x y : Packet α) (hx : x.lanes.size = w)
    (hy : y.lanes.size = w)
    (hb : ∀ i < w, t3AllBelow Gen.simd.math.SERIES_LIMIT (t3Cut i 1 (t3TmercTan k.f0 w
        (x.mul (Packet.splat ⟨(w : Int)⟩ Gen.simd.kernels.DEG_TO_RAD))
        (y.mul (Packet.splat ⟨(w : Int)⟩ Gen.simd.kernels.DEG_TO_RAD))))
      = t3AllBelow Gen.simd.math.SERIES_LIMIT (t3TmercTan k.f0 w
        (x.mul (Packet.splat ⟨(w : Int)⟩ Gen.simd.kernels.DEG_TO_RAD))
        (y.mul (Packet.splat ⟨(w : Int)⟩ Gen.simd.kernels.DEG_TO_RAD)))) :
    t3LaneWise w (Gen.tmerc.batch.Forward.lanes k ⟨(w : Int)⟩ x y)
      (fun i => Gen.tmerc.batch.Forward.lanes k ⟨((1 : Nat) : Int)⟩ (t3Cut i 1 x) (t3Cut i 1 y)) :=
  t3_tmerc_forward k.f0 x y hx hy hb

/-- The forward `cart` as a `Lanes3` kernel. -/
theorem t3_cart_forward_lanes (k : Gen.engine.cart_batch.Forward α) (x y z : Packet α) (hx : x.lanes.size = w)
    (hy : y.lanes.size = w) (hz : z.lanes.size = w) :
    t3LaneWise3 w (Gen.engine.cart_batch.Forward.lanes k ⟨(w : Int)⟩ x y z)
      (fun i => Gen.engine.cart_batch.Forward.lanes k ⟨((1 : Nat) : Int)⟩ (t3Cut i 1 x) (t3Cut i 1 y) (t3Cut i 1 z)) :=
  t3_cart_forward k.f0 x y z hx hy hz

/-! ## `UnitBatch` -/

theorem t3_wise_scale {o : Option (Packet α × Packet α)} {os : Nat → Option (Packet α × Packet α)}
    (h : t3LaneWise w o os) (F : (w : Nat) → Packet α → Packet α)
    (hs : ∀ u, u.lanes.size = w → (F w u).lanes.size = w) (hc : ∀ i < w, ∀ u, t3Cut i 1 (F w u) = F 1 (t3Cut i 1 u)) :
    t3LaneWise w (o.map fun r => (F w r.1, F w r.2)) (fun i => (os i).map fun r => (F 1 r.1, F 1 r.2)) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by simpa using h1, ?_⟩
  intro u v huv
  cases o with
  | none => simp at huv
  | some r =>
    obtain ⟨a, b, c⟩ := h2 r.1 r.2 rfl
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at huv
    obtain ⟨rfl, rfl⟩ := huv
    exact ⟨hs _ a, hs _ b, fun i hi => by
      dsimp only
      rw [c i hi, hc i hi, hc i hi]
      rfl⟩

/-- `Forward::lanes` gives what the formula of the projection gives, times the semi-major axis, and refuses with it; when
the formula works lane by lane, so does `Forward::lanes`. -/
theorem t3_unit_forward_lanes (k : Gen.projections.unit_batch.Forward α) (x y : Packet α) :
    (∀ tok, Gen.projections.unit_batch.Forward.lanes k tok x y = (k.f0.forward_lanes tok x y).map fun r =>
      ((Packet.splat tok (Gen.ellipsoid.Ellipsoid.a' k.f1)).mul r.1, (Packet.splat tok (Gen.ellipsoid.Ellipsoid.a' k.f1)).mul r.2)) ∧
    (t3LaneWise w (k.f0.forward_lanes ⟨(w : Int)⟩ x y)
        (fun i => k.f0.forward_lanes ⟨((1 : Nat) : Int)⟩ (t3Cut i 1 x) (t3Cut i 1 y)) →
      t3LaneWise w (Gen.projections.unit_batch.Forward.lanes k ⟨(w : Int)⟩ x y)
        (fun i => Gen.projections.unit_batch.Forward.lanes k ⟨((1 : Nat) : Int)⟩ (t3Cut i 1 x) (t3Cut i 1 y))) := by
  have e : ∀ tok (x y : Packet α), Gen.projections.unit_batch.Forward.lanes k tok x y = (k.f0.forward_lanes tok x y).map fun r =>
      ((Packet.splat tok (Gen.ellipsoid.Ellipsoid.a' k.f1)).mul r.1,
        (Packet.splat tok (Gen.ellipsoid.Ellipsoid.a' k.f1)).mul r.2) := by
    intro tok x y
    unfold Gen.projections.unit_batch.Forward.lanes
    cases k.f0.forward_lanes tok x y <;> rfl
  refine ⟨fun tok => e tok x y, fun h => ?_⟩
  simp only [e]
  exact t3_wise_scale h (fun w u => (Packet.splat ⟨(w : Int)⟩ (Gen.ellipsoid.Ellipsoid.a' k.f1)).mul u)
    (fun u hu => by t3_sizes [hu]) (fun i hi u => by t3_cuts [t3_cut_splat i 1 hi])

/-- `Inverse::lanes` divides by the semi-major axis (times `1/a`), applies the formula of the projection and turns radians
into degrees; it refuses with the formula, and works lane by lane when the formula does. -/
theorem t3_unit_inverse_lanes (k : Gen.projections.unit_batch.Inverse α) (x y : Packet α) :
    (∀ tok, Gen.projections.unit_batch.Inverse.lanes k tok x y = (k.f0.inverse_lanes tok
        (x.mul (Packet.splat tok (Gen.ellipsoid.Ellipsoid.ra' k.f1))) (y.mul (Packet.splat tok (Gen.ellipsoid.Ellipsoid.ra' k.f1)))).map
      fun r => (r.1.mul (Packet.splat tok Gen.simd.kernels.RAD_TO_DEG), r.2.mul (Packet.splat tok Gen.simd.kernels.RAD_TO_DEG))) ∧
    ((∀ u v : Packet α, u.lanes.size = w → v.lanes.size = w → t3LaneWise w (k.f0.inverse_lanes ⟨(w : Int)⟩ u v)
        (fun i => k.f0.inverse_lanes ⟨((1 : Nat) : Int)⟩ (t3Cut i 1 u) (t3Cut i 1 v))) →
      x.lanes.size = w → y.lanes.size = w →
      t3LaneWise w (Gen.projections.unit_batch.Inverse.lanes k ⟨(w : Int)⟩ x y)
        (fun i => Gen.projections.unit_batch.Inverse.lanes k ⟨((1 : Nat) : Int)⟩ (t3Cut i 1 x) (t3Cut i 1 y))) := by
  have e : ∀ tok (x y : Packet α), Gen.projections.unit_batch.Inverse.lanes k tok x y = (k.f0.inverse_lanes tok
        (x.mul (Packet.splat tok (Gen.ellipsoid.Ellipsoid.ra' k.f1))) (y.mul (Packet.splat tok (Gen.ellipsoid.Ellipsoid.ra' k.f1)))).map
      fun r => (r.1.mul (Packet.splat tok Gen.simd.kernels.RAD_TO_DEG), r.2.mul (Packet.splat tok Gen.simd.kernels.RAD_TO_DEG)) := by
    intro tok x y
    unfold Gen.projections.unit_batch.Inverse.lanes
    dsimp only
    generalize k.f0.inverse_lanes tok _ _ = o
    cases o <;> rfl
  refine ⟨fun tok => e tok x y, fun h hx hy => ?_⟩
  simp only [e]
  refine t3_wise_congr_any (t3_wise_scale (h (x.mul (Packet.splat ⟨(w : Int)⟩ (Gen.ellipsoid.Ellipsoid.ra' k.f1)))
      (y.mul (Packet.splat ⟨(w : Int)⟩ (Gen.ellipsoid.Ellipsoid.ra' k.f1))) (by t3_sizes [hx]) (by t3_sizes [hy]))
    (fun w u => u.mul (Packet.splat ⟨(w : Int)⟩ Gen.simd.kernels.RAD_TO_DEG))
    (fun u hu => by t3_sizes [hu]) (fun i hi u => by t3_cuts [t3_cut_splat i 1 hi])) (fun i hi => ?_)
  t3_cuts [t3_cut_splat i 1 hi]

/-- `Forward::point`: the point of the projection times the semi-major axis, or two `NaN` when it refuses. -/
theorem t3_unit_forward_point (k : Gen.projections.unit_batch.Forward α) (x y : α) :
    (∀ u v, k.f0.forward x y = .ok (u, v) → Gen.projections.unit_batch.Forward.point k x y =
      (Gen.ellipsoid.Ellipsoid.a' k.f1 * u, Gen.ellipsoid.Ellipsoid.a' k.f1 * v)) ∧
    (∀ err, k.f0.forward x y = .error err → Gen.projections.unit_batch.Forward.point k x y = (Num.nan, Num.nan)) := by
  unfold Gen.projections.unit_batch.Forward.point
  constructor
  · intro u v h; rw [h]; rfl
  · intro err h; rw [h]; rfl

/-- `Inverse::point`: the inverse of the projection at the point times `1/a`, in degrees, or two `NaN` when it refuses. -/
theorem t3_unit_inverse_point (k : Gen.projections.unit_batch.Inverse α) (x y : α) :
    (∀ u v, k.f0.inverse (x * Gen.ellipsoid.Ellipsoid.ra' k.f1) (y * Gen.ellipsoid.Ellipsoid.ra' k.f1) = .ok (u, v) →
      Gen.projections.unit_batch.Inverse.point k x y = (Rs.toDegrees u, Rs.toDegrees v)) ∧
    (∀ err, k.f0.inverse (x * Gen.ellipsoid.Ellipsoid.ra' k.f1) (y * Gen.ellipsoid.Ellipsoid.ra' k.f1) = .error err →
      Gen.projections.unit_batch.Inverse.point k x y = (Num.nan, Num.nan)) := by
  unfold Gen.projections.unit_batch.Inverse.point
  constructor
  · intro u v h; dsimp only; rw [h]; rfl
  · intro err h; dsimp only; rw [h]; rfl

/-- What a batch writes: slot `i` of the outputs, for `i` below the number of points, is `t2_value` of the kernel in groups
of eight, of four, or its point, by the vector unit of the processor; the slots after are left alone. -/
theorem t3_run_slots (kernel : Gen.simd.Lanes α) (a b oa ob : Array α) (hn : a.size < 2 ^ 64) :
    Gen.simd.run kernel a b oa ob =
      let out := fun f : Int → α × α => (T2Drive.t2_put oa 0 a.size fun i => (f i).1, T2Drive.t2_put ob 0 a.size fun i => (f i).2)
      if Rs.World.hasUnit "avx512" = true then out (T2Drive.t2_value ⟨8⟩ kernel a b)
      else if Rs.World.hasUnit "avx2" = true ∨ Rs.World.hasUnit "neon" = true then out (T2Drive.t2_value ⟨4⟩ kernel a b)
      else out (fun i => kernel.point (Rs.idx a i) (Rs.idx b i)) := by
  rw [T2Drive.t2_run_way, T2Drive.t2_scalar]
  have h8 := T2Drive.t2_groups 3 (by norm_num) kernel a b oa ob hn
  have h4 := T2Drive.t2_groups 2 (by norm_num) kernel a b oa ob hn
  norm_num at h8 h4
  rw [h8, h4]

/-- The forward batch: slot by slot, the lanes of `Forward::lanes` for a whole group it accepts, else `Forward::point`. -/
theorem t3_unit_batch_forward (k : Gen.projections.unit_batch.UnitBatch α) (a b oa ob : Array α) (hn : a.size < 2 ^ 64) :
    Gen.projections.unit_batch.UnitBatch.forward k a b oa ob =
      let kernel : Gen.simd.Lanes α := ⟨Gen.projections.unit_batch.Forward.point ⟨k.f0, k.f1⟩,
        Gen.projections.unit_batch.Forward.lanes ⟨k.f0, k.f1⟩⟩
      let out := fun f : Int → α × α => (T2Drive.t2_put oa 0 a.size fun i => (f i).1, T2Drive.t2_put ob 0 a.size fun i => (f i).2)
      if Rs.World.hasUnit "avx512" = true then out (T2Drive.t2_value ⟨8⟩ kernel a b)
      else if Rs.World.hasUnit "avx2" = true ∨ Rs.World.hasUnit "neon" = true then out (T2Drive.t2_value ⟨4⟩ kernel a b)
      else out (fun i => kernel.point (Rs.idx a i) (Rs.idx b i)) :=
  t3_run_slots _ a b oa ob hn

/-- The inverse batch: slot by slot, the lanes of `Inverse::lanes` for a whole group it accepts, else `Inverse::point`. -/
theorem t3_unit_batch_inverse (k : Gen.projections.unit_batch.UnitBatch α) (a b oa ob : Array α) (hn : a.size < 2 ^ 64) :
    Gen.projections.unit_batch.UnitBatch.inverse k a b oa ob =
      let kernel : Gen.simd.Lanes α := ⟨Gen.projections.unit_batch.Inverse.point ⟨k.f0, k.f1⟩,
        Gen.projections.unit_batch.Inverse.lanes ⟨k.f0, k.f1⟩⟩
      let out := fun f : Int → α × α => (T2Drive.t2_put oa 0 a.size fun i => (f i).1, T2Drive.t2_put ob 0 a.size fun i => (f i).2)
      if Rs.World.hasUnit "avx512" = true then out (T2Drive.t2_value ⟨8⟩ kernel a b)
      else if Rs.World.hasUnit "avx2" = true ∨ Rs.World.hasUnit "neon" = true then out (T2Drive.t2_value ⟨4⟩ kernel a b)
      else out (fun i => kernel.point (Rs.idx a i) (Rs.idx b i)) :=
  t3_run_slots _ a b oa ob hn

end any

section real
variable {w : Nat}

/-- The forward `merc` kernels on an ellipsoid, in radians and in degrees, as `Lanes`. -/
theorem t3_merc_forward_lanes (k : Gen.merc.batch.Forward ℝ) (r : Gen.merc.batch.ForwardRad ℝ) (e : ℝ)
    (hk : k.f0.model = .Ellipsoid e) (hr : r.f0.model = .Ellipsoid e) (he : |e| ≤ 0.13) (x y : Packet ℝ)
    (hx : x.lanes.size = w) (hy : y.lanes.size = w) :
    t3LaneWise w (Gen.merc.batch.Forward.lanes k ⟨(w : Int)⟩ x y)
      (fun i => Gen.merc.batch.Forward.lanes k ⟨((1 : Nat) : Int)⟩ (t3Cut i 1 x) (t3Cut i 1 y)) ∧
    t3LaneWise w (Gen.merc.batch.ForwardRad.lanes r ⟨(w : Int)⟩ x y)
      (fun i => Gen.merc.batch.ForwardRad.lanes r ⟨((1 : Nat) : Int)⟩ (t3Cut i 1 x) (t3Cut i 1 y)) :=
  ⟨t3_merc_forward k.f0 e hk he x y hx hy, t3_merc_forward_rad r.f0 e hr he x y hx hy⟩

/-- The inverse `merc` kernels, on the ellipsoid and on the unit sphere, as `Lanes`. -/
theorem t3_merc_inverse_lanes (k : Gen.merc.batch.Inverse ℝ) (r : Gen.merc.batch.InverseUnit ℝ)
    (hk : ∀ e, k.f0.model = .Ellipsoid e → |e| < 0.15) (hr : ∀ e, r.f0.model = .Ellipsoid e → |e| < 0.15) (x y : Packet ℝ)
    (hx : x.lanes.size = w) (hy : y.lanes.size = w) :
    t3LaneWise w (Gen.merc.batch.Inverse.lanes k ⟨(w : Int)⟩ x y)
      (fun i => Gen.merc.batch.Inverse.lanes k ⟨((1 : Nat) : Int)⟩ (t3Cut i 1 x) (t3Cut i 1 y)) ∧
    t3LaneWise w (Gen.merc.batch.InverseUnit.lanes r ⟨(w : Int)⟩ x y)
      (fun i => Gen.merc.batch.InverseUnit.lanes r ⟨((1 : Nat) : Int)⟩ (t3Cut i 1 x) (t3Cut i 1 y)) :=
  ⟨t3_merc_inverse k.f0 hk x y hx hy, t3_merc_inverse_unit r.f0 hr x y hx hy⟩

/-- The `lcc` kernels as `Lanes`. -/
theorem t3_lcc_lanes (k : Gen.lcc.batch.Forward ℝ) (r : Gen.lcc.batch.Inverse ℝ) (hk : |k.f0.e| ≤ 0.13)
    (hr : |r.f0.e| < 0.15) (x y : Packet ℝ) (hx : x.lanes.size = w) (hy : y.lanes.size = w) :
    t3LaneWise w (Gen.lcc.batch.Forward.lanes k ⟨(w : Int)⟩ x y)
      (fun i => Gen.lcc.batch.Forward.lanes k ⟨((1 : Nat) : Int)⟩ (t3Cut i 1 x) (t3Cut i 1 y)) ∧
    t3LaneWise w (Gen.lcc.batch.Inverse.lanes r ⟨(w : Int)⟩ x y)
      (fun i => Gen.lcc.batch.Inverse.lanes r ⟨((1 : Nat) : Int)⟩ (t3Cut i 1 x) (t3Cut i 1 y)) :=
  ⟨t3_lcc_forward k.f0 hk x y hx hy, t3_lcc_inverse r.f0 hr x y hx hy⟩

/-- The inverse `cart` as a `Lanes3` kernel. -/
theorem t3_cart_inverse_lanes (k : Gen.engine.cart_batch.Inverse ℝ) (x y z : Packet ℝ) (hx : x.lanes.size = w)
    (hy : y.lanes.size = w) (hz : z.lanes.size = w) :
    t3LaneWise3 w (Gen.engine.cart_batch.Inverse.lanes k ⟨(w : Int)⟩ x y z)
      (fun i => Gen.engine.cart_batch.Inverse.lanes k ⟨((1 : Nat) : Int)⟩ (t3Cut i 1 x) (t3Cut i 1 y) (t3Cut i 1 z)) :=
  t3_cart_inverse k.f0 x y z hx hy hz

end real
end ProjModel
