import ProjProofs.Projections.T3Somerc

namespace ProjModel

open Gen.outside

noncomputable section

variable {w : Nat}

/-- An iteration on a packet: `(value, done)` goes through `step` until every lane is done, `n` rounds at most. -/
def t3Newton (step : Packet ℝ × PacketMask → Packet ℝ × PacketMask) (n : Int) (s : Packet ℝ × PacketMask) :
    Packet ℝ × PacketMask :=
  forIn (m := Id) (Rs.rangeI 0 n) s fun _ r =>
    if PacketMask.all (α := ℝ) (step r).2 = true then ForInStep.done (step r) else ForInStep.yield (step r)

/-- Both parts of a state have `w` lanes. -/
def t3Wide (w : Nat) (r : Packet ℝ × PacketMask) : Prop := r.1.lanes.size = w ∧ r.2.lanes.size = w

theorem t3_newton_eq (step : Packet ℝ × PacketMask → Packet ℝ × PacketMask) (n : Int) (s : Packet ℝ × PacketMask)
    (h0 : t3Wide w s) (hs : ∀ r, t3Wide w r → t3Wide w (step r))
    (hf : ∀ r, t3Wide w r → PacketMask.all (α := ℝ) r.2 = true → step r = r) :
    t3Newton step n s = forIn (m := Id) (Rs.rangeI 0 n) s fun _ r => ForInStep.yield (step r) :=
  t3_break_after (t3Wide w) (fun r => PacketMask.all (α := ℝ) r.2 = true) (fun _ => step) _ _ h0 (fun _ => hs) (fun _ => hf)

theorem t3_newton_wide (step : Packet ℝ × PacketMask → Packet ℝ × PacketMask) (n : Int) (s : Packet ℝ × PacketMask)
    (h0 : t3Wide w s) (hs : ∀ r, t3Wide w r → t3Wide w (step r))
    (hf : ∀ r, t3Wide w r → PacketMask.all (α := ℝ) r.2 = true → step r = r) : t3Wide w (t3Newton step n s) := by
  rw [t3_newton_eq step n s h0 hs hf]
  exact t3_for_inv (t3Wide w) (fun _ => step) _ _ h0 (fun _ => hs)

/-- An iteration that freezes the lanes that are done gives each lane what the iteration of that lane alone gives, though
the packet goes on until its last lane is done. -/
theorem t3_newton_cut (f : (w : Nat) → Packet ℝ × PacketMask → Packet ℝ × PacketMask) (n : Int) (s : Packet ℝ × PacketMask)
    (i : Nat) (hi : i < w) (h0 : t3Wide w s) (f1 : Packet ℝ × PacketMask → Packet ℝ × PacketMask)
    (hs : ∀ r, t3Wide w r → t3Wide w (f w r)) (hf : ∀ r, t3Wide w r → PacketMask.all (α := ℝ) r.2 = true → f w r = r)
    (hs1 : ∀ r, t3Wide 1 r → t3Wide 1 (f1 r)) (hf1 : ∀ r, t3Wide 1 r → PacketMask.all (α := ℝ) r.2 = true → f1 r = r)
    (hc : ∀ r, (t3Cut i 1 (f w r).1, t3CutM i 1 (f w r).2) = f1 (t3Cut i 1 r.1, t3CutM i 1 r.2)) :
    (t3Cut i 1 (t3Newton (f w) n s).1, t3CutM i 1 (t3Newton (f w) n s).2)
      = t3Newton f1 n (t3Cut i 1 s.1, t3CutM i 1 s.2) := by
  have h1 : t3Wide 1 (t3Cut i 1 s.1, t3CutM i 1 s.2) := by
    obtain ⟨a, b⟩ := h0
    constructor
    · rw [t3_size_cut]; omega
    · simp only [t3CutM, Array.size_extract]; omega
  rw [t3_newton_eq (f w) n s h0 hs hf, t3_newton_eq f1 n _ h1 hs1 hf1]
  exact t3_for_hom (fun r : Packet ℝ × PacketMask => (t3Cut i 1 r.1, t3CutM i 1 r.2)) (fun _ => f w) (fun _ => f1) _ _
    (fun _ => hc)

theorem t3_or_all (m k : PacketMask) (h : PacketMask.all (α := ℝ) m = true) (hs : m.lanes.size = k.lanes.size) :
    PacketMask.or (α := ℝ) m k = m := by
  unfold PacketMask.or
  cases m with | mk l =>
  congr 1
  apply Array.ext
  · simp at hs ⊢; omega
  · intro j a b
    simp [Array.getElem_zip, t3_all_get (α := ℝ) _ h j b]

/-! ## The inverse `somerc` -/

/-- One round of the iteration of the inverse `somerc`: `(phip, done)`. -/
def t3SomercStep (l : Gen.projections.ellip.Somerc ℝ) (w : Nat) (con : Packet ℝ) (r : Packet ℝ × PacketMask) :
    Packet ℝ × PacketMask :=
  let k := fun v : ℝ => Packet.splat ⟨(w : Int)⟩ v
  let esp := (k l.e).mul r.1.sin_cos.1
  let delp := ((((con.add (Gen.projections.ellip.somerc_batch.vector.isometric ⟨(w : Int)⟩ r.1)).sub
    ((k l.hlf_e).mul (Gen.projections.ellip.somerc_batch.vector.log_ratio ⟨(w : Int)⟩ esp))).mul
      ((k 1.0).sub (esp.mul esp))).mul r.1.sin_cos.2).mul (k l.rone_es)
  (Packet.select r.2 r.1 (r.1.sub delp), PacketMask.or (α := ℝ) r.2 (delp.abs.lt (k 1.0e-10)))

theorem t3_somerc_wide (l : Gen.projections.ellip.Somerc ℝ) (con : Packet ℝ) (hc : con.lanes.size = w)
    (r : Packet ℝ × PacketMask) (h : t3Wide w r) : t3Wide w (t3SomercStep l w con r) := by
  obtain ⟨h1, h2⟩ := h
  unfold t3SomercStep
  constructor <;> t3_ksizes [hc, h1, h2, t3_size_isometric, t3_size_log_ratio]

theorem t3_somerc_fixed (l : Gen.projections.ellip.Somerc ℝ) (con : Packet ℝ) (hc : con.lanes.size = w)
    (r : Packet ℝ × PacketMask) (h : t3Wide w r) (hd : PacketMask.all (α := ℝ) r.2 = true) : t3SomercStep l w con r = r := by
  obtain ⟨h1, h2⟩ := h
  unfold t3SomercStep
  refine Prod.ext (t3_select_all _ _ _ hd (h2.trans h1.symm) ?_) (t3_or_all _ _ hd ?_)
  · t3_ksizes [hc, h1, t3_size_isometric, t3_size_log_ratio]
  · t3_ksizes [hc, h1, h2, t3_size_isometric, t3_size_log_ratio]

theorem t3_somerc_cut (l : Gen.projections.ellip.Somerc ℝ) (con : Packet ℝ) (i : Nat) (hi : i + 1 ≤ w)
    (r : Packet ℝ × PacketMask) : (t3Cut i 1 (t3SomercStep l w con r).1, t3CutM i 1 (t3SomercStep l w con r).2)
      = t3SomercStep l 1 (t3Cut i 1 con) (t3Cut i 1 r.1, t3CutM i 1 r.2) := by
  unfold t3SomercStep
  t3_kcuts [hi, t3_cut_isometric _ _ hi, t3_cut_log_ratio _ _ hi]

/-- What the inverse `somerc` computes before it iterates: the first latitude, the longitude, the constant of the
iteration, and its four tests. -/
def t3SomercStart (l : Gen.projections.ellip.Somerc ℝ) (w : Nat) (x y : Packet ℝ) :
    Packet ℝ × Packet ℝ × Packet ℝ × PacketMask × PacketMask × PacketMask × PacketMask :=
  let k := fun v : ℝ => Packet.splat ⟨(w : Int)⟩ v
  let phipp := ((k 2.0).mul ((y.div (k l.kr)).exp.atan.sub (k Rs.fracPi4))).sin_cos
  let lampp := (x.div (k l.kr)).sin_cos
  let sine_phip := ((k l.cosp0).mul phipp.1).add (((k l.sinp0).mul phipp.2).mul lampp.2)
  let phip := Gen.simd.kernels.asin ⟨(w : Int)⟩ sine_phip
  let side := (((k l.cosp0).mul phipp.2).mul lampp.2).sub ((k l.sinp0).mul phipp.1)
  let sine_lamp := (phipp.2.mul lampp.1).div phip.sin_cos.2
  let con := ((k l.k).sub (Gen.projections.ellip.somerc_batch.vector.isometric ⟨(w : Int)⟩ phip)).div (k l.c)
  (phip, Gen.simd.kernels.asin ⟨(w : Int)⟩ sine_lamp, con, Gen.simd.kernels.asin_in_domain ⟨(w : Int)⟩ sine_phip,
    side.ge (k 0.0), Gen.simd.kernels.asin_in_domain ⟨(w : Int)⟩ sine_lamp, con.is_finite)

/-- The iteration of the inverse `somerc`. -/
def t3SomercLoop (l : Gen.projections.ellip.Somerc ℝ) (w : Nat) (con phip : Packet ℝ) : Packet ℝ × PacketMask :=
  t3Newton (t3SomercStep l w con) 6
    (phip, (Packet.splat ⟨(w : Int)⟩ (0.0 : ℝ)).gt (Packet.splat ⟨(w : Int)⟩ 0.0))

theorem t3_somerc_shape (l : Gen.projections.ellip.Somerc ℝ) (w : Nat) (x y : Packet ℝ) :
    Gen.projections.ellip.Somerc.inverse_lanes l ⟨(w : Int)⟩ x y =
      let s := t3SomercStart l w x y
      if ¬ (PacketMask.all (α := ℝ) s.2.2.2.1 = true) then none
      else if ¬ (PacketMask.all (α := ℝ) s.2.2.2.2.1 = true) then none
      else if ¬ (PacketMask.all (α := ℝ) s.2.2.2.2.2.1 = true) then none
      else if ¬ (PacketMask.all (α := ℝ) s.2.2.2.2.2.2 = true) then none
      else if PacketMask.all (α := ℝ) (t3SomercLoop l w s.2.2.1 s.1).2 = true then
        some (s.2.1.div (Packet.splat ⟨(w : Int)⟩ l.c), (t3SomercLoop l w s.2.2.1 s.1).1)
      else none := rfl

theorem t3_somerc_loop_cut (l : Gen.projections.ellip.Somerc ℝ) (con phip : Packet ℝ) (hc : con.lanes.size = w)
    (hp : phip.lanes.size = w) (i : Nat) (hi : i < w) :
    (t3Cut i 1 (t3SomercLoop l w con phip).1, t3CutM i 1 (t3SomercLoop l w con phip).2)
      = t3SomercLoop l 1 (t3Cut i 1 con) (t3Cut i 1 phip) := by
  have hc1 : (t3Cut i 1 con).lanes.size = 1 := by rw [t3_size_cut]; omega
  unfold t3SomercLoop
  have key := t3_newton_cut (fun w => t3SomercStep l w con) 6
    (phip, (Packet.splat ⟨(w : Int)⟩ (0.0 : ℝ)).gt (Packet.splat ⟨(w : Int)⟩ 0.0)) i hi ⟨hp, by t3_sizes []⟩
    (t3SomercStep l 1 (t3Cut i 1 con)) (t3_somerc_wide l _ hc) (t3_somerc_fixed l _ hc) (t3_somerc_wide l _ hc1)
    (t3_somerc_fixed l _ hc1) (fun r => t3_somerc_cut l _ i hi r)
  refine key.trans (congrArg _ ?_)
  t3_cuts [t3_cut_splat i 1 hi]

theorem t3_somerc_loop_wide (l : Gen.projections.ellip.Somerc ℝ) (con phip : Packet ℝ) (hc : con.lanes.size = w)
    (hp : phip.lanes.size = w) : t3Wide w (t3SomercLoop l w con phip) :=
  t3_newton_wide _ _ _ ⟨hp, by t3_sizes []⟩ (t3_somerc_wide l _ hc) (t3_somerc_fixed l _ hc)

/-- Over `ℝ` the packet kernel of the inverse `somerc` is its one-lane kernel, lane by lane, the iteration included; it
refuses the packet when a lane fails one of the four tests or has not converged after 6 rounds. -/
theorem t3_somerc_inverse (l : Gen.projections.ellip.Somerc ℝ) (x y : Packet ℝ) (hx : x.lanes.size = w)
    (hy : y.lanes.size = w) :
    t3LaneWise w (Gen.projections.ellip.Somerc.inverse_lanes l ⟨(w : Int)⟩ x y)
      (fun i => Gen.projections.ellip.Somerc.inverse_lanes l ⟨((1 : Nat) : Int)⟩ (t3Cut i 1 x) (t3Cut i 1 y)) := by
  simp only [t3_somerc_shape, t3_ite_flip (PacketMask.all (α := ℝ) (t3SomercLoop _ _ _ _).2 = true) (some _) none]
  have hc : ∀ i < w, (fun s : Packet ℝ × Packet ℝ × Packet ℝ × PacketMask × PacketMask × PacketMask × PacketMask =>
      (t3Cut i 1 s.1, t3Cut i 1 s.2.1, t3Cut i 1 s.2.2.1, t3CutM i 1 s.2.2.2.1, t3CutM i 1 s.2.2.2.2.1,
        t3CutM i 1 s.2.2.2.2.2.1, t3CutM i 1 s.2.2.2.2.2.2)) (t3SomercStart l w x y)
      = t3SomercStart l 1 (t3Cut i 1 x) (t3Cut i 1 y) := by
    intro i hi; unfold t3SomercStart
    t3_kcuts [(show i + 1 ≤ w from hi), t3_cut_isometric _ _ (show i + 1 ≤ w from hi), t3_cut_atan_real]
  have h1 : (t3SomercStart l w x y).1.lanes.size = w := by unfold t3SomercStart; t3_ksizes [hx, hy]
  have h2 : (t3SomercStart l w x y).2.1.lanes.size = w := by unfold t3SomercStart; t3_ksizes [hx, hy]
  have h3 : (t3SomercStart l w x y).2.2.1.lanes.size = w := by
    unfold t3SomercStart; t3_ksizes [hx, hy, t3_size_isometric]
  have h4 : (t3SomercStart l w x y).2.2.2.1.lanes.size = w := by unfold t3SomercStart; t3_ksizes [hx, hy]
  have h5 : (t3SomercStart l w x y).2.2.2.2.1.lanes.size = w := by unfold t3SomercStart; t3_ksizes [hx, hy]
  have h6 : (t3SomercStart l w x y).2.2.2.2.2.1.lanes.size = w := by unfold t3SomercStart; t3_ksizes [hx, hy]
  have h7 : (t3SomercStart l w x y).2.2.2.2.2.2.lanes.size = w := by
    unfold t3SomercStart; t3_ksizes [hx, hy, t3_size_isometric]
  refine t3_wise_guard _ _ _ _ h4 (fun i hi => by rw [← hc i hi]) (fun _ => ?_)
  refine t3_wise_guard _ _ _ _ h5 (fun i hi => by rw [← hc i hi]) (fun _ => ?_)
  refine t3_wise_guard _ _ _ _ h6 (fun i hi => by rw [← hc i hi]) (fun _ => ?_)
  refine t3_wise_guard _ _ _ _ h7 (fun i hi => by rw [← hc i hi]) (fun _ => ?_)
  obtain ⟨a, b⟩ := t3_somerc_loop_wide l _ _ h3 h1
  refine t3_wise_guard _ _ _ _ b (fun i hi => by rw [← hc i hi, ← t3_somerc_loop_cut l _ _ h3 h1 i hi]) (fun _ => ?_)
  refine t3_wise_some _ _ _ _ (by t3_sizes [h2]) a (fun i hi => ?_)
  rw [← hc i hi, ← t3_somerc_loop_cut l _ _ h3 h1 i hi]
  exact ⟨by t3_cuts [t3_cut_splat i 1 hi], rfl⟩

/-! ## The inverse `sterea` -/

/-- One round of the iteration of the inverse `sterea`: `(phi, done)`. -/
def t3StereaStep (l : Gen.projections.sterea.Sterea ℝ) (w : Nat) (num : Packet ℝ) (r : Packet ℝ × PacketMask) :
    Packet ℝ × PacketMask :=
  let k := fun v : ℝ => Packet.splat ⟨(w : Int)⟩ v
  let next := ((k 2.0).mul (num.mul (Gen.projections.sterea.sterea_batch.vector.srat ⟨(w : Int)⟩
    ((k l.gauss.e).mul r.1.sin_cos.1) ((-0.5 : ℝ) * l.gauss.e))).atan).sub (k Rs.fracPi2)
  (Packet.select r.2 r.1 next, PacketMask.or (α := ℝ) r.2 ((next.sub r.1).abs.lt (k Gen.projections.sterea.DEL_TOL)))

theorem t3_sterea_wide (l : Gen.projections.sterea.Sterea ℝ) (num : Packet ℝ) (hc : num.lanes.size = w)
    (r : Packet ℝ × PacketMask) (h : t3Wide w r) : t3Wide w (t3StereaStep l w num r) := by
  obtain ⟨h1, h2⟩ := h
  unfold t3StereaStep
  constructor <;> t3_ksizes [hc, h1, h2, t3_size_srat]

theorem t3_sterea_fixed (l : Gen.projections.sterea.Sterea ℝ) (num : Packet ℝ) (hc : num.lanes.size = w)
    (r : Packet ℝ × PacketMask) (h : t3Wide w r) (hd : PacketMask.all (α := ℝ) r.2 = true) : t3StereaStep l w num r = r := by
  obtain ⟨h1, h2⟩ := h
  unfold t3StereaStep
  refine Prod.ext (t3_select_all _ _ _ hd (h2.trans h1.symm) ?_) (t3_or_all _ _ hd ?_)
  · t3_ksizes [hc, h1, t3_size_srat]
  · t3_ksizes [hc, h1, h2, t3_size_srat]

theorem t3_sterea_cut (l : Gen.projections.sterea.Sterea ℝ) (num : Packet ℝ) (i : Nat) (hi : i + 1 ≤ w)
    (r : Packet ℝ × PacketMask) : (t3Cut i 1 (t3StereaStep l w num r).1, t3CutM i 1 (t3StereaStep l w num r).2)
      = t3StereaStep l 1 (t3Cut i 1 num) (t3Cut i 1 r.1, t3CutM i 1 r.2) := by
  unfold t3StereaStep
  t3_kcuts [hi, t3_cut_srat _ _ hi, t3_cut_atan_real]

/-- Latitude, longitude times `c` and domain that the inverse `sterea` starts from. -/
def t3StereaStart (l : Gen.projections.sterea.Sterea ℝ) (w : Nat) (x y : Packet ℝ) : Packet ℝ × Packet ℝ × PacketMask :=
  let k := fun v : ℝ => Packet.splat ⟨(w : Int)⟩ v
  let xx := x.div (k l.k0)
  let yy := y.div (k l.k0)
  let rho := xx.hypot yy
  let c := ((k 2.0).mul (rho.atan2 (k l.r2))).sin_cos
  let sine := (c.2.mul (k l.sinc0)).add (((yy.mul c.1).mul (k l.cosc0)).div rho)
  let lam := (xx.mul c.1).atan2 (((rho.mul (k l.cosc0)).mul c.2).sub ((yy.mul (k l.sinc0)).mul c.1))
  (Gen.simd.kernels.asin ⟨(w : Int)⟩ sine, lam, PacketMask.and (α := ℝ) (PacketMask.and (α := ℝ) (rho.gt (k 0.0))
    (Gen.simd.kernels.asin_in_domain ⟨(w : Int)⟩ sine)) lam.is_finite)

def t3StereaNum (l : Gen.projections.sterea.Sterea ℝ) (w : Nat) (phi : Packet ℝ) : Packet ℝ :=
  let k := fun v : ℝ => Packet.splat ⟨(w : Int)⟩ v
  ((((k 0.5).mul phi).add (k Rs.fracPi4)).tan.div (k l.gauss.k)).powf (k ((1.0 : ℝ) / l.gauss.c))

/-- The iteration of the inverse `sterea`. -/
def t3StereaLoop (l : Gen.projections.sterea.Sterea ℝ) (w : Nat) (phi : Packet ℝ) : Packet ℝ × PacketMask :=
  t3Newton (t3StereaStep l w (t3StereaNum l w phi)) 20
    (phi, (Packet.splat ⟨(w : Int)⟩ (Gen.projections.sterea.DEL_TOL : ℝ)).lt (Packet.splat ⟨(w : Int)⟩ 0.0))

theorem t3_sterea_shape (l : Gen.projections.sterea.Sterea ℝ) (w : Nat) (x y : Packet ℝ) :
    Gen.projections.sterea.Sterea.inverse_lanes l ⟨(w : Int)⟩ x y =
      if ¬ (PacketMask.all (α := ℝ) (t3StereaStart l w x y).2.2 = true) then none
      else if PacketMask.all (α := ℝ) (t3StereaLoop l w (t3StereaStart l w x y).1).2 = true then
        some ((t3StereaStart l w x y).2.1.div (Packet.splat ⟨(w : Int)⟩ l.gauss.c), (t3StereaLoop l w (t3StereaStart l w x y).1).1)
      else none := rfl

theorem t3_sterea_loop_cut (l : Gen.projections.sterea.Sterea ℝ) (phi : Packet ℝ) (hp : phi.lanes.size = w) (i : Nat)
    (hi : i < w) : (t3Cut i 1 (t3StereaLoop l w phi).1, t3CutM i 1 (t3StereaLoop l w phi).2)
      = t3StereaLoop l 1 (t3Cut i 1 phi) := by
  have hn : (t3StereaNum l w phi).lanes.size = w := by unfold t3StereaNum; t3_ksizes [hp]
  have hn1 : (t3StereaNum l 1 (t3Cut i 1 phi)).lanes.size = 1 := by
    have : (t3Cut i 1 phi).lanes.size = 1 := by rw [t3_size_cut]; omega
    unfold t3StereaNum; t3_ksizes [this]
  have hnc : t3Cut i 1 (t3StereaNum l w phi) = t3StereaNum l 1 (t3Cut i 1 phi) := by
    unfold t3StereaNum; t3_kcuts [(show i + 1 ≤ w from hi),]
  unfold t3StereaLoop
  have key := t3_newton_cut (fun w => t3StereaStep l w (t3StereaNum l w phi)) 20
    (phi, (Packet.splat ⟨(w : Int)⟩ (Gen.projections.sterea.DEL_TOL : ℝ)).lt (Packet.splat ⟨(w : Int)⟩ 0.0)) i hi
    ⟨hp, by t3_sizes []⟩ (t3StereaStep l 1 (t3StereaNum l 1 (t3Cut i 1 phi))) (t3_sterea_wide l _ hn)
    (t3_sterea_fixed l _ hn) (t3_sterea_wide l _ hn1) (t3_sterea_fixed l _ hn1)
    (fun r => by rw [← hnc]; exact t3_sterea_cut l _ i hi r)
  refine key.trans (congrArg _ ?_)
  t3_cuts [t3_cut_splat i 1 hi]

theorem t3_sterea_loop_wide (l : Gen.projections.sterea.Sterea ℝ) (phi : Packet ℝ) (hp : phi.lanes.size = w) :
    t3Wide w (t3StereaLoop l w phi) := by
  have hn : (t3StereaNum l w phi).lanes.size = w := by unfold t3StereaNum; t3_ksizes [hp]
  exact t3_newton_wide _ _ _ ⟨hp, by t3_sizes []⟩ (t3_sterea_wide l _ hn) (t3_sterea_fixed l _ hn)

/-- Over `ℝ` the packet kernel of the inverse `sterea` is its one-lane kernel, lane by lane, the iteration included; it
refuses the packet when a lane is out of the domain or has not converged after 20 rounds. -/
theorem t3_sterea_inverse (l : Gen.projections.sterea.Sterea ℝ) (x y : Packet ℝ) (hx : x.lanes.size = w)
    (hy : y.lanes.size = w) :
    t3LaneWise w (Gen.projections.sterea.Sterea.inverse_lanes l ⟨(w : Int)⟩ x y)
      (fun i => Gen.projections.sterea.Sterea.inverse_lanes l ⟨((1 : Nat) : Int)⟩ (t3Cut i 1 x) (t3Cut i 1 y)) := by
  simp only [t3_sterea_shape, t3_ite_flip (PacketMask.all (α := ℝ) (t3StereaLoop _ _ _).2 = true) (some _) none]
  have hc : ∀ i < w, (t3Cut i 1 (t3StereaStart l w x y).1, t3Cut i 1 (t3StereaStart l w x y).2.1,
      t3CutM i 1 (t3StereaStart l w x y).2.2) = t3StereaStart l 1 (t3Cut i 1 x) (t3Cut i 1 y) := by
    intro i hi; unfold t3StereaStart; t3_kcuts [(show i + 1 ≤ w from hi),]
  have h1 : (t3StereaStart l w x y).1.lanes.size = w := by unfold t3StereaStart; t3_ksizes [hx, hy]
  have h2 : (t3StereaStart l w x y).2.1.lanes.size = w := by unfold t3StereaStart; t3_ksizes [hx, hy]
  have h3 : (t3StereaStart l w x y).2.2.lanes.size = w := by unfold t3StereaStart; t3_ksizes [hx, hy]
  refine t3_wise_guard _ _ _ _ h3 (fun i hi => by rw [← hc i hi]) (fun _ => ?_)
  obtain ⟨a, b⟩ := t3_sterea_loop_wide l _ h1
  refine t3_wise_guard _ _ _ _ b (fun i hi => by rw [← hc i hi, ← t3_sterea_loop_cut l _ h1 i hi]) (fun _ => ?_)
  refine t3_wise_some _ _ _ _ (by t3_sizes [h2]) a (fun i hi => ?_)
  rw [← hc i hi, ← t3_sterea_loop_cut l _ h1 i hi]
  exact ⟨by t3_cuts [t3_cut_splat i 1 hi], rfl⟩

end
end ProjModel
