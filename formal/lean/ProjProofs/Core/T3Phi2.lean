import ProjProofs.Core.T3SinReal
import ProjProofs.Core.T3Kernels

namespace ProjModel

open Gen.outside

noncomputable section

theorem t3_below_lanes (L : ℝ) (p : Packet ℝ) (h : ∀ k < p.lanes.size, t3AllBelow L (t3Cut k 1 p) = true) :
    t3AllBelow L p = true := by
  rw [t3_below_iff]
  intro k hk
  have := h k hk
  rw [t3_cut_one k p hk, t3_below_one] at this
  exact of_decide_eq_true this

/-- With an eccentricity up to 0.13 (that of the Earth is 0.082) `e·sin φ` stays in the range of the series of `atanh`. -/
theorem t3_below_sin (w : Nat) (e : ℝ) (he : |e| ≤ 0.13) (p : Packet ℝ) :
    t3AllBelow Gen.simd.math.SERIES_LIMIT ((Packet.splat ⟨(w : Int)⟩ e).mul p.sin_cos.1) = true := by
  apply t3_below_lanes
  intro k hk
  rw [t3_size_mul, t3_size_splat, (t3_size_sin_cos p).1] at hk
  have hk1 : k + 1 ≤ w := by omega
  have hk2 : k < p.lanes.size := by omega
  rw [t3_cut_mul, t3_cut_splat k 1 hk1, t3_cut_sin, t3_cut_one k p hk2]
  obtain ⟨s, c, hs, hb, -⟩ := t3_sin_cos_bound p.lanes[k]
  rw [hs, t3_one_splat, t3_one_mul, t3_below_one]
  apply decide_eq_true
  have : |e * s| ≤ 0.13 * 1.1 := by
    rw [abs_mul]; exact mul_le_mul he hb (abs_nonneg _) (by norm_num)
  exact lt_of_le_of_lt this (by unfold Gen.simd.math.SERIES_LIMIT; norm_num)

/-- Over `ℝ`, `tsfn` of the sine and cosine of a latitude is its one-lane self, lane by lane. -/
theorem t3_cut_tsfn_real {w : Nat} (i : Nat) (h : i + 1 ≤ w) (e : ℝ) (he : |e| ≤ 0.13) (p : Packet ℝ) :
    t3Cut i 1 (Gen.simd.kernels.tsfn ⟨(w : Int)⟩ p.sin_cos.1 p.sin_cos.2 e)
      = Gen.simd.kernels.tsfn ⟨((1 : Nat) : Int)⟩ (t3Cut i 1 p).sin_cos.1 (t3Cut i 1 p).sin_cos.2 e := by
  rw [t3_cut_tsfn i 1 h _ _ _ (by rw [t3_below_sin w e he, t3_cut_sin, t3_below_sin 1 e he]), t3_cut_sin, t3_cut_cos]

/-- The argument of `atanh` in `phi2`. -/
def t3Phi2Arg (w : Nat) (e : ℝ) (tau : Packet ℝ) : Packet ℝ :=
  ((Packet.splat ⟨(w : Int)⟩ e).mul tau).div (tau.mul_add tau (Packet.splat ⟨(w : Int)⟩ 1.0)).sqrt

theorem t3_cut_phi2_arg {w : Nat} (i n : Nat) (h : i + n ≤ w) (e : ℝ) (tau : Packet ℝ) :
    t3Cut i n (t3Phi2Arg w e tau) = t3Phi2Arg n e (t3Cut i n tau) := by
  unfold t3Phi2Arg; t3_cuts [t3_cut_splat i n h]

theorem t3_below_phi2 (w : Nat) (e : ℝ) (he : |e| < 0.15) (tau : Packet ℝ) :
    t3AllBelow Gen.simd.math.SERIES_LIMIT (t3Phi2Arg w e tau) = true := by
  apply t3_below_lanes
  intro k hk
  have hs : (t3Phi2Arg w e tau).lanes.size = min w tau.lanes.size := by
    unfold t3Phi2Arg; t3_sizes []; omega
  rw [hs] at hk
  have hk1 : k + 1 ≤ w := by omega
  have hk2 : k < tau.lanes.size := by omega
  rw [t3_cut_phi2_arg k 1 hk1, t3_cut_one k tau hk2]
  generalize tau.lanes[k] = t
  unfold t3Phi2Arg
  t3_ones [num_fma, num_sqrt]
  rw [t3_below_one]
  apply decide_eq_true
  have h0 : 0 < √(t * t + (1.0 : ℝ)) := Real.sqrt_pos.mpr (by norm_num; nlinarith [mul_self_nonneg t])
  have h1 : |t| ≤ √(t * t + (1.0 : ℝ)) := by
    apply Real.abs_le_sqrt; norm_num; nlinarith
  rw [abs_div, abs_mul, abs_of_pos h0]
  have : |e| * |t| / √(t * t + (1.0 : ℝ)) ≤ |e| := by
    rw [div_le_iff₀ h0]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg e)
  exact lt_of_le_of_lt this (lt_of_lt_of_eq he (by unfold Gen.simd.math.SERIES_LIMIT; norm_num))

/-- One round of `phi2`: `(tau, active)`. -/
def t3Phi2Step (w : Nat) (e : ℝ) (taup : Packet ℝ) (r : Packet ℝ × PacketMask) : Packet ℝ × PacketMask :=
  let k := fun v : ℝ => Packet.splat ⟨(w : Int)⟩ v
  let tau1 := (r.1.mul_add r.1 (k 1.0)).sqrt
  let sig := ((k e).mul (t3Phi2Arg w e r.1).atanh).sinh
  let taupa := (sig.mul_add sig (k 1.0)).sqrt.mul_add r.1 (sig.mul tau1).neg
  let dtau := ((taup.sub taupa).mul ((k (1.0 - e * e)).mul_add (r.1.mul r.1) (k 1.0))).div
    (((k (1.0 - e * e)).mul tau1).mul (taupa.mul_add taupa (k 1.0)).sqrt)
  (Packet.select r.2 (r.1.add dtau) r.1, PacketMask.and (α := ℝ) r.2 (dtau.abs.ge
    ((k (Num.sqrt (Num.epsilon : ℝ) / 10.0)).mul ((k 1.0).max' taup.abs))))

def t3Phi2Taup (w : Nat) (ts : Packet ℝ) : Packet ℝ :=
  (((Packet.splat ⟨(w : Int)⟩ (1.0 : ℝ)).div ts).sub ts).div (Packet.splat ⟨(w : Int)⟩ 2.0)

def t3Phi2Tau (w : Nat) (e : ℝ) (taup : Packet ℝ) : Packet ℝ :=
  let k := fun v : ℝ => Packet.splat ⟨(w : Int)⟩ v
  Packet.select (taup.abs.gt (k 70.0)) (taup.mul (k (Num.exp (e * Num.atanh e)))) (taup.div (k (1.0 - e * e)))

theorem t3_phi2_shape (w : Nat) (ts : Packet ℝ) (e : ℝ) : Gen.simd.kernels.phi2 ⟨(w : Int)⟩ ts e =
    (forIn (m := Id) (Rs.rangeI 0 5) (t3Phi2Tau w e (t3Phi2Taup w ts),
      (t3Phi2Tau w e (t3Phi2Taup w ts)).abs.lt (Packet.splat ⟨(w : Int)⟩ (2.0 / Num.sqrt (Num.epsilon : ℝ))))
      fun _ r => if ¬ (PacketMask.any (α := ℝ) r.2 = true) then ForInStep.done r
        else ForInStep.yield (t3Phi2Step w e (t3Phi2Taup w ts) r)).1.atan := rfl

theorem t3_and_none (m k : PacketMask) (h : ¬ PacketMask.any (α := ℝ) m = true) (hs : m.lanes.size = k.lanes.size) :
    PacketMask.and (α := ℝ) m k = m := by
  unfold PacketMask.and
  cases m with | mk l =>
  congr 1
  apply Array.ext
  · simp at hs ⊢; omega
  · intro j a b
    simp [Array.getElem_zip, t3_any_get (α := ℝ) _ h j b]

/-- The rounds of `phi2` without the early exit, which changes no lane. -/
theorem t3_phi2_loop (w : Nat) (ts : Packet ℝ) (e : ℝ) (hs : ts.lanes.size = w) : Gen.simd.kernels.phi2 ⟨(w : Int)⟩ ts e =
    (forIn (m := Id) (Rs.rangeI 0 5) (t3Phi2Tau w e (t3Phi2Taup w ts),
      (t3Phi2Tau w e (t3Phi2Taup w ts)).abs.lt (Packet.splat ⟨(w : Int)⟩ (2.0 / Num.sqrt (Num.epsilon : ℝ))))
      fun _ r => ForInStep.yield (t3Phi2Step w e (t3Phi2Taup w ts) r)).1.atan := by
  rw [t3_phi2_shape]
  have hu : (t3Phi2Taup w ts).lanes.size = w := by unfold t3Phi2Taup; t3_sizes [hs]
  have ht : (t3Phi2Tau w e (t3Phi2Taup w ts)).lanes.size = w := by unfold t3Phi2Tau; t3_sizes [hu]
  refine congrArg (fun r : Packet ℝ × PacketMask => r.1.atan) (t3_break_before
    (fun r : Packet ℝ × PacketMask => r.1.lanes.size = w ∧ r.2.lanes.size = w)
    (fun r => ¬ (PacketMask.any (α := ℝ) r.2 = true)) (fun _ => t3Phi2Step w e (t3Phi2Taup w ts)) _ _ ?_ ?_ ?_)
  · constructor <;> t3_sizes [ht]
  · rintro - r ⟨h1, h2⟩
    unfold t3Phi2Step t3Phi2Arg
    constructor <;> t3_sizes [t3_size_sinh, t3_size_atanh, h1, h2, hu]
  · rintro - r ⟨h1, h2⟩ h3
    unfold t3Phi2Step
    refine Prod.ext (t3_select_none _ _ _ h3 (h2.trans h1.symm) ?_) (t3_and_none _ _ h3 ?_)
    · unfold t3Phi2Arg; t3_sizes [t3_size_sinh, t3_size_atanh, h1, hu]
    · unfold t3Phi2Arg; t3_sizes [t3_size_sinh, t3_size_atanh, h1, h2, hu]

theorem t3_size_phi2 (w : Nat) (ts : Packet ℝ) (e : ℝ) (hs : ts.lanes.size = w) :
    (Gen.simd.kernels.phi2 ⟨(w : Int)⟩ ts e).lanes.size = w := by
  rw [t3_phi2_loop w ts e hs, t3_size_atan]
  have hu : (t3Phi2Taup w ts).lanes.size = w := by unfold t3Phi2Taup; t3_sizes [hs]
  have ht : (t3Phi2Tau w e (t3Phi2Taup w ts)).lanes.size = w := by unfold t3Phi2Tau; t3_sizes [hu]
  refine (t3_for_inv (fun r : Packet ℝ × PacketMask => r.1.lanes.size = w ∧ r.2.lanes.size = w)
    (fun _ => t3Phi2Step w e (t3Phi2Taup w ts)) _ _ ?_ ?_).1
  · constructor <;> t3_sizes [ht]
  · rintro - r ⟨h1, h2⟩
    unfold t3Phi2Step t3Phi2Arg
    constructor <;> t3_sizes [t3_size_sinh, t3_size_atanh, h1, h2, hu]

/-- Over `ℝ`, with an eccentricity below 0.15, Newton's iteration `phi2` on a packet is, lane by lane, the iteration of
that lane alone: a lane that has converged is frozen while the others go on. -/
theorem t3_cut_phi2 {w : Nat} (i : Nat) (h : i + 1 ≤ w) (ts : Packet ℝ) (e : ℝ) (he : |e| < 0.15)
    (hs : ts.lanes.size = w) : t3Cut i 1 (Gen.simd.kernels.phi2 ⟨(w : Int)⟩ ts e)
      = Gen.simd.kernels.phi2 ⟨((1 : Nat) : Int)⟩ (t3Cut i 1 ts) e := by
  have hc : (t3Cut i 1 ts).lanes.size = 1 := by rw [t3_size_cut]; omega
  have hu : t3Cut i 1 (t3Phi2Taup w ts) = t3Phi2Taup 1 (t3Cut i 1 ts) := by
    unfold t3Phi2Taup; t3_cuts [t3_cut_splat i 1 h]
  have ht : t3Cut i 1 (t3Phi2Tau w e (t3Phi2Taup w ts)) = t3Phi2Tau 1 e (t3Phi2Taup 1 (t3Cut i 1 ts)) := by
    rw [← hu]; unfold t3Phi2Tau; t3_cuts [t3_cut_splat i 1 h]
  rw [t3_phi2_loop w ts e hs, t3_phi2_loop 1 _ e hc, t3_cut_atan_real]
  have key := t3_for_hom' (fun r : Packet ℝ × PacketMask => (t3Cut i 1 r.1, t3CutM i 1 r.2))
    (fun _ => t3Phi2Step w e (t3Phi2Taup w ts)) (fun _ => t3Phi2Step 1 e (t3Phi2Taup 1 (t3Cut i 1 ts)))
    (Rs.rangeI 0 5) (t3Phi2Tau w e (t3Phi2Taup w ts),
      (t3Phi2Tau w e (t3Phi2Taup w ts)).abs.lt (Packet.splat ⟨(w : Int)⟩ (2.0 / Num.sqrt (Num.epsilon : ℝ))))
    (t3Phi2Tau 1 e (t3Phi2Taup 1 (t3Cut i 1 ts)), (t3Phi2Tau 1 e (t3Phi2Taup 1 (t3Cut i 1 ts))).abs.lt
      (Packet.splat ⟨((1 : Nat) : Int)⟩ (2.0 / Num.sqrt (Num.epsilon : ℝ)))) ?_ ?_
  · have k1 := congrArg Prod.fst key
    dsimp only at k1
    rw [k1]
  · t3_cuts [t3_cut_splat i 1 h, ht]
  · intro _ r
    rw [← hu]
    have ha : t3Cut i 1 (t3Phi2Arg w e r.1).atanh = (t3Phi2Arg 1 e (t3Cut i 1 r.1)).atanh := by
      rw [t3_cut_atanh _ _ _ (by rw [t3_cut_phi2_arg i 1 h, t3_below_phi2 w e he, t3_below_phi2 1 e he]),
        t3_cut_phi2_arg i 1 h]
    unfold t3Phi2Step
    t3_cuts [t3_cut_splat i 1 h, t3_cut_sinh, ha]

end
end ProjModel
