import ProjProofs.Core.T3Lanes

namespace ProjModel

open Gen.outside

theorem t3_min_idem (a b : Nat) : min a (min a b) = min a b := by omega

section
variable {α : Type} [Num α] (i n : Nat)

/-! ## Polynomials -/

theorem t3_cut_estrin4 (p : Packet α) (c : Array α) :
    t3Cut i n (Gen.simd.math.estrin4 p c) = Gen.simd.math.estrin4 (t3Cut i n p) c := by
  unfold Gen.simd.math.estrin4; t3_cuts []

theorem t3_cut_estrin5 (p : Packet α) (c : Array α) :
    t3Cut i n (Gen.simd.math.estrin5 p c) = Gen.simd.math.estrin5 (t3Cut i n p) c := by
  unfold Gen.simd.math.estrin5; t3_cuts []

theorem t3_cut_estrin5_monic (p : Packet α) (c : Array α) :
    t3Cut i n (Gen.simd.math.estrin5_monic p c) = Gen.simd.math.estrin5_monic (t3Cut i n p) c := by
  unfold Gen.simd.math.estrin5_monic; t3_cuts []

theorem t3_cut_estrin12 (p : Packet α) (c : Array α) :
    t3Cut i n (Gen.simd.math.estrin12 p c) = Gen.simd.math.estrin12 (t3Cut i n p) c := by
  unfold Gen.simd.math.estrin12; t3_cuts []

theorem t3_size_estrin4 (p : Packet α) (c : Array α) : (Gen.simd.math.estrin4 p c).lanes.size = p.lanes.size := by
  unfold Gen.simd.math.estrin4; t3_sizes []
theorem t3_size_estrin5 (p : Packet α) (c : Array α) : (Gen.simd.math.estrin5 p c).lanes.size = p.lanes.size := by
  unfold Gen.simd.math.estrin5; t3_sizes []
theorem t3_size_estrin5_monic (p : Packet α) (c : Array α) :
    (Gen.simd.math.estrin5_monic p c).lanes.size = p.lanes.size := by
  unfold Gen.simd.math.estrin5_monic; t3_sizes []
theorem t3_size_estrin12 (p : Packet α) (c : Array α) : (Gen.simd.math.estrin12 p c).lanes.size = p.lanes.size := by
  unfold Gen.simd.math.estrin12; t3_sizes []

theorem t3_cut_atan_rational (p : Packet α) :
    t3Cut i n (Gen.simd.math.atan_rational p) = Gen.simd.math.atan_rational (t3Cut i n p) := by
  unfold Gen.simd.math.atan_rational; t3_cuts [t3_cut_estrin4, t3_cut_estrin5_monic]
theorem t3_size_atan_rational (p : Packet α) : (Gen.simd.math.atan_rational p).lanes.size = p.lanes.size := by
  unfold Gen.simd.math.atan_rational; t3_sizes [t3_size_estrin4, t3_size_estrin5_monic]

theorem t3_cut_exp_reduced (p : Packet α) :
    t3Cut i n (Gen.simd.math.exp_reduced p) = Gen.simd.math.exp_reduced (t3Cut i n p) := by
  unfold Gen.simd.math.exp_reduced; t3_cuts [t3_cut_estrin12]
theorem t3_size_exp_reduced (p : Packet α) : (Gen.simd.math.exp_reduced p).lanes.size = p.lanes.size := by
  unfold Gen.simd.math.exp_reduced; t3_sizes [t3_size_estrin12]

/-! ## Horner loops -/

theorem t3_cut_horner (z x : Packet α) (l : Array α) (s : Packet α) :
    t3Cut i n (forIn (m := Id) l s fun c q => ForInStep.yield (z.mul_add q (x.splat_like c)))
      = forIn (m := Id) l (t3Cut i n s) fun c q =>
          ForInStep.yield ((t3Cut i n z).mul_add q ((t3Cut i n x).splat_like c)) := by
  rw [t3_for_fold, t3_for_fold]
  exact t3_foldl_map (t3Cut i n) _ _ (fun s c => by t3_cuts []) _ _

theorem t3_size_horner (z x : Packet α) (l : Array α) (s : Packet α) (h1 : z.lanes.size = x.lanes.size)
    (h2 : s.lanes.size = x.lanes.size) :
    (forIn (m := Id) l s fun c q => ForInStep.yield (z.mul_add q (x.splat_like c))).lanes.size = x.lanes.size := by
  rw [t3_for_fold]
  generalize l.toList = l
  induction l generalizing s with
  | nil => exact h2
  | cons a l ih => exact ih _ (by t3_sizes [h1, h2])

theorem t3_cut_sinh_series (p : Packet α) :
    t3Cut i n (Gen.simd.math.sinh_series p) = Gen.simd.math.sinh_series (t3Cut i n p) := by
  unfold Gen.simd.math.sinh_series
  simp only [Id.run, bind, pure]
  t3_cuts [t3_cut_horner]
theorem t3_size_sinh_series (p : Packet α) : (Gen.simd.math.sinh_series p).lanes.size = p.lanes.size := by
  unfold Gen.simd.math.sinh_series
  simp only [Id.run, bind, pure]
  rw [t3_size_fma, t3_size_horner _ _ _ _ (by t3_sizes []) (by t3_sizes [])]
  t3_sizes []

/-! ## Mantissa and exponent -/

theorem t3_cut_centered (p : Packet α) :
    (t3Cut i n (Gen.simd.math.centered_mantissa p).1, t3Cut i n (Gen.simd.math.centered_mantissa p).2)
      = Gen.simd.math.centered_mantissa (t3Cut i n p) := by
  unfold Gen.simd.math.centered_mantissa; t3_cuts []
theorem t3_cut_centered1 (p : Packet α) :
    t3Cut i n (Gen.simd.math.centered_mantissa p).1 = (Gen.simd.math.centered_mantissa (t3Cut i n p)).1 :=
  congrArg Prod.fst (t3_cut_centered i n p)
theorem t3_cut_centered2 (p : Packet α) :
    t3Cut i n (Gen.simd.math.centered_mantissa p).2 = (Gen.simd.math.centered_mantissa (t3Cut i n p)).2 :=
  congrArg Prod.snd (t3_cut_centered i n p)
theorem t3_size_centered (p : Packet α) : (Gen.simd.math.centered_mantissa p).1.lanes.size = p.lanes.size ∧
    (Gen.simd.math.centered_mantissa p).2.lanes.size = p.lanes.size := by
  unfold Gen.simd.math.centered_mantissa; constructor <;> t3_sizes []

theorem t3_cut_positive_normal (p : Packet α) :
    t3CutM i n (Gen.simd.math.positive_normal p) = Gen.simd.math.positive_normal (t3Cut i n p) := by
  unfold Gen.simd.math.positive_normal; t3_cuts []
theorem t3_size_positive_normal (p : Packet α) : (Gen.simd.math.positive_normal p).lanes.size = p.lanes.size := by
  unfold Gen.simd.math.positive_normal; t3_sizes []

theorem t3_cut_log1p_from (p q r : Packet α) :
    t3Cut i n (Gen.simd.math.log1p_from p q r)
      = Gen.simd.math.log1p_from (t3Cut i n p) (t3Cut i n q) (t3Cut i n r) := by
  unfold Gen.simd.math.log1p_from; t3_cuts []
theorem t3_size_log1p_from (p q r : Packet α) (h1 : q.lanes.size = p.lanes.size) (h2 : r.lanes.size = p.lanes.size) :
    (Gen.simd.math.log1p_from p q r).lanes.size = p.lanes.size := by
  unfold Gen.simd.math.log1p_from; t3_sizes [h1, h2]

theorem t3_cut_log_dd (p : Packet α) :
    (t3Cut i n (Gen.simd.math.log_dd p).1, t3Cut i n (Gen.simd.math.log_dd p).2)
      = Gen.simd.math.log_dd (t3Cut i n p) := by
  unfold Gen.simd.math.log_dd
  simp only [Id.run, bind, pure]
  t3_cuts [t3_cut_horner, t3_cut_centered1, t3_cut_centered2]
theorem t3_cut_log_dd1 (p : Packet α) :
    t3Cut i n (Gen.simd.math.log_dd p).1 = (Gen.simd.math.log_dd (t3Cut i n p)).1 :=
  congrArg Prod.fst (t3_cut_log_dd i n p)
theorem t3_cut_log_dd2 (p : Packet α) :
    t3Cut i n (Gen.simd.math.log_dd p).2 = (Gen.simd.math.log_dd (t3Cut i n p)).2 :=
  congrArg Prod.snd (t3_cut_log_dd i n p)
theorem t3_size_log_dd (p : Packet α) : (Gen.simd.math.log_dd p).1.lanes.size = p.lanes.size ∧
    (Gen.simd.math.log_dd p).2.lanes.size = p.lanes.size := by
  unfold Gen.simd.math.log_dd
  simp only [Id.run, bind, pure]
  constructor <;>
  t3_sizes [t3_size_centered, t3_size_horner]

/-! ## The transcendental functions -/

theorem t3_cut_add_one (p : Packet α) : t3Cut i n p.add_one = (t3Cut i n p).add_one := by
  unfold Packet.add_one; t3_cuts []
theorem t3_size_add_one (p : Packet α) : p.add_one.lanes.size = p.lanes.size := by
  unfold Packet.add_one; t3_sizes []

theorem t3_cut_exp (p : Packet α) : t3Cut i n p.exp = (t3Cut i n p).exp := by
  unfold Packet.exp; t3_cuts [t3_cut_exp_reduced]
theorem t3_size_exp (p : Packet α) : p.exp.lanes.size = p.lanes.size := by
  unfold Packet.exp; t3_sizes [t3_size_exp_reduced]

theorem t3_cut_log (p : Packet α) : t3Cut i n p.log = (t3Cut i n p).log := by
  unfold Packet.log
  t3_cuts [t3_cut_estrin5, t3_cut_estrin5_monic, t3_cut_centered1, t3_cut_centered2, t3_cut_positive_normal]
theorem t3_size_log (p : Packet α) : p.log.lanes.size = p.lanes.size := by
  unfold Packet.log
  t3_sizes [t3_size_estrin5, t3_size_estrin5_monic, t3_size_centered, t3_size_positive_normal]

theorem t3_cut_sin_cos (p : Packet α) :
    (t3Cut i n p.sin_cos.1, t3Cut i n p.sin_cos.2) = (t3Cut i n p).sin_cos := by
  unfold Packet.sin_cos; t3_cuts [t3_cut_estrin4]
theorem t3_cut_sin (p : Packet α) : t3Cut i n p.sin_cos.1 = (t3Cut i n p).sin_cos.1 :=
  congrArg Prod.fst (t3_cut_sin_cos i n p)
theorem t3_cut_cos (p : Packet α) : t3Cut i n p.sin_cos.2 = (t3Cut i n p).sin_cos.2 :=
  congrArg Prod.snd (t3_cut_sin_cos i n p)
theorem t3_size_sin_cos (p : Packet α) : p.sin_cos.1.lanes.size = p.lanes.size ∧ p.sin_cos.2.lanes.size = p.lanes.size := by
  unfold Packet.sin_cos; constructor <;> t3_sizes [t3_size_estrin4]

theorem t3_cut_tan (p : Packet α) : t3Cut i n p.tan = (t3Cut i n p).tan := by
  unfold Packet.tan; t3_cuts [t3_cut_sin, t3_cut_cos]
theorem t3_size_tan (p : Packet α) : p.tan.lanes.size = p.lanes.size := by
  unfold Packet.tan; t3_sizes [t3_size_sin_cos]

theorem t3_cut_atan2 (p q : Packet α) : t3Cut i n (p.atan2 q) = (t3Cut i n p).atan2 (t3Cut i n q) := by
  unfold Packet.atan2; t3_cuts [t3_cut_atan_rational]
theorem t3_size_atan2 (p q : Packet α) : (p.atan2 q).lanes.size = min p.lanes.size q.lanes.size := by
  unfold Packet.atan2; t3_sizes [t3_size_atan_rational, min_comm, min_left_comm, min_assoc, t3_min_idem]

theorem t3_cut_hypot (p q : Packet α) : t3Cut i n (p.hypot q) = (t3Cut i n p).hypot (t3Cut i n q) := by
  unfold Packet.hypot; t3_cuts []
theorem t3_size_hypot (p q : Packet α) : (p.hypot q).lanes.size = min p.lanes.size q.lanes.size := by
  unfold Packet.hypot; t3_sizes []

theorem t3_cut_powf (p q : Packet α) : t3Cut i n (p.powf q) = (t3Cut i n p).powf (t3Cut i n q) := by
  unfold Packet.powf
  t3_cuts [t3_cut_exp_reduced, t3_cut_positive_normal, t3_cut_log_dd1, t3_cut_log_dd2]
theorem t3_size_powf (p q : Packet α) : (p.powf q).lanes.size = min p.lanes.size q.lanes.size := by
  unfold Packet.powf
  t3_sizes [t3_size_exp_reduced, t3_size_positive_normal, t3_size_log_dd, min_comm, min_left_comm, min_assoc, t3_min_idem]

theorem t3_cut_sinh_exponential (p : Packet α) :
    t3Cut i n (Gen.simd.math.sinh_exponential p) = Gen.simd.math.sinh_exponential (t3Cut i n p) := by
  unfold Gen.simd.math.sinh_exponential; t3_cuts [t3_cut_exp]
theorem t3_size_sinh_exponential (p : Packet α) : (Gen.simd.math.sinh_exponential p).lanes.size = p.lanes.size := by
  unfold Gen.simd.math.sinh_exponential; t3_sizes [t3_size_exp]

end
end ProjModel
