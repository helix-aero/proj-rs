import ProjProofs.Core.Projmath
import ProjModel.Gen.projections.mod_ster.s02

/-! # `mod_ster` (`alsk`, `gs50`, `gs48`, `lee_os`, `mil_os`): conformality on the sphere and on the ellipsoid -/

namespace ProjModel.X2ModSter

open Real LemmasB Filter Topology Gen.projmath

/-- Near `(lam, phi)` the kernel answers; there the images of the meridian and of the parallel are perpendicular, the
orientation is kept, and the scale is `k` along the parallel and `k (1 + d)` along the meridian (`d = 0`: exactly
conformal). `P` and `M` are the lengths on the ground of one radian of longitude and of one radian of latitude, in
semi-major axes. -/
def ConformalAt {ε : Type} (f : ℝ → ℝ → Except ε (ℝ × ℝ)) (P M lam phi k d : ℝ) : Prop :=
  ∃ X Y : ℝ → ℝ → ℝ, (∀ᶠ z in 𝓝 (lam, phi), f z.1 z.2 = .ok (X z.1 z.2, Y z.1 z.2)) ∧
    ∃ ux uy vx vy : ℝ,
      HasDerivAt (fun l => X l phi) ux lam ∧ HasDerivAt (fun l => Y l phi) uy lam ∧
      HasDerivAt (fun p => X lam p) vx phi ∧ HasDerivAt (fun p => Y lam p) vy phi ∧
      ux * vx + uy * vy = 0 ∧ 0 < ux * vy - uy * vx ∧
      ux ^ 2 + uy ^ 2 = (k * P) ^ 2 ∧ vx ^ 2 + vy ^ 2 = (k * (1 + d) * M) ^ 2

theorem x2_of_cr {ε : Type} {f : ℝ → ℝ → Except ε (ℝ × ℝ)} {X Y : ℝ → ℝ → ℝ} {P M lam phi k d A B q : ℝ}
    (h : ∀ᶠ z in 𝓝 (lam, phi), f z.1 z.2 = .ok (X z.1 z.2, Y z.1 z.2))
    (ux : HasDerivAt (fun l => X l phi) A lam) (uy : HasDerivAt (fun l => Y l phi) B lam)
    (vx : HasDerivAt (fun p => X lam p) (-(B * q)) phi) (vy : HasDerivAt (fun p => Y lam p) (A * q) phi)
    (hP : 0 < P) (hM : 0 < M) (hd : 0 < 1 + d) (hq : q = (1 + d) * M / P) (hk : 0 < k)
    (hn : A ^ 2 + B ^ 2 = (k * P) ^ 2) : ConformalAt f P M lam phi k d := by
  refine ⟨X, Y, h, _, _, _, _, ux, uy, vx, vy, by ring, ?_, hn, ?_⟩
  · have : A * (A * q) - B * -(B * q) = (A ^ 2 + B ^ 2) * q := by ring
    rw [this, hn, hq]
    positivity
  · have : (-(B * q)) ^ 2 + (A * q) ^ 2 = (A ^ 2 + B ^ 2) * q ^ 2 := by ring
    rw [this, hn, hq]
    field_simp

/-- The unit lengths of the ellipsoid on a parallel and on a meridian, over the semi-major axis. -/
noncomputable def par (e phi : ℝ) : ℝ := cos phi / √(1 - e ^ 2 * sin phi ^ 2)
noncomputable def mer (e phi : ℝ) : ℝ := (1 - e ^ 2) / √(1 - e ^ 2 * sin phi ^ 2) ^ 3

theorem x2_par_mer {e phi : ℝ} (h0 : 0 ≤ e) (h1 : e < 1) (h : |phi| < π / 2) :
    0 < par e phi ∧ 0 < mer e phi ∧ (1 - e ^ 2) / (cos phi * (1 - e ^ 2 * sin phi ^ 2)) = mer e phi / par e phi := by
  obtain ⟨p, q⟩ := denom_pos h0 h1 phi
  have hc := cos_pos' h
  have hw := sqrt_pos.mpr (p.trans_le q)
  have h2 := sq_sqrt (p.trans_le q).le
  unfold par mer
  refine ⟨by positivity, by positivity, ?_⟩
  generalize √(1 - e ^ 2 * sin phi ^ 2) = w at hw h2 ⊢
  rw [← h2]
  field_simp

/-! ## The polynomial -/

open Gen.projections.mod_ster

/-- The complex number of a pair. -/
noncomputable def toC (z : Complex ℝ) : ℂ := ⟨z.re, z.im⟩

/-- The value of `Σ cₖ zᵏ`, highest coefficient first. -/
noncomputable def horner (w : ℂ) (l : List (Complex ℝ)) (a : ℂ) : ℂ := l.foldl (fun a c => toC c + w * a) a

/-- `zpoly1` is Horner's scheme on complex numbers, times `z`. -/
theorem x2_zpoly1_eq (z : Complex ℝ) (coeff : Array (Complex ℝ)) :
    toC (zpoly1 z coeff) = toC z * horner (toC z) (Rs.slice coeff.reverse 1 (Int.ofNat coeff.reverse.size)).toList
      (toC (Rs.idx coeff ((Int.ofNat coeff.size) - 1))) := by
  have key : ∀ (l : List (Complex ℝ)) (a : Complex ℝ),
      toC (forIn (m := Id) l a fun term a => ForInStep.yield
        ({ re := term.re + z.re * a.re - z.im * a.im, im := term.im + z.re * a.im + z.im * a.re } : Complex ℝ)) =
      horner (toC z) l (toC a) := by
    intro l
    induction l with
    | nil => intro a; rfl
    | cons t l ih =>
      intro a
      simp only [List.forIn_cons, Bind.bind]
      rw [ih]
      unfold horner
      rw [List.foldl_cons]
      congr 1
      apply Complex.ext <;> simp [toC] <;> ring
  unfold zpoly1
  simp only [Id.run, ← Array.forIn_toList, Bind.bind, Pure.pure]
  num_goal
  rw [← key]
  apply Complex.ext <;> simp [toC] <;> ring

/-- The polynomial of the coefficients. -/
noncomputable def poly (coeff : Array (Complex ℝ)) (w : ℂ) : ℂ :=
  ∑ k ∈ Finset.range coeff.size, toC (coeff.getD k default) * w ^ (k + 1)

/-- The top `j` coefficients, by Horner's rule. -/
noncomputable def top (coeff : Array (Complex ℝ)) : ℕ → ℂ → ℂ
  | 0, _ => 0
  | j + 1, w => toC (coeff.getD (coeff.size - 1 - j) default) + w * top coeff j w

theorem x2_top_eq (coeff : Array (Complex ℝ)) (w : ℂ) (j : ℕ) (h : j ≤ coeff.size) :
    top coeff j w = ∑ i ∈ Finset.range j, toC (coeff.getD (coeff.size - j + i) default) * w ^ i := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [top, ih (by omega), Finset.sum_range_succ', Finset.mul_sum, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [show coeff.size - (j + 1) + (i + 1) = coeff.size - j + i by omega]; ring
    · rw [show coeff.size - (j + 1) + 0 = coeff.size - 1 - j by omega]; ring

theorem x2_top_full (coeff : Array (Complex ℝ)) (w : ℂ) : w * top coeff coeff.size w = poly coeff w := by
  rw [x2_top_eq coeff w _ le_rfl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.sub_self, zero_add]; ring

/-- `zpoly1` is the polynomial `Σ cₖ zᵏ⁺¹`: a holomorphic function, so the modified projection stays conformal. -/
theorem x2_zpoly1_poly (z : Complex ℝ) (coeff : Array (Complex ℝ)) (h : 0 < coeff.size) :
    toC (zpoly1 z coeff) = poly coeff (toC z) := by
  rw [x2_zpoly1_eq, ← x2_top_full]
  congr 1
  have key : ∀ j : ℕ, j < coeff.size → horner (toC z) ((coeff.toList.reverse.drop 1).take j)
      (toC (coeff.getD (coeff.size - 1) default)) = top coeff (j + 1) (toC z) := by
    intro j
    induction j with
    | zero => intro _; simp [horner, top]
    | succ j ih =>
      intro hj
      have hl : j < (coeff.toList.reverse.drop 1).length := by simp; omega
      rw [List.take_succ_eq_append_getElem hl]
      unfold horner at ih ⊢
      rw [List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil]
      show _ = toC (coeff.getD (coeff.size - 1 - (j + 1)) default) + toC z * top coeff (j + 1) (toC z)
      congr 2
      rw [List.getElem_drop, List.getElem_reverse, Array.getElem_toList, Array.getD_eq_getD_getElem?,
        Array.getElem?_eq_getElem (by omega), Option.getD_some]
      congr 1
      simp only [Array.length_toList]
      omega
  have e := key (coeff.size - 1) (by omega)
  rw [show coeff.size - 1 + 1 = coeff.size by omega, List.take_of_length_le (by simp)] at e
  rw [← e]
  unfold Rs.slice Rs.idx
  congr 2
  · apply Array.ext'; simp
  · congr 1
    simp only [Int.ofNat_eq_natCast]; omega

theorem x2_artanh_neg (x : ℝ) : artanh (-x) = -artanh x := by
  unfold artanh
  rw [show (1 + -x) / (1 - -x) = ((1 + x) / (1 - x))⁻¹ by rw [inv_div]; ring, sqrt_inv, log_inv]

theorem x2_gd_sin (b : ℝ) : sin (2 * arctan (exp b) - π / 2) = tanh b ∧ cos (2 * arctan (exp b) - π / 2) = 1 / cosh b := by
  have h1 := cos_sq_arctan (exp b)
  have h2 := cos_arctan_pos (exp b)
  have h3 : sin (arctan (exp b)) = exp b * cos (arctan (exp b)) := by
    rw [← tan_mul_cos h2.ne', tan_arctan]
  have hp := exp_pos b
  constructor
  · rw [sin_sub_pi_div_two, cos_two_mul, h1, tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, exp_neg]
    field_simp
    ring
  · rw [cos_sub_pi_div_two, sin_two_mul, h3, cosh_eq, exp_neg,
      show 2 * (exp b * cos (arctan (exp b))) * cos (arctan (exp b)) = 2 * exp b * cos (arctan (exp b)) ^ 2 by ring, h1]
    field_simp
    ring

/-- The derivative of the polynomial of the coefficients. -/
noncomputable def poly' (coeff : Array (Complex ℝ)) (w : ℂ) : ℂ :=
  ∑ k ∈ Finset.range coeff.size, toC (coeff.getD k default) * (((k : ℂ) + 1) * w ^ k)

theorem x2_poly_deriv (coeff : Array (Complex ℝ)) (w : ℂ) : HasDerivAt (poly coeff) (poly' coeff w) w := by
  have : poly coeff = fun w => ∑ k ∈ Finset.range coeff.size, toC (coeff.getD k default) * w ^ (k + 1) := rfl
  rw [this]
  refine HasDerivAt.fun_sum fun k _ => ?_
  exact ((hasDerivAt_pow (k + 1) w).const_mul _).congr_deriv (by push_cast; simp)

/-! ## The stereographic plane -/

/-- The oblique stereographic plane seen from a conformal latitude `F p` whose rate is `cos (F p) q`. -/
theorem x2_stereo {F : ℝ → ℝ} {s c lam phi q : ℝ} (hsc : s ^ 2 + c ^ 2 = 1) (hF : HasDerivAt F (cos (F phi) * q) phi)
    (hD : 0 < 1 + s * sin (F phi) + c * cos (F phi) * cos lam) :
    ∃ P Q : ℝ,
      HasDerivAt (fun l => 2 / (1 + s * sin (F phi) + c * cos (F phi) * cos l) * cos (F phi) * sin l) P lam ∧
      HasDerivAt (fun l => 2 / (1 + s * sin (F phi) + c * cos (F phi) * cos l) *
        (c * sin (F phi) - s * cos (F phi) * cos l)) Q lam ∧
      HasDerivAt (fun p => 2 / (1 + s * sin (F p) + c * cos (F p) * cos lam) * cos (F p) * sin lam) (-(Q * q)) phi ∧
      HasDerivAt (fun p => 2 / (1 + s * sin (F p) + c * cos (F p) * cos lam) *
        (c * sin (F p) - s * cos (F p) * cos lam)) (P * q) phi ∧
      P ^ 2 + Q ^ 2 = (2 * cos (F phi) / (1 + s * sin (F phi) + c * cos (F phi) * cos lam)) ^ 2 := by
  have hD' := hD.ne'
  have hsp := sin_sq_add_cos_sq (F phi)
  have hsl := sin_sq_add_cos_sq lam
  have dDl : HasDerivAt (fun l => 1 + s * sin (F phi) + c * cos (F phi) * cos l) (c * cos (F phi) * -sin lam) lam :=
    ((hasDerivAt_cos lam).const_mul (c * cos (F phi))).const_add _
  have dDp : HasDerivAt (fun p => 1 + s * sin (F p) + c * cos (F p) * cos lam)
      (s * (cos (F phi) * (cos (F phi) * q)) + c * (-sin (F phi) * (cos (F phi) * q)) * cos lam) phi :=
    ((hF.sin.const_mul s).const_add 1).add ((hF.cos.const_mul c).mul_const (cos lam))
  have ql := (hasDerivAt_const lam (2 : ℝ)).div dDl hD'
  have qp := (hasDerivAt_const phi (2 : ℝ)).div dDp hD'
  have a := (ql.mul_const (cos (F phi))).mul (hasDerivAt_sin lam)
  have b := ql.mul ((((hasDerivAt_cos lam).const_mul (s * cos (F phi))).const_sub (c * sin (F phi))))
  have cc := (qp.mul hF.cos).mul_const (sin lam)
  have d := qp.mul ((hF.sin.const_mul c).sub ((hF.cos.const_mul s).mul_const (cos lam)))
  simp only [Pi.div_apply, Pi.mul_apply, Pi.sub_apply] at a b cc d
  refine ⟨2 * cos (F phi) * (cos lam * (1 + s * sin (F phi)) + c * cos (F phi)) /
      (1 + s * sin (F phi) + c * cos (F phi) * cos lam) ^ 2,
    2 * cos (F phi) * (sin lam * (s + sin (F phi))) / (1 + s * sin (F phi) + c * cos (F phi) * cos lam) ^ 2,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine a.congr_deriv ?_
    clear a b cc d ql qp dDl dDp
    generalize sin (F phi) = S at *
    generalize cos (F phi) = C at *
    linear_combination (norm := (field_simp; ring)) (2 * c * C ^ 2 / (1 + s * S + c * C * cos lam) ^ 2) * hsl
  · refine b.congr_deriv ?_
    clear a b cc d ql qp dDl dDp
    generalize sin (F phi) = S at *
    generalize cos (F phi) = C at *
    linear_combination (norm := (field_simp; ring)) (2 * C * sin lam * S / (1 + s * S + c * C * cos lam) ^ 2) * hsc
  · refine cc.congr_deriv ?_
    clear a b cc d ql qp dDl dDp
    generalize sin (F phi) = S at *
    generalize cos (F phi) = C at *
    linear_combination (norm := (field_simp; ring)) (-(2 * sin lam * s * C * q) / (1 + s * S + c * C * cos lam) ^ 2) * hsp
  · refine d.congr_deriv ?_
    clear a b cc d ql qp dDl dDp
    generalize sin (F phi) = S at *
    generalize cos (F phi) = C at *
    linear_combination (norm := (field_simp; ring)) (2 * cos lam * C * q / (1 + s * S + c * C * cos lam) ^ 2) * hsc +
      (2 * cos lam * C * q * (s ^ 2 + c ^ 2) / (1 + s * S + c * C * cos lam) ^ 2) * hsp
  · have key : (cos lam * (1 + s * sin (F phi)) + c * cos (F phi)) ^ 2 + (sin lam * (s + sin (F phi))) ^ 2 =
        (1 + s * sin (F phi) + c * cos (F phi) * cos lam) ^ 2 := by
      linear_combination (sin lam ^ 2 * cos (F phi) ^ 2) * hsc + (sin lam ^ 2 * (1 - s ^ 2)) * hsp +
        ((1 + s * sin (F phi)) ^ 2 - (c * cos (F phi)) ^ 2) * hsl
    have := fun u v w : ℝ => show (2 * cos (F phi) * u / w ^ 2) ^ 2 + (2 * cos (F phi) * v / w ^ 2) ^ 2 =
      4 * cos (F phi) ^ 2 * (u ^ 2 + v ^ 2) / w ^ 4 by ring
    rw [this, key]
    field_simp
    ring

/-- The conformal latitude of the source is the exact one. -/
theorem x2_conformal_lat {e p : ℝ} (h0 : 0 ≤ e) (h1 : e < 1) (h : |p| < π / 2) :
    conformal p e = 2 * arctan (exp (iso e p)) - π / 2 := by
  have hE := abs_lt.mp (e_sin_lt h0 h1 p)
  have hr : 0 < (1 - e * sin p) / (1 + e * sin p) := div_pos (by linarith) (by linarith)
  have T : tan ((π / 2 + p) * (1 / 2)) = exp (artanh (sin p)) := by
    rw [show (π / 2 + p) * (1 / 2) = π / 4 - -p / 2 by ring, tan_quarter (by rwa [abs_neg]), sin_neg, x2_artanh_neg, neg_neg]
  unfold conformal
  num_goal
  rw [T, rpow_def_of_pos hr, ← exp_add]
  congr 4
  unfold iso shift
  rw [artanh_eq_half_log ⟨hE.1.le, hE.2.le⟩, show (1 - e * sin p) / (1 + e * sin p) = ((1 + e * sin p) / (1 - e * sin p))⁻¹ by
    rw [inv_div], log_inv]
  ring

/-- The point of the stereographic plane given to the polynomial. -/
noncomputable def plane (o : ModSter ℝ) (l χ : ℝ) : ℂ :=
  ⟨2 / (1 + o.schio * sin χ + o.cchio * cos χ * cos l) * cos χ * sin l,
    2 / (1 + o.schio * sin χ + o.cchio * cos χ * cos l) * (o.cchio * sin χ - o.schio * cos χ * cos l)⟩

/-- **The modified stereographic projections are conformal**, exactly, on the sphere (`e = 0`) and on the ellipsoid, for any
table of coefficients: wherever the polynomial does not fold (`poly' ≠ 0`), but at the antipode of the centre. -/
theorem x2_mod_ster_conformal (o : ModSter ℝ) (hn : 0 < o.coeff.size) (hsc : o.schio ^ 2 + o.cchio ^ 2 = 1) (h0 : 0 ≤ o.e)
    (h1 : o.e < 1) (lam phi χ : ℝ) (h : |phi| < π / 2) (hχ : χ = conformal phi o.e)
    (hD : 0 < 1 + o.schio * sin χ + o.cchio * cos χ * cos lam) (fold : poly' o.coeff (plane o lam χ) ≠ 0) :
    ConformalAt (ModSter.forward o) (par o.e phi) (mer o.e phi) lam phi
      (‖poly' o.coeff (plane o lam χ)‖ * (2 * cos χ / (par o.e phi * (1 + o.schio * sin χ + o.cchio * cos χ * cos lam)))) 0 := by
  obtain ⟨P, M, hPM⟩ := x2_par_mer h0 h1 h
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun p => 2 * arctan (exp (iso o.e p)) - π / 2 := ⟨_, rfl⟩
  have near : ∀ {p}, |p| < π / 2 → conformal p o.e = F p := fun h => by rw [x2_conformal_lat h0 h1 h, hF]
  have dF : HasDerivAt F (cos (F phi) * (mer o.e phi / par o.e phi)) phi := by
    have d := hasDerivAt_iso h0 h1 h
    rw [hPM] at d
    have g := (x2_gd_sin (iso o.e phi)).2
    rw [hF]
    refine ((d.exp.arctan.const_mul 2).sub_const _).congr_deriv ?_
    simp only
    rw [g, cosh_eq, exp_neg]
    have := exp_pos (iso o.e phi)
    field_simp
    ring
  rw [near h] at hχ
  have cF : 0 < cos (F phi) := by
    rw [hF]; simp only; rw [(x2_gd_sin _).2]; have := cosh_pos (iso o.e phi); positivity
  subst hχ
  obtain ⟨A, B, a1, a2, a3, a4, a5⟩ := x2_stereo hsc dF hD
  have path : ∀ {ξ η : ℝ → ℝ} {t a b : ℝ}, HasDerivAt ξ a t → HasDerivAt η b t →
      HasDerivAt (fun x => poly o.coeff ⟨ξ x, η x⟩) (poly' o.coeff ⟨ξ t, η t⟩ * ⟨a, b⟩) t := by
    intro ξ η t a b h1 h2
    have hw : HasDerivAt (fun x => (⟨ξ x, η x⟩ : ℂ)) ⟨a, b⟩ t := by
      have := h1.ofReal_comp.add (h2.ofReal_comp.mul_const Complex.I)
      have e : ∀ x y : ℝ, (⟨x, y⟩ : ℂ) = (x : ℂ) + y * Complex.I := fun x y => Complex.mk_eq_add_mul_I x y
      simp only [e]
      exact this
    exact (x2_poly_deriv o.coeff ⟨ξ t, η t⟩).comp_of_eq t hw rfl
  have re : ∀ {f : ℝ → ℂ} {t : ℝ} {c : ℂ}, HasDerivAt f c t → HasDerivAt (fun x => (f x).re) c.re t := fun h =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ h
  have im : ∀ {f : ℝ → ℂ} {t : ℝ} {c : ℂ}, HasDerivAt f c t → HasDerivAt (fun x => (f x).im) c.im t := fun h =>
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt _ h
  have L := path a1 a2
  have R := path a3 a4
  change HasDerivAt (fun x => poly o.coeff (plane o x (F phi))) (poly' o.coeff (plane o lam (F phi)) * ⟨A, B⟩) lam at L
  change HasDerivAt (fun x => poly o.coeff (plane o lam (F x))) (poly' o.coeff (plane o lam (F phi)) * _) phi at R
  have hc := norm_pos_iff.mpr fold
  have hc2 : ‖poly' o.coeff (plane o lam (F phi))‖ ^ 2 = (poly' o.coeff (plane o lam (F phi))).re ^ 2 +
      (poly' o.coeff (plane o lam (F phi))).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  generalize poly' o.coeff (plane o lam (F phi)) = c at L R hc hc2 ⊢
  refine x2_of_cr (X := fun l p => (poly o.coeff (plane o l (F p))).re) (Y := fun l p => (poly o.coeff (plane o l (F p))).im)
    ?_ (re L) (im L) (q := mer o.e phi / par o.e phi) ((re R).congr_deriv ?_) ((im R).congr_deriv ?_) P M (by norm_num)
    (by ring) (by positivity) ?_
  · have o1 : ∀ᶠ z : ℝ × ℝ in 𝓝 (lam, phi), |z.2| < π / 2 :=
      (continuous_snd.abs.tendsto (lam, phi)).eventually (gt_mem_nhds h)
    have cF' : ContinuousAt (fun z : ℝ × ℝ => F z.2) (lam, phi) :=
      ContinuousAt.comp (x := (lam, phi)) (g := F) dF.continuousAt continuousAt_snd
    have c1 : ContinuousAt (fun z : ℝ × ℝ => 1 + o.schio * sin (F z.2) + o.cchio * cos (F z.2) * cos z.1) (lam, phi) :=
      (continuousAt_const.add (continuousAt_const.mul (continuous_sin.continuousAt.comp cF'))).add
        ((continuousAt_const.mul (continuous_cos.continuousAt.comp cF')).mul
          (continuous_cos.continuousAt.comp continuousAt_fst))
    filter_upwards [o1, c1.tendsto.eventually (lt_mem_nhds hD)] with ⟨l, p⟩ g1 g2
    simp only at g1 g2 ⊢
    unfold ModSter.forward
    num_goal
    rw [near g1, ite_eq_right g2.ne']
    have pl : toC ⟨2 / (1 + o.schio * sin (F p) + o.cchio * cos (F p) * cos l) * cos (F p) * sin l,
        2 / (1 + o.schio * sin (F p) + o.cchio * cos (F p) * cos l) *
          (o.cchio * sin (F p) - o.schio * cos (F p) * cos l)⟩ = plane o l (F p) := rfl
    rw [← pl, ← x2_zpoly1_poly _ _ hn]
    rfl
  · simp only [Complex.mul_re, Complex.mul_im]; ring
  · simp only [Complex.mul_re, Complex.mul_im]; ring
  · have e1 : (c * ⟨A, B⟩ : ℂ).re ^ 2 + (c * ⟨A, B⟩ : ℂ).im ^ 2 = (c.re ^ 2 + c.im ^ 2) * (A ^ 2 + B ^ 2) := by
      simp only [Complex.mul_im, Complex.mul_re]; ring
    rw [e1, ← hc2, a5]
    field_simp

/-- The seven tables of the source. -/
noncomputable def tables : List (Array (Complex ℝ)) := [MIL_OS, LEE_OS, GS48, ALSK_E, ALSK_S, GS50_E, GS50_S]

theorem x2_no_fold {coeff : Array (Complex ℝ)} (h : coeff ∈ tables) {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    0 < coeff.size ∧ poly' coeff w ≠ 0 := by
  have gen : ∀ (l : List (Complex ℝ)) (a : Complex ℝ), 0 < a.re →
      ∑ k ∈ Finset.range l.length, (|(l.getD k default).re| + |(l.getD k default).im|) * (((k : ℝ) + 2) * (1 / 2) ^ (k + 1)) < a.re →
      0 < (Array.mk (a :: l)).size ∧ poly' (Array.mk (a :: l)) w ≠ 0 := by
    intro l a ha hb
    refine ⟨by simp, fun hz => ?_⟩
    unfold poly' at hz
    rw [List.size_toArray, List.length_cons, Finset.sum_range_succ'] at hz
    have e0 : toC ((Array.mk (a :: l)).getD 0 default) * (((0 : ℕ) : ℂ) + 1) * w ^ 0 = toC a := by simp [Array.getD]
    have e1 : ∀ k, (Array.mk (a :: l)).getD (k + 1) default = l.getD k default := by
      intro k; simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
    simp only [e1] at hz
    rw [← mul_assoc, e0] at hz
    have t : ‖toC a‖ ≤ ∑ k ∈ Finset.range l.length, (|(l.getD k default).re| + |(l.getD k default).im|) *
        (((k : ℝ) + 2) * (1 / 2) ^ (k + 1)) := by
      rw [show toC a = -∑ k ∈ Finset.range l.length, toC (l.getD k default) * ((((k + 1 : ℕ) : ℂ) + 1) * w ^ (k + 1)) by
        linear_combination hz, norm_neg]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_mul, norm_mul, norm_pow]
      have n1 : ‖toC (l.getD k default)‖ ≤ |(l.getD k default).re| + |(l.getD k default).im| :=
        Complex.norm_le_abs_re_add_abs_im _
      have n2 : ‖(((k + 1 : ℕ) : ℂ) + 1)‖ = (k : ℝ) + 2 := by
        rw [show (((k + 1 : ℕ) : ℂ) + 1) = (((k : ℝ) + 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity)]
      rw [n2]
      gcongr
    have : a.re ≤ ‖toC a‖ := (le_abs_self _).trans (Complex.abs_re_le_norm (toC a))
    linarith
  unfold tables at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gen _ _ (by simp only [c]; norm_num) (by simp only [c, List.length, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero, List.getD_cons_succ]; norm_num [abs_of_pos, abs_of_neg])
  · exact gen _ _ (by simp only [c]; norm_num) (by simp only [c, List.length, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero, List.getD_cons_succ]; norm_num [abs_of_pos, abs_of_neg])
  · exact gen _ _ (by simp only [c]; norm_num) (by simp only [c, List.length, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero, List.getD_cons_succ]; norm_num [abs_of_pos, abs_of_neg])
  · exact gen _ _ (by simp only [c]; norm_num) (by simp only [c, List.length, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero, List.getD_cons_succ]; norm_num [abs_of_pos, abs_of_neg])
  · exact gen _ _ (by simp only [c]; norm_num) (by simp only [c, List.length, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero, List.getD_cons_succ]; norm_num [abs_of_pos, abs_of_neg])
  · exact gen _ _ (by simp only [c]; norm_num) (by simp only [c, List.length, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero, List.getD_cons_succ]; norm_num [abs_of_pos, abs_of_neg])
  · exact gen _ _ (by simp only [c]; norm_num) (by simp only [c, List.length, Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero, List.getD_cons_succ]; norm_num [abs_of_pos, abs_of_neg])

/-- **`alsk`, `gs50`, `gs48`, `lee_os` and `mil_os` are conformal within 28 degrees of their centre** (`15 / 17` is the cosine
of 28.07 degrees): with any of the seven tables of the source the map does not fold there. -/
theorem x2_mod_ster_tables (o : ModSter ℝ) (ht : o.coeff ∈ tables) (hsc : o.schio ^ 2 + o.cchio ^ 2 = 1) (h0 : 0 ≤ o.e)
    (h1 : o.e < 1) (lam phi χ : ℝ) (h : |phi| < π / 2) (hχ : χ = conformal phi o.e)
    (near : 15 / 17 ≤ o.schio * sin χ + o.cchio * cos χ * cos lam) :
    ∃ k, 0 < k ∧ ConformalAt (ModSter.forward o) (par o.e phi) (mer o.e phi) lam phi k 0 := by
  have hw : ‖plane o lam χ‖ ≤ 1 / 2 := by
    rw [← abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← abs_norm]
    refine sq_le_sq.mp ?_
    rw [← Complex.normSq_eq_norm_sq]
    unfold plane
    rw [Complex.normSq_mk]
    have hD : 0 < 1 + o.schio * sin χ + o.cchio * cos χ * cos lam := by linarith
    have e : (cos χ * sin lam) ^ 2 + (o.cchio * sin χ - o.schio * cos χ * cos lam) ^ 2 =
        1 - (o.schio * sin χ + o.cchio * cos χ * cos lam) ^ 2 := by
      linear_combination (sin χ ^ 2 + cos χ ^ 2 * cos lam ^ 2) * hsc + sin_sq_add_cos_sq χ +
        cos χ ^ 2 * sin_sq_add_cos_sq lam
    have : ∀ D a b c : ℝ, 2 / D * a * b * (2 / D * a * b) + 2 / D * c * (2 / D * c) = 4 * ((a * b) ^ 2 + c ^ 2) / D ^ 2 := by
      intro D a b c; ring
    rw [this, e, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨n1, n2⟩ := x2_no_fold ht hw
  have hD : 0 < 1 + o.schio * sin χ + o.cchio * cos χ * cos lam := by linarith
  refine ⟨_, ?_, x2_mod_ster_conformal o n1 hsc h0 h1 lam phi χ h hχ hD n2⟩
  obtain ⟨P, -, -⟩ := x2_par_mer h0 h1 h
  have c : 0 < cos χ := by
    rw [hχ, x2_conformal_lat h0 h1 h, (x2_gd_sin _).2]
    have := cosh_pos (iso o.e phi)
    positivity
  have := norm_pos_iff.mpr n2
  positivity

end ProjModel.X2ModSter
