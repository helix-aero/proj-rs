import ProjProofs.Reals
import ProjModel.Gen.projmath
import ProjModel.Gen.angle

/-! # Lemmas shared by the proofs of the spherical projections -/

namespace ProjModel.LotA

open Real

/-! ## `Except`, as `simp` sees it -/

section except
variable {ε ε' α β : Type}
@[simp] theorem pure_ok (a : α) : (pure a : Except ε α) = .ok a := rfl
@[simp] theorem throw_error (e : ε) : (throw e : Except ε α) = .error e := rfl
@[simp] theorem ok_bind (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl
@[simp] theorem error_bind (e : ε) (f : α → Except ε β) : (Except.error e >>= f) = .error e := rfl
@[simp] theorem mapError_ok (g : ε → ε') (a : α) : Except.mapError g (.ok a) = .ok a := rfl
@[simp] theorem mapError_error (g : ε → ε') (e : ε) :
    Except.mapError g (.error e : Except ε α) = .error (g e) := rfl
end except

/-! ## The literals that are integers -/

theorem lit0 : (0.0 : ℝ) = 0 := by norm_num
theorem lit1 : (1.0 : ℝ) = 1 := by norm_num
theorem lit2 : (2.0 : ℝ) = 2 := by norm_num
theorem lit3 : (3.0 : ℝ) = 3 := by norm_num
theorem lit4 : (4.0 : ℝ) = 4 := by norm_num
theorem lit5 : (5.0 : ℝ) = 5 := by norm_num
theorem lit6 : (6.0 : ℝ) = 6 := by norm_num
theorem lit8 : (8.0 : ℝ) = 8 := by norm_num
theorem litHalf : (0.5 : ℝ) = 1 / 2 := by norm_num
theorem litQuarter : (0.25 : ℝ) = 1 / 4 := by norm_num
theorem fracPi4_real : (Rs.fracPi4 : ℝ) = π / 4 := by
  show π / (4.0 : ℝ) = π / 4
  norm_num

/-! ## `aasin`, `aacos`, `asqrt`, `aatan2` -/

/-- `aasin` is `arcsin` up to its tolerance. -/
theorem aasin_ok {v : ℝ} (h : |v| ≤ 1.00000000000001) : Gen.projmath.aasin v = .ok (arcsin v) := by
  unfold Gen.projmath.aasin Gen.projmath.ONE_TOL
  simp only [num_abs, fracPi2_real, num_asin]
  by_cases h1 : |v| ≥ 1.0
  · rw [ite_eq_left h1, ite_eq_right (not_lt.mpr h)]
    change Except.ok _ = Except.ok _
    congr 1
    by_cases h0 : v < 0.0
    · rw [ite_eq_left h0]
      have h0 : v < 0 := by norm_num at h0; exact h0
      rw [abs_of_neg h0] at h1
      rw [arcsin_of_le_neg_one (by norm_num at h1; linarith)]
    · rw [ite_eq_right h0]
      have h0 : 0 ≤ v := by norm_num at h0; exact h0
      rw [abs_of_nonneg h0] at h1
      rw [arcsin_of_one_le (by norm_num at h1; linarith)]
  · rw [ite_eq_right h1]; rfl

/-- Past the tolerance, `aasin` refuses. -/
theorem aasin_error {v : ℝ} (h : 1.00000000000001 < |v|) : Gen.projmath.aasin v = .error () := by
  unfold Gen.projmath.aasin Gen.projmath.ONE_TOL
  simp only [num_abs, fracPi2_real, num_asin]
  have h1 : |v| ≥ 1.0 := by norm_num at h ⊢; linarith
  rw [ite_eq_left h1, ite_eq_left h]; rfl

theorem aasin_of_le_one {v : ℝ} (h : |v| ≤ 1) : Gen.projmath.aasin v = .ok (arcsin v) :=
  aasin_ok (h.trans (by norm_num))

theorem aasin_eq_ok {v a : ℝ} (h : Gen.projmath.aasin v = .ok a) : |v| ≤ 1.00000000000001 ∧ a = arcsin v := by
  by_cases hv : |v| ≤ 1.00000000000001
  · rw [aasin_ok hv] at h; exact ⟨hv, by cases h; rfl⟩
  · rw [aasin_error (not_le.mp hv)] at h; cases h

/-- `aacos` is `arccos` up to its tolerance. -/
theorem aacos_ok {v : ℝ} (h : |v| ≤ 1.00000000000001) : Gen.projmath.aacos v = .ok (arccos v) := by
  unfold Gen.projmath.aacos Gen.projmath.ONE_TOL
  simp only [num_abs, num_pi, num_acos]
  by_cases h1 : |v| ≥ 1.0
  · rw [ite_eq_left h1, ite_eq_right (not_lt.mpr h)]
    change Except.ok _ = Except.ok _
    congr 1
    by_cases h0 : v < 0.0
    · rw [ite_eq_left h0]
      have h0 : v < 0 := by norm_num at h0; exact h0
      rw [abs_of_neg h0] at h1
      rw [arccos_of_le_neg_one (by norm_num at h1; linarith)]
    · rw [ite_eq_right h0]
      have h0 : 0 ≤ v := by norm_num at h0; exact h0
      rw [abs_of_nonneg h0] at h1
      rw [arccos_of_one_le (by norm_num at h1; linarith)]
      norm_num
  · rw [ite_eq_right h1]; rfl

theorem aacos_error {v : ℝ} (h : 1.00000000000001 < |v|) : Gen.projmath.aacos v = .error () := by
  unfold Gen.projmath.aacos Gen.projmath.ONE_TOL
  simp only [num_abs, num_pi, num_acos]
  have h1 : |v| ≥ 1.0 := by norm_num at h ⊢; linarith
  rw [ite_eq_left h1, ite_eq_left h]; rfl

theorem asqrt_eq (v : ℝ) : Gen.projmath.asqrt v = √v := by
  unfold Gen.projmath.asqrt
  simp only [num_sqrt]
  split
  · next h => rw [sqrt_eq_zero_of_nonpos (by norm_num at h; exact h)]; norm_num
  · rfl

theorem aatan2_eq {n d : ℝ} (h : (1 : ℝ) / 10 ^ 50 ≤ |n| ∨ (1 : ℝ) / 10 ^ 50 ≤ |d|) :
    Gen.projmath.aatan2 n d = Complex.arg ⟨d, n⟩ := by
  unfold Gen.projmath.aatan2 Gen.projmath.ATOL
  simp only [num_abs, num_atan2]
  rw [ite_eq_right]
  rintro ⟨h1, h2⟩
  norm_num at h1 h2 h
  rcases h with h | h <;> linarith

/-! ## Angles -/

/-- `arcsin` is Hölder 1/2: what an error on a sine costs on the angle, pole included. -/
theorem abs_arcsin_sub_le {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |arcsin a - arcsin b| ≤ π * √(|a - b| / 2) := by
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (le_of_not_ge hab)
  have ha := abs_le.mp ha
  have hb := abs_le.mp hb
  set u := arcsin a with hu
  set v := arcsin b with hv
  have huv : v ≤ u := monotone_arcsin hab
  have hu2 : u ≤ π / 2 := arcsin_le_pi_div_two a
  have hv2 : -(π / 2) ≤ v := neg_pi_div_two_le_arcsin b
  have sa : sin u = a := sin_arcsin ha.1 ha.2
  have sb : sin v = b := sin_arcsin hb.1 hb.2
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  have hpi := pi_pos
  have key : ((u - v) / π) ^ 2 ≤ (a - b) / 2 := by
    rw [← sa, ← sb, sin_sub_sin]
    have h1 : 2 / π * ((u - v) / 2) ≤ sin ((u - v) / 2) := mul_le_sin (by linarith) (by linarith)
    have h2 : sin ((u - v) / 2) ≤ cos ((u + v) / 2) := by
      rw [← cos_pi_div_two_sub]
      rw [← cos_abs ((u + v) / 2)]
      apply cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
      rw [abs_le]; constructor <;> linarith
    have h3 : 0 ≤ (u - v) / π := by apply div_nonneg <;> linarith
    have h4 : 2 / π * ((u - v) / 2) = (u - v) / π := by ring
    rw [h4] at h1
    have h5 : 0 ≤ sin ((u - v) / 2) := h3.trans h1
    calc ((u - v) / π) ^ 2 ≤ sin ((u - v) / 2) * sin ((u - v) / 2) := by
          rw [sq]; exact mul_le_mul h1 h1 h3 h5
      _ ≤ sin ((u - v) / 2) * cos ((u + v) / 2) := mul_le_mul_of_nonneg_left h2 h5
      _ = _ := by ring
  have := le_sqrt_of_sq_le key
  rwa [div_le_iff₀ hpi, mul_comm] at this

/-- An error `d` on the sine of a latitude moves the latitude by at most `π √(d / 2)`. -/
theorem abs_arcsin_sub_self_le {a phi : ℝ} (ha : |a| ≤ 1) (h : |phi| ≤ π / 2) :
    |arcsin a - phi| ≤ π * √(|a - sin phi| / 2) := by
  have h' := abs_le.mp h
  have := abs_arcsin_sub_le ha (abs_sin_le_one phi)
  rwa [arcsin_sin h'.1 h'.2] at this

theorem cos_pos_of_abs {x : ℝ} (h : |x| < π / 2) : 0 < cos x :=
  cos_pos_of_mem_Ioo ⟨(abs_lt.mp h).1, (abs_lt.mp h).2⟩

theorem abs_sin_lt_one {x : ℝ} (h : |x| < π / 2) : |sin x| < 1 := by
  have := cos_pos_of_abs h
  rw [← sq_lt_one_iff_abs_lt_one]; nlinarith [sin_sq_add_cos_sq x]

theorem cos_nonneg_of_abs {x : ℝ} (h : |x| ≤ π / 2) : 0 ≤ cos x :=
  cos_nonneg_of_mem_Icc ⟨(abs_le.mp h).1, (abs_le.mp h).2⟩

theorem arcsin_sin_abs {x : ℝ} (h : |x| ≤ π / 2) : arcsin (sin x) = x :=
  arcsin_sin (abs_le.mp h).1 (abs_le.mp h).2

/-- The polar angle of `(r sin t, r cos t)`. -/
theorem arg_polar {r t : ℝ} (hr : 0 < r) (h1 : -π < t) (h2 : t ≤ π) :
    Complex.arg ⟨r * cos t, r * sin t⟩ = t := by
  have : (⟨r * cos t, r * sin t⟩ : ℂ) = r * (Complex.cos t + Complex.sin t * Complex.I) := by
    apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  rw [this]
  exact Complex.arg_mul_cos_add_sin_mul_I hr ⟨h1, h2⟩

/-- Away from the poles an error on the sine costs at most twice as much on the angle. -/
theorem abs_arcsin_sub_le_two {a b : ℝ} (ha : |a| ≤ 0.866) (hb : |b| ≤ 0.866) :
    |arcsin a - arcsin b| ≤ 2 * |a - b| := by
  have lip : ∀ x : ℝ, |x| ≤ 0.866 → HasDerivWithinAt arcsin (1 / √(1 - x ^ 2)) {x : ℝ | |x| ≤ 0.866} x := by
    intro x hx
    have := abs_le.mp hx
    norm_num at this
    exact (hasDerivAt_arcsin (by linarith) (by linarith)).hasDerivWithinAt
  have hc : Convex ℝ {x : ℝ | |x| ≤ 0.866} := by
    have : {x : ℝ | |x| ≤ 0.866} = Set.Icc (-0.866) 0.866 := by ext x; simp [abs_le]
    rw [this]; exact convex_Icc _ _
  have := hc.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 2) lip (fun x hx => ?_) hb ha
  · simpa [Real.norm_eq_abs] using this
  · have hx' : |x| ≤ 0.866 := hx
    have h2 : x ^ 2 ≤ 0.75 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg x) hx' 2).trans (by norm_num)
    have h3 : (1 / 2 : ℝ) ≤ √(1 - x ^ 2) := by
      apply le_sqrt_of_sq_le; norm_num at h2 ⊢; linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by linarith)]
    linarith

theorem abs_arctan_sub_le (a b : ℝ) : |arctan a - arctan b| ≤ |a - b| := by
  have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1) (f := arctan) (s := Set.univ)
    (fun x _ => (hasDerivAt_arctan x).hasDerivWithinAt) (fun x _ => ?_) (Set.mem_univ b) (Set.mem_univ a)
  · simpa [Real.norm_eq_abs] using this
  · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg x]

theorem abs_sin_sub_le (a b : ℝ) : |sin a - sin b| ≤ |a - b| := by
  have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1) (f := sin) (s := Set.univ)
    (fun x _ => (hasDerivAt_sin x).hasDerivWithinAt) (fun x _ => abs_cos_le_one x) (Set.mem_univ b) (Set.mem_univ a)
  simpa [Real.norm_eq_abs] using this

theorem abs_cos_sub_le (a b : ℝ) : |cos a - cos b| ≤ |a - b| := by
  have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1) (f := cos) (s := Set.univ)
    (fun x _ => (hasDerivAt_cos x).hasDerivWithinAt) (fun x _ => by simpa using abs_sin_le_one x)
    (Set.mem_univ b) (Set.mem_univ a)
  simpa [Real.norm_eq_abs] using this

/-- `C` stands for 1 in `C * v`. -/
theorem abs_scale_sub_le {C v e : ℝ} (hC : |C - 1| ≤ e) : |C * v - v| ≤ e * |v| := by
  have : C * v - v = (C - 1) * v := by ring
  rw [this, abs_mul]; exact mul_le_mul_of_nonneg_right hC (abs_nonneg _)

theorem abs_tan_half_le_one {phi : ℝ} (h : |phi| ≤ π / 2) : |tan (phi / 2)| ≤ 1 := by
  have hp := abs_le.mp h
  have hpi := pi_pos
  rw [abs_le, ← tan_pi_div_four, ← tan_neg]
  constructor <;> apply strictMonoOn_tan.monotoneOn <;>
    first | (constructor <;> linarith) | linarith

theorem tan_half_sq {phi : ℝ} (h : |phi| < π / 2) : 1 - tan (phi / 2) ^ 2 = cos phi / cos (phi / 2) ^ 2 := by
  have : 0 < cos (phi / 2) := cos_pos_of_abs (by rw [abs_div, abs_two]; linarith [abs_nonneg phi, pi_pos])
  have e : cos phi = cos (phi / 2) ^ 2 - sin (phi / 2) ^ 2 := by rw [← cos_two_mul']; congr 1; ring
  rw [tan_eq_sin_div_cos, e]; field_simp

/-- What a longitude becomes when the constants of the two directions are not exact inverses (`C` for 1)
and the parallel is measured at a latitude a little off (`w'` for `w`). -/
theorem abs_lon_sub_le {lam C w w' e d m : ℝ} (hC : |C - 1| ≤ e) (hw : |w - w'| ≤ d) (hm : 0 < m)
    (hmw : m ≤ w') : |lam * (C * w / w') - lam| ≤ |lam| * (e + (1 + e) * (d / m)) := by
  have hw' := hm.trans_le hmw
  have e1 : lam * (C * w / w') - lam = lam * ((C - 1) + C * ((w - w') / w')) := by field_simp; ring
  rw [e1, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (abs_add_le _ _).trans (add_le_add hC ?_)
  rw [abs_mul, abs_div, abs_of_pos hw']
  have hd := (abs_nonneg _).trans hw
  have he := (abs_nonneg _).trans hC
  have hC1 : |C| ≤ 1 + e := by
    have := abs_add_le (C - 1) 1
    simp only [sub_add_cancel, abs_one] at this; linarith
  apply mul_le_mul hC1 (div_le_div₀ hd hw hm hmw) (by positivity) (by positivity)

/-! ## Areas

`AreaScale f lam phi k`: near `(lam, phi)` the kernel `f` answers, and the area it gives to a small region
is `k` times the area on the sphere of radius 1. `InvAreaScale` says the same of an inverse kernel. -/

def AreaScale {ε : Type} (f : ℝ → ℝ → Except ε (ℝ × ℝ)) (lam phi k : ℝ) : Prop :=
  ∃ X Y : ℝ → ℝ → ℝ, (∀ᶠ l in nhds lam, f l phi = .ok (X l phi, Y l phi)) ∧
    (∀ᶠ p in nhds phi, f lam p = .ok (X lam p, Y lam p)) ∧
    ∃ xl xp yl yp, HasDerivAt (fun l => X l phi) xl lam ∧ HasDerivAt (fun p => X lam p) xp phi ∧
      HasDerivAt (fun l => Y l phi) yl lam ∧ HasDerivAt (fun p => Y lam p) yp phi ∧
      xl * yp - xp * yl = k * cos phi

def InvAreaScale {ε : Type} (f : ℝ → ℝ → Except ε (ℝ × ℝ)) (x y k : ℝ) : Prop :=
  ∃ L P : ℝ → ℝ → ℝ, (∀ᶠ u in nhds x, f u y = .ok (L u y, P u y)) ∧
    (∀ᶠ v in nhds y, f x v = .ok (L x v, P x v)) ∧
    ∃ lx ly px py, HasDerivAt (fun u => L u y) lx x ∧ HasDerivAt (fun v => L x v) ly y ∧
      HasDerivAt (fun u => P u y) px x ∧ HasDerivAt (fun v => P x v) py y ∧
      (lx * py - ly * px) * cos (P x y) = k

/-- The pseudocylindrical and cylindrical case: parallels are straight and evenly divided. -/
theorem AreaScale.of_pseudo {ε : Type} {f : ℝ → ℝ → Except ε (ℝ × ℝ)} {g h : ℝ → ℝ} {lam phi g' h' k : ℝ}
    (ok : ∀ l, ∀ᶠ p in nhds phi, f l p = .ok (l * g p, h p)) (hg : HasDerivAt g g' phi)
    (hh : HasDerivAt h h' phi) (e : g phi * h' = k * cos phi) : AreaScale f lam phi k :=
  ⟨fun l p => l * g p, fun _ p => h p, .of_forall fun l => (ok l).self_of_nhds, ok lam, _, _, _, _,
    (hasDerivAt_id lam).mul_const _, hg.const_mul _, hasDerivAt_const _ _, hh, by rw [← e]; ring⟩

theorem InvAreaScale.of_pseudo {ε : Type} {f : ℝ → ℝ → Except ε (ℝ × ℝ)} {g p : ℝ → ℝ} {x y g' p' k : ℝ}
    (ok : ∀ u, ∀ᶠ v in nhds y, f u v = .ok (u * g v, p v)) (hg : HasDerivAt g g' y)
    (hp : HasDerivAt p p' y) (e : g y * p' * cos (p y) = k) : InvAreaScale f x y k :=
  ⟨fun u v => u * g v, fun _ v => p v, .of_forall fun u => (ok u).self_of_nhds, ok x, _, _, _, _,
    (hasDerivAt_id x).mul_const _, hg.const_mul _, hasDerivAt_const _ _, hp, by rw [← e]; ring⟩

/-- The latitude is most often an `arcsin`: `cos` of it cancels the derivative of `arcsin`. -/
theorem InvAreaScale.of_arcsin' {ε : Type} {f : ℝ → ℝ → Except ε (ℝ × ℝ)} {g s : ℝ → ℝ} {x y g' s' k : ℝ}
    (okx : ∀ᶠ u in nhds x, f u y = .ok (u * g y, arcsin (s y)))
    (oky : ∀ᶠ v in nhds y, f x v = .ok (x * g v, arcsin (s v))) (hg : HasDerivAt g g' y)
    (hs : HasDerivAt s s' y) (h : |s y| < 1) (e : g y * s' = k) : InvAreaScale f x y k := by
  have h := abs_lt.mp h
  have h0 : 0 < 1 - s y ^ 2 := by nlinarith
  refine ⟨fun u v => u * g v, fun _ v => arcsin (s v), okx, oky, _, _, _, _,
    (hasDerivAt_id x).mul_const _, hg.const_mul _, hasDerivAt_const _ _,
    (hasDerivAt_arcsin h.1.ne' h.2.ne).comp y hs, ?_⟩
  rw [cos_arcsin, ← e]
  have := (sqrt_pos.mpr h0).ne'
  field_simp
  ring

theorem InvAreaScale.of_arcsin {ε : Type} {f : ℝ → ℝ → Except ε (ℝ × ℝ)} {g s : ℝ → ℝ} {x y g' s' k : ℝ}
    (ok : ∀ u, ∀ᶠ v in nhds y, f u v = .ok (u * g v, arcsin (s v))) (hg : HasDerivAt g g' y)
    (hs : HasDerivAt s s' y) (h : |s y| < 1) (e : g y * s' = k) : InvAreaScale f x y k :=
  .of_arcsin' (.of_forall fun u => (ok u).self_of_nhds) (ok x) hg hs h e

theorem eventually_abs_lt {s : ℝ → ℝ} {y c : ℝ} (hs : ContinuousAt s y) (h : |s y| < c) :
    ∀ᶠ v in nhds y, |s v| < c := hs.abs.eventually_lt continuousAt_const h

/-! ## Loops

`for` is `forIn`. A state that satisfies `P` on entry and is kept by each round leaves with `P`, or with
`Q` when the loop stopped on a `break`. -/

section loops
variable {ι σ ε : Type}

theorem list_inv (l : List ι) (f : ι → σ → Except ε (ForInStep σ)) (P Q : σ → Prop)
    (hy : ∀ a s s', P s → f a s = .ok (.yield s') → P s')
    (hd : ∀ a s s', P s → f a s = .ok (.done s') → Q s') :
    ∀ s r, P s → forIn l s f = .ok r → P r ∨ Q r := by
  induction l with
  | nil => intro s r hs h; rw [List.forIn_nil] at h; cases h; exact .inl hs
  | cons a l ih =>
    intro s r hs h
    rw [List.forIn_cons] at h
    match hf : f a s with
    | .error e => rw [hf] at h; cases h
    | .ok (.done s') => rw [hf] at h; cases h; exact .inr (hd a s _ hs hf)
    | .ok (.yield s') => rw [hf] at h; exact ih s' r (hy a s s' hs hf) h

theorem array_inv (l : Array ι) (f : ι → σ → Except ε (ForInStep σ)) (P Q : σ → Prop)
    (hy : ∀ a s s', P s → f a s = .ok (.yield s') → P s')
    (hd : ∀ a s s', P s → f a s = .ok (.done s') → Q s') (s r : σ) (hs : P s)
    (h : forIn l s f = .ok r) : P r ∨ Q r := by
  rw [← Array.forIn_toList] at h
  exact list_inv _ f P Q hy hd s r hs h

theorem range_inv (l : Std.Legacy.Range) (f : ℕ → σ → Except ε (ForInStep σ)) (P Q : σ → Prop)
    (hy : ∀ a s s', P s → f a s = .ok (.yield s') → P s')
    (hd : ∀ a s s', P s → f a s = .ok (.done s') → Q s') (s r : σ) (hs : P s)
    (h : forIn l s f = .ok r) : P r ∨ Q r := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  exact list_inv _ f P Q hy hd s r hs h

theorem list_inv_id (l : List ι) (f : ι → σ → Id (ForInStep σ)) (P Q : σ → Prop)
    (hy : ∀ a s s', P s → f a s = ForInStep.yield s' → P s')
    (hd : ∀ a s s', P s → f a s = ForInStep.done s' → Q s') :
    ∀ s, P s → P (forIn (m := Id) l s f) ∨ Q (forIn (m := Id) l s f) := by
  induction l with
  | nil => intro s hs; rw [List.forIn_nil]; exact .inl hs
  | cons a l ih =>
    intro s hs
    rw [List.forIn_cons]
    match hf : f a s with
    | .done s' => exact .inr (hd a s s' hs hf)
    | .yield s' => exact ih s' (hy a s s' hs hf)

theorem range_inv_id (l : Std.Legacy.Range) (f : ℕ → σ → Id (ForInStep σ)) (P Q : σ → Prop)
    (hy : ∀ a s s', P s → f a s = ForInStep.yield s' → P s')
    (hd : ∀ a s s', P s → f a s = ForInStep.done s' → Q s') (s : σ) (hs : P s) :
    P (forIn (m := Id) l s f) ∨ Q (forIn (m := Id) l s f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact list_inv_id _ f P Q hy hd s hs

theorem array_inv_id (l : Array ι) (f : ι → σ → Id (ForInStep σ)) (P Q : σ → Prop)
    (hy : ∀ a s s', P s → f a s = ForInStep.yield s' → P s')
    (hd : ∀ a s s', P s → f a s = ForInStep.done s' → Q s') (s : σ) (hs : P s) :
    P (forIn (m := Id) l s f) ∨ Q (forIn (m := Id) l s f) := by
  rw [← Array.forIn_toList]
  exact list_inv_id _ f P Q hy hd s hs

/-- Two runs of a loop, round by round: what relates their states on entry relates them on exit. -/
theorem list_rel {τ : Type} (R : σ → τ → Prop) (l : List ι) (f : ι → σ → Except ε (ForInStep σ))
    (g : ι → τ → Except ε (ForInStep τ))
    (h : ∀ a s t, R s t → (∃ e, f a s = .error e ∧ g a t = .error e) ∨
      (∃ s' t', R s' t' ∧ f a s = .ok (.yield s') ∧ g a t = .ok (.yield t')) ∨
      (∃ s' t', R s' t' ∧ f a s = .ok (.done s') ∧ g a t = .ok (.done t'))) :
    ∀ s t, R s t → (∃ e, forIn l s f = .error e ∧ forIn l t g = .error e) ∨
      ∃ s' t', R s' t' ∧ forIn l s f = .ok s' ∧ forIn l t g = .ok t' := by
  induction l with
  | nil => intro s t hs; exact .inr ⟨s, t, hs, rfl, rfl⟩
  | cons a l ih =>
    intro s t hs
    rw [List.forIn_cons, List.forIn_cons]
    rcases h a s t hs with ⟨e, h1, h2⟩ | ⟨s', t', hr, h1, h2⟩ | ⟨s', t', hr, h1, h2⟩
    · exact .inl ⟨e, by rw [h1]; rfl, by rw [h2]; rfl⟩
    · rw [h1, h2]; exact ih s' t' hr
    · exact .inr ⟨s', t', hr, by rw [h1]; rfl, by rw [h2]; rfl⟩

theorem array_rel {τ : Type} (R : σ → τ → Prop) (l : Array ι) (f : ι → σ → Except ε (ForInStep σ))
    (g : ι → τ → Except ε (ForInStep τ))
    (h : ∀ a s t, R s t → (∃ e, f a s = .error e ∧ g a t = .error e) ∨
      (∃ s' t', R s' t' ∧ f a s = .ok (.yield s') ∧ g a t = .ok (.yield t')) ∨
      (∃ s' t', R s' t' ∧ f a s = .ok (.done s') ∧ g a t = .ok (.done t')))
    (s : σ) (t : τ) (hs : R s t) : (∃ e, forIn l s f = .error e ∧ forIn l t g = .error e) ∨
      ∃ s' t', R s' t' ∧ forIn l s f = .ok s' ∧ forIn l t g = .ok t' := by
  rw [← Array.forIn_toList, ← Array.forIn_toList]
  exact list_rel R _ f g h s t hs

theorem range_rel {τ : Type} (R : σ → τ → Prop) (l : Std.Legacy.Range) (f : ℕ → σ → Except ε (ForInStep σ))
    (g : ℕ → τ → Except ε (ForInStep τ))
    (h : ∀ a s t, R s t → (∃ e, f a s = .error e ∧ g a t = .error e) ∨
      (∃ s' t', R s' t' ∧ f a s = .ok (.yield s') ∧ g a t = .ok (.yield t')) ∨
      (∃ s' t', R s' t' ∧ f a s = .ok (.done s') ∧ g a t = .ok (.done t')))
    (s : σ) (t : τ) (hs : R s t) : (∃ e, forIn l s f = .error e ∧ forIn l t g = .error e) ∨
      ∃ s' t', R s' t' ∧ forIn l s f = .ok s' ∧ forIn l t g = .ok t' := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.forIn_eq_forIn_range']
  exact list_rel R _ f g h s t hs

end loops

/-- What a latitude is worth when its sine is known to `d`: the pole is where it costs most. -/
theorem lat_of_sin' {a phi d : ℝ} (h : |phi| ≤ π / 2) (ha : |a - sin phi| ≤ d) :
    |arcsin a - phi| ≤ π * √(d / 2) ∧ (|sin phi| ≤ 0.865 → d ≤ 0.001 → |arcsin a - phi| ≤ 2 * d) := by
  constructor
  · set b := max (-1) (min 1 a) with hb
    have hab : arcsin a = arcsin b := by
      rw [hb]
      rcases le_total 1 a with h1 | h1
      · rw [min_eq_left h1, max_eq_right (by norm_num), arcsin_of_one_le h1, arcsin_one]
      · rw [min_eq_right h1]
        rcases le_total a (-1) with h2 | h2
        · rw [max_eq_left h2, arcsin_of_le_neg_one h2, arcsin_neg_one]
        · rw [max_eq_right h2]
    have hs := abs_le.mp (abs_sin_le_one phi)
    have h1 : |b| ≤ 1 := abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have h2 : |b - sin phi| ≤ d := by
      have hd := (abs_nonneg _).trans ha
      have ha := abs_le.mp ha
      rw [hb, abs_le]
      constructor
      · rcases le_total 1 a with h3 | h3
        · rw [min_eq_left h3, max_eq_right (by norm_num)]; linarith
        · rw [min_eq_right h3]; have := le_max_right (-1) a; linarith
      · rcases le_total a (-1) with h3 | h3
        · rw [min_eq_right (by linarith), max_eq_left h3]; linarith
        · have : max (-1) (min 1 a) ≤ a := max_le h3 (min_le_right _ _)
          linarith
    rw [hab]
    exact (abs_arcsin_sub_self_le h1 h).trans
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith)) pi_pos.le)
  · intro hs hd
    have h1 : |a| ≤ 0.866 := by
      have := abs_add_le (a - sin phi) (sin phi)
      rw [sub_add_cancel] at this; norm_num at hs hd ⊢; linarith
    have := abs_arcsin_sub_le_two h1 (hs.trans (by norm_num))
    rw [arcsin_sin_abs h] at this
    linarith

theorem lat_of_sin {a phi : ℝ} (h : |phi| ≤ π / 2) (ha : |a - sin phi| ≤ 1.0e-14) :
    |arcsin a - phi| ≤ 3e-7 ∧ (|sin phi| ≤ 0.865 → |arcsin a - phi| ≤ 2.0e-14) := by
  obtain ⟨h1, h2⟩ := lat_of_sin' h ha
  refine ⟨h1.trans ?_, fun hs => (h2 hs (by norm_num)).trans (by norm_num)⟩
  have h4 : √((1.0e-14 : ℝ) / 2) ≤ 7.2e-8 := sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have := pi_lt_d2
  calc _ ≤ 3.15 * 7.2e-8 := mul_le_mul this.le h4 (sqrt_nonneg _) (by norm_num)
    _ ≤ 3e-7 := by norm_num

/-- `t + sin t` reaches `π` at `π` and not before. -/
theorem abs_le_pi_of_add_sin {t : ℝ} (h : |t + sin t| ≤ π) : |t| ≤ π := by
  have h := abs_le.mp h
  rw [abs_le]
  constructor
  · by_contra hc
    have := sin_lt (x := -(t + π)) (by linarith)
    rw [sin_neg, sin_add_pi] at this; linarith
  · by_contra hc
    have := sin_lt (x := t - π) (by linarith)
    rw [sin_sub_pi] at this; linarith

/-! ## Newton's method

`r = z - (F z - y) / F' z` is the last iterate, taken when its step is under the tolerance. -/

theorem mean_slope {F F' : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s) (hF : ∀ z ∈ s, HasDerivAt F (F' z) z)
    {z phi : ℝ} (hz : z ∈ s) (hphi : phi ∈ s) : ∃ c ∈ s, F z - F phi = F' c * (z - phi) := by
  rcases lt_trichotomy z phi with h | h | h
  · obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope F F' h
      (fun x hx => (hF x (hs.ordConnected.out hz hphi hx)).continuousAt.continuousWithinAt)
      (fun x hx => hF x (hs.ordConnected.out hz hphi ⟨hx.1.le, hx.2.le⟩))
    refine ⟨c, hs.ordConnected.out hz hphi ⟨hc.1.le, hc.2.le⟩, ?_⟩
    rw [hc']; have : phi - z ≠ 0 := (sub_pos.mpr h).ne'
    field_simp; ring
  · exact ⟨z, hz, by rw [h]; ring⟩
  · obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope F F' h
      (fun x hx => (hF x (hs.ordConnected.out hphi hz hx)).continuousAt.continuousWithinAt)
      (fun x hx => hF x (hs.ordConnected.out hphi hz ⟨hx.1.le, hx.2.le⟩))
    refine ⟨c, hs.ordConnected.out hphi hz ⟨hc.1.le, hc.2.le⟩, ?_⟩
    rw [hc']; have : z - phi ≠ 0 := (sub_pos.mpr h).ne'
    field_simp

/-- On an interval where the slope is in `[m, M]`, the last iterate is within `tol (M / m - 1)` of the root. -/
theorem newton_exit {F F' : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s) (hF : ∀ z ∈ s, HasDerivAt F (F' z) z)
    {m M : ℝ} (hm : 0 < m) (hl : ∀ z ∈ s, m ≤ F' z) (hu : ∀ z ∈ s, F' z ≤ M) {z phi tol : ℝ} (hz : z ∈ s)
    (hphi : phi ∈ s) (ht : |(F z - F phi) / F' z| ≤ tol) :
    |z - (F z - F phi) / F' z - phi| ≤ tol * (M / m - 1) := by
  have hz0 := hm.trans_le (hl z hz)
  obtain ⟨c, hc, hcF⟩ := mean_slope hs hF hz hphi
  have hc0 := hm.trans_le (hl c hc)
  have e : z - (F z - F phi) / F' z - phi = (F z - F phi) / F' z * (F' z / F' c - 1) := by
    have : z - phi = (F z - F phi) / F' c := by rw [hcF]; field_simp
    have h2 : z - (F z - F phi) / F' z - phi = z - phi - (F z - F phi) / F' z := by ring
    rw [h2, this]; field_simp
  have hMm : m ≤ M := (hl z hz).trans (hu z hz)
  have h1 : 1 ≤ M / m := by rw [le_div_iff₀ hm]; linarith
  rw [e, abs_mul]
  apply mul_le_mul ht _ (abs_nonneg _) ((abs_nonneg _).trans ht)
  rw [abs_le]
  constructor
  · have : m / M ≤ F' z / F' c := by
      rw [div_le_div_iff₀ (hm.trans_le hMm) hc0]
      nlinarith [hl z hz, hu c hc]
    have h3 : 2 ≤ M / m + m / M := by
      rw [div_add_div _ _ hm.ne' (hm.trans_le hMm).ne', le_div_iff₀ (mul_pos hm (hm.trans_le hMm))]
      nlinarith [sq_nonneg (M - m)]
    linarith
  · have : F' z / F' c ≤ M / m := by
      rw [div_le_div_iff₀ hc0 hm]
      nlinarith [hl c hc, hu z hz]
    linarith

/-- One step of Newton where the slope is in `[m, (1 + q) m]`: the error is multiplied by `q` at most. -/
theorem newton_step {F F' : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s) (hF : ∀ z ∈ s, HasDerivAt F (F' z) z)
    {m q : ℝ} (hm : 0 < m) (hl : ∀ z ∈ s, m ≤ F' z) (hu : ∀ z ∈ s, F' z ≤ (1 + q) * m)
    {z phi : ℝ} (hz : z ∈ s) (hphi : phi ∈ s) :
    |z - (F z - F phi) / F' z - phi| ≤ q * |z - phi| ∧ |(F z - F phi) / F' z| ≤ (1 + q) * |z - phi| := by
  obtain ⟨c, hc, e⟩ := mean_slope hs hF hz hphi
  have hz0 := hm.trans_le (hl z hz)
  have hq : 0 ≤ q := by nlinarith [(hl z hz).trans (hu z hz)]
  have e1 : z - (F z - F phi) / F' z - phi = (1 - F' c / F' z) * (z - phi) := by rw [e]; field_simp; ring
  have e2 : (F z - F phi) / F' z = F' c / F' z * (z - phi) := by rw [e]; ring
  have h1 : F' c / F' z ≤ 1 + q := by
    rw [div_le_iff₀ hz0]; nlinarith [hu c hc, hl z hz]
  have h2 : 0 ≤ F' c / F' z := div_nonneg (hm.le.trans (hl c hc)) hz0.le
  have h3 : 1 - q ≤ F' c / F' z := by
    rw [le_div_iff₀ hz0]
    rcases le_total q 1 with h | h
    · nlinarith [hl c hc, hu z hz, mul_nonneg hq hq, mul_nonneg (mul_nonneg hq hq) hm.le,
        mul_le_mul_of_nonneg_left (hu z hz) (sub_nonneg.mpr h)]
    · nlinarith [hl c hc]
  constructor
  · rw [e1, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
  · rw [e2, abs_mul, abs_of_nonneg h2]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)

/-- After a Newton step `d`, the equation is off by `K d ^ 2` at most, `K` a Lipschitz constant of the slope. -/
theorem newton_quad {G G' : ℝ → ℝ} (hG : ∀ z, HasDerivAt G (G' z) z) {K : ℝ}
    (hL : ∀ a b, |G' a - G' b| ≤ K * |a - b|) {z p : ℝ} (h : G' z ≠ 0) :
    |G (z - (G z - p) / G' z) - p| ≤ K * ((G z - p) / G' z) ^ 2 := by
  set d := (G z - p) / G' z with hd
  have hs : Convex ℝ (Set.uIcc z (z - d)) := convex_uIcc _ _
  obtain ⟨c, hc, e⟩ := mean_slope hs (fun z _ => hG z) (Set.right_mem_uIcc (a := z) (b := z - d)) Set.left_mem_uIcc
  have e1 : G z - p = G' z * d := by rw [hd]; field_simp
  have e2 : G (z - d) - p = (G' z - G' c) * d := by
    have : G (z - d) - p = (G (z - d) - G z) + (G z - p) := by ring
    rw [this, e, e1]; ring
  have h1 : |z - c| ≤ |d| := by
    have := Set.abs_sub_left_of_mem_uIcc hc
    rw [abs_sub_comm] at this
    refine this.trans (le_of_eq ?_)
    rw [← abs_neg]; congr 1; ring
  rw [e2, abs_mul, ← sq_abs d, sq, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have hK : 0 ≤ K := by
    have := (abs_nonneg _).trans (hL 1 0); simpa using this
  exact (hL z c).trans (mul_le_mul_of_nonneg_left h1 hK)

/-- A `for` over `n` rounds that iterates `z - step z` and raises a flag once the step is under `tol`: with the
flag up, the result is one step after a point of any set the iteration stays in. -/
theorem flag_loop {ι ε : Type} (l : Array ι) (step : ℝ → ℝ) {tol z0 : ℝ}
    {f : ι → ℝ × Bool → Except ε (ForInStep (ℝ × Bool))}
    (hf : ∀ a s, f a s = if |step s.1| < tol then .ok (.done (s.1 - step s.1, true))
      else .ok (.yield (s.1 - step s.1, s.2)))
    {r : ℝ × Bool} (h : forIn l (z0, false) f = .ok r) (hr : r.2 = true) {I : Set ℝ} (h0 : z0 ∈ I)
    (hI : ∀ z ∈ I, z - step z ∈ I) : ∃ z ∈ I, r.1 = z - step z ∧ |step z| < tol := by
  have := array_inv l f (fun s => s.1 ∈ I ∧ s.2 = false) (fun s => ∃ z ∈ I, s.1 = z - step z ∧ |step z| < tol)
    (fun a s s' hs e => by
      rw [hf] at e; split at e
      · cases e
      · cases e; exact ⟨hI _ hs.1, hs.2⟩)
    (fun a s s' hs e => by
      rw [hf] at e; split at e
      · next h' => cases e; exact ⟨s.1, hs.1, rfl, h'⟩
      · cases e) (z0, false) r ⟨h0, rfl⟩ h
  rcases this with ⟨_, h⟩ | h
  · rw [hr] at h; cases h
  · exact h

/-- The same loop, with a contraction towards `phi`: after `n` rounds, `(1 + q) q^(n-1) |z0 - phi| < tol`
is enough for the flag to be up. -/
theorem flag_loop_converges {ι ε : Type} (l : Array ι) (step : ℝ → ℝ) {tol z0 phi q R : ℝ}
    {f : ι → ℝ × Bool → Except ε (ForInStep (ℝ × Bool))}
    (hf : ∀ a s, f a s = if |step s.1| < tol then .ok (.done (s.1 - step s.1, true))
      else .ok (.yield (s.1 - step s.1, s.2)))
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (h0 : |z0 - phi| ≤ R)
    (hs : ∀ z, |z - phi| ≤ R → |z - step z - phi| ≤ q * |z - phi| ∧ |step z| ≤ (1 + q) * |z - phi|)
    (hn : 0 < l.size) (ht : (1 + q) * (q ^ (l.size - 1) * R) < tol) :
    ∃ r, forIn l (z0, false) f = .ok (r, true) := by
  have key : ∀ (l : List ι) (z R' : ℝ), 0 < l.length → |z - phi| ≤ R' → R' ≤ R →
      (1 + q) * (q ^ (l.length - 1) * R') < tol → ∃ r, forIn l (z, false) f = .ok (r, true) := by
    intro l
    induction l with
    | nil => intro z R' h; simp at h
    | cons a l ih =>
      intro z R' _ hz hR ht
      rw [List.forIn_cons, hf]
      obtain ⟨h1, h2⟩ := hs z (hz.trans hR)
      split
      · exact ⟨_, rfl⟩
      · next hn =>
        cases l with
        | nil => exact absurd (lt_of_le_of_lt (h2.trans (mul_le_mul_of_nonneg_left hz (by linarith)))
            (by simpa using ht)) hn
        | cons b l =>
          have h3 : |z - step z - phi| ≤ q * R' := h1.trans (mul_le_mul_of_nonneg_left hz hq)
          have h4 : 0 ≤ R' := (abs_nonneg _).trans hz
          refine ih _ (q * R') (by simp) h3 (by nlinarith) ?_
          simp only [List.length_cons, Nat.add_sub_cancel] at ht ⊢
          rw [pow_succ] at ht
          calc _ = _ := by ring
            _ < tol := ht
  rw [← Array.forIn_toList]
  exact key l.toList z0 R (by simpa using hn) h0 le_rfl (by simpa using ht)

/-- Newton's method in such a loop, where the slope around the root is in `[m, (1 + q) m]`: it converges in the
rounds it has, and its answer is within `q tol` of the root. -/
theorem newton_loop {ι ε : Type} (l : Array ι) {F F' : ℝ → ℝ} {tol z0 phi q m R : ℝ}
    {f : ι → ℝ × Bool → Except ε (ForInStep (ℝ × Bool))}
    (hf : ∀ a s, f a s = if |(F s.1 - F phi) / F' s.1| < tol then .ok (.done (s.1 - (F s.1 - F phi) / F' s.1, true))
      else .ok (.yield (s.1 - (F s.1 - F phi) / F' s.1, s.2)))
    (hF : ∀ z, HasDerivAt F (F' z) z) (hm : 0 < m) (hq1 : q ≤ 1) (h0 : |z0 - phi| ≤ R)
    (hl : ∀ z, |z - phi| ≤ R → m ≤ F' z) (hu : ∀ z, |z - phi| ≤ R → F' z ≤ (1 + q) * m)
    (hn : 0 < l.size) (ht : (1 + q) * (q ^ (l.size - 1) * R) < tol) :
    ∃ r, forIn l (z0, false) f = .ok (r, true) ∧ |r - phi| ≤ q * tol := by
  have hR : 0 ≤ R := (abs_nonneg _).trans h0
  have hs : Convex ℝ {z | |z - phi| ≤ R} := by
    have : {z | |z - phi| ≤ R} = Metric.closedBall phi R := by ext z; simp [Real.dist_eq]
    rw [this]; exact convex_closedBall _ _
  have hphi : phi ∈ {z | |z - phi| ≤ R} := by simpa using hR
  have hq : 0 ≤ q := by
    have := (hl phi hphi).trans (hu phi hphi)
    nlinarith
  have hstep := fun z (hz : |z - phi| ≤ R) =>
    newton_step hs (fun z _ => hF z) hm hl hu (show z ∈ {z | |z - phi| ≤ R} from hz) hphi
  obtain ⟨r, hr⟩ := flag_loop_converges l (fun z => (F z - F phi) / F' z) hf hq hq1 h0 hstep hn ht
  refine ⟨r, hr, ?_⟩
  obtain ⟨z, hz, e, hz2⟩ := flag_loop l (fun z => (F z - F phi) / F' z) hf hr rfl (I := {z | |z - phi| ≤ R}) h0
    (fun z hz => ((hstep z hz).1.trans (mul_le_of_le_one_left (abs_nonneg _) hq1)).trans hz)
  have := newton_exit hs (fun z _ => hF z) hm hl hu hz hphi hz2.le
  simp only at e
  rw [e]
  have e2 : (1 + q) * m / m - 1 = q := by field_simp; ring
  rw [e2] at this; linarith

/-- The `while guard != 0` loop: `n` rounds at most of `z ↦ z - step z`, stopped once the step is under `tol`.
The guard is 0 on exit when it did not settle. -/
theorem guard_loop {ε : Type} (step : ℝ → ℝ) {tol z0 : ℝ} {n : ℤ}
    {f : ℕ → ℝ × ℤ → Except ε (ForInStep (ℝ × ℤ))}
    (hf : ∀ a s, f a s = if ¬ s.2 ≠ 0 then .ok (.done (s.1, s.2)) else
      if |step s.1| < tol then .ok (.done (s.1 - step s.1, s.2)) else .ok (.yield (s.1 - step s.1, s.2 - 1)))
    (hn0 : 0 ≤ n) (hn : n ≤ 1000000) {I : Set ℝ} (h0 : z0 ∈ I) (hI : ∀ z ∈ I, z - step z ∈ I) :
    ∃ r : ℝ × ℤ, forIn [:Rs.loopFuel] (z0, n) f = .ok r ∧ r.1 ∈ I ∧
      (r.2 ≠ 0 → ∃ z ∈ I, r.1 = z - step z ∧ |step z| < tol) := by
  have key : ∀ (l : List ℕ) (z : ℝ) (k : ℤ), z ∈ I → 0 ≤ k → k ≤ l.length → ∃ r : ℝ × ℤ,
      forIn l (z, k) f = .ok r ∧ r.1 ∈ I ∧ (r.2 ≠ 0 → ∃ z ∈ I, r.1 = z - step z ∧ |step z| < tol) := by
    intro l
    induction l with
    | nil =>
      intro z k hz h1 h2
      exact ⟨(z, k), rfl, hz, fun h => absurd (le_antisymm (by simpa using h2) h1) h⟩
    | cons a l ih =>
      intro z k hz h1 h2
      rw [List.forIn_cons, hf]
      by_cases hk : k = 0
      · subst hk
        exact ⟨(z, 0), by simp, hz, fun h => absurd rfl h⟩
      · rw [ite_eq_right (not_not.mpr hk)]
        split
        · next h => exact ⟨_, rfl, hI z hz, fun _ => ⟨z, hz, rfl, h⟩⟩
        · refine ih _ (k - 1) (hI z hz) (by omega) ?_
          simp only [List.length_cons] at h2
          push_cast at h2; omega
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact key _ z0 n h0 hn0 (by simpa [Rs.loopFuel, Std.Legacy.Range.size] using hn)

theorem abs_sub_le_of_deriv {G G' : ℝ → ℝ} {B K : ℝ} (hG : ∀ z, HasDerivAt G (G' z) z)
    (hK : ∀ z, |z| ≤ B → |G' z| ≤ K) {a b : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B) : |G a - G b| ≤ K * |a - b| := by
  have hs : Convex ℝ {z : ℝ | |z| ≤ B} := by
    have : {z : ℝ | |z| ≤ B} = Set.Icc (-B) B := by ext z; simp [abs_le]
    rw [this]; exact convex_Icc _ _
  have := hs.norm_image_sub_le_of_norm_hasDerivWithin_le (fun x _ => (hG x).hasDerivWithinAt)
    (fun x hx => by rw [Real.norm_eq_abs]; exact hK x hx) hb ha
  simpa [Real.norm_eq_abs] using this

/-- Where a Newton iteration stops tells how close its answer `r` is to the root, whatever the path: with a slope
of `m` at least and a curvature of `K` at most on `[-B, B]`, within `K tol ^ 2 / m`. -/
theorem newton_answer {F F' F'' : ℝ → ℝ} (hF : ∀ z, HasDerivAt F (F' z) z) (hF' : ∀ z, HasDerivAt F' (F'' z) z)
    {B m K tol : ℝ} (hm0 : 0 < m) (hm : ∀ z, |z| ≤ B → m ≤ F' z) (hK : ∀ z, |z| ≤ B → |F'' z| ≤ K)
    {z r phi : ℝ} (hr : |r| + tol ≤ B) (hphi : |phi| ≤ B) (e : r = z - (F z - F phi) / F' z)
    (ht : |(F z - F phi) / F' z| < tol) : |r - phi| ≤ K * tol ^ 2 / m := by
  have ht0 := (abs_nonneg _).trans_lt ht
  have hs : Convex ℝ {z : ℝ | |z| ≤ B} := by
    have : {z : ℝ | |z| ≤ B} = Set.Icc (-B) B := by ext z; simp [abs_le]
    rw [this]; exact convex_Icc _ _
  set d := (F z - F phi) / F' z with hd
  have hz : |z| ≤ B := by
    have := abs_add_le r d
    rw [show r + d = z by rw [e]; ring] at this; linarith
  have hrB : |r| ≤ B := by linarith
  obtain ⟨c, hc, hcF⟩ := mean_slope hs (fun z _ => hF z) (show r ∈ {z : ℝ | |z| ≤ B} from hrB) hphi
  have hzr : |z - r| = |d| := by rw [e]; congr 1; ring
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK z hz)
  have h1 : F r - F phi = -(F z - F r - F' z * (z - r)) := by
    have : z - r = d := by rw [e]; ring
    have hz0 := (hm0.trans_le (hm z hz)).ne'
    rw [this, hd]; field_simp; ring
  have h2 : |F z - F r - F' z * (z - r)| ≤ K * tol ^ 2 := by
    obtain ⟨b, hb, hbF⟩ := mean_slope (convex_uIcc r z) (fun z _ => hF z) Set.right_mem_uIcc Set.left_mem_uIcc
    have hb1 : |z - b| ≤ |z - r| := by
      have := Set.abs_sub_right_of_mem_uIcc hb
      rw [abs_sub_comm z b, abs_sub_comm z r] ; rw [abs_sub_comm z b, abs_sub_comm z r] at this; exact this
    have hbB : |b| ≤ B := hs.ordConnected.uIcc_subset hrB hz hb
    rw [hbF, ← sub_mul, abs_mul, sq, ← mul_assoc]
    have h3 := abs_sub_le_of_deriv hF' hK hbB hz
    rw [abs_sub_comm b z] at h3
    refine mul_le_mul (h3.trans (mul_le_mul_of_nonneg_left (hb1.trans (hzr ▸ ht.le)) hK0)) (hzr ▸ ht.le) (abs_nonneg _) (by positivity)
  rw [le_div_iff₀ hm0]
  have h4 : m * |r - phi| ≤ |F r - F phi| := by
    rw [hcF, abs_mul]
    exact mul_le_mul_of_nonneg_right ((hm c hc).trans (le_abs_self _)) (abs_nonneg _)
  rw [h1, abs_neg] at h4
  linarith

/-- The step near the root, by the curvature: the error is multiplied by `K R / m` at most in the ball of radius
`R`. -/
theorem newton_step_curv {F F' F'' : ℝ → ℝ} (hF : ∀ z, HasDerivAt F (F' z) z) (hF' : ∀ z, HasDerivAt F' (F'' z) z)
    {B m K R phi z : ℝ} (hm0 : 0 < m) (hm : ∀ z, |z| ≤ B → m ≤ F' z) (hK : ∀ z, |z| ≤ B → |F'' z| ≤ K)
    (hB : ∀ z, |z - phi| ≤ R → |z| ≤ B) (hz : |z - phi| ≤ R) :
    |z - (F z - F phi) / F' z - phi| ≤ K * R / m * |z - phi| ∧ |(F z - F phi) / F' z| ≤ (1 + K * R / m) * |z - phi| := by
  have hR := (abs_nonneg _).trans hz
  have hzB := hB z hz
  have hpB : |phi| ≤ B := hB phi (by simpa using hR)
  have hz0 := hm0.trans_le (hm z hzB)
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK z hzB)
  obtain ⟨c, hc, e⟩ := mean_slope (convex_uIcc phi z) (fun z _ => hF z) Set.right_mem_uIcc Set.left_mem_uIcc
  have hc1 : |z - c| ≤ |z - phi| := by
    have := Set.abs_sub_right_of_mem_uIcc hc
    exact this
  have hcB : |c| ≤ B := by
    apply hB
    have := Set.abs_sub_left_of_mem_uIcc hc
    exact this.trans hz
  have h1 : |(F' z - F' c) / F' z| ≤ K * R / m := by
    rw [abs_div, abs_of_pos hz0]
    exact div_le_div₀ (by positivity) ((abs_sub_le_of_deriv hF' hK hzB hcB).trans
      (mul_le_mul_of_nonneg_left (hc1.trans hz) hK0)) hm0 (hm z hzB)
  have e1 : z - (F z - F phi) / F' z - phi = (F' z - F' c) / F' z * (z - phi) := by rw [e]; field_simp; ring
  have e2 : (F z - F phi) / F' z = (1 - (F' z - F' c) / F' z) * (z - phi) := by rw [e]; field_simp; ring
  constructor
  · rw [e1, abs_mul]; exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  · rw [e2, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine (abs_sub _ _).trans ?_
    rw [abs_one]; linarith

theorem size_rangeI (a b : Int) : (Rs.rangeI a b).size = (b - a).toNat := by simp [Rs.rangeI]

theorem abs_clampF_le (x : ℝ) {b : ℝ} (h : 0 ≤ b) : |Rs.clampF x (-b) b| ≤ b := by
  unfold Rs.clampF
  split
  · rw [abs_neg, abs_of_nonneg h]
  · split
    · rw [abs_of_nonneg h]
    · next h1 h2 => exact abs_le.mpr ⟨not_lt.mp h1, not_lt.mp h2⟩

theorem clampF_eq {x b : ℝ} (h : |x| ≤ b) : Rs.clampF x (-b) b = x := by
  have := abs_le.mp h
  unfold Rs.clampF
  rw [ite_eq_right (not_lt.mpr this.1), ite_eq_right (not_lt.mpr this.2)]

end ProjModel.LotA
