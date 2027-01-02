import ProjProofs.LemmasB
import ProjProofs.Core.Projmath
import ProjModel.Gen.projections.laea.s02

/-! # `laea` on the ellipsoid: every region has on the map the area that it has on the ellipsoid

The program goes through the authalic latitude, a series in the third flattening `n` cut after `n⁶`. `x1_series` measures what the
cut leaves of the equation of equal areas; `x1_authalic` and `x1_through` make of it a statement on areas. -/

/-! ## Series in `n` cut after `n⁶`, computed on whole numbers -/

namespace ProjModel.X1Series

def va : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a :: s, [] => a :: s
  | a :: s, b :: t => (a + b) :: va s t

def vs (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: s => c * a :: vs c s

def vm : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: s, b => va (vs a b) (0 :: vm s b)

def vn : List ℤ → ℕ
  | [] => 0
  | a :: s => a.natAbs + vn s

noncomputable def ve (x : ℝ) : List ℤ → ℝ
  | [] => 0
  | a :: s => a + x * ve x s

def pa : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], b => b
  | a :: s, [] => a :: s
  | a :: s, b :: t => va a b :: pa s t

def ps (v : List ℤ) : List (List ℤ) → List (List ℤ)
  | [] => []
  | a :: s => vm v a :: ps v s

def pm : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], _ => []
  | a :: s, b => pa (ps a b) ([] :: pm s b)

def pn : List (List ℤ) → ℕ
  | [] => 0
  | a :: s => vn a + (pn s + 399) / 400

noncomputable def pe (n x : ℝ) : List (List ℤ) → ℝ
  | [] => 0
  | a :: s => ve x a + n * pe n x s

theorem x1_va (x : ℝ) : ∀ a b, ve x (va a b) = ve x a + ve x b
  | [], b => by simp [va, ve]
  | a :: s, [] => by simp [va, ve]
  | a :: s, b :: t => by simp only [va, ve, x1_va x s t]; push_cast; ring

theorem x1_vs (x : ℝ) (c : ℤ) : ∀ a, ve x (vs c a) = c * ve x a
  | [] => by simp [vs, ve]
  | a :: s => by simp only [vs, ve, x1_vs x c s]; push_cast; ring

theorem x1_vm (x : ℝ) : ∀ a b, ve x (vm a b) = ve x a * ve x b
  | [], b => by simp [vm, ve]
  | a :: s, b => by simp only [vm, ve, x1_va, x1_vs, x1_vm x s b]; push_cast; ring

theorem x1_vn {x : ℝ} (hx : |x| ≤ 1) : ∀ a, |ve x a| ≤ vn a
  | [] => by simp [vn, ve]
  | a :: s => by
    have h := x1_vn hx s
    simp only [vn, ve]
    push_cast [Nat.cast_natAbs]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans h

theorem x1_pa (n x : ℝ) : ∀ a b, pe n x (pa a b) = pe n x a + pe n x b
  | [], b => by simp [pa, pe]
  | a :: s, [] => by simp [pa, pe]
  | a :: s, b :: t => by simp only [pa, pe, x1_va, x1_pa n x s t]; ring

theorem x1_ps (n x : ℝ) (v : List ℤ) : ∀ a, pe n x (ps v a) = ve x v * pe n x a
  | [] => by simp [ps, pe]
  | a :: s => by simp only [ps, pe, x1_vm, x1_ps n x v s]; ring

theorem x1_pm (n x : ℝ) : ∀ a b, pe n x (pm a b) = pe n x a * pe n x b
  | [], b => by simp [pm, pe]
  | a :: s, b => by simp only [pm, pe, x1_pa, x1_ps, x1_pm n x s b, ve]; ring

theorem x1_pn {n x : ℝ} (h0 : 0 ≤ n) (h1 : n ≤ 1 / 400) (hx : |x| ≤ 1) : ∀ a, |pe n x a| ≤ pn a
  | [] => by simp [pn, pe]
  | a :: s => by
    have h := x1_pn h0 h1 hx s
    have hv := x1_vn hx a
    simp only [pn, pe]
    rw [Nat.cast_add]
    refine (abs_add_le _ _).trans (add_le_add hv ?_)
    rw [abs_mul, abs_of_nonneg h0]
    have : (pn s : ℝ) / 400 ≤ (((pn s + 399) / 400 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by norm_num)]
      have : pn s ≤ (pn s + 399) / 400 * 400 := by omega
      exact_mod_cast this
    calc n * |pe n x s| ≤ 1 / 400 * pn s := by gcongr
      _ = (pn s : ℝ) / 400 := by ring
      _ ≤ _ := this

theorem x1_split (n x : ℝ) (p : List (List ℤ)) : ∀ k, pe n x p = pe n x (p.take k) + n ^ k * pe n x (p.drop k) := by
  induction p with
  | nil => intro k; simp [pe]
  | cons a s ih =>
    intro k
    cases k with
    | zero => simp [pe]
    | succ k => simp only [List.take_succ_cons, List.drop_succ_cons, pe]; rw [ih k]; ring

/-- `d f` is the value of `p` to `k n⁷`. -/
structure Cut where
  d : ℕ
  p : List (List ℤ)
  k : ℕ

def Near (n x f : ℝ) (t : Cut) : Prop := |t.d * f - pe n x t.p| ≤ t.k * n ^ 7

namespace Cut

def mul (s t : Cut) : Cut :=
  ⟨s.d * t.d, (pm s.p t.p).take 7, pn ((pm s.p t.p).drop 7) + pn s.p * t.k + pn t.p * s.k + (s.k * t.k + 400 ^ 7 - 1) / 400 ^ 7⟩

def add (s t : Cut) : Cut := ⟨s.d * t.d, pa (ps [(t.d : ℤ)] s.p) (ps [(s.d : ℤ)] t.p), t.d * s.k + s.d * t.k⟩

def smul (c : ℤ) (s : Cut) : Cut := ⟨s.d, ps [c] s.p, c.natAbs * s.k⟩

def div (s : Cut) (m : ℕ) : Cut := ⟨s.d * m, s.p, s.k⟩

/-- `f` is the value of `p` to `k n⁷`. -/
def poly (p : List (List ℤ)) (k : ℕ) : Cut := ⟨10 ^ 12, ps [10 ^ 12] p, k * 10 ^ 12⟩

/-- `p` is the constant `c d`, and the error stays under `m d`. -/
def isConst (s : Cut) (c m : ℕ) : Bool :=
  (match s.p with
    | [] => false
    | a :: s' => (match a with
      | [] => false
      | b :: a' => decide (b = (c * s.d : ℕ)) && a'.all (· == 0)) && s'.all (·.all (· == 0))) && decide (s.k ≤ m * s.d) && decide (0 < s.d)

end Cut

section
variable {n x : ℝ} (h0 : 0 ≤ n) (h1 : n ≤ 1 / 400) (hx : |x| ≤ 1)

theorem x1_poly {f : ℝ} (p : List (List ℤ)) (k : ℕ) (h : |f - pe n x p| ≤ k * n ^ 7) : Near n x f (.poly p k) := by
  unfold Near Cut.poly
  rw [x1_ps]
  simp only [ve]
  rw [show ((10 ^ 12 : ℕ) : ℝ) = 10 ^ 12 by norm_num, show ((10 ^ 12 : ℤ) : ℝ) = 10 ^ 12 by norm_num,
    show ((k * 10 ^ 12 : ℕ) : ℝ) = k * 10 ^ 12 by push_cast; ring,
    show (10 : ℝ) ^ 12 * f - (10 ^ 12 + x * 0) * pe n x p = 10 ^ 12 * (f - pe n x p) by ring, abs_mul, abs_of_pos (by positivity)]
  linarith

include h0 h1 hx in
theorem x1_mul {f g : ℝ} {s t : Cut} (hf : Near n x f s) (hg : Near n x g t) : Near n x (f * g) (s.mul t) := by
  unfold Near Cut.mul at *
  have a := x1_split n x (pm s.p t.p) 7
  rw [x1_pm] at a
  have b := x1_pn h0 h1 hx ((pm s.p t.p).drop 7)
  have bs := x1_pn h0 h1 hx s.p
  have bt := x1_pn h0 h1 hx t.p
  have n7 : 0 ≤ n ^ 7 := by positivity
  have n71 : n ^ 7 ≤ 1 / 400 ^ 7 := (pow_le_pow_left₀ h0 h1 7).trans (by norm_num)
  have kk : (s.k : ℝ) * t.k / 400 ^ 7 ≤ ((s.k * t.k + 400 ^ 7 - 1) / 400 ^ 7 : ℕ) := by
    rw [div_le_iff₀ (by norm_num)]
    have : s.k * t.k ≤ (s.k * t.k + 400 ^ 7 - 1) / 400 ^ 7 * 400 ^ 7 := by generalize s.k * t.k = u; omega
    exact_mod_cast this
  generalize pe n x ((pm s.p t.p).drop 7) = hi at *
  generalize pe n x ((pm s.p t.p).take 7) = lo at *
  generalize pe n x s.p = P at *
  generalize pe n x t.p = Q at *
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
  generalize (((s.k * t.k + 400 ^ 7 - 1) / 400 ^ 7 : ℕ) : ℝ) = kl at *
  rw [show (s.d : ℝ) * t.d * (f * g) - lo = n ^ 7 * hi + P * (t.d * g - Q) + Q * (s.d * f - P) + (s.d * f - P) * (t.d * g - Q) by
    linear_combination a]
  generalize (s.d : ℝ) * f - P = α at *
  generalize (t.d : ℝ) * g - Q = β at *
  have e1 : |n ^ 7 * hi| ≤ pn ((pm s.p t.p).drop 7) * n ^ 7 := by rw [abs_mul, abs_of_nonneg n7, mul_comm]; gcongr
  have e2 : |P * β| ≤ pn s.p * (t.k * n ^ 7) := by rw [abs_mul]; gcongr
  have e3 : |Q * α| ≤ pn t.p * (s.k * n ^ 7) := by rw [abs_mul]; gcongr
  have e4 : |α * β| ≤ kl * n ^ 7 := by
    rw [abs_mul]
    calc |α| * |β| ≤ (s.k * n ^ 7) * (t.k * n ^ 7) := by gcongr
      _ ≤ (s.k * (1 / 400 ^ 7)) * (t.k * n ^ 7) := by gcongr
      _ = s.k * t.k / 400 ^ 7 * n ^ 7 := by ring
      _ ≤ _ := by gcongr
  calc _ ≤ |n ^ 7 * hi| + |P * β| + |Q * α| + |α * β| :=
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ ≤ _ := by linarith

theorem x1_add {f g : ℝ} {s t : Cut} (hf : Near n x f s) (hg : Near n x g t) : Near n x (f + g) (s.add t) := by
  unfold Near Cut.add at *
  rw [x1_pa, x1_ps, x1_ps]
  simp only [ve]
  push_cast
  rw [show (s.d : ℝ) * t.d * (f + g) - ((t.d + x * 0) * pe n x s.p + (s.d + x * 0) * pe n x t.p) =
    t.d * (s.d * f - pe n x s.p) + s.d * (t.d * g - pe n x t.p) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
  have := mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α := ℝ) t.d)
  have := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) s.d)
  linarith

theorem x1_smul {f : ℝ} {s : Cut} (c : ℤ) (hf : Near n x f s) : Near n x (c * f) (s.smul c) := by
  unfold Near Cut.smul at *
  rw [x1_ps]
  simp only [ve]
  push_cast [Nat.cast_natAbs]
  rw [show (s.d : ℝ) * (c * f) - (c + x * 0) * pe n x s.p = c * (s.d * f - pe n x s.p) by ring, abs_mul, mul_assoc]
  gcongr

theorem x1_div {f : ℝ} {s : Cut} (m : ℕ) (hm : 0 < m) (hf : Near n x f s) : Near n x (f / m) (s.div m) := by
  unfold Near Cut.div at *
  push_cast
  have : (m : ℝ) ≠ 0 := by positivity
  rwa [show (s.d : ℝ) * m * (f / m) = s.d * f by field_simp]

theorem x1_zeros (x : ℝ) : ∀ a : List ℤ, a.all (· == 0) = true → ve x a = 0
  | [], _ => rfl
  | a :: s, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    simp only [ve, h.1, x1_zeros x s h.2]; simp

theorem x1_zeros' (n x : ℝ) : ∀ a : List (List ℤ), a.all (·.all (· == 0)) = true → pe n x a = 0
  | [], _ => rfl
  | a :: s, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [pe, x1_zeros x a h.1, x1_zeros' n x s h.2]; simp

include h0 in
theorem x1_const {f : ℝ} {s : Cut} {c m : ℕ} (hf : Near n x f s) (h : s.isConst c m = true) : |f - c| ≤ m * n ^ 7 := by
  obtain ⟨d, p, k⟩ := s
  unfold Cut.isConst at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h2, h3⟩, h4⟩ := h
  rcases p with _ | ⟨_ | ⟨b, a⟩, q⟩
  · simp at h2
  · simp at h2
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    unfold Near at hf
    simp only [pe, ve, x1_zeros x a h2.1.2, x1_zeros' n x q h2.2, h2.1.1] at hf
    push_cast at hf
    have d0 : (0 : ℝ) < d := by exact_mod_cast h4
    have k0 : (k : ℝ) ≤ m * d := by exact_mod_cast h3
    rw [show (d : ℝ) * f - (c * d + x * 0 + n * 0) = d * (f - c) by ring, abs_mul, abs_of_pos d0] at hf
    refine le_of_mul_le_mul_left (hf.trans ?_) d0
    calc (k : ℝ) * n ^ 7 ≤ m * d * n ^ 7 := by gcongr
      _ = _ := by ring

end

/-- `2 (Σ Cₖ sin 2kφ) / sin 2φ`, times 1915538625. -/
def slopeCut : List (List ℤ) := [[], [-5108103000], [-340540200, 5789183400], [3140537400, 583783200, -8281072800],
  [678918240, -7835667840, -970809840, 12988095120], [-1618638840, -1411693920, 17868745440, 1604977920, -21423991680],
  [-427308728, 7665541944, 2797912640, -39040131776, -2660461056, 36498190208]]

/-- The derivative of the authalic latitude, times 1915538625. -/
def rateCut : List (List ℤ) := [[1915538625], [0, -5108103000], [-5789183400, -340540200, 11578366800],
  [-583783200, 19702683000, 1167566400, -24843218400], [7835667840, 2620537920, -54635621040, -2912429520, 51952380480],
  [1411693920, -37356129720, -7638321600, 139302203040, 6419911680, -107119958400],
  [-7665541944, -6023134008, 132451479216, 19035582144, -338651478144, -13302305280, 218989141248]]

namespace Cut

def g : Cut := (poly slopeCut 0).div 1915538625
def b : Cut := (poly rateCut 0).div 1915538625
def v : Cut := (poly [[1, -1]] 0).div 2
def one : Cut := poly [[1]] 0
def w : Cut := ((poly [[1, 0, -1]] 0).div 4).mul (g.mul g)
def co : Cut := (one.smul 720 |>.add <| w.mul <| (one.smul (-360)).add <| w.mul <| (one.smul 30).add (w.smul (-1))).div 720
def si : Cut := (one.smul 5040 |>.add <| w.mul <| (one.smul (-840)).add <| w.mul <| (one.smul 42).add (w.smul (-1))).div 5040
def z : Cut := (poly [[], [4]] 0).mul (poly [[1], [-2], [3], [-4], [5], [-6], [7]] 9)
def tl (m : ℕ) (t : Cut) : Cut := (one.div m).add (z.mul t)
def qq : Cut := ((poly [[1], [2], [1]] 0).mul (poly [[1], [2], [3], [4], [5], [6], [7]] 9)).add
  (tl 1 <| tl 3 <| tl 5 <| tl 7 <| tl 9 <| tl 11 <| tl 13 <| tl 15 <| tl 17 (one.div 19))
def den : Cut := one.add ((v.mul z).smul (-1))
def all : Cut := (((co.add ((v.mul (g.mul si)).smul (-1))).mul b).mul (den.mul den)).mul qq

end Cut

theorem x1_all : Cut.all.isConst 2 24000 = true := by decide +kernel

section
variable (n x : ℝ)

noncomputable def slope : ℝ := pe n x slopeCut / (1915538625 : ℕ)
noncomputable def rate : ℝ := pe n x rateCut / (1915538625 : ℕ)
noncomputable def sqCut : ℝ := (1 - x ^ 2) / (4 : ℕ) * (slope n x * slope n x)
noncomputable def cosCut (w : ℝ) : ℝ := (((720 : ℤ) : ℝ) * 1 + w * (((-360 : ℤ) : ℝ) * 1 + w * (((30 : ℤ) : ℝ) * 1 + ((-1 : ℤ) : ℝ) * w))) / (720 : ℕ)
noncomputable def sincCut (w : ℝ) : ℝ := (((5040 : ℤ) : ℝ) * 1 + w * (((-840 : ℤ) : ℝ) * 1 + w * (((42 : ℤ) : ℝ) * 1 + ((-1 : ℤ) : ℝ) * w))) / (5040 : ℕ)
noncomputable def es : ℝ := 4 * n * (1 / (1 + n) ^ 2)
noncomputable def tail (m : ℕ) (z t : ℝ) : ℝ := 1 / m + z * t
noncomputable def pole : ℝ := (1 + n) ^ 2 * (1 / (1 - n) ^ 2) + tail 1 (es n) (tail 3 (es n) (tail 5 (es n) (tail 7 (es n) (tail 9 (es n)
  (tail 11 (es n) (tail 13 (es n) (tail 15 (es n) (tail 17 (es n) (1 / (19 : ℕ))))))))))
noncomputable def den : ℝ := 1 + ((-1 : ℤ) : ℝ) * ((1 - x) / (2 : ℕ) * es n)

/-- The equation of equal areas between the ellipsoid and the sphere of the authalic latitude, cut after `n⁶`. -/
theorem x1_series {n x : ℝ} (h0 : 0 ≤ n) (h1 : n ≤ 1 / 400) (hx : |x| ≤ 1) :
    |(cosCut (sqCut n x) + ((-1 : ℤ) : ℝ) * ((1 - x) / (2 : ℕ) * (slope n x * sincCut (sqCut n x)))) * rate n x * (den n x * den n x) * pole n - 2| ≤
      24000 * n ^ 7 := by
  have m := fun {f g : ℝ} {s t : Cut} (a : Near n x f s) (b : Near n x g t) => x1_mul h0 h1 hx a b
  have exact : ∀ (f : ℝ) (p : List (List ℤ)), f = pe n x p → Near n x f (.poly p 0) := fun f p e =>
    x1_poly p 0 (by rw [e]; simp)
  have one : Near n x 1 Cut.one := exact _ _ (by simp [pe, ve])
  have g : Near n x (slope n x) Cut.g := x1_div _ (by norm_num) (exact _ _ rfl)
  have b : Near n x (rate n x) Cut.b := x1_div _ (by norm_num) (exact _ _ rfl)
  have v : Near n x ((1 - x) / (2 : ℕ)) Cut.v := x1_div _ (by norm_num) (exact _ _ (by simp [pe, ve]; ring))
  have w : Near n x (sqCut n x) Cut.w := m (x1_div _ (by norm_num) (exact _ _ (by simp [pe, ve]; ring))) (m g g)
  have co : Near n x (cosCut (sqCut n x)) Cut.co := x1_div _ (by norm_num) (x1_add (x1_smul _ one) (m w (x1_add (x1_smul _ one)
    (m w (x1_add (x1_smul _ one) (x1_smul _ w))))))
  have si : Near n x (sincCut (sqCut n x)) Cut.si := x1_div _ (by norm_num) (x1_add (x1_smul _ one) (m w (x1_add (x1_smul _ one)
    (m w (x1_add (x1_smul _ one) (x1_smul _ w))))))
  have n7 : 0 ≤ n ^ 7 := by positivity
  have i1 : Near n x (1 / (1 + n) ^ 2) (.poly [[1], [-2], [3], [-4], [5], [-6], [7]] 9) := by
    refine x1_poly _ _ ?_
    have hp : (0 : ℝ) < (1 + n) ^ 2 := by positivity
    rw [show 1 / (1 + n) ^ 2 - pe n x [[1], [-2], [3], [-4], [5], [-6], [7]] = -((8 + 7 * n) * n ^ 7 / (1 + n) ^ 2) by
      simp only [pe, ve]; push_cast; field_simp; ring, abs_neg, abs_of_nonneg (by positivity), div_le_iff₀ hp]
    push_cast
    have : 8 + 7 * n ≤ 9 * (1 + n) ^ 2 := by linarith [show (1 + n) ^ 2 = 1 + 2 * n + n ^ 2 by ring, sq_nonneg n]
    calc (8 + 7 * n) * n ^ 7 ≤ 9 * (1 + n) ^ 2 * n ^ 7 := by gcongr
      _ = _ := by ring
  have i2 : Near n x (1 / (1 - n) ^ 2) (.poly [[1], [2], [3], [4], [5], [6], [7]] 9) := by
    refine x1_poly _ _ ?_
    have hq : 0 < 1 - n := by linarith
    have hp : (0 : ℝ) < (1 - n) ^ 2 := by positivity
    rw [show 1 / (1 - n) ^ 2 - pe n x [[1], [2], [3], [4], [5], [6], [7]] = (8 - 7 * n) * n ^ 7 / (1 - n) ^ 2 by
      simp only [pe, ve]; push_cast; field_simp; ring,
      abs_of_nonneg (div_nonneg (mul_nonneg (by linarith) n7) hp.le), div_le_iff₀ hp]
    push_cast
    have : 8 - 7 * n ≤ 9 * (1 - n) ^ 2 := by linarith [show (1 - n) ^ 2 = 1 - 2 * n + n ^ 2 by ring, sq_nonneg n]
    calc (8 - 7 * n) * n ^ 7 ≤ 9 * (1 - n) ^ 2 * n ^ 7 := by gcongr
      _ = _ := by ring
  have z : Near n x (es n) Cut.z := m (exact _ _ (by simp [pe, ve]; ring)) i1
  have tl : ∀ {t : ℝ} {c : Cut} (k : ℕ), 0 < k → Near n x t c → Near n x (tail k (es n) t) (Cut.tl k c) := fun k hk h =>
    x1_add (x1_div _ hk one) (m z h)
  have qq : Near n x (pole n) Cut.qq := x1_add (m (exact _ _ (by simp [pe, ve]; ring)) i2) (tl 1 (by norm_num) (tl 3 (by norm_num)
    (tl 5 (by norm_num) (tl 7 (by norm_num) (tl 9 (by norm_num) (tl 11 (by norm_num) (tl 13 (by norm_num) (tl 15 (by norm_num)
    (tl 17 (by norm_num) (x1_div _ (by norm_num) one))))))))))
  have dn : Near n x (den n x) Cut.den := x1_add one (x1_smul _ (m v z))
  have := x1_const h0 (m (m (m (x1_add co (x1_smul _ (m v (m g si)))) b) (m dn dn)) qq) x1_all
  push_cast at this ⊢
  exact this

end

end ProjModel.X1Series

/-! ## The table that leads from the geographic to the authalic latitude -/

namespace ProjModel.Gen.projmath

open Real LemmasB

/-- `clenshaw` sums `f₀ sin 2ζ + f₁ sin 4ζ + f₂ sin 6ζ + …`, whatever the number of coefficients. -/
theorem x1a_clenshaw_eq (ζ : ℝ) (f : Array ℝ) (hf : f.size ≤ Rs.loopFuel) :
    clenshaw (sin ζ) (cos ζ) f = ∑ j ∈ Finset.range f.size, f.getD j default * sin (2 * (j + 1) * ζ) := by
  unfold clenshaw
  simp only [Id.run]
  num_goal
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  have hx : 2 * (cos ζ - sin ζ) * (cos ζ + sin ζ) = 2 * cos (2 * ζ) := by
    rw [cos_two_mul]; linear_combination -2 * sin_sq_add_cos_sq ζ
  rw [hx]
  refine forIn_rule_id _ (fun n (b : ℝ × ℝ × ℤ) => 0 ≤ b.2.2 ∧ b.2.2 ≤ n ∧
      ∑ j ∈ Finset.Ico b.2.2.toNat f.size, f.getD j default * sin (2 * (j + 1) * ζ) =
        b.1 * sin (2 * (b.2.2 + 1) * ζ) - b.2.1 * sin (2 * b.2.2 * ζ) ∧ b.2.2.toNat ≤ f.size)
    (fun (b : ℝ × ℝ × ℤ) => 2 * sin ζ * cos ζ * b.1 = ∑ j ∈ Finset.range f.size, f.getD j default * sin (2 * (j + 1) * ζ))
    ?_ ?_ ?_ _ _ ?_
  · rintro n a ⟨u0, u1, k⟩ b' ⟨h1, h2, h3, h4⟩ h
    try simp only at h1 h2 h3 h4 h
    split at h
    · cases h
    rename_i hk
    cases h
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨(k - 1).toNat, by omega⟩
    have e1 : ((m : ℤ) + 1).toNat = m + 1 := by omega
    have e2 : ((m : ℤ) + 1 - 1).toNat = m := by omega
    rw [e1] at h3 h4
    refine ⟨by simp only; omega, by simp only; push_cast at h2; omega, ?_, by simp only; omega⟩
    simp only [e2, Rs.idx]
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), h3]
    push_cast
    have t1 : sin (2 * ((m : ℝ) + 1 + 1) * ζ) = 2 * cos (2 * ζ) * sin (2 * ((m : ℝ) + 1) * ζ) - sin (2 * m * ζ) := by
      rw [show 2 * ((m : ℝ) + 1 + 1) * ζ = 2 * (m + 1) * ζ + 2 * ζ by ring,
        show 2 * (m : ℝ) * ζ = 2 * (m + 1) * ζ - 2 * ζ by ring, sin_add, sin_sub]
      ring
    rw [t1, show (m : ℝ) + 1 - 1 = m by ring]
    ring
  · rintro n a ⟨u0, u1, k⟩ b' ⟨h1, h2, h3, h4⟩ h
    try simp only at h1 h2 h3 h4 h
    split at h
    · rename_i hk
      cases h
      obtain rfl : k = 0 := by omega
      simp only [Int.toNat_zero, Int.cast_zero, zero_add, mul_zero, zero_mul, sin_zero, sub_zero, mul_one] at h3
      rw [Finset.range_eq_Ico, h3, sin_two_mul]; ring
    · cases h
  · rintro ⟨u0, u1, k⟩ ⟨h1, h2, h3, h4⟩
    try simp only at h1 h2 h3 h4
    obtain rfl : k = 0 := by push_cast at h2; omega
    simp only [Int.toNat_zero, Int.cast_zero, zero_add, mul_zero, zero_mul, sin_zero, sub_zero, mul_one] at h3
    rw [Finset.range_eq_Ico, h3, sin_two_mul]; ring
  · refine ⟨by simp, ?_, by simp, by simp⟩
    show (f.size : ℤ) ≤ _
    simp only [List.length_range', Rs.loopFuel] at *
    omega

/-- A latitude of `auxlat_convert`: `ζ + Σ fⱼ sin 2(j+1)ζ`. -/
theorem x1a_auxlat_eq (ζ : ℝ) (f : Array ℝ) (hf : f.size ≤ Rs.loopFuel) :
    auxlat_convert ζ f = ζ + ∑ j ∈ Finset.range f.size, f.getD j default * sin (2 * (j + 1) * ζ) := by
  unfold auxlat_convert auxlat_convert_sincos
  num_goal
  rw [x1a_clenshaw_eq ζ f hf]

theorem x1a_polyval_0 (x : ℝ) (p : Array ℝ) :
    polyval x p 0 = Rs.idx p 0 := by
  unfold polyval
  simp only [Id.run, pure, bind]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size]
  obtain ⟨N, hN⟩ : ∃ N, (Rs.loopFuel - 0 + 1 - 1) / 1 = N + 1 := ⟨999999, rfl⟩
  rw [hN]
  simp only [List.range'_succ, List.forIn_cons]
  num_goal
  simp [Rs.wrapU]

theorem x1a_polyval_1 (x : ℝ) (p : Array ℝ) :
    polyval x p 1 = Rs.idx p 1 * x + Rs.idx p 0 := by
  unfold polyval
  simp only [Id.run, pure, bind]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size]
  obtain ⟨N, hN⟩ : ∃ N, (Rs.loopFuel - 0 + 1 - 1) / 1 = N + 1 + 1 := ⟨999998, rfl⟩
  rw [hN]
  simp only [List.range'_succ, List.forIn_cons]
  num_goal
  simp [Rs.wrapU]

theorem x1a_polyval_2 (x : ℝ) (p : Array ℝ) :
    polyval x p 2 = (Rs.idx p 2 * x + Rs.idx p 1) * x + Rs.idx p 0 := by
  unfold polyval
  simp only [Id.run, pure, bind]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size]
  obtain ⟨N, hN⟩ : ∃ N, (Rs.loopFuel - 0 + 1 - 1) / 1 = N + 1 + 1 + 1 := ⟨999997, rfl⟩
  rw [hN]
  simp only [List.range'_succ, List.forIn_cons]
  num_goal
  simp [Rs.wrapU]

theorem x1a_polyval_3 (x : ℝ) (p : Array ℝ) :
    polyval x p 3 = ((Rs.idx p 3 * x + Rs.idx p 2) * x + Rs.idx p 1) * x + Rs.idx p 0 := by
  unfold polyval
  simp only [Id.run, pure, bind]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size]
  obtain ⟨N, hN⟩ : ∃ N, (Rs.loopFuel - 0 + 1 - 1) / 1 = N + 1 + 1 + 1 + 1 := ⟨999996, rfl⟩
  rw [hN]
  simp only [List.range'_succ, List.forIn_cons]
  num_goal
  simp [Rs.wrapU]

theorem x1a_polyval_4 (x : ℝ) (p : Array ℝ) :
    polyval x p 4 = (((Rs.idx p 4 * x + Rs.idx p 3) * x + Rs.idx p 2) * x + Rs.idx p 1) * x + Rs.idx p 0 := by
  unfold polyval
  simp only [Id.run, pure, bind]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size]
  obtain ⟨N, hN⟩ : ∃ N, (Rs.loopFuel - 0 + 1 - 1) / 1 = N + 1 + 1 + 1 + 1 + 1 := ⟨999995, rfl⟩
  rw [hN]
  simp only [List.range'_succ, List.forIn_cons]
  num_goal
  simp [Rs.wrapU]

theorem x1a_polyval_5 (x : ℝ) (p : Array ℝ) :
    polyval x p 5 = ((((Rs.idx p 5 * x + Rs.idx p 4) * x + Rs.idx p 3) * x + Rs.idx p 2) * x + Rs.idx p 1) * x + Rs.idx p 0 := by
  unfold polyval
  simp only [Id.run, pure, bind]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size]
  obtain ⟨N, hN⟩ : ∃ N, (Rs.loopFuel - 0 + 1 - 1) / 1 = N + 1 + 1 + 1 + 1 + 1 + 1 := ⟨999994, rfl⟩
  rw [hN]
  simp only [List.range'_succ, List.forIn_cons]
  num_goal
  simp [Rs.wrapU]

theorem x1a_slice_idx (a : Array ℝ) (o : ℕ) (j : ℕ) (h : o + j < a.size) :
    Rs.idx (Rs.slice a o (Int.ofNat a.size)) j = Rs.idx a ((o + j : ℕ) : ℤ) := by
  unfold Rs.idx Rs.slice
  simp only [Int.toNat_natCast, Int.ofNat_eq_natCast]
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_extract_of_lt (by omega)]
  simp [h]

set_option maxRecDepth 100000 in
/-- The coefficients of the table that lead to the authalic latitude. -/
theorem x1a_coeffs {α : Type} [Num α] :
    Rs.idx (COEFFS (α := α)) 129 = -4.0 / 3.0 ∧
    Rs.idx (COEFFS (α := α)) 130 = -4.0 / 45.0 ∧
    Rs.idx (COEFFS (α := α)) 131 = 88.0 / 315.0 ∧
    Rs.idx (COEFFS (α := α)) 132 = 538.0 / 4725.0 ∧
    Rs.idx (COEFFS (α := α)) 133 = 20824.0 / 467775.0 ∧
    Rs.idx (COEFFS (α := α)) 134 = -44732.0 / 2837835.0 ∧
    Rs.idx (COEFFS (α := α)) 135 = 34.0 / 45.0 ∧
    Rs.idx (COEFFS (α := α)) 136 = 8.0 / 105.0 ∧
    Rs.idx (COEFFS (α := α)) 137 = -2482.0 / 14175.0 ∧
    Rs.idx (COEFFS (α := α)) 138 = -37192.0 / 467775.0 ∧
    Rs.idx (COEFFS (α := α)) 139 = -12467764.0 / 212837625.0 ∧
    Rs.idx (COEFFS (α := α)) 140 = -1532.0 / 2835.0 ∧
    Rs.idx (COEFFS (α := α)) 141 = -898.0 / 14175.0 ∧
    Rs.idx (COEFFS (α := α)) 142 = 54968.0 / 467775.0 ∧
    Rs.idx (COEFFS (α := α)) 143 = 100320856.0 / 1915538625.0 ∧
    Rs.idx (COEFFS (α := α)) 144 = 6007.0 / 14175.0 ∧
    Rs.idx (COEFFS (α := α)) 145 = 24496.0 / 467775.0 ∧
    Rs.idx (COEFFS (α := α)) 146 = -5884124.0 / 70945875.0 ∧
    Rs.idx (COEFFS (α := α)) 147 = -23356.0 / 66825.0 ∧
    Rs.idx (COEFFS (α := α)) 148 = -839792.0 / 19348875.0 ∧
    Rs.idx (COEFFS (α := α)) 149 = 570284222.0 / 1915538625.0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

set_option maxRecDepth 100000 in
theorem x1a_unroll {β : Type} [Num β] (n : β) :
    let t := fun o : ℤ => Rs.slice (COEFFS (α := β)) o (Int.ofNat (COEFFS (α := β)).size)
    auxlat_coeffs n .Geographic .Authalic = some #[n * polyval n (t 129) 5, n * n * polyval n (t 135) 4,
      n * n * n * polyval n (t 140) 3, n * n * n * n * polyval n (t 144) 2,
      n * n * n * n * n * polyval n (t 147) 1, n * n * n * n * n * n * polyval n (t 149) 0] := by
  have hk : AUX_NUMBER (α := β) * AuxLat.index (α := β) .Authalic + AuxLat.index (α := β) .Geographic = 30 := rfl
  have h1 : Rs.idx (PTRS (α := β)) 30 = 129 := rfl
  have h2 : Rs.idx (PTRS (α := β)) (30 + 1) = 150 := rfl
  have hr : (Rs.rangeI 0 (Int.ofNat (Array.replicate (Int.toNat (ORDER (α := β))) (0.0 : β)).size)).toList =
      [0, 1, 2, 3, 4, 5] := by
    rw [Array.size_replicate, show Int.toNat (ORDER (α := β)) = 6 from rfl]
    simp [Rs.rangeI, List.range_succ]
  unfold auxlat_coeffs
  simp only [Id.run, bind, pure, hk, h1, h2, ← Array.forIn_toList, hr, List.forIn_cons, List.forIn_nil]
  rfl

/-- The six coefficients of the authalic latitude. -/
noncomputable def x1a_c (n : ℝ) : Fin 6 → ℝ := ![
  n * ((((((-44732 / 2837835) * n + 20824 / 467775) * n + 538 / 4725) * n + 88 / 315) * n + -4 / 45) * n + -4 / 3),
  n * n * (((((-12467764 / 212837625) * n + -37192 / 467775) * n + -2482 / 14175) * n + 8 / 105) * n + 34 / 45),
  n * n * n * ((((100320856 / 1915538625) * n + 54968 / 467775) * n + -898 / 14175) * n + -1532 / 2835),
  n * n * n * n * (((-5884124 / 70945875) * n + 24496 / 467775) * n + 6007 / 14175),
  n * n * n * n * n * ((-839792 / 19348875) * n + -23356 / 66825),
  n * n * n * n * n * n * (570284222 / 1915538625)]

theorem x1a_to_xi_eq (n : ℝ) : auxlat_coeffs n .Geographic .Authalic =
    some #[x1a_c n 0, x1a_c n 1, x1a_c n 2, x1a_c n 3, x1a_c n 4, x1a_c n 5] := by
  have hs : ∀ {β : Type} [Num β], (COEFFS (α := β)).size = 150 := rfl
  have sl : ∀ (o j : ℕ) (v w : ℝ), o + j < 150 → Rs.idx (COEFFS (α := ℝ)) ((o + j : ℕ) : ℤ) = v → v = w →
      Rs.idx (Rs.slice (COEFFS (α := ℝ)) o (Int.ofNat (COEFFS (α := ℝ)).size)) j = w := by
    intro o j v w h hv hw; rw [x1a_slice_idx _ _ _ (by rw [hs]; exact h), hv, hw]
  obtain ⟨g129, g130, g131, g132, g133, g134, g135, g136, g137, g138, g139, g140, g141, g142, g143, g144, g145, g146, g147, g148, g149⟩ := x1a_coeffs (α := ℝ)
  have c129 := sl 129 0 _ (-4 / 3) (by norm_num) g129 (by norm_num [ndiv, nneg])
  have c130 := sl 129 1 _ (-4 / 45) (by norm_num) g130 (by norm_num [ndiv, nneg])
  have c131 := sl 129 2 _ (88 / 315) (by norm_num) g131 (by norm_num [ndiv, nneg])
  have c132 := sl 129 3 _ (538 / 4725) (by norm_num) g132 (by norm_num [ndiv, nneg])
  have c133 := sl 129 4 _ (20824 / 467775) (by norm_num) g133 (by norm_num [ndiv, nneg])
  have c134 := sl 129 5 _ (-44732 / 2837835) (by norm_num) g134 (by norm_num [ndiv, nneg])
  have c135 := sl 135 0 _ (34 / 45) (by norm_num) g135 (by norm_num [ndiv, nneg])
  have c136 := sl 135 1 _ (8 / 105) (by norm_num) g136 (by norm_num [ndiv, nneg])
  have c137 := sl 135 2 _ (-2482 / 14175) (by norm_num) g137 (by norm_num [ndiv, nneg])
  have c138 := sl 135 3 _ (-37192 / 467775) (by norm_num) g138 (by norm_num [ndiv, nneg])
  have c139 := sl 135 4 _ (-12467764 / 212837625) (by norm_num) g139 (by norm_num [ndiv, nneg])
  have c140 := sl 140 0 _ (-1532 / 2835) (by norm_num) g140 (by norm_num [ndiv, nneg])
  have c141 := sl 140 1 _ (-898 / 14175) (by norm_num) g141 (by norm_num [ndiv, nneg])
  have c142 := sl 140 2 _ (54968 / 467775) (by norm_num) g142 (by norm_num [ndiv, nneg])
  have c143 := sl 140 3 _ (100320856 / 1915538625) (by norm_num) g143 (by norm_num [ndiv, nneg])
  have c144 := sl 144 0 _ (6007 / 14175) (by norm_num) g144 (by norm_num [ndiv, nneg])
  have c145 := sl 144 1 _ (24496 / 467775) (by norm_num) g145 (by norm_num [ndiv, nneg])
  have c146 := sl 144 2 _ (-5884124 / 70945875) (by norm_num) g146 (by norm_num [ndiv, nneg])
  have c147 := sl 147 0 _ (-23356 / 66825) (by norm_num) g147 (by norm_num [ndiv, nneg])
  have c148 := sl 147 1 _ (-839792 / 19348875) (by norm_num) g148 (by norm_num [ndiv, nneg])
  have c149 := sl 149 0 _ (570284222 / 1915538625) (by norm_num) g149 (by norm_num [ndiv, nneg])
  simp only [Int.ofNat_eq_natCast, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at c129 c130 c131 c132 c133 c134 c135 c136 c137 c138 c139 c140 c141 c142 c143 c144 c145 c146 c147 c148 c149
  rw [x1a_unroll]
  simp only [Int.ofNat_eq_natCast, x1a_polyval_0, x1a_polyval_1, x1a_polyval_2, x1a_polyval_3, x1a_polyval_4, x1a_polyval_5, nmul,
    c129, c130, c131, c132, c133, c134, c135, c136, c137, c138, c139, c140, c141, c142, c143, c144, c145, c146, c147, c148, c149]
  rfl

end ProjModel.Gen.projmath

/-! ## The authalic latitude of the program -/

namespace ProjModel.X1Series

open Real LemmasB Gen.projmath

theorem x1_exp {d : ℝ} (h : |d| ≤ 1) : |cos d - cosCut (d ^ 2)| ≤ 3e-5 * |d| ^ 8 ∧ |sin d - d * sincCut (d ^ 2)| ≤ 3e-5 * |d| ^ 8 := by
  have hn : ‖(d : ℂ) * Complex.I‖ = |d| := by simp
  have b := Complex.exp_bound (x := (d : ℂ) * Complex.I) (by rw [hn]; exact h) (n := 8) (by norm_num)
  have i2 := Complex.I_sq
  have i3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, i2]; ring
  have i4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  have i5 : Complex.I ^ 5 = Complex.I := by rw [pow_succ, i4]; ring
  have i6 : Complex.I ^ 6 = -1 := by rw [pow_succ, i5, ← sq, i2]
  have i7 : Complex.I ^ 7 = -Complex.I := by rw [pow_succ, i6]; ring
  have e : ∑ m ∈ Finset.range 8, ((d : ℂ) * Complex.I) ^ m / (m.factorial : ℂ) =
      ((cosCut (d ^ 2) : ℝ) : ℂ) + ((d * sincCut (d ^ 2) : ℝ) : ℂ) * Complex.I := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, mul_pow, i2, i3, i4, i5, i6, i7, Nat.factorial, cosCut, sincCut]
    push_cast
    ring
  rw [e, Complex.exp_mul_I, hn, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at b
  have b : ‖((cos d - cosCut (d ^ 2) : ℝ) : ℂ) + ((sin d - d * sincCut (d ^ 2) : ℝ) : ℂ) * Complex.I‖ ≤ 3e-5 * |d| ^ 8 := by
    refine le_trans (le_of_eq ?_) (b.trans ?_)
    · congr 1; push_cast; ring
    · rw [mul_comm]
      gcongr
      norm_num [Nat.factorial]
  constructor
  · refine le_trans (le_of_eq ?_) ((Complex.abs_re_le_norm _).trans b)
    rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
  · refine le_trans (le_of_eq ?_) ((Complex.abs_im_le_norm _).trans b)
    rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]

/-- The latitude that `authalic_forward` gives when the third flattening is under 1/100. -/
noncomputable def lat (n φ : ℝ) : ℝ := auxlat_convert φ #[x1a_c n 0, x1a_c n 1, x1a_c n 2, x1a_c n 3, x1a_c n 4, x1a_c n 5]

theorem x1_lat_sum (n φ : ℝ) : lat n φ = φ + (x1a_c n 0 * sin (2 * φ) + x1a_c n 1 * sin (4 * φ) + x1a_c n 2 * sin (6 * φ) +
    x1a_c n 3 * sin (8 * φ) + x1a_c n 4 * sin (10 * φ) + x1a_c n 5 * sin (12 * φ)) := by
  unfold lat
  rw [x1a_auxlat_eq _ _ (by simp [Rs.loopFuel])]
  simp only [List.size_toArray, List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

theorem x1_multiples (x : ℝ) : (cos (2 * x) = 2 * cos x ^ 2 - 1 ∧ cos (3 * x) = 4 * cos x ^ 3 - 3 * cos x ∧
    cos (4 * x) = 8 * cos x ^ 4 - 8 * cos x ^ 2 + 1 ∧ cos (5 * x) = 16 * cos x ^ 5 - 20 * cos x ^ 3 + 5 * cos x ∧
    cos (6 * x) = 32 * cos x ^ 6 - 48 * cos x ^ 4 + 18 * cos x ^ 2 - 1) ∧
    (sin (2 * x) = sin x * (2 * cos x) ∧ sin (3 * x) = sin x * (4 * cos x ^ 2 - 1) ∧
    sin (4 * x) = sin x * (8 * cos x ^ 3 - 4 * cos x) ∧ sin (5 * x) = sin x * (16 * cos x ^ 4 - 12 * cos x ^ 2 + 1) ∧
    sin (6 * x) = sin x * (32 * cos x ^ 5 - 32 * cos x ^ 3 + 6 * cos x)) := by
  have next : ∀ k : ℝ, cos ((k + 2) * x) = 2 * cos x * cos ((k + 1) * x) - cos (k * x) := by
    intro k
    rw [show (k + 2) * x = (k + 1) * x + x by ring, show k * x = (k + 1) * x - x by ring, cos_add, cos_sub]; ring
  have next' : ∀ k : ℝ, sin ((k + 2) * x) = 2 * cos x * sin ((k + 1) * x) - sin (k * x) := by
    intro k
    rw [show (k + 2) * x = (k + 1) * x + x by ring, show k * x = (k + 1) * x - x by ring, sin_add, sin_sub]; ring
  have a := cos_two_mul x
  have b := next 1
  have c := next 2
  have d := next 3
  have e := next 4
  have a' : sin (2 * x) = sin x * (2 * cos x) := by rw [sin_two_mul]; ring
  have b' := next' 1
  have c' := next' 2
  have d' := next' 3
  have e' := next' 4
  norm_num at b c d e b' c' d' e'
  rw [a] at b
  rw [b, a] at c
  rw [c, b] at d
  rw [d, c] at e
  rw [a'] at b'
  rw [b', a'] at c'
  rw [c', b'] at d'
  rw [d', c'] at e'
  exact ⟨⟨a, by rw [b]; ring, by rw [c]; ring, by rw [d]; ring, by rw [e]; ring⟩,
    a', by rw [b']; ring, by rw [c']; ring, by rw [d']; ring, by rw [e']; ring⟩

theorem x1_lat (n φ : ℝ) : lat n φ = φ + sin φ * cos φ * slope n (cos (2 * φ)) := by
  obtain ⟨-, s2, s3, s4, s5, s6⟩ := x1_multiples (2 * φ)
  rw [x1_lat_sum, show 4 * φ = 2 * (2 * φ) by ring, show 6 * φ = 3 * (2 * φ) by ring, show 8 * φ = 4 * (2 * φ) by ring,
    show 10 * φ = 5 * (2 * φ) by ring, show 12 * φ = 6 * (2 * φ) by ring, s2, s3, s4, s5, s6]
  have hs := sin_two_mul φ
  generalize sin (2 * φ) = s at *
  generalize cos (2 * φ) = x at *
  rw [hs]
  unfold slope slopeCut
  simp only [x1a_c, pe, ve, Matrix.cons_val]
  push_cast
  ring

theorem x1_lat_deriv (n φ : ℝ) : HasDerivAt (lat n) (rate n (cos (2 * φ))) φ := by
  have d : ∀ k : ℝ, HasDerivAt (fun p => sin (k * p)) (k * cos (k * φ)) φ := fun k => by
    have := ((hasDerivAt_id φ).const_mul k).sin
    simpa [mul_comm] using this
  have h := (hasDerivAt_id φ).add (((((((d 2).const_mul (x1a_c n 0)).add ((d 4).const_mul (x1a_c n 1))).add ((d 6).const_mul (x1a_c n 2))).add
    ((d 8).const_mul (x1a_c n 3))).add ((d 10).const_mul (x1a_c n 4))).add ((d 12).const_mul (x1a_c n 5)))
  rw [show lat n = _ from funext (x1_lat_sum n)]
  refine h.congr_deriv ?_
  obtain ⟨⟨s2, s3, s4, s5, s6⟩, -⟩ := x1_multiples (2 * φ)
  rw [show 4 * φ = 2 * (2 * φ) by ring, show 6 * φ = 3 * (2 * φ) by ring, show 8 * φ = 4 * (2 * φ) by ring,
    show 10 * φ = 5 * (2 * φ) by ring, show 12 * φ = 6 * (2 * φ) by ring, s2, s3, s4, s5, s6]
  generalize cos (2 * φ) = x at *
  unfold rate rateCut
  simp only [x1a_c, pe, ve, Matrix.cons_val]
  push_cast
  ring

section
variable {n x : ℝ} (h0 : 0 ≤ n) (h1 : n ≤ 1 / 400) (hx : |x| ≤ 1)

include h0 h1 hx in
theorem x1_slope_le : |slope n x| ≤ 3 * n := by
  have h := x1_pn h0 h1 hx slopeCut.tail
  have k : (pn slopeCut.tail : ℝ) ≤ 3 * 1915538625 := by exact_mod_cast (by decide +kernel : pn slopeCut.tail ≤ 3 * 1915538625)
  have e : pe n x slopeCut = n * pe n x slopeCut.tail := by
    show ve x [] + n * pe n x slopeCut.tail = _
    simp [ve]
  unfold slope
  rw [e, abs_div, abs_mul, abs_of_nonneg h0, Nat.abs_cast, div_le_iff₀ (by norm_num)]
  push_cast
  calc n * |pe n x slopeCut.tail| ≤ n * (3 * 1915538625) := by gcongr; exact h.trans k
    _ = _ := by ring

include h0 h1 hx in
theorem x1_rate_near : |rate n x - 1| ≤ 1 / 50 := by
  have h := x1_pn h0 h1 hx rateCut.tail
  have k : (pn rateCut.tail : ℝ) ≤ 3 * 1915538625 := by exact_mod_cast (by decide +kernel : pn rateCut.tail ≤ 3 * 1915538625)
  have e : pe n x rateCut = 1915538625 + n * pe n x rateCut.tail := by
    show ve x [1915538625] + n * pe n x rateCut.tail = _
    simp [ve]
  unfold rate
  rw [e, show ((1915538625 + n * pe n x rateCut.tail) / (1915538625 : ℕ) - 1 : ℝ) = n * pe n x rateCut.tail / 1915538625 by
    push_cast; ring, abs_div, abs_mul, abs_of_nonneg h0, abs_of_pos (by norm_num : (0 : ℝ) < 1915538625), div_le_iff₀ (by norm_num)]
  calc n * |pe n x rateCut.tail| ≤ 1 / 400 * (3 * 1915538625) := by gcongr; exact h.trans k
    _ ≤ _ := by norm_num

end

theorem x1_lat_mono {n : ℝ} (h0 : 0 ≤ n) (h1 : n ≤ 1 / 400) : StrictMono (lat n) := by
  refine strictMono_of_deriv_pos fun p => ?_
  rw [(x1_lat_deriv n p).deriv]
  have := abs_le.mp (x1_rate_near h0 h1 (abs_cos_le_one (2 * p)))
  linarith

theorem x1_lat_lt {n φ : ℝ} (h0 : 0 ≤ n) (h1 : n ≤ 1 / 400) (h : |φ| < π / 2) : |lat n φ| < π / 2 := by
  have h := abs_lt.mp h
  have a := x1_lat_mono h0 h1 h.1
  have b := x1_lat_mono h0 h1 h.2
  rw [x1_lat n (-(π / 2)), cos_neg, cos_pi_div_two] at a
  rw [x1_lat n (π / 2), cos_pi_div_two] at b
  simp only [mul_zero, zero_mul, add_zero] at a b
  exact abs_lt.mpr ⟨a, b⟩

theorem x1_pole_le {n : ℝ} (h0 : 0 ≤ n) (h1 : n ≤ 1 / 400) : 0 < pole n ∧ pole n ≤ 3 ∧ 0 ≤ es n ∧ es n < 1 / 100 := by
  have a : 0 ≤ es n := by unfold es; positivity
  have b : es n < 1 / 100 := by
    unfold es
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    linarith [show (1 + n) ^ 2 = 1 + 2 * n + n ^ 2 by ring, sq_nonneg n]
  have t : ∀ (m : ℕ) (t : ℝ), 1 ≤ m → 0 ≤ t → t ≤ 51 / 50 → 0 ≤ tail m (es n) t ∧ tail m (es n) t ≤ 51 / 50 := fun m t hm t0 t1 => by
    unfold tail
    have : (1 : ℝ) / m ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast hm
    refine ⟨by positivity, ?_⟩
    have : es n * t ≤ 1 / 100 * (51 / 50) := by gcongr
    linarith
  have t0 : 0 ≤ (1 : ℝ) / (19 : ℕ) ∧ (1 : ℝ) / (19 : ℕ) ≤ 51 / 50 := by norm_num
  have t1 := t 17 _ (by norm_num) t0.1 t0.2
  have t2 := t 15 _ (by norm_num) t1.1 t1.2
  have t3 := t 13 _ (by norm_num) t2.1 t2.2
  have t4 := t 11 _ (by norm_num) t3.1 t3.2
  have t5 := t 9 _ (by norm_num) t4.1 t4.2
  have t6 := t 7 _ (by norm_num) t5.1 t5.2
  have t7 := t 5 _ (by norm_num) t6.1 t6.2
  have t8 := t 3 _ (by norm_num) t7.1 t7.2
  have t9 := t 1 _ (by norm_num) t8.1 t8.2
  have hq : 0 < 1 - n := by linarith
  have c : (1 + n) ^ 2 * (1 / (1 - n) ^ 2) ≤ 19 / 10 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    have : n ^ 2 ≤ 1 / 400 * n := by rw [sq]; gcongr
    linarith [show (1 + n) ^ 2 = 1 + 2 * n + n ^ 2 by ring, show (1 - n) ^ 2 = 1 - 2 * n + n ^ 2 by ring, sq_nonneg n]
  have c' : 0 < (1 + n) ^ 2 * (1 / (1 - n) ^ 2) := by positivity
  unfold pole
  refine ⟨by linarith [t9.1], ?_, a, b⟩
  have := t9.2
  linarith

/-- **The authalic latitude keeps areas.** With `q` the area of a hemisphere, the area element of the sphere of radius `√(q/2)`
at the authalic latitude is the area element of the ellipsoid, to `12100 n⁷`. -/
theorem x1_authalic {n φ : ℝ} (h0 : 0 ≤ n) (h1 : n ≤ 1 / 400) (h : |φ| < π / 2) :
    |(1 - es n) * pole n / 2 * (cos (lat n φ) * rate n (cos (2 * φ))) - (1 - es n) * cos φ / (1 - es n * sin φ ^ 2) ^ 2| ≤
      12100 * n ^ 7 * ((1 - es n) * cos φ / (1 - es n * sin φ ^ 2) ^ 2) := by
  have c0 : 0 < cos φ := cos_pos_of_mem_Ioo (abs_lt.mp h)
  have c1 := cos_le_one φ
  have hx := abs_cos_le_one (2 * φ)
  have hs := x1_slope_le h0 h1 hx
  have hr := abs_le.mp (x1_rate_near h0 h1 hx)
  have ser := x1_series h0 h1 hx
  obtain ⟨p0, p1, e0, e1⟩ := x1_pole_le h0 h1
  have sc := sin_sq_add_cos_sq φ
  have s1 := abs_sin_le_one φ
  have n7 : 0 ≤ n ^ 7 := by positivity
  have hv : (1 - cos (2 * φ)) / ((2 : ℕ) : ℝ) = sin φ ^ 2 := by rw [cos_two_mul]; push_cast; linear_combination -sc
  have hw : sqCut n (cos (2 * φ)) = (sin φ * cos φ * slope n (cos (2 * φ))) ^ 2 := by
    have := sin_sq_add_cos_sq (2 * φ)
    have t := sin_two_mul φ
    unfold sqCut
    rw [show 1 - cos (2 * φ) ^ 2 = (2 * sin φ * cos φ) ^ 2 by rw [← t]; linarith]
    push_cast; ring
  have hd : den n (cos (2 * φ)) = 1 - es n * sin φ ^ 2 := by unfold den; rw [hv]; push_cast; ring
  have d0 : 0 < 1 - es n * sin φ ^ 2 := by linarith [mul_le_of_le_one_right e0 (sin_sq_le_one φ)]
  have d1 : 1 - es n * sin φ ^ 2 ≤ 1 := by linarith [mul_nonneg e0 (sq_nonneg (sin φ))]
  rw [hv, hw, hd] at ser
  rw [x1_lat]
  generalize slope n (cos (2 * φ)) = g at *
  generalize rate n (cos (2 * φ)) = b at *
  set δ := sin φ * cos φ * g with hδ
  have dl : |δ| ≤ cos φ * (3 * n) := by
    rw [hδ, abs_mul, abs_mul, abs_of_pos c0]
    calc |sin φ| * cos φ * |g| ≤ 1 * cos φ * (3 * n) := by gcongr
      _ = _ := by ring
  have dl1 : |δ| ≤ 1 := dl.trans ((mul_le_mul c1 (by linarith : 3 * n ≤ 1) (by positivity) one_pos.le).trans_eq (one_mul 1))
  obtain ⟨r1, r2⟩ := x1_exp dl1
  have d8 : 3e-5 * |δ| ^ 8 ≤ cos φ * n ^ 7 := by
    calc 3e-5 * |δ| ^ 8 ≤ 3e-5 * (cos φ * (3 * n)) ^ 8 := by gcongr
      _ = cos φ ^ 7 * (n * (3e-5 * 6561)) * (cos φ * n ^ 7) := by ring
      _ ≤ 1 * (cos φ * n ^ 7) := by
        gcongr
        calc cos φ ^ 7 * (n * (3e-5 * 6561)) ≤ 1 * (1 / 400 * (3e-5 * 6561)) := by
              gcongr; exact pow_le_one₀ c0.le c1
          _ ≤ 1 := by norm_num
      _ = _ := one_mul _
  set R1 := cos δ - cosCut (δ ^ 2) with hR1
  set R2 := sin δ - δ * sincCut (δ ^ 2) with hR2
  have eta : |cos φ * R1 - sin φ * R2| ≤ 2 * (cos φ * n ^ 7) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos c0]
    calc cos φ * |R1| + |sin φ| * |R2| ≤ 1 * (cos φ * n ^ 7) + 1 * (cos φ * n ^ 7) := by
          gcongr
          · exact r1.trans d8
          · exact r2.trans d8
      _ = _ := by ring
  set A := cosCut (δ ^ 2) + ((-1 : ℤ) : ℝ) * (sin φ ^ 2 * (g * sincCut (δ ^ 2))) with hA
  have ec : cos (φ + δ) = cos φ * A + (cos φ * R1 - sin φ * R2) := by
    rw [cos_add, hA, hR1, hR2]
    push_cast
    rw [show sin φ * (sin δ - δ * sincCut (δ ^ 2)) = sin φ * sin δ - sin φ * (sin φ * cos φ * g) * sincCut (δ ^ 2) by rw [← hδ]; ring]
    ring
  generalize cos φ * R1 - sin φ * R2 = η at *
  set D := 1 - es n * sin φ ^ 2 with hD
  have e10 : 0 < 1 - es n := by linarith
  rw [ec, show (1 - es n) * pole n / 2 * ((cos φ * A + η) * b) - (1 - es n) * cos φ / D ^ 2 =
    (1 - es n) / (2 * D ^ 2) * (cos φ * (A * b * (D * D) * pole n - 2) + η * (b * (D * D) * pole n)) by field_simp; ring,
    abs_mul, abs_of_pos (by positivity)]
  have k : |η * (b * (D * D) * pole n)| ≤ 2 * (cos φ * n ^ 7) * 4 := by
    rw [abs_mul]
    gcongr
    rw [abs_mul, abs_mul, abs_of_pos p0, abs_of_pos (mul_pos d0 d0), abs_of_pos (by linarith)]
    calc b * (D * D) * pole n ≤ (51 / 50) * (1 * 1) * 3 := by gcongr; linarith
      _ ≤ 4 := by norm_num
  have k2 : |cos φ * (A * b * (D * D) * pole n - 2)| ≤ cos φ * (24000 * n ^ 7) := by
    rw [abs_mul, abs_of_pos c0]; gcongr
  calc (1 - es n) / (2 * D ^ 2) * |cos φ * (A * b * (D * D) * pole n - 2) + η * (b * (D * D) * pole n)|
      ≤ (1 - es n) / (2 * D ^ 2) * (24200 * (cos φ * n ^ 7)) := by
        gcongr
        have : 0 ≤ cos φ * n ^ 7 := by positivity
        linarith [abs_add_le (cos φ * (A * b * (D * D) * pole n - 2)) (η * (b * (D * D) * pole n))]
    _ = _ := by field_simp; ring

/-- The quantity `authalic_q` of the pole. -/
theorem x1_pole {n e : ℝ} (h0 : 0 ≤ n) (h1 : n ≤ 1 / 400) (he : 1e-7 ≤ e) (hes : e ^ 2 = 4 * n / (1 + n) ^ 2) :
    authalic_q 1 e (1 - e ^ 2) = (1 - es n) * pole n ∧ e < 1 / 10 := by
  have ee : e ^ 2 = es n := by rw [hes]; unfold es; ring
  have e2 := (x1_pole_le h0 h1).2.2.2
  have e0 : 0 < e := lt_of_lt_of_le (by norm_num) he
  have e1 : e < 1 / 10 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [ee]; exact e2.trans_eq (by norm_num))
  refine ⟨?_, e1⟩
  have hs : Gen.projmath.atanh e =
      e * (e * e) * Gen.fmath.estrin9 (e * e) (Rs.slice (Gen.fmath.ATANH_TAIL (α := ℝ)) 0 9) + e := by
    unfold Gen.projmath.atanh Gen.fmath.atanh_small
    rw [Gen.projmath.limit_real]
    num_goal
    rw [ite_eq_left (by rwa [abs_of_pos e0]), Option.getD_some]
  have hz : (1 : ℝ) - e * e ≠ 0 := by rw [← sq, ee]; linarith
  have hq : 1 - n ≠ 0 := by linarith
  have hp : 1 + n ≠ 0 := by positivity
  have inv : (1 + n) ^ 2 * (1 / (1 - n) ^ 2) = 1 / (1 - es n) := by
    have : 1 - es n = (1 - n) ^ 2 / (1 + n) ^ 2 := by unfold es; field_simp; ring
    rw [this]; field_simp
  unfold authalic_q
  simp only [Id.run]
  num_goal
  simp only [mul_one]
  rw [ite_eq_left (by rw [show (1.0e-7 : ℝ) = 1e-7 by norm_num]; exact he), ite_eq_right hz, hs, Gen.projmath.estrin_atanh]
  unfold pole
  rw [inv, ← ee]
  unfold tail
  push_cast
  field_simp
  ring

end ProjModel.X1Series

/-! ## Areas on the sphere and on the ellipsoid -/

namespace ProjModel.X1Authalic

open Real MeasureTheory Set LemmasB

/-- The area on the unit sphere of a region given in longitude and latitude. -/
noncomputable def sphereArea (S : Set (ℝ × ℝ)) : ENNReal := ∫⁻ p in S, ENNReal.ofReal (cos p.2)

/-- `f` answers on `D`, is injective there and multiplies the area of every region by `c`. -/
def Keeps {ε : Type} (f : ℝ → ℝ → Except ε (ℝ × ℝ)) (D : Set (ℝ × ℝ)) (c : ℝ) : Prop :=
  ∃ F : ℝ × ℝ → ℝ × ℝ, (∀ p ∈ D, f p.1 p.2 = .ok (F p)) ∧ InjOn F D ∧
    ∀ S ⊆ D, MeasurableSet S → volume (F '' S) = ENNReal.ofReal c * sphereArea S

theorem x1_det (a b c d : ℝ) :
    ((a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)).det = a * d - b * c := by
  rw [← Matrix.toLin_finTwoProd_toContinuousLinearMap, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin,
    Matrix.det_fin_two_of]

/-- The change of variables: the area of an image is the integral of the Jacobian determinant. -/
theorem x1_image {D : Set (ℝ × ℝ)} (F : ℝ × ℝ → ℝ × ℝ) (xl xp yl yp J : ℝ × ℝ → ℝ) (inj : InjOn F D)
    (hF : ∀ p ∈ D, HasFDerivAt F
      ((xl p • ContinuousLinearMap.fst ℝ ℝ ℝ + xp p • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (yl p • ContinuousLinearMap.fst ℝ ℝ ℝ + yp p • ContinuousLinearMap.snd ℝ ℝ ℝ)) p)
    (hJ : ∀ p ∈ D, |xl p * yp p - xp p * yl p| = J p) {S : Set (ℝ × ℝ)} (hS : S ⊆ D) (mS : MeasurableSet S) :
    volume (F '' S) = ∫⁻ p in S, ENNReal.ofReal (J p) := by
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume mS (fun p hp => (hF p (hS hp)).hasFDerivWithinAt)
    (inj.mono hS)]
  refine setLIntegral_congr_fun mS fun p hp => ?_
  simp only [x1_det, hJ p (hS hp)]

theorem x1_keeps {ε : Type} {f : ℝ → ℝ → Except ε (ℝ × ℝ)} {D : Set (ℝ × ℝ)} {c : ℝ} (F : ℝ × ℝ → ℝ × ℝ)
    (xl xp yl yp : ℝ × ℝ → ℝ) (hc : 0 ≤ c) (ok : ∀ p ∈ D, f p.1 p.2 = .ok (F p)) (inj : InjOn F D)
    (hF : ∀ p ∈ D, HasFDerivAt F
      ((xl p • ContinuousLinearMap.fst ℝ ℝ ℝ + xp p • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (yl p • ContinuousLinearMap.fst ℝ ℝ ℝ + yp p • ContinuousLinearMap.snd ℝ ℝ ℝ)) p)
    (hJ : ∀ p ∈ D, |xl p * yp p - xp p * yl p| = c * cos p.2) : Keeps f D c := by
  refine ⟨F, ok, inj, fun S hS mS => ?_⟩
  rw [x1_image F xl xp yl yp _ inj hF hJ hS mS, sphereArea, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp only [ENNReal.ofReal_mul hc]

/-- The four derivatives of `f, g` at `(lam, phi)`, with Jacobian determinant `j`. -/
def Partials (f g : ℝ → ℝ → ℝ) (lam phi j : ℝ) : Prop :=
  ∃ xl yl xp yp : ℝ,
    HasDerivAt (fun l => f l phi) xl lam ∧ HasDerivAt (fun l => g l phi) yl lam ∧
    HasDerivAt (fun p => f lam p) xp phi ∧ HasDerivAt (fun p => g lam p) yp phi ∧ xl * yp - yl * xp = j

theorem x1_oblique (s c : ℝ) (hsc : s ^ 2 + c ^ 2 = 1) (lam phi : ℝ)
    (hD : 0 < 1 + s * sin phi + c * cos phi * cos lam) :
    Partials (fun l p => √(2 / (1 + s * sin p + c * cos p * cos l)) * cos p * sin l)
      (fun l p => √(2 / (1 + s * sin p + c * cos p * cos l)) * (c * sin p - s * cos p * cos l)) lam phi (cos phi) := by
  have hsp := sin_sq_add_cos_sq phi
  have hsl := sin_sq_add_cos_sq lam
  have dDl : HasDerivAt (fun l => 1 + s * sin phi + c * cos phi * cos l) (c * cos phi * -sin lam) lam :=
    ((hasDerivAt_cos lam).const_mul (c * cos phi)).const_add _
  have dDp : HasDerivAt (fun p => 1 + s * sin p + c * cos p * cos lam)
      (s * cos phi + c * -sin phi * cos lam) phi :=
    (((hasDerivAt_sin phi).const_mul s).const_add 1).add (((hasDerivAt_cos phi).const_mul c).mul_const (cos lam))
  have h2D : 0 < 2 / (1 + s * sin phi + c * cos phi * cos lam) := by positivity
  have kl := ((hasDerivAt_const lam (2 : ℝ)).div dDl hD.ne').sqrt h2D.ne'
  have kp := ((hasDerivAt_const phi (2 : ℝ)).div dDp hD.ne').sqrt h2D.ne'
  simp only [Pi.div_apply, zero_mul, zero_sub] at kl kp
  have a := (kl.mul_const (cos phi)).mul (hasDerivAt_sin lam)
  have b := kl.mul ((((hasDerivAt_cos lam).const_mul (s * cos phi)).const_sub (c * sin phi)))
  have cc := (kp.mul (hasDerivAt_cos phi)).mul_const (sin lam)
  have d := kp.mul (((hasDerivAt_sin phi).const_mul c).sub
    (((hasDerivAt_cos phi).const_mul s).mul_const (cos lam)))
  simp only [Pi.sub_apply] at a b cc d
  refine ⟨_, _, _, _, a, b, cc, d, ?_⟩
  set D := 1 + s * sin phi + c * cos phi * cos lam with hDdef
  set k := √(2 / D) with hk
  have hk2 : k ^ 2 = 2 / D := sq_sqrt h2D.le
  have hk0 : 0 < k := sqrt_pos.mpr h2D
  have fk : ∀ D' : ℝ, -(2 * D') / D ^ 2 / (2 * k) = -(k * D') / (2 * D) := by
    intro D'
    have e : (2 : ℝ) = k ^ 2 * D := by rw [hk2]; field_simp
    have h1 := hk0.ne'
    have h2 := hD.ne'
    conv_lhs => rw [show -(2 * D') = -(k ^ 2 * D * D') by rw [← e]]
    field_simp
  rw [fk, fk]
  have J0 : cos phi * cos lam * (c * cos phi - s * -sin phi * cos lam) -
      s * cos phi * sin lam * (-sin phi * sin lam) = cos phi * (s * sin phi + c * cos phi * cos lam) := by
    linear_combination (s * cos phi * sin phi) * hsl
  have I1 : cos phi * sin lam * (c * cos phi - s * -sin phi * cos lam) -
      (-sin phi * sin lam) * (c * sin phi - s * cos phi * cos lam) = c * sin lam := by
    linear_combination (c * sin lam) * hsp
  have I2 : cos phi * cos lam * (c * sin phi - s * cos phi * cos lam) -
      cos phi * sin lam * (-(s * cos phi * -sin lam)) = c * cos phi * sin phi * cos lam - s * cos phi ^ 2 := by
    linear_combination (-s * cos phi ^ 2) * hsl
  have X : (c * cos phi * -sin lam) * (c * sin lam) +
      (s * cos phi + c * -sin phi * cos lam) * (c * cos phi * sin phi * cos lam - s * cos phi ^ 2) =
      -(cos phi * (1 - (s * sin phi + c * cos phi * cos lam) ^ 2)) := by
    linear_combination (-(cos phi * c ^ 2)) * hsl + (-(cos phi * c ^ 2 * cos lam ^ 2) - cos phi * s ^ 2) * hsp +
      (-cos phi) * hsc
  have hz : s * sin phi + c * cos phi * cos lam = D - 1 := by rw [hDdef]; ring
  rw [hz] at J0 X
  have expand : ∀ kl kp : ℝ,
      (kl * cos phi * sin lam + k * cos phi * cos lam) *
        (kp * (c * sin phi - s * cos phi * cos lam) + k * (c * cos phi - s * -sin phi * cos lam)) -
      (kl * (c * sin phi - s * cos phi * cos lam) + k * -(s * cos phi * -sin lam)) *
        ((kp * cos phi + k * -sin phi) * sin lam) =
      k ^ 2 * (cos phi * cos lam * (c * cos phi - s * -sin phi * cos lam) -
          s * cos phi * sin lam * (-sin phi * sin lam)) +
        kl * k * (cos phi * sin lam * (c * cos phi - s * -sin phi * cos lam) -
          (-sin phi * sin lam) * (c * sin phi - s * cos phi * cos lam)) +
        kp * k * (cos phi * cos lam * (c * sin phi - s * cos phi * cos lam) -
          cos phi * sin lam * (-(s * cos phi * -sin lam))) := fun kl kp => by ring
  rw [expand, J0, I1, I2]
  have h2 := hD.ne'
  have : k ^ 2 * (cos phi * (D - 1)) + -(k * (c * cos phi * -sin lam)) / (2 * D) * k * (c * sin lam) +
      -(k * (s * cos phi + c * -sin phi * cos lam)) / (2 * D) * k *
        (c * cos phi * sin phi * cos lam - s * cos phi ^ 2) =
      k ^ 2 * (cos phi * (D - 1) - ((c * cos phi * -sin lam) * (c * sin lam) +
        (s * cos phi + c * -sin phi * cos lam) * (c * cos phi * sin phi * cos lam - s * cos phi ^ 2)) / (2 * D)) := by
    ring
  rw [this, X, hk2]
  field_simp
  ring

/-- The derivative of a function of two variables from its two partial derivatives. -/
theorem x1_total {X : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {xl xp : ℝ} (d : DifferentiableAt ℝ X p)
    (hl : HasDerivAt (fun l => X (l, p.2)) xl p.1) (hp : HasDerivAt (fun q => X (p.1, q)) xp p.2) :
    HasFDerivAt X (xl • ContinuousLinearMap.fst ℝ ℝ ℝ + xp • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h := d.hasFDerivAt
  refine h.congr_fderiv ?_
  have c1 : HasDerivAt (fun l : ℝ => (l, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 := (hasDerivAt_id p.1).prodMk (hasDerivAt_const _ _)
  have c2 : HasDerivAt (fun q : ℝ => (p.1, q)) ((0 : ℝ), (1 : ℝ)) p.2 := (hasDerivAt_const _ _).prodMk (hasDerivAt_id p.2)
  have e1 := (HasFDerivAt.comp_hasDerivAt (l := X) p.1 h c1).unique hl
  have e2 := (HasFDerivAt.comp_hasDerivAt (l := X) p.2 h c2).unique hp
  ext <;> simp [e1, e2]

theorem x1_cos {p : ℝ} (hp : |p| < π / 2) : 0 < cos p := cos_pos_of_mem_Ioo (abs_lt.mp hp)

/-- A point of the globe is known from its three coordinates in space. -/
theorem x1_point {l p l' p' : ℝ} (hl : |l| < π) (hl' : |l'| < π) (hp : |p| < π / 2) (hp' : |p'| < π / 2)
    (h1 : sin p = sin p') (h2 : cos p * cos l = cos p' * cos l') (h3 : cos p * sin l = cos p' * sin l') :
    l = l' ∧ p = p' := by
  have a := abs_lt.mp hp
  have a' := abs_lt.mp hp'
  have e : p = p' := injOn_sin ⟨a.1.le, a.2.le⟩ ⟨a'.1.le, a'.2.le⟩ h1
  subst e
  refine ⟨?_, rfl⟩
  have c := x1_cos hp
  have b := abs_lt.mp hl
  have b' := abs_lt.mp hl'
  rw [← arg_of c rfl rfl b.1 b.2.le, ← arg_of c rfl rfl b'.1 b'.2.le, h2, h3]

/-- **Lambert's azimuthal map**, from any origin (`s`, `c`: sine and cosine of its latitude), of the globe whose longitudes are
shrunk by `w` and whose latitudes are moved by `θ` in such a way that areas are multiplied by `n w`. -/
theorem x1_lambert {ε : Type} {f : ℝ → ℝ → Except ε (ℝ × ℝ)} {D : Set (ℝ × ℝ)} (s c w A B n : ℝ) (θ θ' : ℝ → ℝ)
    (hsc : s ^ 2 + c ^ 2 = 1) (hw : 0 < w) (hw1 : w ≤ 1) (hA : 0 < A) (hB : 0 < B) (hn : 0 < n)
    (hD : ∀ p ∈ D, |p.1| < π ∧ |p.2| < π / 2)
    (hθ : ∀ p, |p| < π / 2 → |θ p| < π / 2) (dθ : ∀ p, |p| < π / 2 → HasDerivAt θ (θ' p) p)
    (iθ : InjOn θ {p | |p| < π / 2}) (eθ : ∀ p, |p| < π / 2 → cos (θ p) * θ' p = n * cos p)
    (pos : ∀ p ∈ D, 0 < 1 + s * sin (θ p.2) + c * cos (θ p.2) * cos (w * p.1))
    (ok : ∀ p ∈ D, f p.1 p.2 =
      .ok (A * (√(2 / (1 + s * sin (θ p.2) + c * cos (θ p.2) * cos (w * p.1))) * cos (θ p.2) * sin (w * p.1)),
        B * (√(2 / (1 + s * sin (θ p.2) + c * cos (θ p.2) * cos (w * p.1))) *
          (c * sin (θ p.2) - s * cos (θ p.2) * cos (w * p.1))))) : Keeps f D (A * B * w * n) := by
  have key : ∀ p ∈ D, ∃ xl yl xp yp : ℝ,
      HasFDerivAt (fun p : ℝ × ℝ => (A * (√(2 / (1 + s * sin (θ p.2) + c * cos (θ p.2) * cos (w * p.1))) * cos (θ p.2) * sin (w * p.1)),
        B * (√(2 / (1 + s * sin (θ p.2) + c * cos (θ p.2) * cos (w * p.1))) *
          (c * sin (θ p.2) - s * cos (θ p.2) * cos (w * p.1)))))
        ((xl • ContinuousLinearMap.fst ℝ ℝ ℝ + xp • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          (yl • ContinuousLinearMap.fst ℝ ℝ ℝ + yp • ContinuousLinearMap.snd ℝ ℝ ℝ)) p ∧
        xl * yp - xp * yl = A * B * w * n * cos p.2 := by
    intro p hp
    have h0 := pos p hp
    have hp2 := (hD p hp).2
    obtain ⟨xl, yl, xp, yp, a, b, a', b', j⟩ := x1_oblique s c hsc (w * p.1) (θ p.2) h0
    have dw : HasDerivAt (fun l : ℝ => w * l) w p.1 := by simpa using (hasDerivAt_id p.1).const_mul w
    have dt := dθ p.2 hp2
    have dd : DifferentiableAt ℝ (fun p : ℝ × ℝ => θ p.2) p :=
      DifferentiableAt.comp (g := θ) p dt.differentiableAt differentiableAt_snd
    have d1 : DifferentiableAt ℝ (fun p : ℝ × ℝ => cos (w * p.1)) p := by fun_prop
    have d2 : DifferentiableAt ℝ (fun p : ℝ × ℝ => sin (w * p.1)) p := by fun_prop
    have h1 : 1 + s * sin (θ p.2) + c * cos (θ p.2) * cos (w * p.1) ≠ 0 := h0.ne'
    have h2 : 2 / (1 + s * sin (θ p.2) + c * cos (θ p.2) * cos (w * p.1)) ≠ 0 := (div_pos two_pos h0).ne'
    have dr : DifferentiableAt ℝ (fun p : ℝ × ℝ => √(2 / (1 + s * sin (θ p.2) + c * cos (θ p.2) * cos (w * p.1)))) p := by
      have dn : DifferentiableAt ℝ (fun p : ℝ × ℝ => 1 + s * sin (θ p.2) + c * cos (θ p.2) * cos (w * p.1)) p :=
        ((dd.sin.const_mul s).const_add 1).add ((dd.cos.const_mul c).mul d1)
      have d3 : DifferentiableAt ℝ (fun _ : ℝ × ℝ => (2 : ℝ)) p := differentiableAt_const _
      have d4 := d3.fun_mul (dn.fun_inv h1)
      simp only [← div_eq_mul_inv] at d4
      exact d4.sqrt h2
    refine ⟨A * (xl * w), B * (yl * w), A * (xp * θ' p.2), B * (yp * θ' p.2),
      (x1_total (((dr.mul dd.cos).mul d2).const_mul A) ((a.comp p.1 dw).const_mul A) ((a'.comp p.2 dt).const_mul A)).prodMk
        (x1_total ((dr.mul ((dd.sin.const_mul c).sub ((dd.cos.const_mul s).mul d1))).const_mul B) ((b.comp p.1 dw).const_mul B) ((b'.comp p.2 dt).const_mul B)), ?_⟩
    linear_combination (A * B * w * θ' p.2) * j + (A * B * w) * eθ p.2 hp2
  choose! xl yl xp yp hF hJ using key
  refine x1_keeps _ xl xp yl yp (by positivity) ok ?_ hF fun p hp => ?_
  · intro p hp q hq h
    simp only [Prod.mk.injEq] at h
    have h1 := mul_left_cancel₀ hA.ne' h.1
    have h2 := mul_left_cancel₀ hB.ne' h.2
    have p1 := pos p hp
    have q1 := pos q hq
    set C := s * sin (θ p.2) + c * cos (θ p.2) * cos (w * p.1) with hC
    set C' := s * sin (θ q.2) + c * cos (θ q.2) * cos (w * q.1) with hC'
    have eC : 1 + s * sin (θ p.2) + c * cos (θ p.2) * cos (w * p.1) = 1 + C := by rw [hC]; ring
    have eC' : 1 + s * sin (θ q.2) + c * cos (θ q.2) * cos (w * q.1) = 1 + C' := by rw [hC']; ring
    rw [eC] at h1 h2 p1
    rw [eC'] at h1 h2 q1
    have k1 : √(2 / (1 + C)) ^ 2 = 2 / (1 + C) := sq_sqrt (by positivity)
    have k2 : √(2 / (1 + C')) ^ 2 = 2 / (1 + C') := sq_sqrt (by positivity)
    have norm : ∀ l t : ℝ, (cos t * sin l) ^ 2 + (c * sin t - s * cos t * cos l) ^ 2 =
        1 - (s * sin t + c * cos t * cos l) ^ 2 := fun l t => by
      linear_combination (cos t) ^ 2 * sin_sq_add_cos_sq l + sin_sq_add_cos_sq t +
        ((sin t) ^ 2 + (cos t * cos l) ^ 2) * hsc
    have r1 : √(2 / (1 + C)) ^ 2 * (1 - C ^ 2) = √(2 / (1 + C')) ^ 2 * (1 - C' ^ 2) := by
      rw [hC, hC', ← norm, ← norm, ← hC, ← hC']
      linear_combination (√(2 / (1 + C)) * cos (θ p.2) * sin (w * p.1) + √(2 / (1 + C')) * cos (θ q.2) * sin (w * q.1)) * h1 +
        (√(2 / (1 + C)) * (c * sin (θ p.2) - s * cos (θ p.2) * cos (w * p.1)) +
          √(2 / (1 + C')) * (c * sin (θ q.2) - s * cos (θ q.2) * cos (w * q.1))) * h2
    have r2 : C = C' := by
      rw [k1, k2] at r1
      have e1 : 2 / (1 + C) * (1 - C ^ 2) = 2 * (1 - C) := by field_simp; ring
      have e2 : 2 / (1 + C') * (1 - C' ^ 2) = 2 * (1 - C') := by field_simp; ring
      rw [e1, e2] at r1; linarith
    have k0 : 0 < √(2 / (1 + C)) := sqrt_pos.mpr (by positivity)
    rw [← r2] at h1 h2
    have h3 : cos (θ p.2) * sin (w * p.1) = cos (θ q.2) * sin (w * q.1) :=
      mul_left_cancel₀ k0.ne' (by linear_combination h1)
    have h4 := mul_left_cancel₀ k0.ne' h2
    rw [hC, hC'] at r2
    have small : ∀ l : ℝ, |l| < π → |w * l| < π := fun l hl => by
      rw [abs_mul, abs_of_pos hw]; exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hw1) hl
    have := x1_point (small _ (hD p hp).1) (small _ (hD q hq).1) (hθ _ (hD p hp).2) (hθ _ (hD q hq).2)
      (by linear_combination s * r2 + c * h4 - (sin (θ p.2) - sin (θ q.2)) * hsc)
      (by linear_combination c * r2 - s * h4 - (cos (θ p.2) * cos (w * p.1) - cos (θ q.2) * cos (w * q.1)) * hsc) h3
    exact Prod.ext (mul_left_cancel₀ hw.ne' this.1) (iθ (hD p hp).2 (hD q hq).2 this.2)
  · have := x1_cos (hD p hp).2
    rw [hJ p hp, abs_of_pos (by positivity)]

/-- The area element of the ellipsoid of revolution of semi-major axis 1 and eccentricity `e`, in longitude and latitude:
the product of the two radii of curvature and of the cosine of the latitude. `e = 0` is the sphere. -/
noncomputable def element (e phi : ℝ) : ℝ := (1 - e ^ 2) * cos phi / (1 - (e * sin phi) ^ 2) ^ 2

/-- The area on that ellipsoid of a region given in longitude and latitude. -/
noncomputable def ellArea (e : ℝ) (S : Set (ℝ × ℝ)) : ENNReal := ∫⁻ p in S, ENNReal.ofReal (element e p.2)

/-- `f` answers on `D`, puts no two points of `D` at the same place, and the image of every measurable region has the area that
the region has on the ellipsoid, up to the relative error `d`. -/
def Faithful {ε : Type} (f : ℝ → ℝ → Except ε (ℝ × ℝ)) (D : Set (ℝ × ℝ)) (e d : ℝ) : Prop :=
  ∃ F : ℝ × ℝ → ℝ × ℝ, (∀ p ∈ D, f p.1 p.2 = .ok (F p)) ∧ InjOn F D ∧
    ∀ S ⊆ D, MeasurableSet S → ENNReal.ofReal (1 - d) * ellArea e S ≤ volume (F '' S) ∧
      volume (F '' S) ≤ ENNReal.ofReal (1 + d) * ellArea e S

open X1Series in
/-- **From the sphere to the ellipsoid**: a map of the sphere that multiplies areas by half of `q` at the pole, given the authalic
latitude of the program, is a map of the ellipsoid that keeps areas, to `12100 n⁷`. -/
theorem x1_through {ε : Type} {f g : ℝ → ℝ → Except ε (ℝ × ℝ)} {D D' : Set (ℝ × ℝ)} {n e : ℝ} (h0 : 0 ≤ n) (h1 : n ≤ 1 / 400)
    (he : e ^ 2 = es n) (hg : Keeps g D' ((1 - es n) * pole n / 2)) (hD : ∀ p ∈ D, |p.2| < π / 2 ∧ (p.1, lat n p.2) ∈ D')
    (ok : ∀ p ∈ D, f p.1 p.2 = g p.1 (lat n p.2)) : Faithful f D e (12100 * n ^ 7) := by
  obtain ⟨F, okF, inj, vol⟩ := hg
  obtain ⟨p0, -, e0, e1⟩ := x1_pole_le h0 h1
  have n7 : 0 ≤ n ^ 7 := by positivity
  have n7' : 12100 * n ^ 7 ≤ 1 := by
    have := pow_le_pow_left₀ h0 h1 7
    norm_num at this ⊢; linarith
  have c0 : 0 ≤ (1 - es n) * pole n / 2 := by have : 0 < 1 - es n := by linarith
                                              positivity
  have iP : InjOn (fun p : ℝ × ℝ => (p.1, lat n p.2)) univ := fun p _ q _ h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 ((x1_lat_mono h0 h1).injective h.2)
  have dP : ∀ p : ℝ × ℝ, HasFDerivAt (fun p : ℝ × ℝ => (p.1, lat n p.2))
      (((1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + rate n (cos (2 * p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := fun p => by
    have d := x1_lat_deriv n p.2
    exact (x1_total (by fun_prop) (hasDerivAt_id p.1) (hasDerivAt_const p.2 p.1)).prodMk
      (x1_total (DifferentiableAt.comp (g := lat n) p d.differentiableAt differentiableAt_snd) (hasDerivAt_const p.1 (lat n p.2)) d)
  refine ⟨fun p => F (p.1, lat n p.2), fun p hp => by rw [ok p hp]; exact okF _ (hD p hp).2, fun p hp q hq h =>
    iP (mem_univ _) (mem_univ _) (inj (hD p hp).2 (hD q hq).2 h), fun S hS mS => ?_⟩
  have im : (fun p : ℝ × ℝ => F (p.1, lat n p.2)) '' S = F '' ((fun p : ℝ × ℝ => (p.1, lat n p.2)) '' S) := by rw [image_image]
  have mI : MeasurableSet ((fun p : ℝ × ℝ => (p.1, lat n p.2)) '' S) :=
    mS.image_of_continuousOn_injOn (fun p _ => (dP p).continuousAt.continuousWithinAt) (iP.mono (subset_univ _))
  have sI : (fun p : ℝ × ℝ => (p.1, lat n p.2)) '' S ⊆ D' := by rintro _ ⟨p, hp, rfl⟩; exact (hD p (hS hp)).2
  have ar := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume mS (fun p _ => (dP p).hasFDerivWithinAt)
    (iP.mono (subset_univ S)) (fun p => ENNReal.ofReal (cos p.2))
  have bd : ∀ p ∈ S, (1 - 12100 * n ^ 7) * element e p.2 ≤
      (1 - es n) * pole n / 2 * (|rate n (cos (2 * p.2))| * cos (lat n p.2)) ∧
      (1 - es n) * pole n / 2 * (|rate n (cos (2 * p.2))| * cos (lat n p.2)) ≤ (1 + 12100 * n ^ 7) * element e p.2 := fun p hp => by
    have a := x1_authalic h0 h1 (hD p (hS hp)).1
    have r := (abs_le.mp (x1_rate_near h0 h1 (abs_cos_le_one (2 * p.2)))).1
    have el : element e p.2 = (1 - es n) * cos p.2 / (1 - es n * sin p.2 ^ 2) ^ 2 := by unfold element; rw [mul_pow, he]
    rw [abs_of_pos (by linarith), el, mul_comm (rate n _)]
    have a := abs_le.mp a
    constructor <;> linarith [a.1, a.2]
  rw [im, vol _ sI mI, sphereArea, ar, ellArea, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  constructor
  · refine setLIntegral_mono' mS fun p hp => ?_
    rw [x1_det, ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul c0, ← ENNReal.ofReal_mul (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa using (bd p hp).1
  · refine setLIntegral_mono' mS fun p hp => ?_
    rw [x1_det, ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul c0, ← ENNReal.ofReal_mul (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa using (bd p hp).2

/-- The latitude of the program is the series. -/
theorem x1_forward {n : ℝ} (h0 : 0 ≤ n) (h1 : n ≤ 1 / 400) (phi sinphi e one_es qp : ℝ) :
    Gen.projmath.authalic_forward phi sinphi n e one_es qp = X1Series.lat n phi := by
  unfold Gen.projmath.authalic_forward Gen.projmath.SERIES_N
  simp only [Id.run]
  num_goal
  rw [ite_eq_left (by rw [abs_of_nonneg h0]; norm_num; linarith), Gen.projmath.x1a_to_xi_eq]
  rfl

end ProjModel.X1Authalic

namespace ProjModel.Gen.projections.laea

open Real Set LemmasB X1Authalic X1Series

/-- **`laea` on the ellipsoid** (EPSG:3035 and its kind), oblique or equatorial, with the constants that `build` stores and a third
flattening `n ≤ 1/400` (the Earth: 1/595). Away from the point opposite to the origin, no two points share a place and every
region has on the map the area that it has on the ellipsoid, to `12100 n⁷` in relative value: `5e-16` for the Earth. -/
theorem x1_laea_ellipsoid (o : Laea ℝ) (b1 : ℝ) (he : o.ellips = true) (h0 : 0 ≤ o.n) (h1 : o.n ≤ 1 / 400) (e0 : 1e-7 ≤ o.e)
    (e1 : o.e ^ 2 = 4 * o.n / (1 + o.n) ^ 2) (hq : o.qp = projmath.authalic_q 1 o.e (1 - o.e ^ 2)) (hx : 0 < o.xmf) (hy : 0 < o.ymf)
    (hxy : o.xmf * o.ymf = o.qp / 2)
    (hm : (o.mode = .Equator ∧ b1 = 0) ∨ (o.mode = .Oblique ∧ o.sinb1 = sin b1 ∧ o.cosb1 = cos b1)) :
    Faithful (Laea.forward o) {p | |p.1| < π ∧ |p.2| < π / 2 ∧
      1.0e-10 < 1 + (sin b1 * sin (Laea.beta o p.2) + cos b1 * cos (Laea.beta o p.2) * cos p.1)} o.e (12100 * o.n ^ 7) := by
  have hb : ∀ p, Laea.beta o p = lat o.n p := fun p => x1_forward h0 h1 _ _ _ _ _
  have qv := (x1_pole h0 h1 e0 e1).1
  have ee : o.e ^ 2 = es o.n := by rw [e1]; unfold es; ring
  simp only [hb]
  set G : ℝ → ℝ → Except Unit (ℝ × ℝ) := fun l b => .ok (o.xmf * (√(2 / (1 + sin b1 * sin b + cos b1 * cos b * cos (1 * l))) * cos b * sin (1 * l)),
    o.ymf * (√(2 / (1 + sin b1 * sin b + cos b1 * cos b * cos (1 * l))) * (cos b1 * sin b - sin b1 * cos b * cos (1 * l)))) with hG
  have k := x1_lambert (f := G) (D := {p | |p.1| < π ∧ |p.2| < π / 2 ∧ 1.0e-10 < 1 + (sin b1 * sin p.2 + cos b1 * cos p.2 * cos p.1)})
    (sin b1) (cos b1) 1 o.xmf o.ymf 1 id (fun _ => 1) (sin_sq_add_cos_sq _) one_pos le_rfl hx hy one_pos
    (fun _ h => ⟨h.1, h.2.1⟩) (fun _ h => h) (fun p _ => hasDerivAt_id p) (fun _ _ _ _ h => h) (fun p _ => by simp)
    (fun p hp => by have := hp.2.2; norm_num at this; simp only [id, one_mul]; linarith) (fun p hp => rfl)
  rw [mul_one, mul_one, hxy, hq, qv] at k
  obtain ⟨F, okF, inj, vol⟩ := k
  have k' : Keeps (fun l b => (.ok (F (l, b)) : Except Gen.engine.TransformError (ℝ × ℝ)))
      {p | |p.1| < π ∧ |p.2| < π / 2 ∧ 1.0e-10 < 1 + (sin b1 * sin p.2 + cos b1 * cos p.2 * cos p.1)}
      ((1 - es o.n) * pole o.n / 2) := ⟨F, fun _ _ => rfl, inj, vol⟩
  refine x1_through h0 h1 ee k' (fun p hp => ⟨hp.2.1, hp.1, x1_lat_lt h0 h1 hp.2.1, hp.2.2⟩) fun p hp => ?_
  have v := okF (p.1, lat o.n p.2) ⟨hp.1, x1_lat_lt h0 h1 hp.2.1, hp.2.2⟩
  simp only [hG, Except.ok.injEq] at v
  rw [← v]
  have h3 := hp.2.2
  unfold Laea.forward Laea.forward_ellipsoid EPS10
  rcases hm with ⟨hm, rfl⟩ | ⟨hm, h4, h5⟩
  · rw [sin_zero, cos_zero] at h3 ⊢
    simp only [he, hm, hb]
    num_goal
    have h6 : (1.0e-10 : ℝ) < 1 + cos (lat o.n p.2) * cos p.1 := by simpa using h3
    have h7 : (0 : ℝ) < 1 + cos (lat o.n p.2) * cos p.1 := lt_trans (by norm_num) h6
    simp only [abs_of_pos h7, ite_eq_right (not_lt.mpr h6.le)]
    simp only [zero_mul, one_mul, add_zero, sub_zero]
    congr 2 <;> ring
  · simp only [he, hm, hb, h4, h5]
    num_goal
    have h6 : (1.0e-10 : ℝ) < 1 + sin b1 * sin (lat o.n p.2) + cos b1 * cos (lat o.n p.2) * cos p.1 := by rw [add_assoc]; exact h3
    have h7 : (0 : ℝ) < 1 + sin b1 * sin (lat o.n p.2) + cos b1 * cos (lat o.n p.2) * cos p.1 := lt_trans (by norm_num) h6
    simp only [abs_of_pos h7, ite_eq_right (not_lt.mpr h6.le)]
    simp only [one_mul]
    congr 2 <;> ring

/-- The factor of the polar map. -/
private theorem x1_polar_factor {c b : ℝ} (hc : 0 ≤ c) (hb : |b| < π / 2) :
    √c * (√(2 / (1 + sin b)) * cos b) = √(2 * c * (1 - sin b)) := by
  have h0 := x1_cos hb
  have h1 := abs_lt.mp (not_le.mp (LemmasB.abs_sin_lt hb))
  have h2 := sin_sq_add_cos_sq b
  have h3 : 0 < 1 + sin b := by linarith
  refine (sqrt_eq_iff_mul_self_eq (by have : 0 ≤ 1 - sin b := by linarith
                                      positivity) (by positivity)).mpr ?_ |>.symm
  have a : √c * √c = c := mul_self_sqrt hc
  have a' : √(2 / (1 + sin b)) * √(2 / (1 + sin b)) = 2 / (1 + sin b) := mul_self_sqrt (by positivity)
  refine Eq.symm ?_
  calc √c * (√(2 / (1 + sin b)) * cos b) * (√c * (√(2 / (1 + sin b)) * cos b)) =
        √c * √c * (√(2 / (1 + sin b)) * √(2 / (1 + sin b))) * cos b ^ 2 := by ring
    _ = 2 * c * (1 - sin b) := by rw [a, a']; field_simp; linear_combination c * h2

/-- **`laea` on the ellipsoid at a pole** (EPSG:3408, 6931 and their kind), with a third flattening `n ≤ 1/400`: farther than
`1e-10` from the other pole and than some 20 centimetres from the origin, no two points share a place and every region has
on the map the area that it has on the ellipsoid, to `12100 n⁷` in relative value. -/
theorem x1_laea_polar (o : Laea ℝ) (s : ℝ) (he : o.ellips = true) (h0 : 0 ≤ o.n) (h1 : o.n ≤ 1 / 400) (e0 : 1e-7 ≤ o.e)
    (e1 : o.e ^ 2 = 4 * o.n / (1 + o.n) ^ 2) (hq : o.qp = projmath.authalic_q 1 o.e (1 - o.e ^ 2))
    (hm : (o.mode = .North ∧ s = 1) ∨ (o.mode = .South ∧ s = -1)) :
    Faithful (Laea.forward o) {p | |p.1| < π ∧ |p.2| < π / 2 ∧ 1.0e-10 ≤ |s * (π / 2) + p.2| ∧
      1.0e-15 ≤ o.qp * (1 - s * sin (Laea.beta o p.2))} o.e (12100 * o.n ^ 7) := by
  have hb : ∀ p, Laea.beta o p = lat o.n p := fun p => x1_forward h0 h1 _ _ _ _ _
  have qv := (x1_pole h0 h1 e0 e1).1
  have ee : o.e ^ 2 = es o.n := by rw [e1]; unfold es; ring
  obtain ⟨p0, -, -, p3⟩ := x1_pole_le h0 h1
  have q0 : 0 < o.qp / 2 := by
    rw [hq, qv]; have : 0 < 1 - es o.n := by linarith
    positivity
  have r0 : 0 < √(o.qp / 2) := sqrt_pos.mpr q0
  have s2 : s ^ 2 + 0 ^ 2 = 1 := by rcases hm with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  have pos : ∀ b : ℝ, |b| < π / 2 → 0 < 1 + s * sin b := fun b hb => by
    have h1 := abs_lt.mp (not_le.mp (LemmasB.abs_sin_lt hb))
    rcases hm with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> linarith
  simp only [hb]
  set G : ℝ → ℝ → Except Unit (ℝ × ℝ) := fun l b => .ok (√(o.qp / 2) * (√(2 / (1 + s * sin b + 0 * cos b * cos (1 * l))) * cos b * sin (1 * l)),
    √(o.qp / 2) * (√(2 / (1 + s * sin b + 0 * cos b * cos (1 * l))) * (0 * sin b - s * cos b * cos (1 * l)))) with hG
  have k := x1_lambert (f := G) (D := {p | |p.1| < π ∧ |p.2| < π / 2})
    s 0 1 √(o.qp / 2) √(o.qp / 2) 1 id (fun _ => 1) s2 one_pos le_rfl r0 r0 one_pos
    (fun _ h => h) (fun _ h => h) (fun p _ => hasDerivAt_id p) (fun _ _ _ _ h => h) (fun p _ => by simp)
    (fun p hp => by have := pos p.2 hp.2; simp only [id, zero_mul, add_zero]; exact this) (fun p hp => rfl)
  rw [mul_one, mul_one, mul_self_sqrt q0.le, hq, qv] at k
  obtain ⟨F, okF, inj, vol⟩ := k
  have k' : Keeps (fun l b => (.ok (F (l, b)) : Except Gen.engine.TransformError (ℝ × ℝ))) {p | |p.1| < π ∧ |p.2| < π / 2}
      ((1 - es o.n) * pole o.n / 2) := ⟨F, fun _ _ => rfl, inj, vol⟩
  refine x1_through h0 h1 ee k' (fun p hp => ⟨hp.2.1, hp.1, x1_lat_lt h0 h1 hp.2.1⟩) fun p hp => ?_
  have hl := x1_lat_lt h0 h1 hp.2.1
  have v := okF (p.1, lat o.n p.2) ⟨hp.1, hl⟩
  simp only [hG, Except.ok.injEq] at v
  rw [← v]
  obtain ⟨-, -, h3, h4⟩ := hp
  unfold Laea.forward Laea.forward_ellipsoid EPS10
  rcases hm with ⟨hm, rfl⟩ | ⟨hm, rfl⟩
  · have f := x1_polar_factor q0.le hl
    rw [show 2 * (o.qp / 2) * (1 - sin (lat o.n p.2)) = o.qp - sin (lat o.n p.2) * o.qp by ring] at f
    rw [one_mul] at h3 h4
    simp only [he, hm, hb]
    num_goal
    rw [ite_eq_right (not_lt.mpr h3), ite_eq_left (show o.qp - sin (lat o.n p.2) * o.qp ≥ 1.0e-15 by linarith), ← f]
    simp only [one_mul, zero_mul, add_zero, zero_sub]
    congr 2 <;> ring
  · have f := x1_polar_factor q0.le (b := -lat o.n p.2) (by rwa [abs_neg])
    rw [sin_neg, cos_neg, show 2 * (o.qp / 2) * (1 - -sin (lat o.n p.2)) = o.qp + sin (lat o.n p.2) * o.qp by ring] at f
    rw [neg_one_mul, neg_add_eq_sub] at h3
    simp only [he, hm, hb]
    num_goal
    rw [ite_eq_right (not_lt.mpr h3), ite_eq_left (show o.qp + sin (lat o.n p.2) * o.qp ≥ 1.0e-15 by linarith), ← f]
    simp only [neg_mul, one_mul, zero_mul, add_zero, zero_sub, neg_neg]
    congr 2 <;> ring

/-- **`laea` as built on an ellipsoid**, with a latitude of origin that is 0 or at least `1e-10` from the equator and from the poles:
away from the point opposite to the origin, no two points share a place and every region has on the map the area that it has
on the ellipsoid, to `12100 n⁷` in relative value. -/
theorem x1_laea_built (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (h0 : 0 < frame.earth.n) (h1 : frame.earth.n ≤ 1 / 400)
    (e0 : 1e-7 ≤ frame.earth.e) (hes : frame.earth.es = frame.earth.e ^ 2)
    (e1 : frame.earth.e ^ 2 = 4 * frame.earth.n / (1 + frame.earth.n) ^ 2)
    (hp : frame.phi0 = 0 ∨ (1e-10 ≤ |frame.phi0| ∧ |frame.phi0| < π / 2 - 1e-10)) :
    ∃ K : Gen.engine.Kernel ℝ, (build "laea" params frame = .ok (some (Gen.engine.classic_step frame K)) ∨
        build "laea" params frame = .ok (some (Gen.engine.classic_step_batch frame K default))) ∧
      Faithful K.forward {p | |p.1| < π ∧ |p.2| < π / 2 ∧ 1.0e-10 < 1 + (sin (lat frame.earth.n frame.phi0) * sin (lat frame.earth.n p.2) +
        cos (lat frame.earth.n frame.phi0) * cos (lat frame.earth.n p.2) * cos p.1)} frame.earth.e (12100 * frame.earth.n ^ 7) := by
  have qv := (x1_pole h0.le h1 e0 e1).1
  obtain ⟨p0, -, -, p3⟩ := x1_pole_le h0.le h1
  have q0 : 0 < projmath.authalic_q 1 frame.earth.e (1 - frame.earth.e ^ 2) := by
    rw [qv]; have : 0 < 1 - es frame.earth.n := by linarith
    positivity
  have en : frame.earth.e ^ 2 ≠ 0 := by have : 0 < frame.earth.e := lt_of_lt_of_le (by norm_num) e0
                                        positivity
  have r0 : 0 < √(1 / 2 * projmath.authalic_q 1 frame.earth.e (1 - frame.earth.e ^ 2)) := sqrt_pos.mpr (by positivity)
  have rr : √(1 / 2 * projmath.authalic_q 1 frame.earth.e (1 - frame.earth.e ^ 2)) * √(1 / 2 * projmath.authalic_q 1 frame.earth.e (1 - frame.earth.e ^ 2)) =
    projmath.authalic_q 1 frame.earth.e (1 - frame.earth.e ^ 2) / 2 := by rw [mul_self_sqrt (by positivity)]; ring
  have hb : ∀ (o : Laea ℝ), o.n = frame.earth.n → ∀ p, Laea.beta o p = lat frame.earth.n p := fun o h p => by
    unfold Laea.beta; rw [h]; exact x1_forward h0.le h1 _ _ _ _ _
  have fin : ∀ (o : Laea ℝ) (b1 : ℝ), b1 = lat frame.earth.n frame.phi0 → o.ellips = true → o.n = frame.earth.n → o.e = frame.earth.e →
      o.qp = projmath.authalic_q 1 frame.earth.e (1 - frame.earth.e ^ 2) → 0 < o.xmf → 0 < o.ymf → o.xmf * o.ymf = o.qp / 2 →
      ((o.mode = .Equator ∧ b1 = 0) ∨ (o.mode = .Oblique ∧ o.sinb1 = sin b1 ∧ o.cosb1 = cos b1)) →
      Faithful (Laea.toKernel o).forward {p | |p.1| < π ∧ |p.2| < π / 2 ∧ 1.0e-10 < 1 + (sin (lat frame.earth.n frame.phi0) * sin (lat frame.earth.n p.2) +
        cos (lat frame.earth.n frame.phi0) * cos (lat frame.earth.n p.2) * cos p.1)} frame.earth.e (12100 * frame.earth.n ^ 7) := by
    intro o b1 h1b h2 h3 h4 h5 h6 h7 h8 h9
    have := x1_laea_ellipsoid o b1 h2 (by rw [h3]; exact h0.le) (by rw [h3]; exact h1) (by rw [h4]; exact e0) (by rw [h3, h4]; exact e1)
      (by rw [h4]; exact h5) h6 h7 h8 h9
    simp only [hb o h3, h1b] at this
    rw [h3, h4] at this
    exact this
  have hπ := pi_gt_three
  unfold build
  simp only [ne_eq, not_true_eq_false, ite_false, Gen.ellipsoid.Ellipsoid.es', Gen.ellipsoid.Ellipsoid.e',
    Gen.ellipsoid.Ellipsoid.one_es, Gen.ellipsoid.Ellipsoid.n']
  num_goal
  rcases hp with hp | ⟨hp, hp'⟩
  · have hz : ¬ |(0 : ℝ) - π / 2| < 1e-10 := by
      rw [zero_sub, abs_neg, abs_of_pos (by positivity)]; norm_num; linarith
    have l0 : lat frame.earth.n 0 = 0 := by rw [x1_lat]; simp
    simp only [hp, abs_zero, EPS10, show (1.0e-10 : ℝ) = 1e-10 by norm_num, hz, show (0 : ℝ) < 1e-10 by norm_num, hes, en, not_false_eq_true,
      decide_true, ite_true, ite_false] at fin ⊢
    split
    · exact ⟨_, .inr rfl, fin _ 0 l0.symm rfl rfl rfl rfl one_pos (by positivity) (by ring) (.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨_, .inl rfl, fin _ 0 l0.symm rfl rfl rfl rfl one_pos (by positivity) (by ring) (.inl ⟨rfl, rfl⟩)⟩
  · have hlt : |frame.phi0| < π / 2 := hp'.trans (by norm_num)
    have hz : ¬ |(|frame.phi0| - π / 2)| < 1e-10 := by rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
    have hz' : ¬ |frame.phi0| < 1e-10 := not_lt.mpr hp
    have hc := x1_cos hlt
    have hcb := x1_cos (x1_lat_lt h0.le h1 hlt)
    have hw : 0 < 1 - frame.earth.e ^ 2 * sin frame.phi0 * sin frame.phi0 := by
      have e2 : frame.earth.e ^ 2 < 1 := by rw [e1]; unfold es at p3; rw [mul_one_div] at p3; linarith
      rw [mul_assoc, ← sq]
      linarith [mul_le_of_le_one_right (sq_nonneg frame.earth.e) (sin_sq_le_one frame.phi0)]
    have hdd := div_pos hc (mul_pos (mul_pos (sqrt_pos.mpr hw) r0) hcb)
    simp only [EPS10, show (1.0e-10 : ℝ) = 1e-10 by norm_num, hz, hz', hes, en, not_false_eq_true, decide_true, ite_true, ite_false,
      x1_forward h0.le h1] at fin ⊢
    have pr : ∀ a b c : ℝ, 0 < b → a * a = c → a * b * (a / b) = c := fun a b c hb h => by field_simp; linarith
    split
    · exact ⟨_, .inr rfl, fin _ _ rfl rfl rfl rfl rfl (mul_pos r0 hdd) (div_pos r0 hdd) (pr _ _ _ hdd rr) (.inr ⟨rfl, rfl, rfl⟩)⟩
    · exact ⟨_, .inl rfl, fin _ _ rfl rfl rfl rfl rfl (mul_pos r0 hdd) (div_pos r0 hdd) (pr _ _ _ hdd rr) (.inr ⟨rfl, rfl, rfl⟩)⟩

end ProjModel.Gen.projections.laea
