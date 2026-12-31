import ProjProofs.LemmasB
import ProjProofs.Core.Projmath
import ProjModel.Gen.projections.healpix.s02

/-! # `healpix` and `rhealpix`: every region of the sphere has `3π/8` times its area on the map

`Keeps f D c`: on `D` (longitude, latitude) the map `f` answers, puts no two points at the same place, and the
image of every measurable region has `c` times the area of the region on the sphere of radius 1. -/

/-! ## Series in `n` cut after `n⁶`, computed on whole numbers -/

namespace ProjModel.X1HSeries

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

end ProjModel.X1HSeries

/-! ## The table that leads from the geographic to the authalic latitude -/

namespace ProjModel.Gen.projmath

open Real LemmasB

/-- `clenshaw` sums `f₀ sin 2ζ + f₁ sin 4ζ + f₂ sin 6ζ + …`, whatever the number of coefficients. -/
theorem x1h_clenshaw_eq (ζ : ℝ) (f : Array ℝ) (hf : f.size ≤ Rs.loopFuel) :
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
theorem x1h_auxlat_eq (ζ : ℝ) (f : Array ℝ) (hf : f.size ≤ Rs.loopFuel) :
    auxlat_convert ζ f = ζ + ∑ j ∈ Finset.range f.size, f.getD j default * sin (2 * (j + 1) * ζ) := by
  unfold auxlat_convert auxlat_convert_sincos
  num_goal
  rw [x1h_clenshaw_eq ζ f hf]

theorem x1h_polyval_0 (x : ℝ) (p : Array ℝ) :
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

theorem x1h_polyval_1 (x : ℝ) (p : Array ℝ) :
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

theorem x1h_polyval_2 (x : ℝ) (p : Array ℝ) :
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

theorem x1h_polyval_3 (x : ℝ) (p : Array ℝ) :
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

theorem x1h_polyval_4 (x : ℝ) (p : Array ℝ) :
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

theorem x1h_polyval_5 (x : ℝ) (p : Array ℝ) :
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

theorem x1h_slice_idx (a : Array ℝ) (o : ℕ) (j : ℕ) (h : o + j < a.size) :
    Rs.idx (Rs.slice a o (Int.ofNat a.size)) j = Rs.idx a ((o + j : ℕ) : ℤ) := by
  unfold Rs.idx Rs.slice
  simp only [Int.toNat_natCast, Int.ofNat_eq_natCast]
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_extract_of_lt (by omega)]
  simp [h]

set_option maxRecDepth 100000 in
/-- The coefficients of the table that lead to the authalic latitude. -/
theorem x1h_coeffs {α : Type} [Num α] :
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
theorem x1h_unroll {β : Type} [Num β] (n : β) :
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
noncomputable def x1h_c (n : ℝ) : Fin 6 → ℝ := ![
  n * ((((((-44732 / 2837835) * n + 20824 / 467775) * n + 538 / 4725) * n + 88 / 315) * n + -4 / 45) * n + -4 / 3),
  n * n * (((((-12467764 / 212837625) * n + -37192 / 467775) * n + -2482 / 14175) * n + 8 / 105) * n + 34 / 45),
  n * n * n * ((((100320856 / 1915538625) * n + 54968 / 467775) * n + -898 / 14175) * n + -1532 / 2835),
  n * n * n * n * (((-5884124 / 70945875) * n + 24496 / 467775) * n + 6007 / 14175),
  n * n * n * n * n * ((-839792 / 19348875) * n + -23356 / 66825),
  n * n * n * n * n * n * (570284222 / 1915538625)]

theorem x1h_to_xi_eq (n : ℝ) : auxlat_coeffs n .Geographic .Authalic =
    some #[x1h_c n 0, x1h_c n 1, x1h_c n 2, x1h_c n 3, x1h_c n 4, x1h_c n 5] := by
  have hs : ∀ {β : Type} [Num β], (COEFFS (α := β)).size = 150 := rfl
  have sl : ∀ (o j : ℕ) (v w : ℝ), o + j < 150 → Rs.idx (COEFFS (α := ℝ)) ((o + j : ℕ) : ℤ) = v → v = w →
      Rs.idx (Rs.slice (COEFFS (α := ℝ)) o (Int.ofNat (COEFFS (α := ℝ)).size)) j = w := by
    intro o j v w h hv hw; rw [x1h_slice_idx _ _ _ (by rw [hs]; exact h), hv, hw]
  obtain ⟨g129, g130, g131, g132, g133, g134, g135, g136, g137, g138, g139, g140, g141, g142, g143, g144, g145, g146, g147, g148, g149⟩ := x1h_coeffs (α := ℝ)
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
  rw [x1h_unroll]
  simp only [Int.ofNat_eq_natCast, x1h_polyval_0, x1h_polyval_1, x1h_polyval_2, x1h_polyval_3, x1h_polyval_4, x1h_polyval_5, nmul,
    c129, c130, c131, c132, c133, c134, c135, c136, c137, c138, c139, c140, c141, c142, c143, c144, c145, c146, c147, c148, c149]
  rfl

end ProjModel.Gen.projmath

/-! ## The authalic latitude of the program -/

namespace ProjModel.X1HSeries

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
noncomputable def lat (n φ : ℝ) : ℝ := auxlat_convert φ #[x1h_c n 0, x1h_c n 1, x1h_c n 2, x1h_c n 3, x1h_c n 4, x1h_c n 5]

theorem x1_lat_sum (n φ : ℝ) : lat n φ = φ + (x1h_c n 0 * sin (2 * φ) + x1h_c n 1 * sin (4 * φ) + x1h_c n 2 * sin (6 * φ) +
    x1h_c n 3 * sin (8 * φ) + x1h_c n 4 * sin (10 * φ) + x1h_c n 5 * sin (12 * φ)) := by
  unfold lat
  rw [x1h_auxlat_eq _ _ (by simp [Rs.loopFuel])]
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
  simp only [x1h_c, pe, ve, Matrix.cons_val]
  push_cast
  ring

theorem x1_lat_deriv (n φ : ℝ) : HasDerivAt (lat n) (rate n (cos (2 * φ))) φ := by
  have d : ∀ k : ℝ, HasDerivAt (fun p => sin (k * p)) (k * cos (k * φ)) φ := fun k => by
    have := ((hasDerivAt_id φ).const_mul k).sin
    simpa [mul_comm] using this
  have h := (hasDerivAt_id φ).add (((((((d 2).const_mul (x1h_c n 0)).add ((d 4).const_mul (x1h_c n 1))).add ((d 6).const_mul (x1h_c n 2))).add
    ((d 8).const_mul (x1h_c n 3))).add ((d 10).const_mul (x1h_c n 4))).add ((d 12).const_mul (x1h_c n 5)))
  rw [show lat n = _ from funext (x1_lat_sum n)]
  refine h.congr_deriv ?_
  obtain ⟨⟨s2, s3, s4, s5, s6⟩, -⟩ := x1_multiples (2 * φ)
  rw [show 4 * φ = 2 * (2 * φ) by ring, show 6 * φ = 3 * (2 * φ) by ring, show 8 * φ = 4 * (2 * φ) by ring,
    show 10 * φ = 5 * (2 * φ) by ring, show 12 * φ = 6 * (2 * φ) by ring, s2, s3, s4, s5, s6]
  generalize cos (2 * φ) = x at *
  unfold rate rateCut
  simp only [x1h_c, pe, ve, Matrix.cons_val]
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

end ProjModel.X1HSeries

namespace ProjModel.X1Healpix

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

/-- The area element of the ellipsoid of revolution of semi-major axis 1 and eccentricity `e`, in longitude and latitude:
the product of the two radii of curvature and of the cosine of the latitude. `e = 0` is the sphere. -/
noncomputable def element (e phi : ℝ) : ℝ := (1 - e ^ 2) * cos phi / (1 - (e * sin phi) ^ 2) ^ 2

/-- The area on that ellipsoid of a region given in longitude and latitude. -/
noncomputable def ellArea (e : ℝ) (S : Set (ℝ × ℝ)) : ENNReal := ∫⁻ p in S, ENNReal.ofReal (element e p.2)

/-- `f` answers on `D`, puts no two points of `D` at the same place, and the image of every measurable region has `k` times the area
that the region has on the ellipsoid, up to the relative error `d`. -/
def Faithful {ε : Type} (f : ℝ → ℝ → Except ε (ℝ × ℝ)) (D : Set (ℝ × ℝ)) (e k d : ℝ) : Prop :=
  ∃ F : ℝ × ℝ → ℝ × ℝ, (∀ p ∈ D, f p.1 p.2 = .ok (F p)) ∧ InjOn F D ∧
    ∀ S ⊆ D, MeasurableSet S → ENNReal.ofReal (k * (1 - d)) * ellArea e S ≤ volume (F '' S) ∧
      volume (F '' S) ≤ ENNReal.ofReal (k * (1 + d)) * ellArea e S

open X1HSeries in
/-- **From the sphere to the ellipsoid**: a map of the sphere that multiplies areas by `k` times half of `q` at the pole, given the authalic
latitude of the program, is a map of the ellipsoid that multiplies areas by `k`, to `12100 n⁷`. -/
theorem x1_through {ε : Type} {f g : ℝ → ℝ → Except ε (ℝ × ℝ)} {D D' : Set (ℝ × ℝ)} {n e k : ℝ} (h0 : 0 ≤ n) (h1 : n ≤ 1 / 400) (k0 : 0 ≤ k)
    (he : e ^ 2 = es n) (hg : Keeps g D' (k * ((1 - es n) * pole n / 2))) (hD : ∀ p ∈ D, |p.2| < π / 2 ∧ (p.1, lat n p.2) ∈ D')
    (ok : ∀ p ∈ D, f p.1 p.2 = g p.1 (lat n p.2)) : Faithful f D e k (12100 * n ^ 7) := by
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
  have ck : 0 ≤ k * ((1 - es n) * pole n / 2) := mul_nonneg k0 c0
  rw [im, vol _ sI mI, sphereArea, ar, ellArea, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  constructor
  · refine setLIntegral_mono' mS fun p hp => ?_
    rw [x1_det, ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul ck, ← ENNReal.ofReal_mul (mul_nonneg k0 (by linarith))]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left (bd p hp).1 k0
  · refine setLIntegral_mono' mS fun p hp => ?_
    rw [x1_det, ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul ck, ← ENNReal.ofReal_mul (mul_nonneg k0 (by linarith))]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left (bd p hp).2 k0

/-- The latitude of the program is the series. -/
theorem x1_forward {n : ℝ} (h0 : 0 ≤ n) (h1 : n ≤ 1 / 400) (phi sinphi e one_es qp : ℝ) :
    Gen.projmath.authalic_forward phi sinphi n e one_es qp = X1HSeries.lat n phi := by
  unfold Gen.projmath.authalic_forward Gen.projmath.SERIES_N
  simp only [Id.run]
  num_goal
  rw [ite_eq_left (by rw [abs_of_nonneg h0]; norm_num; linarith), Gen.projmath.x1h_to_xi_eq]
  rfl

end ProjModel.X1Healpix

namespace ProjModel.Gen.projections.healpix

open Real Set LemmasB X1Healpix Filter Topology

/-- The abscissa of the tip of the triangle `c`. -/
noncomputable def x1_tip (c : ℤ) : ℝ := -3 * (π / 4) + c * (π / 2)

/-- The x1_turn of `k` right angles. -/
def x1_turn (k : ℤ) (d : ℝ × ℝ) : ℝ × ℝ :=
  if k % 4 = 0 then d else if k % 4 = 1 then (-d.2, d.1) else if k % 4 = 2 then (-d.1, -d.2) else (d.2, -d.1)

theorem x1_rot_turn (k : ℤ) (h0 : -3 ≤ k) (h1 : k ≤ 3) (dx dy : ℝ) :
    (Rs.idx (Rs.idx (Rs.idx (ROT (α := ℝ)) (rotate_index (α := ℝ) k)) 0) 0 * dx +
      Rs.idx (Rs.idx (Rs.idx (ROT (α := ℝ)) (rotate_index (α := ℝ) k)) 0) 1 * dy,
      Rs.idx (Rs.idx (Rs.idx (ROT (α := ℝ)) (rotate_index (α := ℝ) k)) 1) 0 * dx +
      Rs.idx (Rs.idx (Rs.idx (ROT (α := ℝ)) (rotate_index (α := ℝ) k)) 1) 1 * dy) = x1_turn k (dx, dy) := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl : k = -3 ∨ k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  all_goals
    simp only [rotate_index, ROT, x1_turn]
    norm_num [Rs.idx]

/-- The forward finds the triangle of a point: the one whose x1_tip is within `π/4`. -/
theorem x1_cap {x y : ℝ} {ns ss c : ℤ} (h0 : 0 ≤ c) (h1 : c ≤ 3) (hx : |x - x1_tip c| < π / 4) :
    (π / 4 < y → get_cap x y ns ss false = { cn := c, x := x1_tip c, y := π / 2, region := .North }) ∧
      (y < -(π / 4) → get_cap x y ns ss false = { cn := c, x := x1_tip c, y := -(π / 2), region := .South }) := by
  have hp := pi_pos
  have hm := abs_lt.mp hx
  have key : (if x < -(π / 2) then ((0 : ℤ), -3 * (π / 4)) else if x < 0 then (1, -(π / 4)) else
      if x < π / 2 then (2, π / 4) else (3, 3 * (π / 4))) = (c, x1_tip c) := by
    unfold x1_tip at hm ⊢
    obtain rfl | rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
    · push_cast at hm ⊢
      rw [ite_eq_left (by linarith)]; simp
    · push_cast at hm ⊢
      rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]
      refine Prod.ext rfl ?_; simp only; ring
    · push_cast at hm ⊢
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left (by linarith)]
      refine Prod.ext rfl ?_; simp only; ring
    · push_cast at hm ⊢
      rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith)]
      refine Prod.ext rfl ?_; simp only; ring
  constructor
  · intro hy
    unfold get_cap
    simp only [Id.run, pure, Bool.false_eq_true, not_false_eq_true, ite_true]
    num_goal
    simp only [(show (3.0 : ℝ) = 3 by norm_num), ite_eq_left hy, key]
  · intro hy
    unfold get_cap
    simp only [Id.run, pure, Bool.false_eq_true, not_false_eq_true, ite_true]
    num_goal
    simp only [(show (3.0 : ℝ) = 3 by norm_num), ite_eq_right (show ¬ π / 4 < y by linarith), ite_eq_left hy, key]

theorem x1_combine_north {x y : ℝ} {ns ss c : ℤ} (h : get_cap x y ns ss false =
    { cn := c, x := x1_tip c, y := π / 2, region := .North }) (c0 : 0 ≤ c) (c1 : c ≤ 3) (s0 : 0 ≤ ns) (s1 : ns ≤ 3) :
    combine_caps x y ns ss false = ((x1_turn (c - ns) (x - x1_tip c, y - π / 2)).1 + x1_tip ns,
        (x1_turn (c - ns) (x - x1_tip c, y - π / 2)).2 + π / 2) := by
  have htip : ∀ i : ℤ, -3 * (π / 4) + i * (π / 2) = x1_tip i := fun _ => rfl
  rw [← x1_rot_turn (c - ns) (by omega) (by omega)]
  unfold combine_caps
  simp only [Id.run, pure, h, reduceCtorEq, ite_false, ite_true, Bool.false_eq_true]
  num_goal
  simp only [(show (3.0 : ℝ) = 3 by norm_num), htip]

theorem x1_combine_south {x y : ℝ} {ns ss c : ℤ} (h : get_cap x y ns ss false =
    { cn := c, x := x1_tip c, y := -(π / 2), region := .South }) (c0 : 0 ≤ c) (c1 : c ≤ 3) (s0 : 0 ≤ ss) (s1 : ss ≤ 3) :
    combine_caps x y ns ss false = ((x1_turn (-(c - ss)) (x - x1_tip c, y - -(π / 2))).1 + x1_tip ss,
        (x1_turn (-(c - ss)) (x - x1_tip c, y - -(π / 2))).2 + -(π / 2)) := by
  have htip : ∀ i : ℤ, -3 * (π / 4) + i * (π / 2) = x1_tip i := fun _ => rfl
  rw [← x1_rot_turn (-(c - ss)) (by omega) (by omega)]
  unfold combine_caps
  simp only [Id.run, pure, h, reduceCtorEq, ite_false, Bool.false_eq_true]
  num_goal
  simp only [(show (3.0 : ℝ) = 3 by norm_num), htip]

/-- The points of the globe off the seams of the map: the poles, the date line, the two parallels of sine `2/3` and, beyond
them, the meridians 0 and 90 degrees east and west. -/
def x1_globe : Set (ℝ × ℝ) :=
  {p | |p.1| < π ∧ |p.2| < π / 2 ∧ (|sin p.2| < 2 / 3 ∨ (2 / 3 < |sin p.2| ∧ ∀ k : ℤ, p.1 ≠ k * (π / 2)))}

theorem x1_cos {p : ℝ} (hp : |p| < π / 2) : 0 < cos p := cos_pos_of_mem_Ioo (abs_lt.mp hp)

private theorem x1_cut {p : ℝ} (hp : |p| < π / 2) : |p| ≤ arcsin (2 / 3) ↔ |sin p| ≤ 2 / 3 := by
  have hm := abs_lt.mp hp
  have hsin : |sin p| = sin |p| := by
    rcases le_total 0 p with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi h (by linarith))]
    · rw [abs_of_nonpos h, sin_neg, abs_of_nonpos (sin_nonpos_of_nonpos_of_neg_pi_le h (by linarith))]
  rw [hsin, le_arcsin_iff_sin_le ⟨by linarith [abs_nonneg p], hp.le⟩ ⟨by norm_num, by norm_num⟩]

private theorem x1_band {l p : ℝ} (hp : |p| < π / 2) (hs : |sin p| < 2 / 3) : healpix_sphere l p = (l, 3 * π / 8 * sin p) := by
  unfold healpix_sphere
  simp only [Id.run, pure]
  num_goal
  simp only [show (3.0 : ℝ) = 3 by norm_num, show (8.0 : ℝ) = 8 by norm_num]
  rw [ite_eq_left ((x1_cut hp).mpr hs.le)]

private theorem x1_polar {l p s : ℝ} {k : ℤ} (hs : s = 1 ∨ s = -1) (hp : |p| < π / 2) (h : 2 / 3 < s * sin p) (_ : 0 ≤ k) (k1 : k ≤ 3)
    (hl : |l - x1_tip k| < π / 4) : healpix_sphere l p =
      (x1_tip k + (l - x1_tip k) * √(3 * (1 - s * sin p)), s * (π / 4) * (2 - √(3 * (1 - s * sin p)))) := by
  have hπ := pi_pos
  have hm := abs_lt.mp hp
  have a : |sin p| = s * sin p ∧ sign p = s := by
    rcases hs with rfl | rfl
    · have p0 : 0 < p := by
        by_contra h0
        have := sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.mp h0) (by linarith)
        linarith
      rw [abs_of_pos (by linarith)]
      refine ⟨by ring, ?_⟩
      unfold sign; num_goal; rw [ite_eq_left p0]
    · have p0 : p < 0 := by
        by_contra h0
        have := sin_nonneg_of_nonneg_of_le_pi (not_lt.mp h0) (by linarith)
        linarith
      rw [abs_of_neg (by linarith)]
      refine ⟨by ring, ?_⟩
      unfold sign; num_goal; rw [ite_eq_right (not_lt.mpr p0.le), ite_eq_left p0]
  have hb : ¬ |p| ≤ arcsin (2 / 3) := fun hb => by have := (x1_cut hp).mp hb; rw [a.1] at this; linarith
  have fl : ⌊2 * l / π + 2⌋ = k := by
    have hl := abs_lt.mp hl
    unfold x1_tip at hl
    rw [Int.floor_eq_iff]
    constructor
    · have : ((k : ℝ) - 2) * π ≤ 2 * l := by nlinarith
      rw [← le_div_iff₀ hπ] at this; linarith
    · have : 2 * l < ((k : ℝ) - 1) * π := by nlinarith
      rw [← div_lt_iff₀ hπ] at this; linarith
  unfold healpix_sphere
  simp only [Id.run, pure]
  num_goal
  have : ¬ (4 : ℝ) ≤ (k : ℝ) := by
    have : (k : ℝ) ≤ 3 := by exact_mod_cast k1
    linarith
  simp only [show (3.0 : ℝ) = 3 by norm_num]
  rw [ite_eq_right hb, a.1, a.2, fl, ite_eq_right this]
  unfold x1_tip
  rw [mul_comm (π / 2) (k : ℝ)]

/-- Where a point of the globe goes: the band, or the triangle `k` of one of the two caps. -/
private theorem x1_place {p : ℝ × ℝ} (hp : p ∈ x1_globe) : |sin p.2| < 2 / 3 ∨
    ∃ (s : ℝ) (k : ℤ), (s = 1 ∨ s = -1) ∧ 0 ≤ k ∧ k ≤ 3 ∧ |p.1 - x1_tip k| < π / 4 ∧ 2 / 3 < s * sin p.2 ∧ s * sin p.2 < 1 := by
  obtain ⟨h1, h2, h3 | ⟨h3, h4⟩⟩ := hp
  · exact .inl h3
  right
  have hπ := pi_pos
  have hl := abs_lt.mp h1
  obtain ⟨s, hs, e⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ |sin p.2| = s * sin p.2 := by
    rcases abs_choice (sin p.2) with h | h
    · exact ⟨1, .inl rfl, by rw [h]; ring⟩
    · exact ⟨-1, .inr rfl, by rw [h]; ring⟩
  have f1 := Int.floor_le (2 * p.1 / π + 2)
  have f2 := Int.lt_floor_add_one (2 * p.1 / π + 2)
  set k := ⌊2 * p.1 / π + 2⌋ with hk
  have g1 : ((k : ℝ) - 2) * π ≤ 2 * p.1 := by rw [← le_div_iff₀ hπ]; linarith
  have g2 : 2 * p.1 < ((k : ℝ) - 1) * π := by rw [← div_lt_iff₀ hπ]; linarith
  have g3 : ((k : ℝ) - 2) * π ≠ 2 * p.1 := fun h => h4 (k - 2) (by push_cast; linarith)
  have g1 := lt_of_le_of_ne g1 g3
  have k0 : -1 < k := by
    have : (-1 : ℝ) < k := by nlinarith
    exact_mod_cast this
  have k1 : k < 4 := by
    have : (k : ℝ) < 4 := by nlinarith
    exact_mod_cast this
  refine ⟨s, k, hs, by omega, by omega, ?_, by rw [← e]; exact h3, by rw [← e]; exact not_le.mp (abs_sin_lt h2)⟩
  unfold x1_tip
  rw [abs_lt]; constructor <;> nlinarith

/-- The distance from the pole of a parallel, over a quarter of a right angle. -/
private theorem x1_width {t : ℝ} (h : 2 / 3 < t) (h1 : t < 1) : 0 < √(3 * (1 - t)) ∧ √(3 * (1 - t)) < 1 ∧ √(3 * (1 - t)) ^ 2 = 3 * (1 - t) := by
  refine ⟨sqrt_pos.mpr (by linarith), ?_, sq_sqrt (by linarith)⟩
  rw [sqrt_lt' one_pos]; linarith

private theorem x1_width_deriv {s p : ℝ} (h : s * sin p < 1) :
    HasDerivAt (fun p => √(3 * (1 - s * sin p))) (-(3 * (s * cos p)) / (2 * √(3 * (1 - s * sin p)))) p := by
  have d := ((((hasDerivAt_sin p).const_mul s).const_sub 1).const_mul 3).sqrt (by linarith : 3 * (1 - s * sin p) ≠ 0)
  exact d.congr_deriv (by ring)

/-- The map of the sphere multiplies areas by `3π/8` near every point off the seams. -/
private theorem x1_local_area {p : ℝ × ℝ} (hp : p ∈ x1_globe) : ∃ xl xp yl yp : ℝ,
    HasFDerivAt (fun q : ℝ × ℝ => healpix_sphere q.1 q.2)
      ((xl • ContinuousLinearMap.fst ℝ ℝ ℝ + xp • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (yl • ContinuousLinearMap.fst ℝ ℝ ℝ + yp • ContinuousLinearMap.snd ℝ ℝ ℝ)) p ∧
      xl * yp - xp * yl = 3 * π / 8 * cos p.2 := by
  have h2 := hp.2.1
  have n2 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, |q.2| < π / 2 :=
    (continuous_abs.comp continuous_snd).tendsto p |>.eventually (gt_mem_nhds h2)
  rcases x1_place hp with h | ⟨s, k, hs, k0, k1, hl, h, h'⟩
  · have n1 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, |sin q.2| < 2 / 3 :=
      (continuous_abs.comp (continuous_sin.comp continuous_snd)).tendsto p |>.eventually (gt_mem_nhds h)
    refine ⟨1, 0, 0, 3 * π / 8 * cos p.2, ?_, by ring⟩
    have d : HasFDerivAt (fun q : ℝ × ℝ => (q.1, 3 * π / 8 * sin q.2)) _ p :=
      (x1_total (by fun_prop) (hasDerivAt_id p.1) (hasDerivAt_const p.2 p.1)).prodMk
        (x1_total (by fun_prop) (hasDerivAt_const p.1 (3 * π / 8 * sin p.2)) ((hasDerivAt_sin p.2).const_mul _))
    refine d.congr_of_eventuallyEq ?_
    filter_upwards [n1, n2] with q a b using x1_band b a
  · have n1 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, 2 / 3 < s * sin q.2 :=
      (continuous_const.mul (continuous_sin.comp continuous_snd)).tendsto p |>.eventually (lt_mem_nhds h)
    have n3 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, |q.1 - x1_tip k| < π / 4 :=
      (continuous_abs.comp (continuous_fst.sub continuous_const)).tendsto p |>.eventually (gt_mem_nhds hl)
    have dw := x1_width_deriv h'
    have w := x1_width h h'
    have dS : DifferentiableAt ℝ (fun q : ℝ × ℝ => √(3 * (1 - s * sin q.2))) p :=
      DifferentiableAt.comp (g := fun p => √(3 * (1 - s * sin p))) p dw.differentiableAt differentiableAt_snd
    have dL : DifferentiableAt ℝ (fun q : ℝ × ℝ => q.1 - x1_tip k) p := by fun_prop
    have d : HasFDerivAt (fun q : ℝ × ℝ => (x1_tip k + (q.1 - x1_tip k) * √(3 * (1 - s * sin q.2)), s * (π / 4) * (2 - √(3 * (1 - s * sin q.2))))) _ p :=
      (x1_total ((dL.fun_mul dS).const_add _)
        ((((hasDerivAt_id p.1).sub_const (x1_tip k)).mul_const (√(3 * (1 - s * sin p.2)))).const_add (x1_tip k))
        ((dw.const_mul (p.1 - x1_tip k)).const_add (x1_tip k))).prodMk
        (x1_total ((dS.const_sub 2).const_mul _) (hasDerivAt_const p.1 (s * (π / 4) * (2 - √(3 * (1 - s * sin p.2)))))
          ((dw.const_sub 2).const_mul (s * (π / 4))))
    refine ⟨_, _, _, _, d.congr_of_eventuallyEq ?_, ?_⟩
    · filter_upwards [n1, n2, n3] with q a b c using x1_polar hs b a k0 k1 c
    · have w0 := w.1
      have ss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
      generalize √(3 * (1 - s * sin p.2)) = W at *
      field_simp
      linear_combination (8 * π * W * cos p.2) * ss

/-- The triangle `k` of the cap `s` (1 north, -1 south) on the map. -/
private def Tri (s : ℝ) (k : ℤ) (z : ℝ × ℝ) : Prop := |z.1 - x1_tip k| < π / 2 - s * z.2 ∧ π / 4 < s * z.2

private theorem x1_image_band {p : ℝ × ℝ} (hp : p ∈ x1_globe) (h : |sin p.2| < 2 / 3) : |(healpix_sphere p.1 p.2).2| < π / 4 := by
  rw [x1_band hp.2.1 h]
  simp only
  have := pi_pos
  rw [abs_mul, abs_of_pos (by positivity)]
  calc 3 * π / 8 * |sin p.2| < 3 * π / 8 * (2 / 3) := by gcongr
    _ = π / 4 := by ring

private theorem x1_image_tri {p : ℝ × ℝ} {s : ℝ} {k : ℤ} (hp : p ∈ x1_globe) (hs : s = 1 ∨ s = -1) (k0 : 0 ≤ k) (k1 : k ≤ 3)
    (hl : |p.1 - x1_tip k| < π / 4) (h : 2 / 3 < s * sin p.2) (h' : s * sin p.2 < 1) : Tri s k (healpix_sphere p.1 p.2) := by
  rw [x1_polar hs hp.2.1 h k0 k1 hl]
  have w := x1_width h h'
  have ss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hπ := pi_pos
  unfold Tri
  simp only
  generalize √(3 * (1 - s * sin p.2)) = W at *
  rw [add_sub_cancel_left, abs_mul, abs_of_pos w.1, show s * (s * (π / 4) * (2 - W)) = π / 4 * (2 - W) by linear_combination (π / 4 * (2 - W)) * ss]
  constructor <;> nlinarith

private theorem x1_tri_cell {s s' : ℝ} {k k' : ℤ} {z : ℝ × ℝ} (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1) (h : Tri s k z) (h' : Tri s' k' z) :
    s = s' ∧ k = k' := by
  have hπ := pi_pos
  obtain ⟨a, b⟩ := h
  obtain ⟨a', b'⟩ := h'
  have e : s = s' := by
    rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> first | rfl | (exfalso; linarith)
  subst e
  refine ⟨rfl, ?_⟩
  have a := abs_lt.mp a
  have a' := abs_lt.mp a'
  unfold x1_tip at a a'
  have c1 : (k : ℝ) - k' < 1 := by nlinarith
  have c2 : (k' : ℝ) - k < 1 := by nlinarith
  have c1 : k - k' < 1 := by exact_mod_cast c1
  have c2 : k' - k < 1 := by exact_mod_cast c2
  omega

/-- No two points of the globe share a place on the map. -/
private theorem x1_sphere_inj : InjOn (fun q : ℝ × ℝ => healpix_sphere q.1 q.2) x1_globe := by
  intro p hp q hq e
  beta_reduce at e
  have hπ := pi_pos
  have sinj : sin p.2 = sin q.2 → p.2 = q.2 := fun h =>
    injOn_sin ⟨(abs_lt.mp hp.2.1).1.le, (abs_lt.mp hp.2.1).2.le⟩ ⟨(abs_lt.mp hq.2.1).1.le, (abs_lt.mp hq.2.1).2.le⟩ h
  have mix : ∀ p ∈ x1_globe, ∀ q ∈ x1_globe, |sin p.2| < 2 / 3 → healpix_sphere p.1 p.2 = healpix_sphere q.1 q.2 → |sin q.2| < 2 / 3 := by
    intro p hp q hq h e
    rcases x1_place hq with h' | ⟨s, k, hs, k0, k1, hl, h1, h2⟩
    · exact h'
    · have a := x1_image_band hp h
      have b := (x1_image_tri hq hs k0 k1 hl h1 h2).2
      rw [e] at a
      have a := abs_lt.mp a
      rcases hs with rfl | rfl <;> (exfalso; linarith)
  rcases x1_place hp with h | ⟨s, k, hs, k0, k1, hl, h1, h2⟩
  · have h' := mix p hp q hq h e
    rw [x1_band hp.2.1 h, x1_band hq.2.1 h'] at e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext e.1 (sinj (mul_left_cancel₀ (by positivity : 3 * π / 8 ≠ 0) e.2))
  · rcases x1_place hq with h' | ⟨s', k', hs', k0', k1', hl', h1', h2'⟩
    · have := abs_lt.mp (mix q hq p hp h' e.symm)
      rcases hs with rfl | rfl <;> (exfalso; linarith)
    · have t := x1_image_tri hp hs k0 k1 hl h1 h2
      have t' := x1_image_tri hq hs' k0' k1' hl' h1' h2'
      rw [← e] at t'
      obtain ⟨rfl, rfl⟩ := x1_tri_cell hs hs' t t'
      rw [x1_polar hs hp.2.1 h1 k0 k1 hl, x1_polar hs hq.2.1 h1' k0 k1 hl'] at e
      simp only [Prod.mk.injEq] at e
      have w := x1_width h1 h2
      have w' := x1_width h1' h2'
      have s0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
      have e1 : √(3 * (1 - s * sin p.2)) = √(3 * (1 - s * sin q.2)) := by
        have := mul_left_cancel₀ (mul_ne_zero s0 (by positivity : π / 4 ≠ 0)) e.2; linarith
      have e2 : sin p.2 = sin q.2 := by
        have := w.2.2; rw [e1, w'.2.2] at this
        exact mul_left_cancel₀ s0 (by linarith)
      rw [e1] at e
      have := mul_right_cancel₀ w'.1.ne' (add_left_cancel e.1)
      exact Prod.ext (by linarith) (sinj e2)

/-- A turn, a shift and a scale after a map: the Jacobian determinant is multiplied by the square of the scale. -/
private theorem x1_rigid {H : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ} {xl xp yl yp : ℝ} (a b t u r : ℝ) (hab : a ^ 2 + b ^ 2 = 1)
    (d : HasFDerivAt H ((xl • ContinuousLinearMap.fst ℝ ℝ ℝ + xp • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (yl • ContinuousLinearMap.fst ℝ ℝ ℝ + yp • ContinuousLinearMap.snd ℝ ℝ ℝ)) p) : ∃ xl' xp' yl' yp' : ℝ,
    HasFDerivAt (fun q => ((a * (H q).1 - b * (H q).2 + t) * r, (b * (H q).1 + a * (H q).2 + u) * r))
      ((xl' • ContinuousLinearMap.fst ℝ ℝ ℝ + xp' • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (yl' • ContinuousLinearMap.fst ℝ ℝ ℝ + yp' • ContinuousLinearMap.snd ℝ ℝ ℝ)) p ∧
      xl' * yp' - xp' * yl' = r ^ 2 * (xl * yp - xp * yl) := by
  have d1 := d.fst
  have d2 := d.snd
  refine ⟨(a * xl - b * yl) * r, (a * xp - b * yp) * r, (b * xl + a * yl) * r, (b * xp + a * yp) * r,
    (((((d1.const_mul a).sub (d2.const_mul b)).add_const t).mul_const r).prodMk
      ((((d1.const_mul b).add (d2.const_mul a)).add_const u).mul_const r)).congr_fderiv ?_, ?_⟩
  · ext <;> simp <;> ring
  · linear_combination r ^ 2 * (xl * yp - xp * yl) * hab

/-- **`healpix` on the sphere**, whatever the angle of `rot_xy` and the radius: off the seams no two points of the globe share a
place, and every region has on the map `3π/8` times its area on the sphere: the twelve cells cut from one square grid are
equal on the globe. -/
theorem x1_healpix (o : Healpix ℝ) (hr : o.rhealpix = false) (he : o.ellipsoidal = false) (h0 : 0 < o.radius) :
    Keeps (Healpix.forward o) x1_globe (o.radius ^ 2 * (3 * π / 8)) := by
  have hπ := pi_pos
  have key : ∀ p ∈ x1_globe, ∃ xl xp yl yp : ℝ, HasFDerivAt (fun q : ℝ × ℝ =>
      ((cos (-o.rot) * (healpix_sphere q.1 q.2).1 - sin (-o.rot) * (healpix_sphere q.1 q.2).2 + 0) * o.radius,
        (sin (-o.rot) * (healpix_sphere q.1 q.2).1 + cos (-o.rot) * (healpix_sphere q.1 q.2).2 + 0) * o.radius))
      ((xl • ContinuousLinearMap.fst ℝ ℝ ℝ + xp • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (yl • ContinuousLinearMap.fst ℝ ℝ ℝ + yp • ContinuousLinearMap.snd ℝ ℝ ℝ)) p ∧
      xl * yp - xp * yl = o.radius ^ 2 * (3 * π / 8) * cos p.2 := by
    intro p hp
    obtain ⟨xl, xp, yl, yp, d, j⟩ := x1_local_area hp
    obtain ⟨xl', xp', yl', yp', d', j'⟩ := x1_rigid (cos (-o.rot)) (sin (-o.rot)) 0 0 o.radius (cos_sq_add_sin_sq _) d
    exact ⟨xl', xp', yl', yp', d', by rw [j', j]; ring⟩
  choose! xl xp yl yp hF hJ using key
  refine x1_keeps _ xl xp yl yp (by positivity) (fun p _ => ?_) (fun p hp q hq e => ?_) hF fun p hp => ?_
  · unfold Healpix.forward Healpix.auth_forward rotate
    simp only [hr, he, Bool.false_eq_true, ite_false]
    num_goal
    congr 2 <;> ring
  · simp only [Prod.mk.injEq] at e
    have e1 := mul_right_cancel₀ h0.ne' e.1
    have e2 := mul_right_cancel₀ h0.ne' e.2
    have c := cos_sq_add_sin_sq (-o.rot)
    refine x1_sphere_inj hp hq (Prod.ext ?_ ?_)
    · beta_reduce
      linear_combination cos (-o.rot) * e1 + sin (-o.rot) * e2 - ((healpix_sphere p.1 p.2).1 - (healpix_sphere q.1 q.2).1) * c
    · beta_reduce
      linear_combination cos (-o.rot) * e2 - sin (-o.rot) * e1 - ((healpix_sphere p.1 p.2).2 - (healpix_sphere q.1 q.2).2) * c
  · have := x1_cos hp.2.1
    rw [hJ p hp, abs_of_pos (by positivity)]

/-! ## `rhealpix`: the triangles assembled into two squares -/

/-- A turn by right angles is a turn. -/
private theorem x1_turn_eq (k : ℤ) : ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧ ∀ d : ℝ × ℝ, x1_turn k d = (a * d.1 - b * d.2, b * d.1 + a * d.2) := by
  unfold x1_turn
  split_ifs
  · exact ⟨1, 0, by norm_num, fun d => Prod.ext (by simp) (by simp)⟩
  · exact ⟨0, 1, by norm_num, fun d => Prod.ext (by simp) (by simp)⟩
  · exact ⟨-1, 0, by norm_num, fun d => Prod.ext (by simp) (by simp)⟩
  · exact ⟨0, -1, by norm_num, fun d => Prod.ext (by simp) (by simp)⟩

/-- A point of the quarter of a square that touches the side `s`, turned by right angles, tells the turn and itself. -/
private theorem x1_turn_wedge {s : ℝ} {j j' : ℤ} {d d' : ℝ × ℝ} (h : |d.1| < s * d.2) (h' : |d'.1| < s * d'.2) (hs : s = 1 ∨ s = -1)
    (e : x1_turn j d = x1_turn j' d') : j % 4 = j' % 4 ∧ d = d' := by
  obtain ⟨x, y⟩ := d
  obtain ⟨x', y'⟩ := d'
  have h := abs_lt.mp h
  have h' := abs_lt.mp h'
  simp only at h h'
  obtain hj | hj | hj | hj : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
  all_goals
    obtain hj' | hj' | hj' | hj' : j' % 4 = 0 ∨ j' % 4 = 1 ∨ j' % 4 = 2 ∨ j' % 4 = 3 := by omega
  all_goals
    simp [x1_turn, hj, hj'] at e
    rcases hs with rfl | rfl <;>
      first
      | (refine ⟨by omega, Prod.ext (by simp only; linarith [e.1, e.2]) (by simp only; linarith [e.1, e.2])⟩)
      | (exfalso; linarith [e.1, e.2, h.1, h.2, h'.1, h'.2])

/-- What the assembly does to a point of the map. -/
private theorem x1_assemble_band {z : ℝ × ℝ} (ns ss : ℤ) (h : |z.2| < π / 4) : combine_caps z.1 z.2 ns ss false = z := by
  have hm := abs_lt.mp h
  have : get_cap z.1 z.2 ns ss false = { cn := 0, x := z.1, y := z.2, region := .Equatorial } := by
    unfold get_cap
    simp only [Id.run, pure]
    num_goal
    simp only [ite_eq_right (not_lt.mpr hm.2.le), ite_eq_right (not_lt.mpr hm.1.le)]
  unfold combine_caps
  simp only [Id.run, pure, this, ite_true]

private theorem x1_assemble_tri {z : ℝ × ℝ} {ns ss k : ℤ} {s : ℝ} (hs : s = 1 ∨ s = -1) (k0 : 0 ≤ k) (k1 : k ≤ 3) (n0 : 0 ≤ ns) (n1 : ns ≤ 3)
    (s0 : 0 ≤ ss) (s1 : ss ≤ 3) (h : Tri s k z) : ∃ m : ℤ, (s = 1 → m = ns) ∧ (s = -1 → m = ss) ∧
      ∃ i : ℤ, (s = 1 → i = 1) ∧ (s = -1 → i = -1) ∧
      combine_caps z.1 z.2 ns ss false = ((x1_turn (i * (k - m)) (z.1 - x1_tip k, z.2 - s * (π / 2))).1 + x1_tip m,
        (x1_turn (i * (k - m)) (z.1 - x1_tip k, z.2 - s * (π / 2))).2 + s * (π / 2)) := by
  obtain ⟨h1, h2⟩ := h
  have hl : |z.1 - x1_tip k| < π / 4 := by linarith
  have c := x1_cap (y := z.2) (ns := ns) (ss := ss) k0 k1 hl
  rcases hs with rfl | rfl
  · refine ⟨ns, fun _ => rfl, fun h => by norm_num at h, 1, fun _ => rfl, fun h => by norm_num at h, ?_⟩
    rw [x1_combine_north (c.1 (by linarith)) k0 k1 n0 n1]
    simp only [one_mul]
  · refine ⟨ss, fun h => by norm_num at h, fun _ => rfl, -1, fun h => by norm_num at h, fun _ => rfl, ?_⟩
    rw [x1_combine_south (c.2 (by linarith)) k0 k1 s0 s1]
    simp only [neg_mul, one_mul]

private theorem x1_turn_small (k : ℤ) (d : ℝ × ℝ) (B : ℝ) (h1 : |d.1| < B) (h2 : |d.2| < B) :
    |(x1_turn k d).2| < B := by
  unfold x1_turn
  split_ifs <;> simp [h1, h2]

/-- The assembly keeps the points of the map apart. -/
private theorem x1_assemble_inj {ns ss : ℤ} (n0 : 0 ≤ ns) (n1 : ns ≤ 3) (s0 : 0 ≤ ss) (s1 : ss ≤ 3) {z z' : ℝ × ℝ}
    (h : |z.2| < π / 4 ∨ ∃ (s : ℝ) (k : ℤ), (s = 1 ∨ s = -1) ∧ 0 ≤ k ∧ k ≤ 3 ∧ Tri s k z)
    (h' : |z'.2| < π / 4 ∨ ∃ (s : ℝ) (k : ℤ), (s = 1 ∨ s = -1) ∧ 0 ≤ k ∧ k ≤ 3 ∧ Tri s k z')
    (e : combine_caps z.1 z.2 ns ss false = combine_caps z'.1 z'.2 ns ss false) : z = z' := by
  have hπ := pi_pos
  have wedge : ∀ {z : ℝ × ℝ} {s : ℝ} {k : ℤ}, (s = 1 ∨ s = -1) → Tri s k z →
      |z.1 - x1_tip k| < -s * (z.2 - s * (π / 2)) ∧ |z.2 - s * (π / 2)| < π / 4 := by
    intro z s k hs t
    have a := abs_nonneg (z.1 - x1_tip k)
    obtain ⟨t1, t2⟩ := t
    rcases hs with rfl | rfl
    · exact ⟨by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    · exact ⟨by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  have far : ∀ {z : ℝ × ℝ} {s : ℝ} {k : ℤ}, (s = 1 ∨ s = -1) → 0 ≤ k → k ≤ 3 → Tri s k z → π / 4 < s * (combine_caps z.1 z.2 ns ss false).2 := by
    intro z s k hs k0 k1 t
    obtain ⟨m, -, -, i, -, -, e⟩ := x1_assemble_tri hs k0 k1 n0 n1 s0 s1 t
    have w := wedge hs t
    have b := x1_turn_small (i * (k - m)) (z.1 - x1_tip k, z.2 - s * (π / 2)) (π / 4) (by have := t.1; have := t.2; simp only; linarith) w.2
    have b := abs_lt.mp b
    rw [e]
    rcases hs with rfl | rfl <;> simp only <;> linarith
  rcases h with h | ⟨s, k, hs, k0, k1, t⟩ <;> rcases h' with h' | ⟨s', k', hs', k0', k1', t'⟩
  · rwa [x1_assemble_band ns ss h, x1_assemble_band ns ss h'] at e
  · have a := far hs' k0' k1' t'
    rw [← e, x1_assemble_band ns ss h] at a
    have := abs_lt.mp h
    rcases hs' with rfl | rfl <;> (exfalso; linarith)
  · have a := far hs k0 k1 t
    rw [e, x1_assemble_band ns ss h'] at a
    have := abs_lt.mp h'
    rcases hs with rfl | rfl <;> (exfalso; linarith)
  · have a := far hs k0 k1 t
    have a' := far hs' k0' k1' t'
    have es : s = s' := by
      rw [e] at a
      rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> first | rfl | (exfalso; linarith)
    subst es
    obtain ⟨m, m1, m2, i, i1, i2, f⟩ := x1_assemble_tri hs k0 k1 n0 n1 s0 s1 t
    obtain ⟨m', m1', m2', i', i1', i2', f'⟩ := x1_assemble_tri hs k0' k1' n0 n1 s0 s1 t'
    have hm : m = m' ∧ i = i' ∧ (i = 1 ∨ i = -1) := by
      rcases hs with rfl | rfl
      · exact ⟨(m1 rfl).trans (m1' rfl).symm, (i1 rfl).trans (i1' rfl).symm, .inl (i1 rfl)⟩
      · exact ⟨(m2 rfl).trans (m2' rfl).symm, (i2 rfl).trans (i2' rfl).symm, .inr (i2 rfl)⟩
    obtain ⟨rfl, rfl, hi⟩ := hm
    rw [f, f'] at e
    simp only [Prod.mk.injEq, add_left_inj] at e
    have w := x1_turn_wedge (s := -s) (wedge hs t).1 (wedge hs t').1 (by rcases hs with rfl | rfl <;> simp) (Prod.ext e.1 e.2)
    have kk : k = k' := by rcases hi with rfl | rfl <;> omega
    subst kk
    have w1 := congrArg Prod.fst w.2
    have w2 := congrArg Prod.snd w.2
    simp only at w1 w2
    exact Prod.ext (by linarith) (by linarith)

/-- **`rhealpix` on the sphere**, for the sixteen places of the two polar squares: off the seams no two points of the globe share
a place, and every region has on the map `3π/8` times its area on the sphere. -/
theorem x1_rhealpix (o : Healpix ℝ) (hr : o.rhealpix = true) (he : o.ellipsoidal = false) (h0 : 0 < o.radius)
    (n0 : 0 ≤ o.north_square) (n1 : o.north_square ≤ 3) (s0 : 0 ≤ o.south_square) (s1 : o.south_square ≤ 3) :
    Keeps (Healpix.forward o) x1_globe (o.radius ^ 2 * (3 * π / 8)) := by
  have hπ := pi_pos
  have key : ∀ p ∈ x1_globe, ∃ xl xp yl yp : ℝ, HasFDerivAt (fun q : ℝ × ℝ =>
      ((combine_caps (healpix_sphere q.1 q.2).1 (healpix_sphere q.1 q.2).2 o.north_square o.south_square false).1 * o.radius,
        (combine_caps (healpix_sphere q.1 q.2).1 (healpix_sphere q.1 q.2).2 o.north_square o.south_square false).2 * o.radius))
      ((xl • ContinuousLinearMap.fst ℝ ℝ ℝ + xp • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (yl • ContinuousLinearMap.fst ℝ ℝ ℝ + yp • ContinuousLinearMap.snd ℝ ℝ ℝ)) p ∧
      xl * yp - xp * yl = o.radius ^ 2 * (3 * π / 8) * cos p.2 := by
    intro p hp
    obtain ⟨xl, xp, yl, yp, d, j⟩ := x1_local_area hp
    have co := d.continuousAt
    have fin : ∀ a b t u : ℝ, a ^ 2 + b ^ 2 = 1 → (∀ᶠ q : ℝ × ℝ in 𝓝 p,
        combine_caps (healpix_sphere q.1 q.2).1 (healpix_sphere q.1 q.2).2 o.north_square o.south_square false =
          (a * (healpix_sphere q.1 q.2).1 - b * (healpix_sphere q.1 q.2).2 + t, b * (healpix_sphere q.1 q.2).1 + a * (healpix_sphere q.1 q.2).2 + u)) →
        ∃ xl xp yl yp : ℝ, HasFDerivAt (fun q : ℝ × ℝ =>
          ((combine_caps (healpix_sphere q.1 q.2).1 (healpix_sphere q.1 q.2).2 o.north_square o.south_square false).1 * o.radius,
            (combine_caps (healpix_sphere q.1 q.2).1 (healpix_sphere q.1 q.2).2 o.north_square o.south_square false).2 * o.radius))
          ((xl • ContinuousLinearMap.fst ℝ ℝ ℝ + xp • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
            (yl • ContinuousLinearMap.fst ℝ ℝ ℝ + yp • ContinuousLinearMap.snd ℝ ℝ ℝ)) p ∧
          xl * yp - xp * yl = o.radius ^ 2 * (3 * π / 8) * cos p.2 := by
      intro a b t u hab ev
      obtain ⟨xl', xp', yl', yp', d', j'⟩ := x1_rigid a b t u o.radius hab d
      refine ⟨xl', xp', yl', yp', d'.congr_of_eventuallyEq ?_, by rw [j', j]; ring⟩
      filter_upwards [ev] with q hq
      rw [hq]
    rcases x1_place hp with h | ⟨s, k, hs, k0, k1, hl, h1, h2⟩
    · refine fin 1 0 0 0 (by norm_num) ?_
      have n : ∀ᶠ q : ℝ × ℝ in 𝓝 p, |(healpix_sphere q.1 q.2).2| < π / 4 :=
        (co.snd.abs).eventually (gt_mem_nhds (x1_image_band hp h))
      filter_upwards [n] with q hq
      rw [x1_assemble_band _ _ hq]
      exact Prod.ext (by ring) (by ring)
    · obtain ⟨t1, t2⟩ := x1_image_tri hp hs k0 k1 hl h1 h2
      obtain ⟨m, m1, m2, i, i1, i2, -⟩ := x1_assemble_tri hs k0 k1 n0 n1 s0 s1 ⟨t1, t2⟩
      obtain ⟨a, b, hab, tu⟩ := x1_turn_eq (i * (k - m))
      refine fin a b (-a * x1_tip k + b * (s * (π / 2)) + x1_tip m) (-b * x1_tip k - a * (s * (π / 2)) + s * (π / 2)) hab ?_
      have c1 : ContinuousAt (fun q : ℝ × ℝ => (healpix_sphere q.1 q.2).1) p := co.fst
      have c2 : ContinuousAt (fun q : ℝ × ℝ => (healpix_sphere q.1 q.2).2) p := co.snd
      have n : ∀ᶠ q : ℝ × ℝ in 𝓝 p, |(healpix_sphere q.1 q.2).1 - x1_tip k| < π / 2 - s * (healpix_sphere q.1 q.2).2 :=
        ((c1.sub continuousAt_const).abs).eventually_lt (continuousAt_const.sub (continuousAt_const.mul c2)) t1
      have n' : ∀ᶠ q : ℝ × ℝ in 𝓝 p, π / 4 < s * (healpix_sphere q.1 q.2).2 :=
        (continuousAt_const.mul c2).eventually (lt_mem_nhds t2)
      filter_upwards [n, n'] with q hq hq'
      obtain ⟨m', m1', m2', i', i1', i2', f⟩ := x1_assemble_tri hs k0 k1 n0 n1 s0 s1 (z := healpix_sphere q.1 q.2) ⟨hq, hq'⟩
      have hm : m' = m ∧ i' = i := by
        rcases hs with rfl | rfl
        · exact ⟨(m1' rfl).trans (m1 rfl).symm, (i1' rfl).trans (i1 rfl).symm⟩
        · exact ⟨(m2' rfl).trans (m2 rfl).symm, (i2' rfl).trans (i2 rfl).symm⟩
      rw [f, hm.1, hm.2, tu]
      exact Prod.ext (by simp only; ring) (by simp only; ring)
  choose! xl xp yl yp hF hJ using key
  refine x1_keeps _ xl xp yl yp (by positivity) (fun p _ => ?_) (fun p hp q hq e => ?_) hF fun p hp => ?_
  · unfold Healpix.forward Healpix.auth_forward
    simp only [hr, he, Bool.false_eq_true, ite_false, ite_true]
  · simp only [Prod.mk.injEq] at e
    have e1 := mul_right_cancel₀ h0.ne' e.1
    have e2 := mul_right_cancel₀ h0.ne' e.2
    have im : ∀ p ∈ x1_globe, |(healpix_sphere p.1 p.2).2| < π / 4 ∨
        ∃ (s : ℝ) (k : ℤ), (s = 1 ∨ s = -1) ∧ 0 ≤ k ∧ k ≤ 3 ∧ Tri s k (healpix_sphere p.1 p.2) := by
      intro p hp
      rcases x1_place hp with h | ⟨s, k, hs, k0, k1, hl, h1, h2⟩
      · exact .inl (x1_image_band hp h)
      · exact .inr ⟨s, k, hs, k0, k1, x1_image_tri hp hs k0 k1 hl h1 h2⟩
    exact x1_sphere_inj hp hq (x1_assemble_inj n0 n1 s0 s1 (im p hp) (im q hq) (Prod.ext e1 e2))
  · have := x1_cos hp.2.1
    rw [hJ p hp, abs_of_pos (by positivity)]

/-! ## On the ellipsoid -/

open X1HSeries in
private theorem x1_ellipsoid (o : Healpix ℝ) (he : o.ellipsoidal = true) (h0 : 0 ≤ o.n) (h1 : o.n ≤ 1 / 400) (e0 : 1e-7 ≤ o.e)
    (e1 : o.e ^ 2 = 4 * o.n / (1 + o.n) ^ 2) (hq : o.radius = √(1 / 2 * projmath.authalic_q 1 o.e (1 - o.e ^ 2)))
    (k : 0 < o.radius → Keeps (Healpix.forward { o with ellipsoidal := false }) x1_globe (o.radius ^ 2 * (3 * π / 8))) :
    Faithful (Healpix.forward o) {p | |p.2| < π / 2 ∧ (p.1, lat o.n p.2) ∈ x1_globe} o.e (3 * π / 8) (12100 * o.n ^ 7) := by
  have ee : o.e ^ 2 = es o.n := by rw [e1]; unfold es; ring
  obtain ⟨p0, -, -, p3⟩ := x1_pole_le h0 h1
  rw [(x1_pole h0 h1 e0 e1).1] at hq
  have q0 : 0 < 1 / 2 * ((1 - es o.n) * pole o.n) := by
    have : 0 < 1 - es o.n := by linarith
    positivity
  have k := k (by rw [hq]; exact sqrt_pos.mpr q0)
  rw [show o.radius ^ 2 * (3 * π / 8) = 3 * π / 8 * ((1 - es o.n) * pole o.n / 2) by rw [hq, sq_sqrt q0.le]; ring] at k
  refine x1_through h0 h1 (by positivity) ee k (fun p hp => hp) fun p hp => ?_
  unfold Healpix.forward Healpix.auth_forward
  simp only [he, ite_true, Bool.false_eq_true, ite_false]
  rw [x1_forward h0 h1]

/-- **`healpix` on the ellipsoid**, with the radius that `build` stores and a third flattening `n ≤ 1/400` (the Earth: 1/595): off the
seams, drawn at the authalic latitude, no two points share a place and every region has on the map `3π/8` times the area that
it has on the ellipsoid, to `12100 n⁷` in relative value: `5e-16` for the Earth. The cells are equal on the ellipsoid. -/
theorem x1_healpix_ellipsoid (o : Healpix ℝ) (hr : o.rhealpix = false) (he : o.ellipsoidal = true) (h0 : 0 ≤ o.n) (h1 : o.n ≤ 1 / 400)
    (e0 : 1e-7 ≤ o.e) (e1 : o.e ^ 2 = 4 * o.n / (1 + o.n) ^ 2) (hq : o.radius = √(1 / 2 * projmath.authalic_q 1 o.e (1 - o.e ^ 2))) :
    Faithful (Healpix.forward o) {p | |p.2| < π / 2 ∧ (p.1, X1HSeries.lat o.n p.2) ∈ x1_globe} o.e (3 * π / 8) (12100 * o.n ^ 7) :=
  x1_ellipsoid o he h0 h1 e0 e1 hq fun r => x1_healpix { o with ellipsoidal := false } hr rfl r

/-- **`rhealpix` on the ellipsoid**, for the sixteen places of the two polar squares: the same. -/
theorem x1_rhealpix_ellipsoid (o : Healpix ℝ) (hr : o.rhealpix = true) (he : o.ellipsoidal = true) (h0 : 0 ≤ o.n) (h1 : o.n ≤ 1 / 400)
    (e0 : 1e-7 ≤ o.e) (e1 : o.e ^ 2 = 4 * o.n / (1 + o.n) ^ 2) (hq : o.radius = √(1 / 2 * projmath.authalic_q 1 o.e (1 - o.e ^ 2)))
    (n0 : 0 ≤ o.north_square) (n1 : o.north_square ≤ 3) (s0 : 0 ≤ o.south_square) (s1 : o.south_square ≤ 3) :
    Faithful (Healpix.forward o) {p | |p.2| < π / 2 ∧ (p.1, X1HSeries.lat o.n p.2) ∈ x1_globe} o.e (3 * π / 8) (12100 * o.n ^ 7) :=
  x1_ellipsoid o he h0 h1 e0 e1 hq fun r => x1_rhealpix { o with ellipsoidal := false } hr rfl r n0 n1 s0 s1

private theorem x1_square_range {params : Gen.engine.Params} {key : String} {v : ℤ} (h : square (α := ℝ) params key = .ok v) : 0 ≤ v ∧ v ≤ 3 := by
  unfold square at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  repeat' split at h
  all_goals try (cases h; done)
  rename_i c
  cases h
  simpa using c

/-- **`healpix` and `rhealpix` as built**: every accepted definition, on a sphere or on an ellipsoid of third flattening
`0 < n ≤ 1/400`, is a map on which, off the seams, no two points share a place and every region has `3π/8` times its area. -/
theorem x1_built (name : String) (params : Gen.engine.Params) (frame : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (ok : build name params frame = .ok (some st)) :
    ∃ K : Gen.engine.Kernel ℝ, st = Gen.engine.classic_step frame K ∧
      (frame.earth.es = 0 → Keeps K.forward x1_globe (3 * π / 8)) ∧
      (0 < frame.earth.n → frame.earth.n ≤ 1 / 400 → 1e-7 ≤ frame.earth.e → frame.earth.es = frame.earth.e ^ 2 →
        frame.earth.e ^ 2 = 4 * frame.earth.n / (1 + frame.earth.n) ^ 2 →
        Faithful K.forward {p | |p.2| < π / 2 ∧ (p.1, X1HSeries.lat frame.earth.n p.2) ∈ x1_globe} frame.earth.e (3 * π / 8)
          (12100 * frame.earth.n ^ 7)) := by
  have fin : ∀ o : Healpix ℝ, (o.rhealpix = false ∨ (0 ≤ o.north_square ∧ o.north_square ≤ 3 ∧ 0 ≤ o.south_square ∧ o.south_square ≤ 3)) →
      o.ellipsoidal = decide (¬ frame.earth.es = 0) → o.n = frame.earth.n → o.e = frame.earth.e →
      o.radius = √(1 / 2 * if o.ellipsoidal = true then projmath.authalic_q 1 frame.earth.e (1 - frame.earth.es) else 2) →
      st = Gen.engine.classic_step frame (Healpix.toKernel o) → ∃ K : Gen.engine.Kernel ℝ, st = Gen.engine.classic_step frame K ∧
        (frame.earth.es = 0 → Keeps K.forward x1_globe (3 * π / 8)) ∧
        (0 < frame.earth.n → frame.earth.n ≤ 1 / 400 → 1e-7 ≤ frame.earth.e → frame.earth.es = frame.earth.e ^ 2 →
          frame.earth.e ^ 2 = 4 * frame.earth.n / (1 + frame.earth.n) ^ 2 →
          Faithful K.forward {p | |p.2| < π / 2 ∧ (p.1, X1HSeries.lat frame.earth.n p.2) ∈ x1_globe} frame.earth.e (3 * π / 8)
            (12100 * frame.earth.n ^ 7)) := by
    intro o sq el hn he hr hst
    refine ⟨_, hst, fun h => ?_, fun h0 h1 e0 h2 e1 => ?_⟩
    · have el : o.ellipsoidal = false := by rw [el]; simp [h]
      have r1 : o.radius = 1 := by rw [hr, el]; norm_num
      show Keeps (Healpix.forward o) _ _
      rw [show 3 * π / 8 = o.radius ^ 2 * (3 * π / 8) by rw [r1]; ring]
      rcases hb : o.rhealpix with _ | _
      · exact x1_healpix o hb el (by rw [r1]; exact one_pos)
      · rcases sq with sq | sq
        · rw [hb] at sq; cases sq
        · exact x1_rhealpix o hb el (by rw [r1]; exact one_pos) sq.1 sq.2.1 sq.2.2.1 sq.2.2.2
    · have en : frame.earth.es ≠ 0 := by
        have : 0 < frame.earth.e := lt_of_lt_of_le (by norm_num) e0
        rw [h2]; positivity
      have el : o.ellipsoidal = true := by rw [el]; simp [en]
      rw [el, h2] at hr
      simp only [ite_true] at hr
      show Faithful (Healpix.forward o) _ _ _ _
      rw [← hn, ← he] at *
      rcases hb : o.rhealpix with _ | _
      · exact x1_healpix_ellipsoid o hb el h0.le h1 e0 e1 hr
      · rcases sq with sq | sq
        · rw [hb] at sq; cases sq
        · exact x1_rhealpix_ellipsoid o hb el h0.le h1 e0 e1 hr sq.1 sq.2.1 sq.2.2.1 sq.2.2.2
  unfold build at ok
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, Gen.ellipsoid.Ellipsoid.es', Gen.ellipsoid.Ellipsoid.e',
    Gen.ellipsoid.Ellipsoid.one_es, Gen.ellipsoid.Ellipsoid.n'] at ok
  num_at ok
  split at ok
  · split at ok
    · cases ok
    · injection ok with ok; injection ok with ok
      exact fin _ (.inl rfl) rfl rfl rfl rfl ok.symm
  · split at ok
    · cases ok
    · rename_i a ha
      split at ok
      · cases ok
      · rename_i b hb
        injection ok with ok; injection ok with ok
        have ra := x1_square_range ha
        have rb := x1_square_range hb
        exact fin _ (.inr ⟨ra.1, ra.2, rb.1, rb.2⟩) rfl rfl rfl rfl ok.symm
  · cases ok

end ProjModel.Gen.projections.healpix
