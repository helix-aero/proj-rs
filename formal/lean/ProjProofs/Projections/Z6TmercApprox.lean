import ProjProofs.Core.MeridianArc
import ProjProofs.Projections.FlatTmercApprox
import ProjProofs.Projections.FullM
import ProjProofs.Projections.X2Tmerc
import ProjProofs.Projections.Z6Kernel

/-! # `tmerc +approx` and `utm +approx`, there and back off the central meridian -/

set_option linter.all false
set_option linter.deprecated false
set_option maxRecDepth 100000

namespace ProjModel.Z6TmercApprox

open Real LemmasB Gen.projmath Gen.tmerc_approx


/-- A monomial `q aⁱ bʲ nᵏ mˡ`. -/
abbrev Mono := ℤ × ℕ × ℕ × ℕ × ℕ

structure Tm where
  p : List Mono
  r : ℕ
  z : ℕ

def up (x y : ℕ) : ℕ := x / y + 1

def ins (q : ℤ) (i j k l : ℕ) : List Mono → List Mono
  | [] => [(q, i, j, k, l)]
  | (q', i', j', k', l') :: t =>
    bif Nat.beq i i' && (Nat.beq j j' && (Nat.beq k k' && Nat.beq l l')) then (q + q', i', j', k', l') :: t
    else (q', i', j', k', l') :: ins q i j k l t

def insR (q : ℤ) (i j k l : ℕ) (t : List Mono) : List Mono :=
  bif Nat.ble j k then ins q (i + j) 0 (k - j) (l + j) t else ins q (i + k) (j - k) 0 (l + k) t

def dropped (i j k l : ℕ) : Bool := Nat.ble 2 (i + j) && Nat.ble 7 (i + j + k + l)

def keep1 (q : ℤ) (i j k l : ℕ) : List Mono → List Mono → List Mono
  | [], acc => acc
  | (q', i', j', k', l') :: t, acc =>
    bif dropped (i + i') (j + j') (k + k') (l + l') then keep1 q i j k l t acc
    else keep1 q i j k l t (insR (q * q') (i + i') (j + j') (k + k') (l + l') acc)

def lost1 (q : ℤ) (i j k l : ℕ) : List Mono → ℕ → ℕ
  | [], acc => acc
  | (q', i', j', k', l') :: t, acc =>
    bif dropped (i + i') (j + j') (k + k') (l + l') then
      lost1 q i j k l t (acc + up (q.natAbs * q'.natAbs) (100800 ^ (i + i' + (j + j') + (k + k') + (l + l') - 4)))
    else lost1 q i j k l t acc

def keep : List Mono → List Mono → List Mono → List Mono
  | [], _, acc => acc
  | (q, i, j, k, l) :: s, t, acc => keep s t (keep1 q i j k l t acc)

def lost : List Mono → List Mono → ℕ → ℕ
  | [], _, acc => acc
  | (q, i, j, k, l) :: s, t, acc => lost s t (lost1 q i j k l t acc)

def size (x : ℕ) : List Mono → ℕ
  | [] => 0
  | (q, i, j, k, l) :: t => up (x * q.natAbs) (100800 ^ (i + j + k + l)) + size x t

def addP : List Mono → List Mono → List Mono
  | [], acc => acc
  | (q, i, j, k, l) :: t, acc => addP t (ins q i j k l acc)

def negP : List Mono → List Mono
  | [] => []
  | (q, i, j, k, l) :: t => (-q, i, j, k, l) :: negP t

def Tm.add (s t : Tm) : Tm := ⟨addP s.p t.p, s.r + t.r, s.z + t.z⟩
def Tm.neg (s : Tm) : Tm := ⟨negP s.p, s.r, s.z⟩
def Tm.mul (s t : Tm) : Tm := ⟨keep s.p t.p [], lost s.p t.p 0 + size t.r s.p + size s.r t.p + up (s.r * t.r) (100800 ^ 4),
  size t.z s.p + size s.z t.p + up (s.z * t.r + s.r * t.z) (100800 ^ 4) + up (s.z * t.z) (10 ^ 12)⟩
def Tm.num (q : ℤ) : Tm := ⟨[(q, 0, 0, 0, 0)], 0, 0⟩

def zeros : List Mono → Bool
  | [] => true
  | (q, _, _, _, _) :: t => decide (q = 0) && zeros t

def Tm.le (s t : Tm) : Bool := zeros (addP s.p (negP t.p)) && (Nat.ble s.r t.r && Nat.ble s.z t.z)

/-- Every term has two factors of `a`, `b` and four in all, and they weigh at most `r`. -/
def rests : List Mono → ℕ → Bool
  | [], _ => true
  | (q, i, j, k, l) :: t, r =>
    (decide (q = 0) || (Nat.ble 2 (i + j) && Nat.ble 4 (i + j + k + l))) && rests t r

def weight : List Mono → ℕ
  | [] => 0
  | (q, i, j, k, l) :: t => up q.natAbs (100800 ^ (i + j + k + l - 4)) + weight t

def Tm.only (s : Tm) (r z : ℕ) : Bool := rests s.p 0 && (Nat.ble (s.r + weight s.p) r && Nat.ble s.z z)

variable {a b n m G Z : ℝ}

structure Ctx (a b n m G Z : ℝ) : Prop where
  a0 : 0 ≤ a
  b0 : 0 ≤ b
  n0 : 0 ≤ n
  m0 : 0 ≤ m
  rel : a * m = b * n
  a1 : a ≤ 1 / 100800
  b1 : b ≤ 1 / 100800
  n1 : n ≤ 1 / 100800
  m1 : m ≤ 1 / 100800
  drop : ∀ i j k l : ℕ, 2 ≤ i + j → 4 ≤ i + j + k + l → a ^ i * b ^ j * n ^ k * m ^ l ≤ G / 100800 ^ (i + j + k + l - 4)
  G0 : 0 ≤ G
  G1 : G ≤ 1 / 100800 ^ 4
  Z0 : 0 ≤ Z
  Z1 : Z ≤ 1 / 10 ^ 12

noncomputable def ev (a b n m : ℝ) : List Mono → ℝ
  | [] => 0
  | (q, i, j, k, l) :: t => q * (a ^ i * b ^ j * n ^ k * m ^ l) + ev a b n m t

/-- `x` is the polynomial of `t`, to `t.r G + t.z Z`. -/
def z6_ap (a b n m G Z x : ℝ) (t : Tm) : Prop := |x - ev a b n m t.p| ≤ t.r * G + t.z * Z

theorem z6_up_le (x y : ℕ) (hy : 0 < y) : (x : ℝ) / y ≤ (up x y : ℕ) := by
  have h : (0 : ℝ) < y := by exact_mod_cast hy
  rw [div_le_iff₀ h]
  have := Nat.lt_div_mul_add (a := x) hy
  unfold up
  have h2 : x ≤ (x / y + 1) * y := by nlinarith
  exact_mod_cast h2

theorem z6_ev_ins (q : ℤ) (i j k l : ℕ) (t : List Mono) :
    ev a b n m (ins q i j k l t) = q * (a ^ i * b ^ j * n ^ k * m ^ l) + ev a b n m t := by
  induction t with
  | nil => simp [ins, ev]
  | cons x t ih =>
    obtain ⟨q', i', j', k', l'⟩ := x
    unfold ins
    cases h : Nat.beq i i' && (Nat.beq j j' && (Nat.beq k k' && Nat.beq l l')) with
    | true =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      obtain rfl := Nat.eq_of_beq_eq_true h1
      obtain rfl := Nat.eq_of_beq_eq_true h2
      obtain rfl := Nat.eq_of_beq_eq_true h3
      obtain rfl := Nat.eq_of_beq_eq_true h4
      simp only [Bool.cond_true, ev]; push_cast; ring
    | false => simp only [Bool.cond_false, ev, ih]; ring

theorem z6_ev_insR (c : Ctx a b n m G Z) (q : ℤ) (i j k l : ℕ) (t : List Mono) :
    ev a b n m (insR q i j k l t) = q * (a ^ i * b ^ j * n ^ k * m ^ l) + ev a b n m t := by
  unfold insR
  cases h : Nat.ble j k with
  | true =>
    have h' := Nat.le_of_ble_eq_true h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h'
    rw [Bool.cond_true, z6_ev_ins, Nat.add_sub_cancel_left]
    have : (a * m) ^ j = (b * n) ^ j := by rw [c.rel]
    rw [mul_pow, mul_pow] at this
    congr 2
    rw [pow_add, pow_add, pow_add, pow_zero]
    linear_combination a ^ i * n ^ d * m ^ l * this
  | false =>
    have h' : k ≤ j := by
      by_contra hh
      rw [Nat.ble_eq_true_of_le (by omega)] at h; cases h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h'
    rw [Bool.cond_false, z6_ev_ins, Nat.add_sub_cancel_left]
    have : (a * m) ^ k = (b * n) ^ k := by rw [c.rel]
    rw [mul_pow, mul_pow] at this
    congr 2
    rw [pow_add, pow_add, pow_add, pow_zero]
    linear_combination a ^ i * b ^ d * m ^ l * this

theorem z6_ev_addP (s t : List Mono) : ev a b n m (addP s t) = ev a b n m s + ev a b n m t := by
  induction s generalizing t with
  | nil => simp [addP, ev]
  | cons x s ih => obtain ⟨q, i, j, k, l⟩ := x; simp only [addP, ih, z6_ev_ins, ev]; ring

theorem z6_ev_negP (s : List Mono) : ev a b n m (negP s) = -ev a b n m s := by
  induction s with
  | nil => simp [negP, ev]
  | cons x s ih => obtain ⟨q, i, j, k, l⟩ := x; simp only [negP, ih, ev]; push_cast; ring

theorem z6_ev_zeros (s : List Mono) (h : zeros s = true) : ev a b n m s = 0 := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    obtain ⟨q, i, j, k, l⟩ := x
    simp only [zeros, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [ev, h.1, ih h.2]

theorem z6_mono_drop (c : Ctx a b n m G Z) (q : ℤ) (x i j k l : ℕ) (hx : (x : ℝ) = |(q : ℝ)|) (h2 : 2 ≤ i + j) (h4 : 4 ≤ i + j + k + l) :
    |(q : ℝ) * (a ^ i * b ^ j * n ^ k * m ^ l)| ≤ (up x (100800 ^ (i + j + k + l - 4)) : ℕ) * G := by
  have p : 0 ≤ a ^ i * b ^ j * n ^ k * m ^ l := by
    have := c.a0; have := c.b0; have := c.n0; have := c.m0; positivity
  rw [abs_mul, abs_of_nonneg p, ← hx]
  calc (x : ℝ) * (a ^ i * b ^ j * n ^ k * m ^ l) ≤ x * (G / 100800 ^ (i + j + k + l - 4)) := by
        gcongr; exact c.drop i j k l h2 h4
    _ = x / ((100800 ^ (i + j + k + l - 4) : ℕ) : ℝ) * G := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (z6_up_le _ _ (by positivity)) c.G0

theorem z6_ev_mul1 (c : Ctx a b n m G Z) (q : ℤ) (i j k l : ℕ) (t acc : List Mono) (w : ℕ) (x : ℝ)
    (h : |x - ev a b n m acc| ≤ w * G) :
    |x + q * (a ^ i * b ^ j * n ^ k * m ^ l) * ev a b n m t - ev a b n m (keep1 q i j k l t acc)| ≤ (lost1 q i j k l t w : ℕ) * G := by
  induction t generalizing acc w x with
  | nil => simpa [keep1, lost1, ev] using h
  | cons y t ih =>
    obtain ⟨q', i', j', k', l'⟩ := y
    unfold keep1 lost1
    have e : x + q * (a ^ i * b ^ j * n ^ k * m ^ l) * ev a b n m ((q', i', j', k', l') :: t) =
        (x + ((q * q' : ℤ) : ℝ) * (a ^ (i + i') * b ^ (j + j') * n ^ (k + k') * m ^ (l + l'))) +
          q * (a ^ i * b ^ j * n ^ k * m ^ l) * ev a b n m t := by
      simp only [ev]; push_cast; ring
    rw [e]
    cases hd : dropped (i + i') (j + j') (k + k') (l + l') with
    | true =>
      simp only [Bool.cond_true]
      simp only [dropped, Bool.and_eq_true] at hd
      have h2 := Nat.le_of_ble_eq_true hd.1
      have h7 := Nat.le_of_ble_eq_true hd.2
      refine ih _ _ _ ?_
      have hh := z6_mono_drop c (q * q') (q.natAbs * q'.natAbs) (i + i') (j + j') (k + k') (l + l')
        (by rw [← Int.natAbs_mul, Nat.cast_natAbs]; push_cast; rfl) h2 (by omega)
      have := abs_add_le (x - ev a b n m acc) (((q * q' : ℤ) : ℝ) * (a ^ (i + i') * b ^ (j + j') * n ^ (k + k') * m ^ (l + l')))
      rw [Nat.cast_add, add_mul]
      rw [add_sub_right_comm]
      linarith
    | false =>
      simp only [Bool.cond_false]
      refine ih _ _ _ ?_
      rw [z6_ev_insR c, add_comm x, add_sub_add_left_eq_sub]
      exact h

theorem z6_ev_mul (c : Ctx a b n m G Z) (s t acc : List Mono) (w : ℕ) (x : ℝ) (h : |x - ev a b n m acc| ≤ w * G) :
    |x + ev a b n m s * ev a b n m t - ev a b n m (keep s t acc)| ≤ (lost s t w : ℕ) * G := by
  induction s generalizing acc w x with
  | nil => simpa [keep, lost, ev] using h
  | cons y s ih =>
    obtain ⟨q, i, j, k, l⟩ := y
    unfold keep lost
    have := ih _ _ _ (z6_ev_mul1 c q i j k l t acc w x h)
    rw [show x + ev a b n m ((q, i, j, k, l) :: s) * ev a b n m t =
      x + q * (a ^ i * b ^ j * n ^ k * m ^ l) * ev a b n m t + ev a b n m s * ev a b n m t by simp only [ev]; ring]
    exact this

theorem z6_ev_size (c : Ctx a b n m G Z) (x : ℕ) (s : List Mono) : |ev a b n m s| * x ≤ (size x s : ℕ) := by
  induction s with
  | nil => simp [ev, size]
  | cons y s ih =>
    obtain ⟨q, i, j, k, l⟩ := y
    simp only [ev, size]
    push_cast
    have p : 0 ≤ a ^ i * b ^ j * n ^ k * m ^ l := by
      have := c.a0; have := c.b0; have := c.n0; have := c.m0; positivity
    have e : a ^ i * b ^ j * n ^ k * m ^ l ≤ 1 / 100800 ^ (i + j + k + l) := by
      have := c.a0; have := c.b0; have := c.n0; have := c.m0
      calc a ^ i * b ^ j * n ^ k * m ^ l ≤ (1 / 100800) ^ i * (1 / 100800) ^ j * (1 / 100800) ^ k * (1 / 100800) ^ l := by
            gcongr
            exacts [c.a1, c.b1, c.n1, c.m1]
        _ = _ := by rw [← pow_add, ← pow_add, ← pow_add, one_div_pow]
    have h1 := z6_up_le (x * q.natAbs) (100800 ^ (i + j + k + l)) (by positivity)
    push_cast at h1
    have hq : ((q.natAbs : ℕ) : ℝ) = |(q : ℝ)| := by rw [Nat.cast_natAbs]; push_cast; rfl
    calc |(q : ℝ) * (a ^ i * b ^ j * n ^ k * m ^ l) + ev a b n m s| * x
        ≤ (|(q : ℝ)| * (1 / 100800 ^ (i + j + k + l)) + |ev a b n m s|) * x := by
          gcongr
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_nonneg p]
          gcongr
      _ = x * |(q : ℝ)| / 100800 ^ (i + j + k + l) + |ev a b n m s| * x := by ring
      _ ≤ _ := by
          rw [hq] at h1
          linarith

theorem z6_ap.add {x y : ℝ} {s t : Tm} (h : z6_ap a b n m G Z x s) (k : z6_ap a b n m G Z y t) : z6_ap a b n m G Z (x + y) (s.add t) := by
  unfold z6_ap Tm.add at *
  simp only [z6_ev_addP]
  push_cast
  rw [abs_le] at *
  constructor <;> linarith [h.1, h.2, k.1, k.2]

theorem z6_ap.neg {x : ℝ} {s : Tm} (h : z6_ap a b n m G Z x s) : z6_ap a b n m G Z (-x) s.neg := by
  unfold z6_ap Tm.neg at *
  simp only [z6_ev_negP]
  rw [abs_le] at *
  constructor <;> linarith [h.1, h.2]

theorem z6_ap.sub {x y : ℝ} {s t : Tm} (h : z6_ap a b n m G Z x s) (k : z6_ap a b n m G Z y t) :
    z6_ap a b n m G Z (x - y) (s.add t.neg) := by
  rw [sub_eq_add_neg]; exact h.add k.neg

theorem z6_ap.mul (c : Ctx a b n m G Z) {x y : ℝ} {s t : Tm} (h : z6_ap a b n m G Z x s) (k : z6_ap a b n m G Z y t) :
    z6_ap a b n m G Z (x * y) (s.mul t) := by
  unfold z6_ap Tm.mul at *
  simp only
  have e := z6_ev_mul c s.p t.p [] 0 0 (by simp [ev])
  rw [zero_add] at e
  set P := ev a b n m s.p
  set Q := ev a b n m t.p
  have g := c.G0; have z := c.Z0
  have sr := mul_le_mul_of_nonneg_right (z6_ev_size c t.r s.p) g
  have sz := mul_le_mul_of_nonneg_right (z6_ev_size c t.z s.p) z
  have tr := mul_le_mul_of_nonneg_right (z6_ev_size c s.r t.p) g
  have tz := mul_le_mul_of_nonneg_right (z6_ev_size c s.z t.p) z
  have u1 := mul_le_mul_of_nonneg_right (z6_up_le (s.r * t.r) (100800 ^ 4) (by positivity)) g
  have u2 := mul_le_mul_of_nonneg_right (z6_up_le (s.z * t.r + s.r * t.z) (100800 ^ 4) (by positivity)) z
  have u3 := mul_le_mul_of_nonneg_right (z6_up_le (s.z * t.z) (10 ^ 12) (by positivity)) z
  push_cast at u1 u2 u3 ⊢
  have e1 : x * y - ev a b n m (keep s.p t.p []) = (x - P) * (y - Q) + P * (y - Q) + Q * (x - P) + (P * Q - ev a b n m (keep s.p t.p [])) := by ring
  rw [e1]
  have hx0 : 0 ≤ s.r * G + s.z * Z := by positivity
  have b1 : |(x - P) * (y - Q)| ≤ (s.r * G + s.z * Z) * (t.r * G + t.z * Z) := by
    rw [abs_mul]; exact mul_le_mul h k (abs_nonneg _) hx0
  have b2 : |P * (y - Q)| ≤ |P| * (t.r * G + t.z * Z) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left k (abs_nonneg _)
  have b3 : |Q * (x - P)| ≤ |Q| * (s.r * G + s.z * Z) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  have t3 := abs_add_le ((x - P) * (y - Q) + P * (y - Q) + Q * (x - P)) (P * Q - ev a b n m (keep s.p t.p []))
  have t2 := abs_add_le ((x - P) * (y - Q) + P * (y - Q)) (Q * (x - P))
  have t1 := abs_add_le ((x - P) * (y - Q)) (P * (y - Q))
  have g1 : (s.r * t.r : ℝ) * G * G ≤ (s.r * t.r : ℝ) * G * (1 / 100800 ^ 4) := mul_le_mul_of_nonneg_left c.G1 (by positivity)
  have g2 : ((s.z * t.r + s.r * t.z : ℝ)) * Z * G ≤ (s.z * t.r + s.r * t.z : ℝ) * Z * (1 / 100800 ^ 4) :=
    mul_le_mul_of_nonneg_left c.G1 (by positivity)
  have g3 : (s.z * t.z : ℝ) * Z * Z ≤ (s.z * t.z : ℝ) * Z * (1 / 10 ^ 12) := mul_le_mul_of_nonneg_left c.Z1 (by positivity)
  have b1' : (s.r * G + s.z * Z) * (t.r * G + t.z * Z) =
      (s.r * t.r : ℝ) * G * G + (s.z * t.r + s.r * t.z : ℝ) * Z * G + (s.z * t.z : ℝ) * Z * Z := by ring
  have c1 : (s.r * t.r : ℝ) / 103238605209600000000 * G = (s.r * t.r : ℝ) * G * (1 / 100800 ^ 4) := by ring
  have c2 : (s.z * t.r + s.r * t.z : ℝ) / 103238605209600000000 * Z = (s.z * t.r + s.r * t.z : ℝ) * Z * (1 / 100800 ^ 4) := by ring
  have c3 : (s.z * t.z : ℝ) / 1000000000000 * Z = (s.z * t.z : ℝ) * Z * (1 / 10 ^ 12) := by ring
  rw [c1] at u1; rw [c2] at u2; rw [c3] at u3
  rw [b1'] at b1
  nlinarith

theorem z6_ap.num (q : ℤ) : z6_ap a b n m G Z q (Tm.num q) := by unfold z6_ap Tm.num; simp [ev]

theorem z6_ap.le (c : Ctx a b n m G Z) {x : ℝ} {s : Tm} (h : z6_ap a b n m G Z x s) (t : Tm) (k : Tm.le s t = true) : z6_ap a b n m G Z x t := by
  unfold Tm.le at k
  simp only [Bool.and_eq_true] at k
  have e := z6_ev_zeros (a := a) (b := b) (n := n) (m := m) _ k.1
  rw [z6_ev_addP, z6_ev_negP] at e
  have r : (s.r : ℝ) ≤ t.r := by exact_mod_cast Nat.le_of_ble_eq_true k.2.1
  have z : (s.z : ℝ) ≤ t.z := by exact_mod_cast Nat.le_of_ble_eq_true k.2.2
  unfold z6_ap at *
  rw [show ev a b n m t.p = ev a b n m s.p by linarith]
  have := mul_le_mul_of_nonneg_right r c.G0
  have := mul_le_mul_of_nonneg_right z c.Z0
  linarith

theorem z6_ev_rests (c : Ctx a b n m G Z) (s : List Mono) (h : rests s 0 = true) : |ev a b n m s| ≤ (weight s : ℕ) * G := by
  induction s with
  | nil => simp [ev, weight]
  | cons y s ih =>
    obtain ⟨q, i, j, k, l⟩ := y
    simp only [rests, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    simp only [ev, weight]
    push_cast
    refine (abs_add_le _ _).trans ?_
    rw [add_mul]
    refine add_le_add ?_ (ih h.2)
    rcases h.1 with rfl | h1
    · simp only [Int.cast_zero, zero_mul, abs_zero]; exact mul_nonneg (by positivity) c.G0
    · exact z6_mono_drop c q q.natAbs i j k l (by rw [Nat.cast_natAbs]; push_cast; rfl) (Nat.le_of_ble_eq_true h1.1) (Nat.le_of_ble_eq_true h1.2)

theorem z6_ap.small (c : Ctx a b n m G Z) {x : ℝ} {s : Tm} (h : z6_ap a b n m G Z x s) (r z : ℕ) (k : s.only r z = true) :
    |x| ≤ r * G + z * Z := by
  unfold Tm.only at k
  simp only [Bool.and_eq_true] at k
  have e := z6_ev_rests c _ k.1
  have hr : ((s.r + weight s.p : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.le_of_ble_eq_true k.2.1
  have hz : (s.z : ℝ) ≤ z := by exact_mod_cast Nat.le_of_ble_eq_true k.2.2
  have h1 := mul_le_mul_of_nonneg_right hr c.G0
  have h2 := mul_le_mul_of_nonneg_right hz c.Z0
  unfold z6_ap at h
  push_cast at h1
  have := abs_add_le (x - ev a b n m s.p) (ev a b n m s.p)
  rw [sub_add_cancel] at this
  linarith

theorem z6_ap.one : z6_ap a b n m G Z 1 (Tm.num 1) := by simpa using z6_ap.num (a := a) (b := b) (n := n) (m := m) (G := G) (Z := Z) 1

theorem z6_ap.nat (q : ℕ) [q.AtLeastTwo] : z6_ap a b n m G Z (OfNat.ofNat q : ℝ) (Tm.num (OfNat.ofNat q : ℤ)) := by
  have := z6_ap.num (a := a) (b := b) (n := n) (m := m) (G := G) (Z := Z) (OfNat.ofNat q : ℤ)
  rwa [Int.cast_ofNat] at this

theorem z6_ap.bound (c : Ctx a b n m G Z) {x : ℝ} {s : Tm} (h : z6_ap a b n m G Z x s) (K : ℕ)
    (k : (Nat.ble (size (10 ^ 6) s.p) K && (Nat.ble s.r (10 ^ 17) && Nat.ble s.z (10 ^ 9))) = true) : |x| ≤ K / 10 ^ 6 + 1 / 500 := by
  simp only [Bool.and_eq_true] at k
  have k1 : ((size (10 ^ 6) s.p : ℕ) : ℝ) ≤ K := by exact_mod_cast Nat.le_of_ble_eq_true k.1
  have k2 : (s.r : ℝ) ≤ 10 ^ 17 := by exact_mod_cast Nat.le_of_ble_eq_true k.2.1
  have k3 : (s.z : ℝ) ≤ 10 ^ 9 := by exact_mod_cast Nat.le_of_ble_eq_true k.2.2
  have e := z6_ev_size c (10 ^ 6) s.p
  push_cast at e
  have g1 : (s.r : ℝ) * G ≤ 10 ^ 17 * (1 / 100800 ^ 4) := mul_le_mul k2 c.G1 c.G0 (by positivity)
  have g2 : (s.z : ℝ) * Z ≤ 10 ^ 9 * (1 / 10 ^ 12) := mul_le_mul k3 c.Z1 c.Z0 (by positivity)
  unfold z6_ap at h
  have := abs_add_le (x - ev a b n m s.p) (ev a b n m s.p)
  rw [sub_add_cancel] at this
  rw [show (10 : ℕ) ^ 6 = 1000000 by norm_num] at k1
  norm_num at g1 g2 ⊢
  linarith

theorem z6_ap.exact (t : Tm) : z6_ap a b n m G Z (ev a b n m t.p) ⟨t.p, 0, 0⟩ := by unfold z6_ap; simp

theorem z6_ap.near {x y : ℝ} {s : Tm} (h : z6_ap a b n m G Z x s) (r z : ℕ) (k : |y - x| ≤ r * G + z * Z) :
    z6_ap a b n m G Z y ⟨s.p, s.r + r, s.z + z⟩ := by
  unfold z6_ap at *
  push_cast
  rw [abs_le] at *
  constructor <;> linarith [h.1, h.2, k.1, k.2]

theorem z6_ap.inv (c : Ctx a b n m G Z) {x : ℝ} {s : Tm} (h : z6_ap a b n m G Z x s) (t : Tm) (r z : ℕ)
    (k1 : ((Tm.num 1).add (s.mul ⟨t.p, 0, 0⟩).neg).only r z = true)
    (k2 : (Nat.ble (size (10 ^ 6) t.p) 1080000 && ((Nat.ble r (10 ^ 17) && Nat.ble z (10 ^ 9)) &&
      (Nat.ble (11 * r) (10 * t.r) && Nat.ble (11 * z) (10 * t.z)))) = true) : x ≠ 0 ∧ |1 / x| ≤ 11 / 10 ∧ z6_ap a b n m G Z (1 / x) t := by
  simp only [Bool.and_eq_true] at k2
  have hP := (z6_ap.exact (G := G) (Z := Z) (a := a) (b := b) (n := n) (m := m) t).bound c 1080000
    (by show (Nat.ble (size (10 ^ 6) t.p) 1080000 && (Nat.ble 0 (10 ^ 17) && Nat.ble 0 (10 ^ 9))) = true; rw [k2.1]; rfl)
  have h1 := (z6_ap.one.sub (h.mul c (z6_ap.exact t))).small c r z k1
  set P := ev a b n m t.p
  have r1 : (r : ℝ) ≤ 10 ^ 17 := by exact_mod_cast Nat.le_of_ble_eq_true k2.2.1.1
  have z1 : (z : ℝ) ≤ 10 ^ 9 := by exact_mod_cast Nat.le_of_ble_eq_true k2.2.1.2
  have r2 : 11 * (r : ℝ) ≤ 10 * t.r := by exact_mod_cast Nat.le_of_ble_eq_true k2.2.2.1
  have z2 : 11 * (z : ℝ) ≤ 10 * t.z := by exact_mod_cast Nat.le_of_ble_eq_true k2.2.2.2
  have g1 : (r : ℝ) * G ≤ 10 ^ 17 * (1 / 100800 ^ 4) := mul_le_mul r1 c.G1 c.G0 (by positivity)
  have g2 : (z : ℝ) * Z ≤ 10 ^ 9 * (1 / 10 ^ 12) := mul_le_mul z1 c.Z1 c.Z0 (by positivity)
  have small : |1 - x * P| ≤ 1 / 500 := by norm_num at g1 g2; linarith
  have x0 : x ≠ 0 := by
    rintro rfl
    rw [zero_mul, sub_zero, abs_one] at small; norm_num at small
  have e : 1 / x - P = 1 / x * (1 - x * P) := by field_simp
  have bx : |1 / x| ≤ 11 / 10 := by
    have t1 := abs_add_le (1 / x - P) P
    rw [sub_add_cancel, e, abs_mul] at t1
    have := mul_le_mul_of_nonneg_left small (abs_nonneg (1 / x))
    norm_num at hP
    linarith
  refine ⟨x0, bx, ?_⟩
  unfold z6_ap
  rw [show ev a b n m t.p = P from rfl, e, abs_mul]
  have g := mul_le_mul_of_nonneg_right r2 c.G0
  have g' := mul_le_mul_of_nonneg_right z2 c.Z0
  calc |1 / x| * |1 - x * P| ≤ 11 / 10 * (r * G + z * Z) := mul_le_mul bx h1 (abs_nonneg _) (by norm_num)
    _ ≤ _ := by linarith

def divs (d : ℕ) : List Mono → List Mono
  | [] => []
  | (q, i, j, k, l) :: t => (q / d, i, j, k, l) :: divs d t

def dvds (d : ℕ) : List Mono → Bool
  | [] => true
  | (q, _, _, _, _) :: t => decide ((q / d) * d = q) && dvds d t

def Tm.div (s : Tm) (d : ℕ) : Tm := ⟨divs d s.p, up s.r d, up s.z d + 1⟩

theorem z6_ev_divs (d : ℕ) (s : List Mono) (h : dvds d s = true) : ev a b n m (divs d s) * d = ev a b n m s := by
  induction s with
  | nil => simp [divs, ev]
  | cons x s ih =>
    obtain ⟨q, i, j, k, l⟩ := x
    simp only [dvds, Bool.and_eq_true, decide_eq_true_eq] at h
    have e : ((q / (d : ℤ) : ℤ) : ℝ) * d = q := by exact_mod_cast h.1
    simp only [ev, divs]
    rw [add_mul, ih h.2]
    linear_combination (a ^ i * b ^ j * n ^ k * m ^ l) * e

/-- A product by a decimal that is `1 / d` to `1e-20`. -/
theorem z6_ap.scale (c : Ctx a b n m G Z) (hZ : 1 / 10 ^ 21 ≤ Z) {x f : ℝ} {s : Tm} (h : z6_ap a b n m G Z x s) (d : ℕ) (hd : 0 < d)
    (hx : |x| ≤ 1 / 10) (hf : |f - 1 / d| ≤ 1 / 10 ^ 20) (k : dvds d s.p = true) : z6_ap a b n m G Z (f * x) (s.div d) := by
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  have e := z6_ev_divs (a := a) (b := b) (n := n) (m := m) d s.p k
  have u1 := mul_le_mul_of_nonneg_right (z6_up_le s.r d hd) c.G0
  have u2 := mul_le_mul_of_nonneg_right (z6_up_le s.z d hd) c.Z0
  unfold z6_ap Tm.div at *
  simp only
  push_cast
  have e1 : f * x - ev a b n m (divs d s.p) = (f - 1 / d) * x + (x - ev a b n m s.p) / d := by
    rw [← e]; field_simp; ring
  rw [e1]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_div, abs_of_pos d0]
  have b1 : |f - 1 / d| * |x| ≤ 1 / 10 ^ 20 * (1 / 10) := mul_le_mul hf hx (abs_nonneg _) (by positivity)
  have b2 : |x - ev a b n m s.p| / d ≤ (s.r * G + s.z * Z) / d := by gcongr
  have b3 : (s.r * G + s.z * Z) / d = s.r / d * G + s.z / d * Z := by ring
  have b4 : (1 : ℝ) / 10 ^ 20 * (1 / 10) = 1 / 10 ^ 21 := by norm_num
  linarith

def tX : Tm := ⟨[(1, 0, 0, 0, 0), (-840, 0, 1, 0, 0), (840, 1, 0, 0, 0), (211680, 0, 2, 0, 0), (4233600, 1, 0, 1, 0), (-3810240, 1, 1, 0, 0),
  (1058400, 2, 0, 0, 0), (-25401600, 0, 3, 0, 0), (4546886400, 1, 2, 0, 0), (-61878297600, 2, 0, 0, 1), (14936140800, 2, 0, 1, 0), (-12167366400, 2,
  1, 0, 0), (1549497600, 3, 0, 0, 0)], 26, 34⟩

def tYq : Tm := ⟨[(1, 0, 0, 0, 0), (-420, 0, 1, 0, 0), (2100, 1, 0, 0, 0), (70560, 0, 2, 0, 0), (19051200, 1, 0, 1, 0), (-4092480, 1, 1, 0, 0),
  (4304160, 2, 0, 0, 0), (-6350400, 0, 3, 0, 0), (42674688000, 1, 0, 2, 0), (3448267200, 1, 2, 0, 0), (-117355392000, 2, 0, 0, 1), (96018048000, 2,
  0, 1, 0), (-19756094400, 2, 1, 0, 0), (8795304000, 3, 0, 0, 0)], 45, 63⟩

def tT : Tm := ⟨[(1, 0, 0, 0, 0), (-420, 0, 1, 0, 0), (2100, 1, 0, 0, 0), (70560, 0, 2, 0, 0), (-19051200, 1, 0, 0, 1), (19051200, 1, 0, 1, 0),
  (-4092480, 1, 1, 0, 0), (4304160, 2, 0, 0, 0), (-6350400, 0, 3, 0, 0), (42674688000, 1, 0, 2, 0), (32006016000, 1, 1, 0, 1), (3448267200, 1, 2, 0,
  0), (-213373440000, 2, 0, 0, 1), (96018048000, 2, 0, 1, 0), (-19756094400, 2, 1, 0, 0), (8795304000, 3, 0, 0, 0), (-26212927104000, 1, 2, 0, 1),
  (403275801600000, 2, 0, 0, 2), (-806551603200000, 2, 0, 1, 1), (310522367232000, 2, 1, 0, 1), (-348833568384000, 3, 0, 0, 1), (13227446292480000,
  1, 3, 0, 1), (-1626008032051200000, 2, 0, 2, 1), (-2032510040064000000, 2, 1, 0, 2), (-495545305006080000, 2, 2, 0, 1), (9857673694310400000, 3,
  0, 0, 2), (-6605657630208000000, 3, 0, 1, 1), (1848616274534400000, 3, 1, 0, 1), (-1097878042275840000, 4, 0, 0, 1), (-4532497389342720000, 1, 4,
  0, 1), (3628030421514240000000, 2, 2, 0, 2), (433629242014187520000, 2, 3, 0, 1), (-3841443975720960000000, 3, 0, 0, 3), (33463245299613696000000,
  3, 0, 1, 2), (-16987718914854912000000, 3, 0, 2, 1), (-32379104444243558400000, 3, 1, 0, 2), (-3321487257271787520000, 3, 2, 0, 1),
  (54283871648021299200000, 4, 0, 0, 2), (-21366965047176806400000, 4, 0, 1, 1), (5867206082451947520000, 4, 1, 0, 1), (-2495034799814430720000, 5,
  0, 0, 1)], 37290000000000, 445700⟩

def tU : Tm := ⟨[(1, 0, 0, 0, 0), (10080, 0, 0, 1, 0), (-840, 0, 1, 0, 0), (4200, 1, 0, 0, 0), (25401600, 0, 0, 2, 0), (317520, 0, 2, 0, 0),
  (-46569600, 1, 0, 0, 1), (80438400, 1, 0, 1, 0), (-9948960, 1, 1, 0, 0), (13018320, 2, 0, 0, 0), (-71971200, 0, 3, 0, 0), (-405409536000, 1, 0, 1,
  1), (576108288000, 1, 0, 2, 0), (83215641600, 1, 1, 0, 1), (10630569600, 1, 2, 0, 0), (-623050444800, 2, 0, 0, 1), (403275801600, 2, 0, 1, 0),
  (-60316099200, 2, 1, 0, 0), (35668080000, 3, 0, 0, 0), (10313049600, 0, 4, 0, 0), (-967861923840000, 1, 0, 2, 1), (1828183633920000, 1, 0, 3, 0),
  (-82724882688000, 1, 2, 0, 1), (-3500746905600, 1, 3, 0, 0), (1984116943872000, 2, 0, 0, 2), (-7897036363776000, 2, 0, 1, 1), (3615143519232000,
  2, 0, 2, 0), (1200481648128000, 2, 1, 0, 1), (48433637145600, 2, 2, 0, 0), (-2602409160960000, 3, 0, 0, 1), (926808873984000, 3, 0, 1, 0),
  (-125593029273600, 3, 1, 0, 0), (55466070105600, 4, 0, 0, 0), (-896168448000, 0, 5, 0, 0), (2168010709401600000, 1, 0, 4, 0), (53336361351168000,
  1, 3, 0, 1), (538597237248000, 1, 4, 0, 0), (13821068272435200000, 2, 0, 1, 2), (-42095541274214400000, 2, 0, 2, 1), (14001735831552000000, 2, 0,
  3, 0), (-6451660044103680000, 2, 1, 0, 2), (-1821019663346688000, 2, 2, 0, 1), (-31066575418368000, 2, 3, 0, 0), (42732932121169920000, 3, 0, 0,
  2), (-50372588906680320000, 3, 0, 1, 1), (10650029989294080000, 3, 0, 2, 0), (8702320784790528000, 3, 1, 0, 1), (192627823223808000, 3, 2, 0, 0),
  (-8637402342417408000, 4, 0, 0, 1), (1720774260753408000, 4, 0, 1, 0), (-242055993973248000, 4, 1, 0, 0), (75712791329280000, 5, 0, 0, 0),
  (40327580160000, 0, 6, 0, 0), (-24290753323253760000, 1, 4, 0, 1), (-43795752053760000, 1, 5, 0, 0), (29707166745575424000000, 2, 0, 2, 2),
  (-109495380878327808000000, 2, 0, 3, 1), (31983577990447104000000, 2, 0, 4, 0), (11580284670221352960000, 2, 2, 0, 2), (1826314154843996160000, 2,
  3, 0, 1), (12141464886351360000, 2, 4, 0, 0), (-81814220140688179200000, 3, 0, 0, 3), (461830725322083532800000, 3, 0, 1, 2),
  (-430074788456123596800000, 3, 0, 2, 1), (63185588120154931200000, 3, 0, 3, 0), (-129568350666842357760000, 3, 1, 0, 2),
  (-16144127881070837760000, 3, 2, 0, 1), (-136360292036290560000, 3, 3, 0, 0), (326712249172417167360000, 4, 0, 0, 2), (-210867939265386332160000,
  4, 0, 1, 1), (23088763019071733760000, 4, 0, 2, 0), (37546819938062991360000, 4, 1, 0, 1), (450960382536168960000, 4, 2, 0, 0),
  (-22591204561264066560000, 5, 0, 0, 1), (2452200779892326400000, 5, 0, 1, 0), (-347521712201395200000, 5, 1, 0, 0), (77357372452416000000, 6, 0,
  0, 0)], 101000000000000, 1014000⟩

def tS : Tm := ⟨[(1, 0, 0, 0, 0), (-1058400, 1, 1, 0, 0), (889056000, 1, 2, 0, 0), (-10668672000, 2, 0, 0, 1), (-4445280000, 2, 1, 0, 0),
  (-336063168000, 1, 3, 0, 0), (-26885053440000, 2, 0, 1, 1), (49289264640000, 2, 1, 0, 1), (10866042432000, 2, 2, 0, 0), (-85136002560000, 3, 0, 0,
  1), (-13778589888000, 3, 1, 0, 0), (76174318080000, 1, 4, 0, 0), (-88075435069440000, 2, 2, 0, 1), (-11815980986880000, 2, 3, 0, 0),
  (429085452902400000, 3, 0, 0, 2), (-609753012019200000, 3, 0, 1, 1), (666211624243200000, 3, 1, 0, 1), (66661490004480000, 3, 2, 0, 0),
  (-426827108413440000, 4, 0, 0, 1), (-37751095872000000, 4, 1, 0, 0), (-10915331696640000, 1, 5, 0, 0), (87556015836979200000, 2, 3, 0, 1),
  (4155730250434560000, 2, 4, 0, 0), (1024385060192256000000, 3, 0, 1, 2), (-1934949558140928000000, 3, 0, 2, 1), (-2099989373394124800000, 3, 1, 0,
  2), (-1307581459107840000000, 3, 2, 0, 1), (-60320381300121600000, 3, 3, 0, 0), (8409442540430131200000, 4, 0, 0, 2), (-3826267900755148800000, 4,
  0, 1, 1), (2836909763586662400000, 4, 1, 0, 1), (147605772189173760000, 4, 2, 0, 0), (-980934512224665600000, 5, 0, 0, 1), (-58705288599767040000,
  5, 1, 0, 0)], 258100000000, 261⟩

def tC : Tm := ⟨[(1, 0, 0, 0, 0), (-3175200, 1, 1, 0, 0), (2667168000, 1, 2, 0, 0), (-32006016000, 2, 0, 0, 1), (-13335840000, 2, 1, 0, 0),
  (-1008189504000, 1, 3, 0, 0), (-80655160320000, 2, 0, 1, 1), (147867793920000, 2, 1, 0, 1), (33270253632000, 2, 2, 0, 0), (-255408007680000, 3, 0,
  0, 1), (-41335769664000, 3, 1, 0, 0), (228522954240000, 1, 4, 0, 0), (-264226305208320000, 2, 2, 0, 1), (-36577115205120000, 2, 3, 0, 0),
  (1287256358707200000, 3, 0, 0, 2), (-1829259036057600000, 3, 0, 1, 1), (2012184939663360000, 3, 1, 0, 1), (205630331235840000, 3, 2, 0, 0),
  (-1280481325240320000, 4, 0, 0, 1), (-113253287616000000, 4, 1, 0, 0), (-32745995089920000, 1, 5, 0, 0), (262668047510937600000, 2, 3, 0, 1),
  (13368270202398720000, 2, 4, 0, 0), (3073155180576768000000, 3, 0, 1, 2), (-5804848674422784000000, 3, 0, 2, 1), (-6299968120182374400000, 3, 1,
  0, 2), (-3996727742781849600000, 3, 2, 0, 1), (-199077583390801920000, 3, 3, 0, 0), (25330766127309619200000, 4, 0, 0, 2),
  (-11478803702265446400000, 4, 0, 1, 1), (8675769106013184000000, 4, 1, 0, 1), (472173536579512320000, 4, 2, 0, 0), (-2942803536673996800000, 5, 0,
  0, 1), (-176115865799301120000, 5, 1, 0, 0)], 756400000000, 472⟩

def tR : Tm := ⟨[(1, 0, 0, 0, 0), (-420, 0, 1, 0, 0), (2100, 1, 0, 0, 0), (70560, 0, 2, 0, 0), (-19051200, 1, 0, 0, 1), (19051200, 1, 0, 1, 0),
  (-5150880, 1, 1, 0, 0), (4304160, 2, 0, 0, 0), (-6350400, 0, 3, 0, 0), (42674688000, 1, 0, 2, 0), (32006016000, 1, 1, 0, 1), (4781851200, 1, 2, 0,
  0), (-224042112000, 2, 0, 0, 1), (96018048000, 2, 0, 1, 0), (-26424014400, 2, 1, 0, 0), (8795304000, 3, 0, 0, 0), (-26212927104000, 1, 2, 0, 1),
  (-784147392000, 1, 3, 0, 0), (403275801600000, 2, 0, 0, 2), (-833436656640000, 2, 0, 1, 1), (384456264192000, 2, 1, 0, 1), (18931558464000, 2, 2,
  0, 0), (-476537572224000, 3, 0, 0, 1), (-27669200832000, 3, 1, 0, 0), (13227446292480000, 1, 3, 0, 1), (286773903360000, 1, 4, 0, 0),
  (-1626008032051200000, 2, 0, 2, 1), (-2032510040064000000, 2, 1, 0, 2), (-655887763722240000, 2, 2, 0, 1), (-24687200321280000, 2, 3, 0, 0),
  (10501301873664000000, 3, 0, 0, 2), (-7520287148236800000, 3, 0, 1, 1), (3025213753282560000, 3, 1, 0, 1), (138195895944960000, 3, 2, 0, 0),
  (-1935723847680000000, 4, 0, 0, 1), (-95128280755200000, 4, 1, 0, 0), (-4532497389342720000, 1, 4, 0, 1), (-72267023646720000, 1, 5, 0, 0),
  (3628030421514240000000, 2, 2, 0, 2), (624323850661969920000, 2, 3, 0, 1), (14514380030545920000, 2, 4, 0, 0), (-3841443975720960000000, 3, 0, 0,
  3), (34999822889902080000000, 3, 0, 1, 2), (-19890143252066304000000, 3, 0, 2, 1), (-36368515150881177600000, 3, 1, 0, 2),
  (-6212394037589483520000, 3, 2, 0, 1), (-192912302935941120000, 3, 3, 0, 0), (69689484747690393600000, 4, 0, 0, 2), (-29425460854022553600000, 4,
  0, 1, 1), (12926350577765560320000, 4, 1, 0, 1), (502249039311237120000, 4, 2, 0, 0), (-5521905210089963520000, 5, 0, 0, 1),
  (-236385434348421120000, 5, 1, 0, 0)], 37930000000000, 446600⟩

def tG : Tm := ⟨[(1, 0, 0, 0, 0), (5040, 0, 0, 1, 0), (-420, 0, 1, 0, 0), (2100, 1, 0, 0, 0), (70560, 0, 2, 0, 0), (-21168000, 1, 0, 0, 1),
  (29635200, 1, 0, 1, 0), (-5150880, 1, 1, 0, 0), (4304160, 2, 0, 0, 0), (-6350400, 0, 3, 0, 0), (-96018048000, 1, 0, 1, 1), (138692736000, 1, 0, 2,
  0), (32361638400, 1, 1, 0, 1), (4781851200, 1, 2, 0, 0), (-250002547200, 2, 0, 0, 1), (117711014400, 2, 0, 1, 0), (-26424014400, 2, 1, 0, 0),
  (8795304000, 3, 0, 0, 0), (215080427520000, 1, 0, 3, 0), (-26244933120000, 1, 2, 0, 1), (-784147392000, 1, 3, 0, 0), (564586122240000, 2, 0, 0,
  2), (-1962608901120000, 2, 0, 1, 1), (483930961920000, 2, 0, 2, 0), (408556794240000, 2, 1, 0, 1), (18931558464000, 2, 2, 0, 0),
  (-609714604800000, 3, 0, 0, 1), (44328332160000, 3, 0, 1, 0), (-27669200832000, 3, 1, 0, 0), (13227446292480000, 1, 3, 0, 1), (286773903360000, 1,
  4, 0, 0), (2032510040064000000, 2, 0, 1, 2), (-5826528781516800000, 2, 0, 2, 1), (-2164623192668160000, 2, 1, 0, 2), (-659839866577920000, 2, 2,
  0, 1), (-24687200321280000, 2, 3, 0, 0), (12438961445191680000, 3, 0, 0, 2), (-9922036512245760000, 3, 0, 1, 1), (3120628807941120000, 3, 1, 0,
  1), (138195895944960000, 3, 2, 0, 0), (-2075176619873280000, 4, 0, 0, 1), (-95128280755200000, 4, 1, 0, 0), (-4532497389342720000, 1, 4, 0, 1),
  (-72267023646720000, 1, 5, 0, 0), (-8195080481538048000000, 2, 0, 3, 1), (3694696750828339200000, 2, 2, 0, 2), (625769191134904320000, 2, 3, 0,
  1), (14514380030545920000, 2, 4, 0, 0), (-14085294577643520000000, 3, 0, 0, 3), (87926384333168640000000, 3, 0, 1, 2), (-57792390479179776000000,
  3, 0, 2, 1), (-39674189480041267200000, 3, 1, 0, 2), (-6336817527208734720000, 3, 2, 0, 1), (-192912302935941120000, 3, 3, 0, 0),
  (84936562064234496000000, 4, 0, 0, 2), (-39181509046329753600000, 4, 0, 1, 1), (13622857893328158720000, 4, 1, 0, 1), (502249039311237120000, 4,
  2, 0, 0), (-6001351745096171520000, 5, 0, 0, 1), (-236385434348421120000, 5, 1, 0, 0)], 40980000000000, 469500⟩

def tK : Tm := ⟨[(1, 0, 0, 0, 0), (-2520, 0, 1, 0, 0), (1058400, 0, 2, 0, 0), (-12700800, 1, 0, 0, 1), (-8467200, 1, 1, 0, 0), (-177811200, 0, 3, 0,
  0), (53343360000, 1, 1, 0, 1), (15647385600, 1, 2, 0, 0), (-106686720000, 2, 0, 0, 1), (-24182323200, 2, 1, 0, 0), (16003008000, 0, 4, 0, 0),
  (-81551328768000, 1, 2, 0, 1), (-13058454528000, 1, 3, 0, 0), (241965480960000, 2, 0, 0, 2), (-430160855040000, 2, 0, 1, 1), (777874212864000, 2,
  1, 0, 1), (99858769920000, 2, 2, 0, 0), (-552039763968000, 3, 0, 0, 1), (-63499935744000, 3, 1, 0, 0), (66137231462400000, 1, 3, 0, 1),
  (2204574382080000, 1, 4, 0, 0), (-542002677350400000, 2, 0, 2, 1), (-1422757028044800000, 2, 1, 0, 2), (-1293789426693120000, 2, 2, 0, 1),
  (-84284642534400000, 2, 3, 0, 0), (6233030789529600000, 3, 0, 0, 2), (-3048765060096000000, 3, 0, 1, 1), (3548665743759360000, 3, 1, 0, 1),
  (275356717332480000, 3, 2, 0, 0), (-1392188722283520000, 4, 0, 0, 1), (-113253287616000000, 4, 1, 0, 0), (-33333164657049600000, 1, 4, 0, 1),
  (-755416231557120000, 1, 5, 0, 0), (5454850445523763200000, 2, 2, 0, 2), (1925464511287296000000, 2, 3, 0, 1), (75580015012024320000, 2, 4, 0, 0),
  (-5121925300961280000000, 3, 0, 0, 3), (17756007709999104000000, 3, 0, 1, 2), (-5804848674422784000000, 3, 0, 2, 1), (-37646150962065408000000, 3,
  1, 0, 2), (-11860712338793472000000, 3, 2, 0, 1), (-547331241172101120000, 3, 3, 0, 0), (50334298138168934400000, 4, 0, 0, 2),
  (-11478803702265446400000, 4, 0, 1, 1), (13905214188093849600000, 4, 1, 0, 1), (711896804082616320000, 4, 2, 0, 0), (-2942803536673996800000, 5,
  0, 0, 1), (-176115865799301120000, 5, 1, 0, 0)], 2677000000000, 462800⟩

def tQ : Tm := ⟨[(6350400, 1, 0, 0, 1), (-10668672000, 1, 1, 0, 1), (21337344000, 2, 0, 0, 1), (7169347584000, 1, 2, 0, 1), (-161310320640000, 2, 0,
  0, 2), (161310320640000, 2, 0, 1, 1), (-93201518592000, 2, 1, 0, 1), (60939454464000, 3, 0, 0, 1), (-2580965130240000, 1, 3, 0, 1),
  (271001338675200000, 2, 0, 2, 1), (542002677350400000, 2, 1, 0, 2), (154857907814400000, 2, 2, 0, 1), (-2439012048076800000, 3, 0, 0, 2),
  (1084005354700800000, 3, 0, 1, 1), (-495545305006080000, 3, 1, 0, 1), (160019838074880000, 4, 0, 0, 1), (575877844684800000, 1, 4, 0, 1),
  (-819508048153804800000, 2, 2, 0, 2), (-134010161974886400000, 2, 3, 0, 1), (4097540240769024000000, 3, 0, 0, 3), (-9560927228461056000000, 3, 0,
  1, 2), (2219500963749888000000, 3, 0, 2, 1), (9343245403170201600000, 3, 1, 0, 2), (1244912399539200000000, 3, 2, 0, 1),
  (-13001153722273382400000, 4, 0, 0, 2), (2701815596257075200000, 4, 0, 1, 1), (-1613135468464128000000, 4, 1, 0, 1), (285398284792320000000, 5, 0,
  0, 1)], 546100000000, 450900⟩

def tW : Tm := ⟨[(1, 0, 0, 0, 0), (-12700800, 1, 0, 0, 1), (21337344000, 1, 1, 0, 1), (-42674688000, 2, 0, 0, 1), (-14338695168000, 1, 2, 0, 1),
  (241965480960000, 2, 0, 0, 2), (-322620641280000, 2, 0, 1, 1), (186403037184000, 2, 1, 0, 1), (-121878908928000, 3, 0, 0, 1), (5161930260480000,
  1, 3, 0, 1), (-542002677350400000, 2, 0, 2, 1), (-813004016025600000, 2, 1, 0, 2), (-309715815628800000, 2, 2, 0, 1), (4336021418803200000, 3, 0,
  0, 2), (-2168010709401600000, 3, 0, 1, 1), (991090610012160000, 3, 1, 0, 1), (-320039676149760000, 4, 0, 0, 1), (-1151755689369600000, 1, 4, 0,
  1), (1229262072230707200000, 2, 2, 0, 2), (268020323949772800000, 2, 3, 0, 1), (-4097540240769024000000, 3, 0, 0, 3), (15024314216153088000000, 3,
  0, 1, 2), (-4439001927499776000000, 3, 0, 2, 1), (-15408458613725184000000, 3, 1, 0, 2), (-2489824799078400000000, 3, 2, 0, 1),
  (23543783300085350400000, 4, 0, 0, 2), (-5403631192514150400000, 4, 0, 1, 1), (3226270936928256000000, 4, 1, 0, 1), (-570796569584640000000, 5, 0,
  0, 1)], 1547000000000, 904100⟩

def tY : Tm := ⟨[(1, 0, 0, 0, 0), (-1680, 0, 1, 0, 0), (1680, 1, 0, 0, 0), (1128960, 0, 2, 0, 0), (-25401600, 1, 0, 0, 1), (8467200, 1, 0, 1, 0),
  (-9031680, 1, 1, 0, 0), (2822400, 2, 0, 0, 0), (-406425600, 0, 3, 0, 0), (85349376000, 1, 1, 0, 1), (15850598400, 1, 2, 0, 0), (-258893107200, 2,
  0, 0, 1), (36984729600, 2, 0, 1, 0), (-32514048000, 2, 1, 0, 0), (4877107200, 3, 0, 0, 0), (87483110400, 0, 4, 0, 0), (-129048256512000, 1, 2, 0,
  1), (-9294547046400, 1, 3, 0, 0), (645241282560000, 2, 0, 0, 2), (-860321710080000, 2, 0, 1, 1), (17923368960000, 2, 0, 2, 0), (923053501440000,
  2, 1, 0, 1), (43045957785600, 2, 2, 0, 0), (-620148566016000, 3, 0, 0, 1), (34054401024000, 3, 0, 1, 0), (-31109847552000, 3, 1, 0, 0),
  (3723366528000, 4, 0, 0, 0), (-10754021376000, 0, 5, 0, 0), (117003752570880000, 1, 3, 0, 1), (2118542211072000, 1, 4, 0, 0),
  (-1084005354700800000, 2, 0, 2, 1), (-3252016064102400000, 2, 1, 0, 2), (-2204746446422016000, 2, 2, 0, 1), (-39854403219456000, 2, 3, 0, 0),
  (15609677107691520000, 3, 0, 0, 2), (-7606104238817280000, 3, 0, 1, 1), (126467291381760000, 3, 0, 2, 0), (5251575782670336000, 3, 1, 0, 1),
  (103002016739328000, 3, 2, 0, 0), (-1762196958756864000, 4, 0, 0, 1), (44736728924160000, 4, 0, 1, 0), (-37563796666368000, 4, 1, 0, 0),
  (3279976519680000, 5, 0, 0, 0), (645241282560000, 0, 6, 0, 0), (-71589520300032000000, 1, 4, 0, 1), (-230996379156480000, 1, 5, 0, 0),
  (7648741782768844800000, 2, 2, 0, 2), (3224265527022059520000, 2, 3, 0, 1), (21292317083197440000, 2, 4, 0, 0), (-16390160963076096000000, 3, 0,
  0, 3), (45528224897433600000000, 3, 0, 1, 2), (-16617802087563264000000, 3, 0, 2, 1), (-72475243008602112000000, 3, 1, 0, 2),
  (-17470823967933235200000, 3, 2, 0, 1), (-110725985052426240000, 3, 3, 0, 0), (107159024137341173760000, 4, 0, 0, 2), (-27846959356641116160000,
  4, 0, 1, 1), (223088301997424640000, 4, 0, 2, 0), (19526730456902860800000, 4, 1, 0, 1), (162135584240394240000, 4, 2, 0, 0),
  (-3970973582229749760000, 5, 0, 0, 1), (46287028645724160000, 5, 0, 1, 0), (-37706610070241280000, 5, 1, 0, 0), (2400942812405760000, 6, 0, 0,
  0)], 3901000000000, 1870000⟩

def tI : Tm := ⟨[(1, 0, 0, 0, 0), (2520, 0, 1, 0, 0), (5292000, 0, 2, 0, 0), (12700800, 1, 0, 0, 1), (8467200, 1, 1, 0, 0), (10846483200, 0, 3, 0,
  0), (10668672000, 1, 1, 0, 1), (27027302400, 1, 2, 0, 0), (106686720000, 2, 0, 0, 1), (24182323200, 2, 1, 0, 0), (22164166080000, 0, 4, 0, 0),
  (27781221888000, 1, 2, 0, 1), (77582582784000, 1, 3, 0, 0), (-80655160320000, 2, 0, 0, 2), (430160855040000, 2, 0, 1, 1), (-25092716544000, 2, 1,
  0, 1), (93713614848000, 2, 2, 0, 0), (552039763968000, 3, 0, 0, 1), (63499935744000, 3, 1, 0, 0), (45274429992960000, 0, 5, 0, 0),
  (55813370941440000, 1, 3, 0, 1), (208144083732480000, 1, 4, 0, 0), (542002677350400000, 2, 0, 2, 1), (67750334668800000, 2, 1, 0, 2),
  (-494819408563200000, 2, 2, 0, 1), (267533166781440000, 2, 3, 0, 0), (-1355006693376000000, 3, 0, 0, 2), (3048765060096000000, 3, 0, 1, 1),
  (1654559958804480000, 3, 1, 0, 1), (454196092815360000, 3, 2, 0, 0), (1392188722283520000, 4, 0, 0, 1), (113253287616000000, 4, 1, 0, 0),
  (92476948478423040000, 0, 6, 0, 0), (114091563582259200000, 1, 4, 0, 1), (529334493939578880000, 1, 5, 0, 0), (-2074379746889318400000, 2, 2, 0,
  2), (-2357576145804902400000, 2, 3, 0, 1), (794523983072440320000, 2, 4, 0, 0), (1024385060192256000000, 3, 0, 0, 3), (-4097540240769024000000, 3,
  0, 1, 2), (5804848674422784000000, 3, 0, 2, 1), (2862587140426137600000, 3, 1, 0, 2), (2729864234809958400000, 3, 2, 0, 1),
  (1490000364375828480000, 3, 3, 0, 0), (-2279256758927769600000, 4, 0, 0, 2), (11478803702265446400000, 4, 0, 1, 1), (9232744607325388800000, 4, 1,
  0, 1), (1519017832714475520000, 4, 2, 0, 0), (2942803536673996800000, 5, 0, 0, 1), (176115865799301120000, 5, 1, 0, 0)], 5257000000000, 524500⟩

def tA : Tm := ⟨[(5040, 1, 0, 0, 0), (-8467200, 1, 1, 0, 0), (8467200, 2, 0, 0, 0), (5689958400, 1, 2, 0, 0), (-128024064000, 2, 0, 0, 1),
  (42674688000, 2, 0, 1, 0), (-45519667200, 2, 1, 0, 0), (14224896000, 3, 0, 0, 0), (-2048385024000, 1, 3, 0, 0), (430160855040000, 2, 1, 0, 1),
  (79887015936000, 2, 2, 0, 0), (-1304821260288000, 3, 0, 0, 1), (186403037184000, 3, 0, 1, 0), (-163870801920000, 3, 1, 0, 0), (24580620288000, 4,
  0, 0, 0), (440914876416000, 1, 4, 0, 0), (-650403212820480000, 2, 2, 0, 1), (-46844517113856000, 2, 3, 0, 0), (3252016064102400000, 3, 0, 0, 2),
  (-4336021418803200000, 3, 0, 1, 1), (90333779558400000, 3, 0, 2, 0), (4652189647257600000, 3, 1, 0, 1), (216951627239424000, 3, 2, 0, 0),
  (-3125548772720640000, 4, 0, 0, 1), (171634181160960000, 4, 0, 1, 0), (-156793631662080000, 4, 1, 0, 0), (18765767301120000, 5, 0, 0, 0),
  (-54200267735040000, 1, 5, 0, 0), (589698912957235200000, 2, 3, 0, 1), (10677452743802880000, 2, 4, 0, 0), (-5463386987692032000000, 3, 0, 2, 1),
  (-16390160963076096000000, 3, 1, 0, 2), (-11111922089966960640000, 3, 2, 0, 1), (-200866192226058240000, 3, 3, 0, 0), (78672772622765260800000, 4,
  0, 0, 2), (-38334765363639091200000, 4, 0, 1, 1), (637395148564070400000, 4, 0, 2, 0), (26467941944658493440000, 4, 1, 0, 1),
  (519130164366213120000, 4, 2, 0, 0), (-8881472672134594560000, 5, 0, 0, 1), (225473113777766400000, 5, 0, 1, 0), (-189321535198494720000, 5, 1, 0,
  0), (16531081659187200000, 6, 0, 0, 0)], 1863000000000, 93670⟩

def tB : Tm := ⟨[(5040, 0, 1, 0, 0), (16934400, 0, 2, 0, 0), (33868800, 1, 1, 0, 0), (48364646400, 0, 3, 0, 0), (125179084800, 1, 2, 0, 0),
  (170698752000, 2, 0, 0, 1), (142248960000, 2, 1, 0, 0), (126999871488000, 0, 4, 0, 0), (467031785472000, 1, 3, 0, 0), (-229419122688000, 2, 1, 0,
  1), (553063956480000, 2, 2, 0, 0), (1691966029824000, 3, 0, 0, 1), (483418865664000, 3, 1, 0, 0), (317039304185856000, 0, 5, 0, 0),
  (1508617134710784000, 1, 4, 0, 0), (-1418240339066880000, 2, 2, 0, 1), (2429699065565184000, 2, 3, 0, 0), (-2168010709401600000, 3, 0, 0, 2),
  (5510360553062400000, 3, 0, 1, 1), (-451668897792000000, 3, 1, 0, 1), (2231459435520000000, 3, 2, 0, 0), (9566347255234560000, 4, 0, 0, 1),
  (1433134658672640000, 4, 1, 0, 0), (765298747040808960000, 0, 6, 0, 0), (4492542758644039680000, 1, 5, 0, 0), (-13476408769908080640000, 2, 3, 0,
  1), (8420896863678136320000, 2, 4, 0, 0), (5463386987692032000000, 3, 0, 2, 1), (20032418954870784000000, 3, 1, 0, 2), (14778299200903741440000,
  3, 2, 0, 1), (11855676230583091200000, 3, 3, 0, 0), (-61053349587458457600000, 4, 0, 0, 2), (52949325555715276800000, 4, 0, 1, 1),
  (14330604989412311040000, 4, 1, 0, 1), (9657719873257881600000, 4, 2, 0, 0), (33352405752095539200000, 5, 0, 0, 1), (3432277121211187200000, 5, 1,
  0, 0)], 9903000000000, 639900⟩

def tN : Tm := ⟨[(5040, 0, 0, 1, 0), (-25401600, 1, 0, 0, 1), (-128024064000, 1, 0, 1, 1), (42674688000, 1, 1, 0, 1), (-85349376000, 2, 0, 0, 1),
  (-28677390336000, 1, 2, 0, 1), (860321710080000, 2, 0, 0, 2), (-1075402137600000, 2, 0, 1, 1), (372806074368000, 2, 1, 0, 1), (-243757817856000,
  3, 0, 0, 1), (10323860520960000, 1, 3, 0, 1), (3252016064102400000, 2, 0, 1, 2), (-4336021418803200000, 2, 0, 2, 1), (-2312544756695040000, 2, 1,
  0, 2), (-619431631257600000, 2, 2, 0, 1), (11634990807121920000, 3, 0, 0, 2), (-5564560820797440000, 3, 0, 1, 1), (1982181220024320000, 3, 1, 0,
  1), (-640079352299520000, 4, 0, 0, 1), (-2303511378739200000, 1, 4, 0, 1), (-5463386987692032000000, 2, 0, 3, 1), (3330064449640857600000, 2, 2,
  0, 2), (536040647899545600000, 2, 3, 0, 1), (-27316934938460160000000, 3, 0, 0, 3), (87414191803072512000000, 3, 0, 1, 2),
  (-30731551805767680000000, 3, 0, 2, 1), (-40494917034219110400000, 3, 1, 0, 2), (-4979649598156800000000, 3, 2, 0, 1), (61994808238016102400000,
  4, 0, 0, 2), (-14033262320617881600000, 4, 0, 1, 1), (6452541873856512000000, 4, 1, 0, 1), (-1141593139169280000000, 5, 0, 0, 1)], 3183000000000,
  47660⟩

def tP : Tm := ⟨[(1260, 0, 1, 0, 0), (2100, 1, 0, 0, 0), (1058400, 0, 2, 0, 0), (-19051200, 1, 0, 0, 1), (2116800, 1, 0, 1, 0), (-1411200, 1, 1, 0,
  0), (-776160, 2, 0, 0, 0), (755697600, 0, 3, 0, 0), (-42674688000, 1, 0, 2, 0), (32006016000, 1, 1, 0, 1), (6327115200, 1, 2, 0, 0),
  (-63300787200, 2, 0, 0, 1), (4978713600, 2, 0, 1, 0), (785332800, 2, 1, 0, 0), (260366400, 3, 0, 0, 0), (35782725888000, 0, 4, 0, 0),
  (-21508042752000, 1, 2, 0, 1), (115232326272000, 1, 3, 0, 0), (483930961920000, 2, 0, 0, 2), (-250927165440000, 2, 0, 1, 1), (-53770106880000, 2,
  0, 2, 0), (299917707264000, 2, 1, 0, 1), (155734872652800, 2, 2, 0, 0), (108735105024000, 3, 0, 0, 1), (-44210976768000, 3, 0, 1, 0),
  (73995775257600, 3, 1, 0, 0), (18126073728000, 4, 0, 0, 0), (341174016658944000, 0, 5, 0, 0), (7742895390720000, 1, 3, 0, 1),
  (1398970028929536000, 1, 4, 0, 0), (3252016064102400000, 2, 0, 2, 1), (-361335118233600000, 2, 0, 3, 0), (-1626008032051200000, 2, 1, 0, 2),
  (-1093027978635264000, 2, 2, 0, 1), (2084431052712960000, 2, 3, 0, 0), (6022251970560000000, 3, 0, 0, 2), (-411018696990720000, 3, 0, 1, 1),
  (-281540279623680000, 3, 0, 2, 0), (339601241032704000, 3, 1, 0, 1), (1594937871959040000, 3, 2, 0, 0), (3867178348873728000, 4, 0, 0, 1),
  (-274087742810112000, 4, 0, 1, 0), (662816041993728000, 4, 1, 0, 0), (73961080736256000, 5, 0, 0, 0), (2032241297069813760000, 0, 6, 0, 0),
  (-1666658232852480000, 1, 4, 0, 1), (10242244918990909440000, 1, 5, 0, 0), (2458524144461414400000, 2, 2, 0, 2), (1617019820985139200000, 2, 3, 0,
  1), (20599549578939211776000, 2, 4, 0, 0), (-12292620722307072000000, 3, 0, 0, 3), (1365846746923008000000, 3, 0, 1, 2), (10706720888379801600000,
  3, 0, 2, 1), (-1540371609029836800000, 3, 0, 3, 0), (-20481739174394265600000, 3, 1, 0, 2), (6712575186130329600000, 3, 2, 0, 1),
  (21288593080304492544000, 3, 3, 0, 0), (-7029124322021867520000, 4, 0, 0, 2), (25594884031982469120000, 4, 0, 1, 1), (-2008770322796052480000, 4,
  0, 2, 0), (-12405388896018800640000, 4, 1, 0, 1), (11129646373313900544000, 4, 2, 0, 0), (14541209163074764800000, 5, 0, 0, 1),
  (479935842978816000000, 5, 0, 1, 0), (2363842693294387200000, 5, 1, 0, 0), (290632302842757120000, 6, 0, 0, 0)], 21350000000000, 256100⟩

def tF : Tm := ⟨[(35289833241600, 0, 4, 0, 0), (10081895040000, 1, 2, 0, 1), (110191734374400, 1, 3, 0, 0), (241965480960000, 2, 0, 0, 2),
  (412237486080000, 2, 0, 1, 1), (-663164651520000, 2, 0, 2, 0), (-210599585280000, 2, 1, 0, 1), (165436962969600, 2, 2, 0, 0), (505663046784000, 3,
  0, 0, 1), (-319484051712000, 3, 0, 1, 0), (78299517542400, 3, 1, 0, 0), (4925370240000, 4, 0, 0, 0), (370507402298880000, 0, 5, 0, 0),
  (128741766902784000, 1, 3, 0, 1), (1636053781630464000, 1, 4, 0, 0), (2032510040064000000, 2, 0, 1, 2), (6955701025996800000, 2, 0, 2, 1),
  (-5149025434828800000, 2, 0, 3, 0), (-457314759014400000, 2, 1, 0, 2), (1215779755631616000, 2, 2, 0, 1), (2749058251140096000, 2, 3, 0, 0),
  (-1476957295779840000, 3, 0, 0, 2), (11541269510830080000, 3, 0, 1, 1), (-4295371218001920000, 3, 0, 2, 0), (-3312975234272256000, 3, 1, 0, 1),
  (2221456403303424000, 3, 2, 0, 0), (5262421213228032000, 4, 0, 0, 1), (-398468754044928000, 4, 0, 1, 0), (818227184463360000, 4, 1, 0, 0),
  (172165011604992000, 5, 0, 0, 0), (2395567629901393920000, 0, 6, 0, 0), (458963350491340800000, 1, 4, 0, 1), (13142283584100249600000, 1, 5, 0,
  0), (24585241444614144000000, 2, 0, 3, 1), (-9105644979486720000000, 2, 0, 4, 0), (2740230036014284800000, 2, 2, 0, 2), (4890314006862520320000,
  2, 3, 0, 1), (29239026343402659840000, 2, 4, 0, 0), (-24329145179566080000000, 3, 0, 0, 3), (-17972266778261913600000, 3, 0, 1, 2),
  (128418049351323648000000, 3, 0, 2, 1), (-26269785765819187200000, 3, 0, 3, 0), (17784869352568012800000, 3, 1, 0, 2), (28742140011930992640000,
  3, 2, 0, 1), (33244261807575490560000, 3, 3, 0, 0), (-110240824260621680640000, 4, 0, 0, 2), (94839601382639124480000, 4, 0, 1, 1),
  (-9454261101558497280000, 4, 0, 2, 0), (-19331772093859921920000, 4, 1, 0, 1), (20153379004365680640000, 4, 2, 0, 0), (36613830079338946560000, 5,
  0, 0, 1), (261818909983088640000, 5, 0, 1, 0), (5663360273523240960000, 5, 1, 0, 0), (855430781158195200000, 6, 0, 0, 0)], 111200000000000,
  3586000⟩

def tL : Tm := ⟨[(1680, 0, 1, 0, 0), (840, 1, 0, 0, 0), (564480, 0, 2, 0, 0), (4233600, 1, 0, 1, 0), (3951360, 1, 1, 0, 0), (352800, 2, 0, 0, 0),
  (270950400, 0, 3, 0, 0), (-2032128000, 1, 2, 0, 0), (-1422489600, 2, 0, 0, 1), (7823692800, 2, 0, 1, 0), (10414656000, 2, 1, 0, 0), (364089600, 3,
  0, 0, 0), (71830034841600, 0, 4, 0, 0), (181145515622400, 1, 3, 0, 0), (-215080427520000, 2, 0, 1, 1), (35846737920000, 2, 0, 2, 0),
  (-93201518592000, 2, 1, 0, 1), (122851891814400, 2, 2, 0, 0), (-14338695168000, 3, 0, 0, 1), (3584673792000, 3, 0, 1, 0), (69687765504000, 3, 1,
  0, 0), (2944553472000, 4, 0, 0, 0), (667986037770240000, 0, 5, 0, 0), (2506233643361280000, 1, 4, 0, 0), (-421815734452224000, 2, 2, 0, 1),
  (3257679848693760000, 2, 3, 0, 0), (2059610173931520000, 3, 0, 0, 2), (-1120138866524160000, 3, 0, 1, 1), (63233645690880000, 3, 0, 2, 0),
  (293412719222784000, 3, 1, 0, 1), (1794254696478720000, 3, 2, 0, 0), (673244754223104000, 4, 0, 0, 1), (-73987667066880000, 4, 0, 1, 0),
  (500158780176384000, 4, 1, 0, 0), (9006492902400000, 5, 0, 0, 0), (3902382197057175552000, 0, 6, 0, 0), (18828444662793142272000, 1, 5, 0, 0),
  (4493337695904153600000, 2, 3, 0, 1), (35623133754766516224000, 2, 4, 0, 0), (8195080481538048000000, 3, 0, 1, 2), (-7284515983589376000000, 3, 0,
  2, 1), (75880374829056000000, 3, 0, 3, 0), (-4249300990427136000000, 3, 1, 0, 2), (13097368230881034240000, 3, 2, 0, 1), (32325712620819480576000,
  3, 3, 0, 0), (16400784215552163840000, 4, 0, 0, 2), (-2916841608428912640000, 4, 0, 1, 1), (-519021763830743040000, 4, 0, 2, 0),
  (10562439775669125120000, 4, 1, 0, 1), (13434704675011952640000, 4, 2, 0, 0), (2398921916708782080000, 5, 0, 0, 1), (-19828264613068800000, 5, 0,
  1, 0), (2165997556600012800000, 5, 1, 0, 0), (43199549108674560000, 6, 0, 0, 0)], 12290000000000, 258600⟩

def tE : Tm := ⟨[(-71695253952000, 0, 4, 0, 0), (-176324698368000, 1, 3, 0, 0), (322620641280000, 2, 0, 1, 1), (-53770106880000, 2, 0, 2, 0),
  (-183714531840000, 2, 1, 0, 1), (-181250068608000, 2, 2, 0, 0), (478553951232000, 3, 0, 0, 1), (-28677390336000, 3, 0, 1, 0), (-9850740480000, 3,
  1, 0, 0), (-4925370240000, 4, 0, 0, 0), (-788363864547840000, 0, 5, 0, 0), (-2861955162436608000, 1, 4, 0, 0), (4525650662400000, 2, 2, 0, 1),
  (-3700435455101952000, 2, 3, 0, 0), (-1698275055697920000, 3, 0, 0, 2), (2344161579540480000, 3, 0, 1, 1), (-189700937072640000, 3, 0, 2, 0),
  (-384832654940160000, 3, 1, 0, 1), (-2051738230284288000, 3, 2, 0, 0), (343241477268480000, 4, 0, 0, 1), (49325111377920000, 4, 0, 1, 0),
  (-466847302795776000, 4, 1, 0, 0), (-12411933004800000, 5, 0, 0, 0), (-5267266706409523200000, 0, 6, 0, 0), (-24682063071498577920000, 1, 5, 0,
  0), (-1920721987860480000000, 2, 2, 0, 2), (-4960403986421882880000, 2, 3, 0, 1), (-45092758868568391680000, 2, 4, 0, 0), (1024385060192256000000,
  3, 0, 0, 3), (-8195080481538048000000, 3, 0, 1, 2), (9560927228461056000000, 3, 0, 2, 1), (-227641124487168000000, 3, 0, 3, 0),
  (4178163139024896000000, 3, 1, 0, 2), (-14056500685409280000000, 3, 2, 0, 1), (-39513164624898693120000, 3, 3, 0, 0), (-21296775700459929600000,
  4, 0, 0, 2), (9983011813447680000000, 4, 0, 1, 1), (295933461833318400000, 4, 0, 2, 0), (-12152987282554675200000, 4, 1, 0, 1),
  (-16225202824615249920000, 4, 2, 0, 0), (-1074931326544158720000, 5, 0, 0, 1), (48156937882583040000, 5, 0, 1, 0), (-2549677326678558720000, 5, 1,
  0, 0), (-54445674502840320000, 6, 0, 0, 0)], 23530000000000, 1782000⟩

def tmA : Tm := ⟨[(5040, 1, 0, 0, 0)], 0, 0⟩
def tmB : Tm := ⟨[(5040, 0, 1, 0, 0)], 0, 0⟩
def tmN : Tm := ⟨[(5040, 0, 0, 1, 0)], 0, 0⟩
def tmM : Tm := ⟨[(5040, 0, 0, 0, 1)], 0, 0⟩

macro "ap_go" : tactic => `(tactic|
  repeat' first
    | assumption
    | exact z6_ap.one
    | exact z6_ap.nat _
    | apply z6_ap.mul ‹_›
    | apply z6_ap.sub
    | apply z6_ap.add)

local notation:50 x " ≃ " t => z6_ap a b n m G Z x t

theorem z6_st_X (c : Ctx a b n m G Z) {A6 A20 A42 B6 B20 B42 N : ℝ} (a6 : A6 ≃ tmA.div 6) (a20 : A20 ≃ tmA.div 20) (a42 : A42 ≃ tmA.div 42)
    (b6 : B6 ≃ tmB.div 6) (b20 : B20 ≃ tmB.div 20) (b42 : B42 ≃ tmB.div 42) (hn : N ≃ tmN) :
    (1 + (A6 - B6 + A6 * N) + A6 * (5 * A20 - 18 * B20 + N * (14 * A20 - 58 * B20)) + B6 * B20 + A6 * A20 * (61 * A42 - 479 * B42) +
      B6 * B20 * (179 * A42 - B42)) ≃ tX := by
  exact z6_ap.le c (by ap_go) tX (by decide +kernel)

theorem z6_st_Yq (c : Ctx a b n m G Z) {A12 A30 A56 B12 B30 B56 N : ℝ} (a6 : A12 ≃ tmA.div 12) (a20 : A30 ≃ tmA.div 30)
    (a42 : A56 ≃ tmA.div 56) (b6 : B12 ≃ tmB.div 12) (b20 : B30 ≃ tmB.div 30) (b42 : B56 ≃ tmB.div 56) (hn : N ≃ tmN) :
    (1 + (5 * A12 - B12 + N * (9 * A12 + 4 * N * A12)) + A12 * (61 * A30 - 58 * B30 + N * (270 * A30 - 330 * B30)) + B12 * B30 +
      A12 * A30 * (1385 * A56 - 3111 * B56) + B12 * B30 * (543 * A56 - B56)) ≃ tYq := by
  exact z6_ap.le c (by ap_go) tYq (by decide +kernel)

/-- What the arc of meridian of `t` half steps is, over the step. -/
noncomputable def arcF (N M A2 B2 B4 t : ℝ) : ℝ :=
  t + 3 * (N * B4) * (t * t) + ((N - M) * (A2 * B4) * (1 + N) + 5 * (N * N) * (B4 * B2)) * (t * t * t)

theorem z6_arcF_back {α β x y : ℝ} (ha : |α| ≤ 1 / 100) (hb : |β| ≤ 1 / 100) (hx : |x| ≤ 6 / 5) (hy : |y| ≤ 6 / 5) :
    |x - y| ≤ 10 / 9 * |x + α * (x * x) + β * (x * x * x) - (y + α * (y * y) + β * (y * y * y))| := by
  have e : x + α * (x * x) + β * (x * x * x) - (y + α * (y * y) + β * (y * y * y)) =
      (x - y) * (1 + (α * (x + y) + β * (x * x + x * y + y * y))) := by ring
  rw [e, abs_mul]
  have h1 : |α * (x + y)| ≤ 1 / 100 * (12 / 5) := by
    rw [abs_mul]; gcongr; exact (abs_add_le _ _).trans (by linarith)
  have h2 : |β * (x * x + x * y + y * y)| ≤ 1 / 100 * (108 / 25) := by
    rw [abs_mul]; gcongr
    have p : ∀ u v : ℝ, |u| ≤ 6 / 5 → |v| ≤ 6 / 5 → |u * v| ≤ 36 / 25 := fun u v hu hv => by
      rw [abs_mul]; calc |u| * |v| ≤ 6 / 5 * (6 / 5) := by gcongr
        _ = _ := by norm_num
    have := p x x hx hx; have := p x y hx hy; have := p y y hy hy
    have := abs_add_le (x * x + x * y) (y * y)
    have := abs_add_le (x * x) (x * y)
    linarith
  have h3 : 9 / 10 ≤ |1 + (α * (x + y) + β * (x * x + x * y + y * y))| := by
    refine le_trans ?_ (le_abs_self _)
    linarith [(abs_le.mp h1).1, (abs_le.mp h2).1]
  have := mul_le_mul_of_nonneg_left h3 (abs_nonneg (x - y))
  linarith

theorem z6_ninths {r z R Q G Z : ℝ} (hr : 10 * r ≤ 9 * R) (hz : 10 * z ≤ 9 * Q) (g : 0 ≤ G) (k : 0 ≤ Z) :
    10 / 9 * (r * G + z * Z) ≤ R * G + Q * Z := by
  have h1 := mul_le_mul_of_nonneg_right hr g
  have h2 := mul_le_mul_of_nonneg_right hz k
  linarith

theorem z6_st_T (c : Ctx a b n m G Z) {A2 B2 B4 N M t y : ℝ} (a2 : A2 ≃ tmA.div 2) (b2 : B2 ≃ tmB.div 2) (b4 : B4 ≃ tmB.div 4)
    (hn : N ≃ tmN) (hm : M ≃ tmM) (hy : y ≃ tYq) (ht : |t| ≤ 6 / 5)
    (hV : |arcF N M A2 B2 B4 t - y| ≤ (30000000000000 : ℕ) * G + (400000 : ℕ) * Z) : t ≃ tT := by
  have h1 := z6_ap.exact (a := a) (b := b) (n := n) (m := m) (G := G) (Z := Z) tT
  set P := ev a b n m tT.p with hP
  have hv := hy.near _ _ hV
  have key : |arcF N M A2 B2 B4 t - arcF N M A2 B2 B4 P| ≤ (33520000000000 : ℕ) * G + (400700 : ℕ) * Z := by
    exact z6_ap.small c (z6_ap.sub hv (by unfold arcF; ap_go)) 33520000000000 400700 (by decide +kernel)
  have bP : |P| ≤ 6 / 5 := by
    have := h1.bound c 1100000 (by decide +kernel)
    norm_num at this ⊢; linarith
  have b1 : |3 * (N * B4)| ≤ 1 / 100 := by
    have := z6_ap.bound c (x := 3 * (N * B4)) (by ap_go) 7000 (by decide +kernel)
    norm_num at this ⊢; linarith
  have b3 : |(N - M) * (A2 * B4) * (1 + N) + 5 * (N * N) * (B4 * B2)| ≤ 1 / 100 := by
    have := z6_ap.bound c (x := (N - M) * (A2 * B4) * (1 + N) + 5 * (N * N) * (B4 * B2)) (by ap_go) 7000 (by decide +kernel)
    norm_num at this ⊢; linarith
  have := z6_arcF_back b1 b3 ht bP
  unfold z6_ap
  rw [← hP]
  unfold arcF at key
  have r1 : 10 * 33520000000000 ≤ 9 * tT.r := by decide +kernel
  have r2 : 10 * 400700 ≤ 9 * tT.z := by decide +kernel
  exact this.trans ((mul_le_mul_of_nonneg_left key (by norm_num)).trans
    (z6_ninths (by exact_mod_cast r1) (by exact_mod_cast r2) c.G0 c.Z0))

theorem z6_st_U (c : Ctx a b n m G Z) {N t : ℝ} (hn : N ≃ tmN) (ht : t ≃ tT) : ((1 + N) * (1 + N) * (t * t)) ≃ tU := by
  exact z6_ap.le c (by ap_go) tU (by decide +kernel)

theorem z6_st_D (c : Ctx a b n m G Z) {A2 B2 U : ℝ} (a2 : A2 ≃ tmA.div 2) (b2 : B2 ≃ tmB.div 2) (hu : U ≃ tU) :
    |A2 * B2 * U * (A2 * B2 * U)| ≤ (55230000000000 : ℕ) * G + (71 : ℕ) * Z := by
  exact z6_ap.small c (by ap_go) 55230000000000 71 (by decide +kernel)

theorem z6_st_S (c : Ctx a b n m G Z) {A6 A20 B4 U σ : ℝ} (a6 : A6 ≃ tmA.div 6) (a20 : A20 ≃ tmA.div 20) (b4 : B4 ≃ tmB.div 4) (hu : U ≃ tU)
    (h : |σ - (1 - A6 * B4 * U + A6 * B4 * U * (A20 * B4 * U))| ≤ (55230000000000 / 4410 + 1 : ℕ) * G + (71 / 4410 + 1 : ℕ) * Z) : σ ≃ tS := by
  exact z6_ap.le c (z6_ap.near (by ap_go) _ _ h) tS (by decide +kernel)

theorem z6_st_C (c : Ctx a b n m G Z) {A2 A4 A6 B4 U κ : ℝ} (a2 : A2 ≃ tmA.div 2) (a4 : A4 ≃ tmA.div 4) (a6 : A6 ≃ tmA.div 6)
    (b4 : B4 ≃ tmB.div 4) (hu : U ≃ tU)
    (h : |κ - (1 - A2 * B4 * U + A4 * B4 * U * (A6 * B4 * U))| ≤ (55230000000000 / 4410 + 1 : ℕ) * G + (71 / 4410 + 1 : ℕ) * Z) : κ ≃ tC := by
  exact z6_ap.le c (z6_ap.near (by ap_go) _ _ h) tC (by decide +kernel)

theorem z6_st_R (c : Ctx a b n m G Z) {t σ : ℝ} (ht : t ≃ tT) (hs : σ ≃ tS) : (t * σ) ≃ tR := by
  exact z6_ap.le c (by ap_go) tR (by decide +kernel)

theorem z6_st_G (c : Ctx a b n m G Z) {N r : ℝ} (hn : N ≃ tmN) (hr : r ≃ tR) : ((1 + N) * r) ≃ tG := by
  exact z6_ap.le c (by ap_go) tG (by decide +kernel)

theorem z6_st_K (c : Ctx a b n m G Z) {B2 C g κ : ℝ} (b2 : B2 ≃ tmB.div 2) (hc : C ≃ tC) (hg : g ≃ tG)
    (h : |κ - (C - B2 * g)| ≤ (0 : ℕ) * G + (450000 : ℕ) * Z) : κ ≃ tK := by
  exact z6_ap.le c (z6_ap.near (by ap_go) _ _ h) tK (by decide +kernel)

theorem z6_st_Q (c : Ctx a b n m G Z) {A4 B4 N M C r g q : ℝ} (a4 : A4 ≃ tmA.div 4) (b4 : B4 ≃ tmB.div 4) (hn : N ≃ tmN) (hm : M ≃ tmM)
    (hc : C ≃ tC) (hr : r ≃ tR) (hg : g ≃ tG)
    (h : |q - (N * B4 * (r * C) + (N - M) * (A4 * B4) * (r * g))| ≤ (0 : ℕ) * G + (450000 : ℕ) * Z) : q ≃ tQ := by
  exact z6_ap.le c (z6_ap.near (by ap_go) _ _ h) tQ (by decide +kernel)

theorem z6_sqrt_near {q : ℝ} (hq : |q| ≤ 1 / 20) : |√(1 - 4 * q) - (1 - 2 * q - 2 * (q * q))| ≤ |2 * q * (2 * q) * (2 * q)| := by
  have h := abs_le.mp hq
  have h0 : 0 ≤ 1 - 4 * q := by linarith
  have e := sq_sqrt h0
  have g := sqrt_nonneg (1 - 4 * q)
  have p : 4 / 5 ≤ 1 - 2 * q - 2 * (q * q) := by nlinarith
  have f : (√(1 - 4 * q) - (1 - 2 * q - 2 * (q * q))) * (√(1 - 4 * q) + (1 - 2 * q - 2 * (q * q))) =
      -(2 * q * (2 * q) * (2 * q)) * (1 + q / 2) := by linear_combination e
  have f2 := congrArg abs f
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos (show 0 < √(1 - 4 * q) + (1 - 2 * q - 2 * (q * q)) by linarith),
    abs_of_pos (show 0 < 1 + q / 2 by linarith)] at f2
  have s : 4 / 5 ≤ √(1 - 4 * q) := le_sqrt_of_sq_le (by nlinarith)
  nlinarith [abs_nonneg (√(1 - 4 * q) - (1 - 2 * q - 2 * (q * q))), abs_nonneg (2 * q * (2 * q) * (2 * q))]

theorem z6_st_W (c : Ctx a b n m G Z) {q : ℝ} (hq : q ≃ tQ) : (√(1 - 4 * q)) ≃ tW := by
  have h1 : |2 * q * (2 * q) * (2 * q)| ≤ (239300000000 : ℕ) * G + (45 : ℕ) * Z := by
    exact z6_ap.small c (by ap_go) 239300000000 45 (by decide +kernel)
  have b : |q| ≤ 1 / 20 := by
    have := hq.bound c 2000 (by decide +kernel)
    norm_num at this ⊢; linarith
  exact z6_ap.le c (z6_ap.near (by ap_go) _ _ ((z6_sqrt_near b).trans h1)) tW (by decide +kernel)

theorem z6_st_Y (c : Ctx a b n m G Z) {q X : ℝ} (hq : q ≃ tQ) (hX : X ≃ tX) : ((1 - 4 * q) * (X * X)) ≃ tY := by
  exact z6_ap.le c (by ap_go) tY (by decide +kernel)

theorem z6_st_I (c : Ctx a b n m G Z) {κ : ℝ} (h : κ ≃ tK) : κ ≠ 0 ∧ |1 / κ| ≤ 11 / 10 ∧ (1 / κ) ≃ tI :=
  h.inv c tI 4774000000000 476300 (by decide +kernel) (by decide +kernel)

theorem z6_st_A (c : Ctx a b n m G Z) {A Y : ℝ} (ha : A ≃ tmA) (hY : Y ≃ tY) : (A * Y) ≃ tA := by
  exact z6_ap.le c (by ap_go) tA (by decide +kernel)

theorem z6_st_B (c : Ctx a b n m G Z) {A A2 B B2 C g Y I v : ℝ} (ha : A ≃ tmA) (a2 : A2 ≃ tmA.div 2) (hb : B ≃ tmB) (b2 : B2 ≃ tmB.div 2)
    (hc : C ≃ tC) (hg : g ≃ tG) (hY : Y ≃ tY) (hI : I ≃ tI)
    (h : |v - (B * (C * C) + A * B * (g * C) + A * (A2 * B2) * (g * g))| ≤ (0 : ℕ) * G + (450000 : ℕ) * Z) :
    (v * (Y * (I * I))) ≃ tB := by
  have h1 := z6_ap.near (by ap_go) _ _ h
  exact z6_ap.le c (by ap_go) tB (by decide +kernel)

theorem z6_st_N (c : Ctx a b n m G Z) {N κ : ℝ} (hn : N ≃ tmN) (h : κ ≃ tK) : (N * (κ * κ)) ≃ tN := by
  exact z6_ap.le c (by ap_go) tN (by decide +kernel)

theorem z6_st_P (c : Ctx a b n m G Z) {U12 U30 U56 V12 V30 V56 n1 : ℝ} (u12 : U12 ≃ tA.div 12) (u30 : U30 ≃ tA.div 30) (u56 : U56 ≃ tA.div 56)
    (v12 : V12 ≃ tB.div 12) (v30 : V30 ≃ tB.div 30) (v56 : V56 ≃ tB.div 56) (hn : n1 ≃ tN) :
    (5 * U12 + 3 * V12 - 9 * (n1 * V12) + n1 * U12 - 4 * (n1 * (n1 * U12)) -
      (U12 * (61 * U30 + 90 * V30 - 252 * (n1 * V30) + 46 * (n1 * U30)) + 45 * (V12 * V30) -
        (U12 * U30 * (1385 * U56 + 3633 * V56) + V12 * V30 * (4095 * U56 + 1575 * V56)))) ≃ tP := by
  exact z6_ap.le c (by ap_go) tP (by decide +kernel)

theorem z6_st_F (c : Ctx a b n m G Z) {A2 B2 N M t n1 Y I C g P : ℝ} (a2 : A2 ≃ tmA.div 2) (b2 : B2 ≃ tmB.div 2) (hn : N ≃ tmN) (hm : M ≃ tmM)
    (ht : t ≃ tT) (h1 : n1 ≃ tN) (hY : Y ≃ tY) (hI : I ≃ tI) (hc : C ≃ tC) (hg : g ≃ tG) (hP : P ≃ tP) :
    ((1 + N) * t - (1 + n1) * (Y * I * (C + A2 * g)) * (1 - P) + A2 * B2 * M) ≃ tF := by
  exact z6_ap.le c (by ap_go) tF (by decide +kernel)

theorem z6_st_L (c : Ctx a b n m G Z) {U6 U20 U42 V6 V20 V42 n1 : ℝ} (u6 : U6 ≃ tA.div 6) (u20 : U20 ≃ tA.div 20) (u42 : U42 ≃ tA.div 42)
    (v6 : V6 ≃ tB.div 6) (v20 : V20 ≃ tB.div 20) (v42 : V42 ≃ tB.div 42) (hn : n1 ≃ tN) :
    (U6 + 2 * V6 + n1 * U6 - (U6 * (5 * U20 + 28 * V20 + 8 * (n1 * V20) + 6 * (n1 * U20)) + 24 * (V6 * V20) -
      (U6 * U20 * (61 * U42 + 662 * V42) + V6 * V20 * (1320 * U42 + 720 * V42)))) ≃ tL := by
  exact z6_ap.le c (by ap_go) tL (by decide +kernel)

theorem z6_st_E (c : Ctx a b n m G Z) {X g L I : ℝ} (hX : X ≃ tX) (hg : g ≃ tW) (hL : L ≃ tL) (hI : I ≃ tI) :
    (X * g * (1 - L) * I - 1) ≃ tE := by
  exact z6_ap.le c (by ap_go) tE (by decide +kernel)

def part (x : ℕ) : List Mono → ℕ
  | [] => 0
  | (q, i, j, k, l) :: t =>
    (bif Nat.beq (min (k + l) 2) x then up q.natAbs (4 ^ min (i + k) (j + l) * 100800 ^ (i + j + k + l - 4)) else 0) + part x t

theorem z6_quarter {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y = 1) (p q : ℕ) : x ^ p * y ^ q ≤ 1 / 4 ^ min p q := by
  have xy : x * y ≤ 1 / 4 := by nlinarith [sq_nonneg (x - y)]
  have x1 : x ≤ 1 := by linarith
  have y1 : y ≤ 1 := by linarith
  have key : (x * y) ^ min p q ≤ 1 / 4 ^ min p q := by
    rw [← one_div_pow]; gcongr
  refine le_trans ?_ key
  rw [mul_pow]
  exact mul_le_mul (pow_le_pow_of_le_one hx x1 (min_le_left _ _)) (pow_le_pow_of_le_one hy y1 (min_le_right _ _)) (by positivity) (by positivity)

theorem z6_part_bound {x y W E : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y = 1) (W0 : 0 ≤ W) (E0 : 0 ≤ E) (W1 : W ≤ 1 / 100800) (E1 : E ≤ 1 / 100800)
    (s : List Mono) (hs : rests s 0 = true) :
    |ev (x * W) (y * W) (x * E) (y * E) s| ≤ (part 0 s : ℕ) * W ^ 4 + (part 1 s : ℕ) * (W ^ 3 * E) + (part 2 s : ℕ) * (W ^ 2 * E ^ 2) := by
  induction s with
  | nil => simp [ev, part]
  | cons z s ih =>
    obtain ⟨q, i, j, k, l⟩ := z
    simp only [rests, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hs
    have ih := ih hs.2
    simp only [ev, part]
    refine (abs_add_le _ _).trans ?_
    have w4 : 0 ≤ W ^ 4 := by positivity
    have w3 : 0 ≤ W ^ 3 * E := by positivity
    have w2 : 0 ≤ W ^ 2 * E ^ 2 := by positivity
    rcases hs.1 with rfl | h1
    · simp only [Int.cast_zero, zero_mul, abs_zero]
      push_cast
      have p0 : ∀ x : ℕ, (0 : ℝ) ≤
          ((bif Nat.beq (min (k + l) 2) x then up 0 (4 ^ min (i + k) (j + l) * 100800 ^ (i + j + k + l - 4)) else 0 : ℕ) : ℝ) :=
        fun x => Nat.cast_nonneg _
      have := mul_nonneg (p0 0) w4; have := mul_nonneg (p0 1) w3; have := mul_nonneg (p0 2) w2
      linarith
    · have h2 := Nat.le_of_ble_eq_true h1.1
      have h4 := Nat.le_of_ble_eq_true h1.2
      set u := up q.natAbs (4 ^ min (i + k) (j + l) * 100800 ^ (i + j + k + l - 4)) with hu
      have term : ∀ T : ℝ, W ^ (i + j) * E ^ (k + l) ≤ T * (1 / 100800) ^ (i + j + k + l - 4) → 0 ≤ T →
          |(q : ℝ) * ((x * W) ^ i * (y * W) ^ j * (x * E) ^ k * (y * E) ^ l)| ≤ u * T := by
        intro T hT T0
        have e : (x * W) ^ i * (y * W) ^ j * (x * E) ^ k * (y * E) ^ l = (x ^ (i + k) * y ^ (j + l)) * (W ^ (i + j) * E ^ (k + l)) := by
          simp only [mul_pow, pow_add]; ring
        have p1 := z6_quarter hx hy h (i + k) (j + l)
        have hq : ((q.natAbs : ℕ) : ℝ) = |(q : ℝ)| := by rw [Nat.cast_natAbs]; push_cast; rfl
        rw [e, abs_mul, abs_of_nonneg (show 0 ≤ (x ^ (i + k) * y ^ (j + l)) * (W ^ (i + j) * E ^ (k + l)) by positivity), ← hq]
        have ul := z6_up_le q.natAbs (4 ^ min (i + k) (j + l) * 100800 ^ (i + j + k + l - 4)) (by positivity)
        rw [← hu] at ul
        push_cast at ul
        calc (q.natAbs : ℝ) * ((x ^ (i + k) * y ^ (j + l)) * (W ^ (i + j) * E ^ (k + l)))
            ≤ (q.natAbs : ℝ) * ((1 / 4 ^ min (i + k) (j + l)) * (T * (1 / 100800) ^ (i + j + k + l - 4))) := by gcongr
          _ = (q.natAbs : ℝ) / (4 ^ min (i + k) (j + l) * 100800 ^ (i + j + k + l - 4)) * T := by
              rw [one_div_pow]; field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right ul T0
      have zero : ∀ x y : ℕ, x ≠ y → Nat.beq x y = false := fun x y h => by
        cases hh : Nat.beq x y with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true hh) h
      rcases Nat.lt_or_ge (k + l) 1 with c0 | c0
      · have hm : min (k + l) 2 = 0 := by omega
        have t := term (W ^ 4) (by
          rw [show k + l = 0 by omega, pow_zero, mul_one, show i + j = 4 + (i + j + k + l - 4) by omega, pow_add]
          have : i + j + k + l = 4 + (i + j + k + l - 4) := by omega
          rw [show 4 + (i + j + k + l - 4) + k + l - 4 = i + j + k + l - 4 by omega]
          gcongr) w4
        rw [hm, zero 0 1 (by norm_num), zero 0 2 (by norm_num), Nat.beq_refl]
        simp only [Bool.cond_true, Bool.cond_false, zero_add]
        push_cast; linarith
      · rcases Nat.lt_or_ge (k + l) 2 with c1 | c1
        · have hm : min (k + l) 2 = 1 := by omega
          have t := term (W ^ 3 * E) (by
            rw [show k + l = 1 by omega, pow_one, show i + j = 3 + (i + j + k + l - 4) by omega, pow_add]
            rw [show 3 + (i + j + k + l - 4) + k + l - 4 = i + j + k + l - 4 by omega]
            calc W ^ 3 * W ^ (i + j + k + l - 4) * E ≤ W ^ 3 * (1 / 100800) ^ (i + j + k + l - 4) * E := by gcongr
              _ = _ := by ring) w3
          rw [hm, zero 1 0 (by norm_num), zero 1 2 (by norm_num), Nat.beq_refl]
          simp only [Bool.cond_true, Bool.cond_false, zero_add]
          push_cast; linarith
        · have hm : min (k + l) 2 = 2 := by omega
          have t := term (W ^ 2 * E ^ 2) (by
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h2
            obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le c1
            rw [hd, hf, show 2 + d + k + l - 4 = d + f by omega, pow_add, pow_add, pow_add]
            calc W ^ 2 * W ^ d * (E ^ 2 * E ^ f) ≤ W ^ 2 * (1 / 100800) ^ d * (E ^ 2 * (1 / 100800) ^ f) := by gcongr
              _ = _ := by ring) w2
          rw [hm, zero 2 0 (by norm_num), zero 2 1 (by norm_num), Nat.beq_refl]
          simp only [Bool.cond_true, Bool.cond_false, zero_add]
          push_cast; linarith

/-- The frame of the checked polynomials for a latitude of squared cosine `x`, a squared longitude `w` and a squared second eccentricity `ε`. -/
theorem z6_ctx_of {x y w ε Z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y = 1) (w0 : 0 ≤ w) (ε0 : 0 ≤ ε) (hw : w + ε ≤ 1 / 20) (Z0 : 0 ≤ Z)
    (Z1 : Z ≤ 1 / 10 ^ 12) :
    Ctx (x * (w / 5040)) (y * (w / 5040)) (x * (ε / 5040)) (y * (ε / 5040)) ((w / 5040) ^ 2 * (w / 5040 + ε / 5040) ^ 2) Z := by
  set W := w / 5040 with hW
  set E := ε / 5040 with hE
  have W0 : 0 ≤ W := by positivity
  have E0 : 0 ≤ E := by positivity
  have S1 : W + E ≤ 1 / 100800 := by rw [hW, hE]; linarith
  have x1 : x ≤ 1 := by linarith
  have y1 : y ≤ 1 := by linarith
  have a1 : ∀ u v : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 / 100800 → u * v ≤ 1 / 100800 := fun u v u0 u1 v0 v1 => by nlinarith
  refine ⟨by positivity, by positivity, by positivity, by positivity, by ring, a1 _ _ hx x1 W0 (by linarith), a1 _ _ hy y1 W0 (by linarith),
    a1 _ _ hx x1 E0 (by linarith), a1 _ _ hy y1 E0 (by linarith), ?_, by positivity, ?_, Z0, Z1⟩
  · intro i j k l h2 h4
    have m : ∀ u : ℝ, u ≤ 1 → ∀ v : ℝ, 0 ≤ v → u * v ≤ v := fun u u1 v v0 => by nlinarith
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h2
    obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le h4
    have hdf : d + (k + l) = 2 + f := by omega
    calc (x * W) ^ i * (y * W) ^ j * (x * E) ^ k * (y * E) ^ l ≤ W ^ i * W ^ j * E ^ k * E ^ l := by
          gcongr
          exacts [m x x1 W W0, m y y1 W W0, m x x1 E E0, m y y1 E E0]
      _ = W ^ 2 * (W ^ d * E ^ (k + l)) := by rw [pow_add E, ← pow_add W, hd, pow_add W]; ring
      _ ≤ W ^ 2 * ((W + E) ^ d * (W + E) ^ (k + l)) := by gcongr <;> linarith
      _ = W ^ 2 * (W + E) ^ 2 * (W + E) ^ f := by rw [← pow_add, hdf, pow_add]; ring
      _ ≤ W ^ 2 * (W + E) ^ 2 * (1 / 100800) ^ f := by gcongr
      _ = _ := by rw [hf, Nat.add_sub_cancel_left, one_div_pow]; ring
  · calc W ^ 2 * (W + E) ^ 2 ≤ (1 / 100800) ^ 2 * (1 / 100800) ^ 2 := by gcongr; linarith
      _ = _ := by norm_num

theorem z6_part_F : rests tF.p 0 = true ∧ part 0 tF.p + tF.r ≤ 2 * 5040 ^ 4 / 5 ∧ part 1 tF.p + 2 * tF.r ≤ 6 * 5040 ^ 4 / 5 ∧
    part 2 tF.p + tF.r ≤ 5 * 5040 ^ 4 / 3 ∧ tF.z ≤ 4000000 := by decide +kernel

theorem z6_part_E : rests tE.p 0 = true ∧ part 0 tE.p + tE.r ≤ 3 * 5040 ^ 4 / 10 ∧ part 1 tE.p + 2 * tE.r ≤ 5040 ^ 4 / 3 ∧
    part 2 tE.p + tE.r ≤ 3 * 5040 ^ 4 / 10 ∧ tE.z ≤ 2000000 := by decide +kernel

theorem z6_final_bound {x y w ε Z v : ℝ} {t : Tm} {c0 c1 c2 zz : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y = 1) (w0 : 0 ≤ w) (ε0 : 0 ≤ ε)
    (hw : w + ε ≤ 1 / 20) (Z0 : 0 ≤ Z)
    (hv : z6_ap (x * (w / 5040)) (y * (w / 5040)) (x * (ε / 5040)) (y * (ε / 5040)) ((w / 5040) ^ 2 * (w / 5040 + ε / 5040) ^ 2) Z v t)
    (ht : rests t.p 0 = true ∧ part 0 t.p + t.r ≤ c0 ∧ part 1 t.p + 2 * t.r ≤ c1 ∧ part 2 t.p + t.r ≤ c2 ∧ t.z ≤ zz) :
    |v| ≤ w ^ 2 * (c0 / 5040 ^ 4 * w ^ 2 + c1 / 5040 ^ 4 * (w * ε) + c2 / 5040 ^ 4 * ε ^ 2) + zz * Z := by
  have b := z6_part_bound hx hy h (show 0 ≤ w / 5040 by positivity) (show 0 ≤ ε / 5040 by positivity) (by linarith) (by linarith) t.p ht.1
  unfold z6_ap at hv
  have h0 : ((part 0 t.p : ℕ) : ℝ) + t.r ≤ c0 := by exact_mod_cast ht.2.1
  have h1 : ((part 1 t.p : ℕ) : ℝ) + 2 * t.r ≤ c1 := by exact_mod_cast ht.2.2.1
  have h2 : ((part 2 t.p : ℕ) : ℝ) + t.r ≤ c2 := by exact_mod_cast ht.2.2.2.1
  have h3 : (t.z : ℝ) ≤ zz := by exact_mod_cast ht.2.2.2.2
  set W := w / 5040
  set E := ε / 5040
  have W0 : 0 ≤ W := by positivity
  have E0 : 0 ≤ E := by positivity
  have e : w ^ 2 * ((c0 : ℝ) / 5040 ^ 4 * w ^ 2 + c1 / 5040 ^ 4 * (w * ε) + c2 / 5040 ^ 4 * ε ^ 2) =
      c0 * W ^ 4 + c1 * (W ^ 3 * E) + c2 * (W ^ 2 * E ^ 2) := by
    simp only [W, E]; ring
  rw [e]
  have g : W ^ 2 * (W + E) ^ 2 = W ^ 4 + 2 * (W ^ 3 * E) + W ^ 2 * E ^ 2 := by ring
  rw [g] at hv
  have m0 := mul_le_mul_of_nonneg_right h0 (show 0 ≤ W ^ 4 by positivity)
  have m1 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ W ^ 3 * E by positivity)
  have m2 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ W ^ 2 * E ^ 2 by positivity)
  have m3 := mul_le_mul_of_nonneg_right h3 Z0
  have := abs_add_le (v - ev (x * W) (y * W) (x * E) (y * E) t.p) (ev (x * W) (y * W) (x * E) (y * E) t.p)
  rw [sub_add_cancel] at this
  linarith

theorem z6_near32 {y : ℝ} (hy : |y| ≤ 1 / 100) : |1 / (1 - y) ^ (3 / 2 : ℝ) - (1 + 3 / 2 * y + 15 / 8 * (y * y))| ≤ 3 * |y| ^ 3 := by
  have b := abs_le.mp hy
  have h0 : 0 < 1 - y := by linarith
  set u := (1 - y) ^ (3 / 2 : ℝ) with hu
  have u0 : 0 < u := by positivity
  have u2 : u ^ 2 = (1 - y) ^ 3 := by rw [hu, ← rpow_natCast, ← rpow_mul h0.le, ← rpow_natCast]; norm_num
  have y2 : y ^ 2 ≤ 1 / 10000 := by nlinarith
  have y0 := sq_nonneg y
  have u3 : 97 / 100 ≤ u ^ 2 := by rw [u2]; nlinarith
  have u1 : u ≤ 51 / 50 := by
    by_contra h
    rw [not_le] at h
    have : (51 / 50 : ℝ) ^ 2 < u ^ 2 := by gcongr
    rw [u2] at this; nlinarith
  have u4 : 24 / 25 ≤ u := by
    by_contra h
    rw [not_le] at h
    have : u ^ 2 < (24 / 25 : ℝ) ^ 2 := by gcongr
    linarith
  set p := 1 + 3 / 2 * y + 15 / 8 * (y * y) with hp
  have p1 : 98 / 100 ≤ p := by rw [hp]; nlinarith
  have e : (1 - p * u) * (1 + p * u) =
      -(y ^ 3 * (-35 / 8 + y * (105 / 64 + y * (21 / 64 + y * (315 / 64 - y * (225 / 64)))))) := by
    have : (1 - p * u) * (1 + p * u) = 1 - p ^ 2 * u ^ 2 := by ring
    rw [this, u2, hp]; ring
  have r : |-35 / 8 + y * (105 / 64 + y * (21 / 64 + y * (315 / 64 - y * (225 / 64))))| ≤ 9 / 2 := by
    have q1 : |315 / 64 - y * (225 / 64)| ≤ 5 := by rw [abs_le]; constructor <;> linarith
    have m : ∀ t K : ℝ, |t| ≤ K → |y * t| ≤ K / 100 := fun t K h => by
      rw [abs_mul]; calc |y| * |t| ≤ 1 / 100 * K := mul_le_mul hy h (abs_nonneg _) (by norm_num)
        _ = _ := by ring
    have q2 := abs_le.mp (m _ _ q1)
    have q3 : |21 / 64 + y * (315 / 64 - y * (225 / 64))| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have q4 := abs_le.mp (m _ _ q3)
    have q5 : |105 / 64 + y * (21 / 64 + y * (315 / 64 - y * (225 / 64)))| ≤ 2 := by rw [abs_le]; constructor <;> linarith
    have q6 := abs_le.mp (m _ _ q5)
    rw [abs_le]; constructor <;> linarith
  have e2 := congrArg abs e
  rw [abs_mul, abs_neg, abs_mul, abs_pow, abs_of_pos (show 0 < 1 + p * u by positivity)] at e2
  have y3 : 0 ≤ |y| ^ 3 := by positivity
  have pu : 47 / 50 ≤ p * u := by nlinarith
  have e3 : 1 / u - p = (1 - p * u) / u := by field_simp
  rw [e3, abs_div, abs_of_pos u0, div_le_iff₀ u0]
  have h1 := mul_le_mul_of_nonneg_left r y3
  have h2 := abs_nonneg (1 - p * u)
  nlinarith

theorem z6_sin_sub {x : ℝ} (hx : |x| ≤ 1) : |sin x - x| ≤ |x| ^ 3 / 5 := by
  have h := (X2Tmerc.x2_trig7 hx).2
  have h0 := abs_nonneg x
  have e : sin x - x = (sin x - (x - x ^ 3 / 6 + x ^ 5 / 120)) + (-(x ^ 3 / 6) + x ^ 5 / 120) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have h2 : |-(x ^ 3 / 6) + x ^ 5 / 120| ≤ |x| ^ 3 / 6 + |x| ^ 5 / 120 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_div, abs_div, abs_pow, abs_pow]; norm_num
  have h5 : |x| ^ 5 ≤ |x| ^ 3 := pow_le_pow_of_le_one h0 hx (by norm_num)
  have h7 : |x| ^ 7 ≤ |x| ^ 3 := pow_le_pow_of_le_one h0 hx (by norm_num)
  have h3 : 0 ≤ |x| ^ 3 := by positivity
  linarith

set_option maxHeartbeats 1600000 in
/-- The rate of the arc of meridian `u` away from the latitude of sine `s` and cosine `c`, over its rate there. -/
theorem z6_rate_taylor {s c E ε w u φ : ℝ} (hs : s = sin φ) (hc : c = cos φ) (E0 : 0 ≤ E) (hE : E ≤ ε) (hε : ε ≤ 1 / 100) (w0 : 0 ≤ w)
    (hw : w ≤ 1 / 25) (hu : |u| ≤ 2 / 7 * w) (hk : |s * c * u| ≤ w / 7) :
    |1 / (1 - E * (sin (φ + u) ^ 2 - s ^ 2)) ^ (3 / 2 : ℝ) -
      (1 + 3 / 2 * E * (2 * s * c * u + (c ^ 2 - s ^ 2) * u ^ 2) + 15 / 2 * E ^ 2 * (s * c * u) ^ 2)| ≤ w ^ 2 * (w + ε) ^ 2 / 50 := by
  have ε0 : 0 ≤ ε := E0.trans hE
  have u0 := abs_nonneg u
  have hu1 : |u| ≤ 1 / 50 := by linarith
  have sc := sin_sq_add_cos_sq φ
  rw [← hs, ← hc] at sc
  have cd : |c ^ 2 - s ^ 2| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg s, sq_nonneg c]
  have u2 : |u| ^ 2 ≤ 4 / 49 * w ^ 2 := by
    calc |u| ^ 2 ≤ (2 / 7 * w) ^ 2 := by gcongr
      _ = _ := by ring
  have su := z6_sin_sub (show |u| ≤ 1 by linarith)
  have s2u := z6_sin_sub (show |2 * u| ≤ 1 by rw [abs_mul, abs_two]; linarith)
  have su' : |sin u| ≤ |u| := abs_sin_le_abs
  set d1 := sin u * cos u - u with hd1
  have d1b : |d1| ≤ 4 / 5 * |u| ^ 3 := by
    have : d1 = (sin (2 * u) - 2 * u) / 2 := by rw [hd1, sin_two_mul]; ring
    rw [this, abs_div, abs_two]
    rw [abs_mul, abs_two, mul_pow] at s2u
    linarith
  set d2 := sin u ^ 2 - u ^ 2 with hd2
  have d2b : |d2| ≤ 2 / 5 * |u| ^ 4 := by
    have : d2 = (sin u - u) * (sin u + u) := by rw [hd2]; ring
    rw [this, abs_mul]
    have h2 : |sin u + u| ≤ 2 * |u| := (abs_add_le _ _).trans (by linarith)
    calc |sin u - u| * |sin u + u| ≤ |u| ^ 3 / 5 * (2 * |u|) := by gcongr
      _ = _ := by ring
  set y := E * (sin (φ + u) ^ 2 - s ^ 2) with hy
  set y0 := E * (2 * s * c * u + (c ^ 2 - s ^ 2) * u ^ 2) with hy0
  set y1 := 2 * E * (s * c * u) with hy1
  have w2 : 0 ≤ w ^ 2 := sq_nonneg w
  have w3 : 0 ≤ w ^ 3 := by positivity
  have a1 : |y - y0| ≤ ε * w ^ 3 / 50 := by
    have e : y - y0 = E * (2 * s * c * d1 + (c ^ 2 - s ^ 2) * d2) := by
      rw [hy, hy0, hd1, hd2, sin_add, ← hs, ← hc]
      have := sin_sq_add_cos_sq u
      linear_combination E * s ^ 2 * this
    rw [e, abs_mul, abs_of_nonneg E0]
    have b1 : |2 * s * c * d1| ≤ 8 / 5 * (w / 7) * (4 / 49 * w ^ 2) := by
      have x1 : |2 * s * c * d1| = 2 * (|s * c| * |d1|) := by
        rw [show 2 * s * c * d1 = 2 * (s * c * d1) by ring, abs_mul, abs_two, abs_mul]
      have x2 : |s * c| * |d1| ≤ |s * c| * (4 / 5 * |u| ^ 3) := by gcongr
      have x3 : |s * c| * (4 / 5 * |u| ^ 3) = 4 / 5 * (|s * c * u| * |u| ^ 2) := by rw [abs_mul (s * c) u]; ring
      have x4 : |s * c * u| * |u| ^ 2 ≤ w / 7 * (4 / 49 * w ^ 2) := by gcongr
      rw [x1]; linarith
    have b2 : |(c ^ 2 - s ^ 2) * d2| ≤ 2 / 5 * (4 / 49 * w ^ 2) ^ 2 := by
      rw [abs_mul]
      calc |c ^ 2 - s ^ 2| * |d2| ≤ 1 * (2 / 5 * |u| ^ 4) := by gcongr
        _ = 2 / 5 * (|u| ^ 2) ^ 2 := by ring
        _ ≤ _ := by gcongr
    have b3 : |2 * s * c * d1 + (c ^ 2 - s ^ 2) * d2| ≤ w ^ 3 / 50 := by
      refine (abs_add_le _ _).trans ?_
      have : w ^ 4 ≤ w ^ 3 * (1 / 25) := by rw [pow_succ]; gcongr
      nlinarith
    calc E * |2 * s * c * d1 + (c ^ 2 - s ^ 2) * d2| ≤ ε * (w ^ 3 / 50) := by gcongr
      _ = _ := by ring
  have a2 : |y0 - y1| ≤ ε * (4 / 49 * w ^ 2) := by
    have e : y0 - y1 = E * ((c ^ 2 - s ^ 2) * u ^ 2) := by rw [hy0, hy1]; ring
    rw [e, abs_mul, abs_of_nonneg E0, abs_mul, abs_pow]
    calc E * (|c ^ 2 - s ^ 2| * |u| ^ 2) ≤ ε * (1 * (4 / 49 * w ^ 2)) := by gcongr
      _ = _ := by ring
  have a3 : |y1| ≤ 2 / 7 * (ε * w) := by
    rw [hy1, abs_mul, abs_of_nonneg (by positivity)]
    calc 2 * E * |s * c * u| ≤ 2 * ε * (w / 7) := by gcongr
      _ = _ := by ring
  have εw : 0 ≤ ε * w := by positivity
  have εw2 : ε * w ^ 2 ≤ ε * w * (1 / 25) := by nlinarith
  have εw3 : ε * w ^ 3 ≤ ε * w ^ 2 * (1 / 25) := by nlinarith [mul_nonneg ε0 w2]
  have t1 : |y - y1| ≤ 1 / 11 * (ε * w ^ 2) := by
    have := abs_sub_le y y0 y1; linarith [mul_nonneg ε0 w2]
  have a4 : |y| ≤ 3 / 10 * (ε * w) := by
    have := abs_sub_abs_le_abs_sub y y1; linarith
  have t2 : |y + y1| ≤ 3 / 5 * (ε * w) := by
    have := abs_add_le y y1; linarith
  have yb : |y| ≤ 1 / 100 := by nlinarith
  have t3 : |y * y - y1 * y1| ≤ 3 / 55 * (ε ^ 2 * w ^ 3) := by
    rw [show y * y - y1 * y1 = (y - y1) * (y + y1) by ring, abs_mul]
    calc |y - y1| * |y + y1| ≤ 1 / 11 * (ε * w ^ 2) * (3 / 5 * (ε * w)) := by gcongr
      _ = _ := by ring
  have t4 : |y| ^ 3 ≤ 27 / 1000 * (ε ^ 3 * w ^ 3) := by
    calc |y| ^ 3 ≤ (3 / 10 * (ε * w)) ^ 3 := by gcongr
      _ = _ := by ring
  have main := z6_near32 yb
  have e : 1 / (1 - y) ^ (3 / 2 : ℝ) - (1 + 3 / 2 * E * (2 * s * c * u + (c ^ 2 - s ^ 2) * u ^ 2) + 15 / 2 * E ^ 2 * (s * c * u) ^ 2) =
      (1 / (1 - y) ^ (3 / 2 : ℝ) - (1 + 3 / 2 * y + 15 / 8 * (y * y))) + 3 / 2 * (y - y0) + 15 / 8 * (y * y - y1 * y1) := by
    rw [hy0, hy1]; ring
  rw [e]
  have f1 := abs_add_le ((1 / (1 - y) ^ (3 / 2 : ℝ) - (1 + 3 / 2 * y + 15 / 8 * (y * y))) + 3 / 2 * (y - y0)) (15 / 8 * (y * y - y1 * y1))
  have f2 := abs_add_le (1 / (1 - y) ^ (3 / 2 : ℝ) - (1 + 3 / 2 * y + 15 / 8 * (y * y))) (3 / 2 * (y - y0))
  rw [abs_mul (15 / 8 : ℝ), abs_of_pos (show (0 : ℝ) < 15 / 8 by norm_num)] at f1
  rw [abs_mul (3 / 2 : ℝ), abs_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)] at f2
  have g2 : ε ^ 2 * w ^ 3 ≤ ε ^ 2 * w ^ 2 * (1 / 25) := by
    rw [show ε ^ 2 * w ^ 3 = ε ^ 2 * w ^ 2 * w by ring]; gcongr
  have g3 : ε ^ 3 * w ^ 3 ≤ ε ^ 2 * w ^ 2 * (1 / 25) := by
    rw [show ε ^ 3 * w ^ 3 = ε ^ 2 * w ^ 2 * (ε * w) by ring]; gcongr; nlinarith
  have g4 : w ^ 2 * (w + ε) ^ 2 = w ^ 4 + 2 * (ε * w ^ 3) + ε ^ 2 * w ^ 2 := by ring
  have g5 : 0 ≤ w ^ 4 := by positivity
  have g6 : 0 ≤ ε ^ 2 * w ^ 2 := by positivity
  have g7 : 0 ≤ ε * w ^ 3 := by positivity
  rw [g4]
  linarith

theorem z6_rate_split {n φ u : ℝ} (h0 : 0 ≤ n) (h1 : n ≤ 1 / 500) (e con E : ℝ) (he : e = 4 * n / (1 + n) ^ 2)
    (hcon : con = 1 - e * sin φ ^ 2) (hE : E = e / con) (c0 : 0 < con) (hy : 0 < 1 - E * (sin (φ + u) ^ 2 - sin φ ^ 2)) :
    arcRate n (φ + u) = (1 - e) / con ^ (3 / 2 : ℝ) * (1 / (1 - E * (sin (φ + u) ^ 2 - sin φ ^ 2)) ^ (3 / 2 : ℝ)) := by
  rw [arcRate_eq h0 (by linarith), ← he]
  have f : 1 - e * sin (φ + u) ^ 2 = con * (1 - E * (sin (φ + u) ^ 2 - sin φ ^ 2)) := by
    rw [hE]; field_simp; rw [hcon]; ring
  rw [f, mul_rpow c0.le hy.le]
  have := rpow_pos_of_pos c0 (3 / 2 : ℝ)
  have := rpow_pos_of_pos hy (3 / 2 : ℝ)
  field_simp

theorem z6_ecc {n e : ℝ} (h0 : 0 ≤ n) (h1 : n ≤ 1 / 500) (he : e = 4 * n / (1 + n) ^ 2) : 0 ≤ e ∧ e ≤ 1 / 125 := by
  rw [he]
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]; nlinarith

theorem z6_seven {n : ℝ} (h0 : 0 ≤ n) (h1 : n ≤ 1 / 500) : 1900 * n ^ 7 ≤ 25 / 10 ^ 17 := by
  calc 1900 * n ^ 7 ≤ 1900 * (1 / 500) ^ 7 := by gcongr
    _ ≤ _ := by norm_num

/-- The arc of meridian of the program from `φ` to `φ + δ`. -/
theorem z6_arc_step {n φ δ w ε e con E : ℝ} (h0 : 0 ≤ n) (h1 : n ≤ 1 / 500) (he : e = 4 * n / (1 + n) ^ 2)
    (hcon : con = 1 - e * sin φ ^ 2) (hE : E = e / con) (c0 : 0 < con) (c1 : con ≤ 1) (E0 : 0 ≤ E) (hEε : E ≤ ε) (hε : ε ≤ 1 / 100)
    (w0 : 0 ≤ w) (hw : w ≤ 1 / 25) (hδ : |δ| ≤ 2 / 7 * w) (hk : |sin φ * cos φ * δ| ≤ w / 7) :
    |con ^ (3 / 2 : ℝ) / (1 - e) * (Meridian.forward (Meridian.new n) (φ + δ) - Meridian.forward (Meridian.new n) φ) -
      (δ + 3 / 2 * E * (sin φ * cos φ * δ ^ 2 + (cos φ ^ 2 - sin φ ^ 2) * δ ^ 3 / 3) + 5 / 2 * E ^ 2 * (sin φ * cos φ) ^ 2 * δ ^ 3)| ≤
      (w ^ 2 * (w + ε) ^ 2 / 50 + 3 / 10 ^ 16) * |δ| := by
  obtain ⟨e0, e1⟩ := z6_ecc h0 h1 he
  have hn : 1 + n ≠ 0 := by linarith
  have ce : 0 < 1 - e := by linarith
  have cp := rpow_pos_of_pos c0 (3 / 2 : ℝ)
  have cp1 : con ^ (3 / 2 : ℝ) ≤ 1 := rpow_le_one c0.le c1 (by norm_num)
  set ρ := con ^ (3 / 2 : ℝ) / (1 - e) with hρ
  have ρ0 : 0 < ρ := by positivity
  have ρ1 : ρ ≤ 51 / 50 := by rw [hρ, div_le_iff₀ ce]; linarith
  have hd : ∀ u : ℝ, HasDerivAt (fun u => ρ * Meridian.forward (Meridian.new n) (φ + u) -
      (u + 3 / 2 * E * (sin φ * cos φ * u ^ 2 + (cos φ ^ 2 - sin φ ^ 2) * u ^ 3 / 3) + 5 / 2 * E ^ 2 * (sin φ * cos φ) ^ 2 * u ^ 3))
      (ρ * (P n (cos (2 * (φ + u))) / (1 + n)) -
        (1 + 3 / 2 * E * (2 * sin φ * cos φ * u + (cos φ ^ 2 - sin φ ^ 2) * u ^ 2) + 15 / 2 * E ^ 2 * (sin φ * cos φ * u) ^ 2)) u := by
    intro u
    have d1 := (hasDerivAt_forward hn (φ + u)).comp_const_add φ u
    have d2 : HasDerivAt (fun u : ℝ => u + 3 / 2 * E * (sin φ * cos φ * u ^ 2 + (cos φ ^ 2 - sin φ ^ 2) * u ^ 3 / 3) +
        5 / 2 * E ^ 2 * (sin φ * cos φ) ^ 2 * u ^ 3)
        (1 + 3 / 2 * E * (sin φ * cos φ * (2 * u) + (cos φ ^ 2 - sin φ ^ 2) * (3 * u ^ 2) / 3) +
          5 / 2 * E ^ 2 * (sin φ * cos φ) ^ 2 * (3 * u ^ 2)) u := by
      have p2 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
      have p3 : HasDerivAt (fun u : ℝ => u ^ 3) (3 * u ^ 2) u := by simpa using hasDerivAt_pow 3 u
      exact ((hasDerivAt_id u).add (((p2.const_mul (sin φ * cos φ)).add ((p3.const_mul (cos φ ^ 2 - sin φ ^ 2)).div_const 3)).const_mul
        (3 / 2 * E))).add (p3.const_mul (5 / 2 * E ^ 2 * (sin φ * cos φ) ^ 2))
    refine ((d1.const_mul ρ).sub d2).congr_deriv ?_
    ring
  have hb : ∀ u ∈ Set.Icc (-|δ|) |δ|, ‖ρ * (P n (cos (2 * (φ + u))) / (1 + n)) -
      (1 + 3 / 2 * E * (2 * sin φ * cos φ * u + (cos φ ^ 2 - sin φ ^ 2) * u ^ 2) + 15 / 2 * E ^ 2 * (sin φ * cos φ * u) ^ 2)‖ ≤
      w ^ 2 * (w + ε) ^ 2 / 50 + 3 / 10 ^ 16 := by
    intro u hu
    have hu' : |u| ≤ |δ| := abs_le.mpr hu
    have k1 : |sin φ * cos φ * u| ≤ w / 7 := by
      refine le_trans ?_ hk
      rw [abs_mul, abs_mul (sin φ * cos φ)]; gcongr
    have rt := z6_rate_taylor rfl rfl E0 hEε hε w0 hw (hu'.trans hδ) k1
    have hy : 0 < 1 - E * (sin (φ + u) ^ 2 - sin φ ^ 2) := by
      have : sin (φ + u) ^ 2 ≤ 1 := sin_sq_le_one _
      nlinarith [sq_nonneg (sin φ)]
    have rs := z6_rate_split h0 h1 e con E he hcon hE c0 hy
    have rn := rate_near h0 (by linarith : n ≤ 1 / 100) (φ + u)
    have one : ρ * arcRate n (φ + u) = 1 / (1 - E * (sin (φ + u) ^ 2 - sin φ ^ 2)) ^ (3 / 2 : ℝ) := by
      rw [rs, hρ]; field_simp
    rw [← one] at rt
    have x1 : |ρ * (P n (cos (2 * (φ + u))) / (1 + n)) - ρ * arcRate n (φ + u)| ≤ 3 / 10 ^ 16 := by
      rw [← mul_sub, abs_mul, abs_of_pos ρ0]
      calc ρ * |P n (cos (2 * (φ + u))) / (1 + n) - arcRate n (φ + u)| ≤ 51 / 50 * (25 / 10 ^ 17) := by
            gcongr; exact rn.trans (z6_seven h0 h1)
        _ ≤ _ := by norm_num
    rw [Real.norm_eq_abs]
    refine (abs_sub_le _ (ρ * arcRate n (φ + u)) _).trans ?_
    linarith
  have m0 : (0 : ℝ) ∈ Set.Icc (-|δ|) |δ| := ⟨by linarith [abs_nonneg δ], abs_nonneg δ⟩
  have mδ : δ ∈ Set.Icc (-|δ|) |δ| := ⟨neg_abs_le δ, le_abs_self δ⟩
  have key := (convex_Icc (-|δ|) |δ|).norm_image_sub_le_of_norm_hasDerivWithin_le (fun u _ => (hd u).hasDerivWithinAt) hb m0 mδ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at key
  refine le_trans (le_of_eq ?_) key
  congr 1
  rw [add_zero]; ring

theorem z6_arc_slope {n : ℝ} (h0 : 0 ≤ n) (h1 : n ≤ 1 / 500) {x y : ℝ} (h : x ≤ y) :
    49 / 50 * (y - x) ≤ Meridian.forward (Meridian.new n) y - Meridian.forward (Meridian.new n) x := by
  have hn : 1 + n ≠ 0 := by linarith
  have hd := fun t => hasDerivAt_forward hn t
  refine Convex.mul_sub_le_image_sub_of_le_deriv convex_univ (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt) (fun t _ => ?_) x (Set.mem_univ _) y (Set.mem_univ _) h
  rw [(hd t).deriv]
  have rn := abs_le.mp ((rate_near h0 (by linarith : n ≤ 1 / 100) t).trans (z6_seven h0 h1))
  obtain ⟨e0, e1⟩ := z6_ecc h0 h1 rfl
  have a : 124 / 125 ≤ arcRate n t := by
    rw [arcRate_eq h0 (by linarith)]
    set e := 4 * n / (1 + n) ^ 2
    have s1 := sin_sq_le_one t
    have s0 := sq_nonneg (sin t)
    have c0 : 0 < 1 - e * sin t ^ 2 := by nlinarith
    have p := rpow_pos_of_pos c0 (3 / 2 : ℝ)
    have p1 : (1 - e * sin t ^ 2) ^ (3 / 2 : ℝ) ≤ 1 := rpow_le_one c0.le (by nlinarith) (by norm_num)
    rw [le_div_iff₀ p]; linarith
  have : (25 : ℝ) / 10 ^ 17 ≤ 1 / 125 := by norm_num
  linarith [rn.1]

theorem z6_arc_reach {n : ℝ} (h0 : 0 ≤ n) (h1 : n ≤ 1 / 500) (φ q : ℝ) :
    ∃ ψ, Meridian.forward (Meridian.new n) ψ = Meridian.forward (Meridian.new n) φ + q ∧ |ψ - φ| ≤ 50 / 49 * |q| := by
  have hn : 1 + n ≠ 0 := by linarith
  have cont : Continuous (Meridian.forward (Meridian.new n)) :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_forward hn t).continuousAt
  have q0 := abs_nonneg q
  have hq := abs_le.mp (le_refl |q|)
  have lo := z6_arc_slope h0 h1 (show φ - 2 * |q| ≤ φ by linarith)
  have hi := z6_arc_slope h0 h1 (show φ ≤ φ + 2 * |q| by linarith)
  obtain ⟨ψ, -, hψ⟩ := intermediate_value_Icc (show φ - 2 * |q| ≤ φ + 2 * |q| by linarith) cont.continuousOn
    (show Meridian.forward (Meridian.new n) φ + q ∈ Set.Icc _ _ from ⟨by linarith, by linarith⟩)
  refine ⟨ψ, hψ, ?_⟩
  rcases le_total φ ψ with h | h
  · have := z6_arc_slope h0 h1 h
    rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith
  · have := z6_arc_slope h0 h1 h
    rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith

theorem z6_ratio {k N t d : ℝ} (hk : k ≠ 0) (hN : 0 ≤ N) (hd : d = k * (1 + N) / 2 * t) (h : |d| ≤ 56 / 100 * |k|) : |t| ≤ 6 / 5 := by
  have k0 : 0 < |k| := abs_pos.mpr hk
  have e : |k| * (1 + N) / 2 * |t| = |d| := by
    rw [hd, abs_mul, abs_div, abs_mul, abs_two, abs_of_pos (show 0 < 1 + N by linarith)]
  have t0 := abs_nonneg t
  have : |k| * |t| ≤ |k| * (6 / 5) := by nlinarith [mul_nonneg (mul_nonneg k0.le hN) t0]
  exact le_of_mul_le_mul_left this k0

set_option maxHeartbeats 1600000 in
/-- The step of latitude that the quadratic part of the northing stands for, as `k (1 + N) t / 2`. -/
theorem z6_arc_solve {n φ w e con e' G Z Y : ℝ} (h0 : 0 ≤ n) (h1 : n ≤ 1 / 500) (he : e = 4 * n / (1 + n) ^ 2)
    (hcon : con = 1 - e * sin φ ^ 2) (he' : e' = e / (1 - e)) (w0 : 0 ≤ w) (hw : w ≤ 1 / 25) (hY : |Y| ≤ 21 / 20)
    (hG : 5040 ^ 4 * G = w ^ 2 * (w + e') ^ 2) (hZ : 1 / 10 ^ 21 ≤ Z) :
    ∃ ψ t, Meridian.forward (Meridian.new n) ψ =
        Meridian.forward (Meridian.new n) φ + sin φ * cos φ * w / √con / 2 * Y ∧
      ψ = φ + sin φ * cos φ * w * (1 + e' * cos φ ^ 2) * t / 2 ∧ |ψ - φ| ≤ 2 / 7 * w ∧
      (sin φ * cos φ * w ≠ 0 → |t| ≤ 6 / 5 ∧
        |arcF (e' * cos φ ^ 2) (e' * sin φ ^ 2) (cos φ ^ 2 * w / 2) (sin φ ^ 2 * w / 2) (sin φ ^ 2 * w / 4) t - Y| ≤
          (30000000000000 : ℕ) * G + (400000 : ℕ) * Z) := by
  obtain ⟨e0, e1⟩ := z6_ecc h0 h1 he
  have s1 := sin_sq_le_one φ
  have s0 := sq_nonneg (sin φ)
  have sc1 := sin_sq_add_cos_sq φ
  have c2 := sq_nonneg (cos φ)
  have ce : 0 < 1 - e := by linarith
  have c0 : 124 / 125 ≤ con := by rw [hcon]; nlinarith
  have c1 : con ≤ 1 := by rw [hcon]; nlinarith
  have cp : 0 < con := by linarith
  have e'0 : 0 ≤ e' := by rw [he']; positivity
  have e'1 : e' ≤ 1 / 100 := by rw [he', div_le_iff₀ ce]; linarith
  have rt : 0 < √con := sqrt_pos.mpr cp
  have rt1 : 99 / 100 ≤ √con := le_sqrt_of_sq_le (by norm_num; linarith)
  have rt2 : √con * √con = con := mul_self_sqrt cp.le
  have scb : |sin φ * cos φ| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (sin φ + cos φ), sq_nonneg (sin φ - cos φ)]
  have N0 : 0 ≤ e' * cos φ ^ 2 := by positivity
  set k := sin φ * cos φ * w with hk
  have kb : |k| ≤ w / 2 := by
    rw [hk, abs_mul, abs_of_nonneg w0]; nlinarith
  obtain ⟨ψ, hψ, bψ⟩ := z6_arc_reach h0 h1 φ (k / √con / 2 * Y)
  have qb : |k / √con / 2 * Y| ≤ 54 / 100 * |k| := by
    rw [abs_mul, abs_div, abs_div, abs_two, abs_of_pos rt]
    have a1 : |k| / √con ≤ 100 / 99 * |k| := by rw [div_le_iff₀ rt]; nlinarith [abs_nonneg k]
    calc |k| / √con / 2 * |Y| ≤ 100 / 99 * |k| / 2 * (21 / 20) := by gcongr
      _ ≤ _ := by linarith [abs_nonneg k]
  have dk : |ψ - φ| ≤ 56 / 100 * |k| := by linarith [abs_nonneg k]
  have d1 : |ψ - φ| ≤ 2 / 7 * w := by linarith
  by_cases kz : k = 0
  · rw [kz, abs_zero, mul_zero] at dk
    have : ψ = φ := by linarith [abs_eq_zero.mp (le_antisymm dk (abs_nonneg _))]
    exact ⟨ψ, 0, hψ, by rw [this, kz]; ring, d1, fun h => absurd kz h⟩
  have hH : k * (1 + e' * cos φ ^ 2) ≠ 0 := mul_ne_zero kz (by linarith)
  refine ⟨ψ, 2 * (ψ - φ) / (k * (1 + e' * cos φ ^ 2)), hψ, by field_simp; ring, d1, fun _ => ?_⟩
  set t := 2 * (ψ - φ) / (k * (1 + e' * cos φ ^ 2)) with ht
  have hδ : ψ - φ = k * (1 + e' * cos φ ^ 2) / 2 * t := by rw [ht]; field_simp
  have tb : |t| ≤ 6 / 5 :=
    z6_ratio kz N0 hδ dk
  refine ⟨tb, ?_⟩
  have dsc : |sin φ * cos φ * (ψ - φ)| ≤ w / 7 := by
    rw [abs_mul]
    calc |sin φ * cos φ| * |ψ - φ| ≤ 1 / 2 * (2 / 7 * w) := by gcongr
      _ = _ := by ring
  have hE0 : 0 ≤ e / con := by positivity
  have hE1 : e / con ≤ e' := by
    rw [he']; refine div_le_div_of_nonneg_left e0 ce ?_
    rw [hcon]; nlinarith
  have main := z6_arc_step (δ := ψ - φ) h0 h1 he hcon rfl cp c1 hE0 hE1 e'1 w0 hw d1 dsc
  rw [add_sub_cancel, hψ, add_sub_cancel_left] at main
  have p32 : con ^ (3 / 2 : ℝ) = con * √con := by
    rw [sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add cp, rpow_one]
  have onN : con = (1 - e) * (1 + e' * cos φ ^ 2) := by
    rw [hcon, he']; field_simp; linear_combination -e * sc1
  have eE : e / con * (1 + e' * cos φ ^ 2) = e' := by
    have : 1 + e' * cos φ ^ 2 ≠ 0 := by linarith
    rw [onN, he']
    rw [he'] at this
    field_simp
  have left : con ^ (3 / 2 : ℝ) / (1 - e) * (k / √con / 2 * Y) = k * (1 + e' * cos φ ^ 2) / 2 * Y := by
    rw [p32]
    have : con * √con / (1 - e) * (k / √con / 2 * Y) = con / (1 - e) * (k / 2 * Y) := by field_simp
    rw [this]
    have : con / (1 - e) = 1 + e' * cos φ ^ 2 := by rw [div_eq_iff ce.ne', onN]; ring
    rw [this]; ring
  rw [left, hδ] at main
  set H := k * (1 + e' * cos φ ^ 2) / 2 with hHd
  have H0 : H ≠ 0 := by rw [hHd]; exact div_ne_zero hH two_ne_zero
  have alg : H * Y - (H * t + 3 / 2 * (e / con) * (sin φ * cos φ * (H * t) ^ 2 + (cos φ ^ 2 - sin φ ^ 2) * (H * t) ^ 3 / 3) +
      5 / 2 * (e / con) ^ 2 * (sin φ * cos φ) ^ 2 * (H * t) ^ 3) =
      -(H * (arcF (e' * cos φ ^ 2) (e' * sin φ ^ 2) (cos φ ^ 2 * w / 2) (sin φ ^ 2 * w / 2) (sin φ ^ 2 * w / 4) t - Y)) := by
    have q1 : e / con * H = e' * k / 2 := by rw [hHd]; linear_combination k / 2 * eE
    have q2 : 3 / 2 * (e / con) * (sin φ * cos φ * (H * t) ^ 2 + (cos φ ^ 2 - sin φ ^ 2) * (H * t) ^ 3 / 3) =
        H * (3 / 2 * (e / con * H) * (sin φ * cos φ * t ^ 2 + (cos φ ^ 2 - sin φ ^ 2) * H * t ^ 3 / 3)) := by ring
    have q3 : 5 / 2 * (e / con) ^ 2 * (sin φ * cos φ) ^ 2 * (H * t) ^ 3 = H * (5 / 2 * (e / con * H) ^ 2 * (sin φ * cos φ) ^ 2 * t ^ 3) := by
      ring
    rw [q2, q3, q1]
    unfold arcF
    rw [show (cos φ ^ 2 - sin φ ^ 2) * H * t ^ 3 / 3 = (cos φ ^ 2 - sin φ ^ 2) * (k * (1 + e' * cos φ ^ 2) / 2) * t ^ 3 / 3 by rw [hHd], hk]
    ring
  rw [alg, abs_neg, abs_mul, abs_mul] at main
  have H1 : 0 < |H| := abs_pos.mpr H0
  have main2 : |H| * |arcF (e' * cos φ ^ 2) (e' * sin φ ^ 2) (cos φ ^ 2 * w / 2) (sin φ ^ 2 * w / 2) (sin φ ^ 2 * w / 4) t - Y| ≤
      |H| * ((w ^ 2 * (w + e') ^ 2 / 50 + 3 / 10 ^ 16) * |t|) := by linarith
  refine (le_of_mul_le_mul_left main2 H1).trans ?_
  rw [← hG]
  have G0 : 0 ≤ G := by
    have : 0 ≤ 5040 ^ 4 * G := by rw [hG]; positivity
    linarith [(mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 5040 ^ 4 by norm_num)).mp this]
  calc (5040 ^ 4 * G / 50 + 3 / 10 ^ 16) * |t| ≤ (5040 ^ 4 * G / 50 + 3 / 10 ^ 16) * (6 / 5) := by gcongr
    _ ≤ _ := by norm_num at hZ ⊢; linarith

theorem z6_dec3 : |(0.16666666666666666666 : ℝ) - 1 / (6 : ℕ)| ≤ 1 / 10 ^ 20 := by norm_num [abs_le]
theorem z6_dec4 : |(0.08333333333333333333 : ℝ) - 1 / (12 : ℕ)| ≤ 1 / 10 ^ 20 := by norm_num [abs_le]
theorem z6_dec5 : |(0.05 : ℝ) - 1 / (20 : ℕ)| ≤ 1 / 10 ^ 20 := by norm_num [abs_le]
theorem z6_dec6 : |(0.03333333333333333333 : ℝ) - 1 / (30 : ℕ)| ≤ 1 / 10 ^ 20 := by norm_num [abs_le]
theorem z6_dec7 : |(0.02380952380952380952 : ℝ) - 1 / (42 : ℕ)| ≤ 1 / 10 ^ 20 := by norm_num [abs_le]
theorem z6_dec8 : |(0.01785714285714285714 : ℝ) - 1 / (56 : ℕ)| ≤ 1 / 10 ^ 20 := by norm_num [abs_le]

/-- The polynomial of the easting, over `cos φ λ / √(1 - e² sin² φ)`. -/
noncomputable def polyX (f3 f5 f7 A B N : ℝ) : ℝ :=
  1 + (f3 * A - f3 * B + f3 * A * N) + f3 * A * (5 * (f5 * A) - 18 * (f5 * B) + N * (14 * (f5 * A) - 58 * (f5 * B))) + f3 * B * (f5 * B) +
    f3 * A * (f5 * A) * (61 * (f7 * A) - 479 * (f7 * B)) + f3 * B * (f5 * B) * (179 * (f7 * A) - f7 * B)

/-- The polynomial of the northing. -/
noncomputable def polyY (f4 f6 f8 A B N : ℝ) : ℝ :=
  1 + (5 * (f4 * A) - f4 * B + N * (9 * (f4 * A) + 4 * N * (f4 * A))) +
    f4 * A * (61 * (f6 * A) - 58 * (f6 * B) + N * (270 * (f6 * A) - 330 * (f6 * B))) + f4 * B * (f6 * B) +
    f4 * A * (f6 * A) * (1385 * (f8 * A) - 3111 * (f8 * B)) + f4 * B * (f6 * B) * (543 * (f8 * A) - f8 * B)

/-- The polynomial of the latitude of the inverse, in `U = d²` and `V = t² d²`. -/
noncomputable def polyP (f4 f6 f8 U V n : ℝ) : ℝ :=
  5 * (f4 * U) + 3 * (f4 * V) - 9 * (n * (f4 * V)) + n * (f4 * U) - 4 * (n * (n * (f4 * U))) -
    (f4 * U * (61 * (f6 * U) + 90 * (f6 * V) - 252 * (n * (f6 * V)) + 46 * (n * (f6 * U))) + 45 * (f4 * V * (f6 * V)) -
      (f4 * U * (f6 * U) * (1385 * (f8 * U) + 3633 * (f8 * V)) + f4 * V * (f6 * V) * (4095 * (f8 * U) + 1575 * (f8 * V))))

/-- The polynomial of the longitude of the inverse. -/
noncomputable def polyL (f3 f5 f7 U V n : ℝ) : ℝ :=
  f3 * U + 2 * (f3 * V) + n * (f3 * U) - (f3 * U * (5 * (f5 * U) + 28 * (f5 * V) + 8 * (n * (f5 * V)) + 6 * (n * (f5 * U))) +
    24 * (f3 * V * (f5 * V)) - (f3 * U * (f5 * U) * (61 * (f7 * U) + 662 * (f7 * V)) + f3 * V * (f5 * V) * (1320 * (f7 * U) + 720 * (f7 * V))))

/-- `sin δ / δ` and `cos δ` by their first terms. -/
theorem z6_trig_cut {δ : ℝ} (h : |δ| ≤ 1 / 50) : ∃ σ, sin δ = δ * σ ∧ |σ - (1 - δ ^ 2 / 6 + δ ^ 4 / 120)| ≤ δ ^ 4 / 4410 ∧
    |cos δ - (1 - δ ^ 2 / 2 + δ ^ 4 / 24)| ≤ δ ^ 4 / 4410 := by
  have t := X2Tmerc.x2_trig7 (h.trans (by norm_num))
  have d0 := abs_nonneg δ
  have e4 : δ ^ 4 = |δ| ^ 4 := by rw [← abs_pow]; exact (abs_of_nonneg (by positivity)).symm
  have hc : |cos δ - (1 - δ ^ 2 / 2 + δ ^ 4 / 24)| ≤ δ ^ 4 / 4410 := by
    have e : cos δ - (1 - δ ^ 2 / 2 + δ ^ 4 / 24) = (cos δ - (1 - δ ^ 2 / 2 + δ ^ 4 / 24 - δ ^ 6 / 720)) + -(δ ^ 6 / 720) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have a6 : |-(δ ^ 6 / 720)| = |δ| ^ 6 / 720 := by rw [abs_neg, abs_div, abs_pow]; norm_num
    have d4 : 0 ≤ |δ| ^ 4 := by positivity
    have b6 : |δ| ^ 6 ≤ |δ| ^ 4 * (1 / 2500) := by
      calc |δ| ^ 6 = |δ| ^ 4 * |δ| ^ 2 := by ring
        _ ≤ |δ| ^ 4 * (1 / 50) ^ 2 := by gcongr
        _ = _ := by norm_num
    have b7 : |δ| ^ 7 ≤ |δ| ^ 4 * (1 / 125000) := by
      calc |δ| ^ 7 = |δ| ^ 4 * |δ| ^ 3 := by ring
        _ ≤ |δ| ^ 4 * (1 / 50) ^ 3 := by gcongr
        _ = _ := by norm_num
    rw [a6]
    linarith [t.1]
  by_cases z : δ = 0
  · subst z; exact ⟨1, by simp, by norm_num, hc⟩
  refine ⟨sin δ / δ, by field_simp, ?_, hc⟩
  have e : sin δ / δ - (1 - δ ^ 2 / 6 + δ ^ 4 / 120) = (sin δ - (δ - δ ^ 3 / 6 + δ ^ 5 / 120)) / δ := by field_simp
  rw [e, abs_div, div_le_iff₀ (abs_pos.mpr z), e4]
  refine t.2.trans ?_
  have : |δ| ^ 7 ≤ |δ| ^ 5 := pow_le_pow_of_le_one d0 (h.trans (by norm_num)) (by norm_num)
  calc |δ| ^ 7 / 4410 ≤ |δ| ^ 5 / 4410 := by gcongr
    _ = _ := by ring

theorem z6_sin_lip (a b : ℝ) : |sin a - sin b| ≤ |a - b| := by
  rw [sin_sub_sin, abs_mul, abs_mul, abs_two]
  have h1 := abs_sin_le_abs (x := (a - b) / 2)
  have h2 := abs_cos_le_one ((a + b) / 2)
  rw [abs_div, abs_two] at h1
  nlinarith [abs_nonneg (sin ((a - b) / 2)), abs_nonneg (cos ((a + b) / 2)), abs_nonneg (a - b)]

/-- `x` against a checked polynomial, at the latitude `φ`, for `w = λ²`. -/
def Fr (φ w ε Z x : ℝ) (t : Tm) : Prop :=
  z6_ap (cos φ ^ 2 * (w / 5040)) (sin φ ^ 2 * (w / 5040)) (cos φ ^ 2 * (ε / 5040)) (sin φ ^ 2 * (ε / 5040))
    ((w / 5040) ^ 2 * (w / 5040 + ε / 5040) ^ 2) Z x t

theorem z6_ap.over {a b n m G Z : ℝ} (c : Ctx a b n m G Z) (hZ : 1 / 10 ^ 21 ≤ Z) {x y : ℝ} {s : Tm} (h : z6_ap a b n m G Z x s) (d : ℕ) (hd : 0 < d)
    (hx : |x| ≤ 1 / 10) (k : dvds d s.p = true) (e : y = x / d) : z6_ap a b n m G Z y (s.div d) := by
  have := h.scale c hZ (f := 1 / d) d hd hx (by simp) k
  rw [e, div_eq_mul_one_div, mul_comm]; exact this

theorem z6_rd_cut {a b n m G Z σ τ δ : ℝ} (c : Ctx a b n m G Z) {A2 B2 U : ℝ}
    (hd : |A2 * B2 * U * (A2 * B2 * U)| ≤ (55230000000000 : ℕ) * G + (71 : ℕ) * Z)
    (e : δ ^ 2 = A2 * B2 * U) (h : |σ - τ| ≤ δ ^ 4 / 4410) : |σ - τ| ≤ (55230000000000 / 4410 + 1 : ℕ) * G + (71 / 4410 + 1 : ℕ) * Z := by
  have h4 : δ ^ 4 = A2 * B2 * U * (A2 * B2 * U) := by rw [← e]; ring
  have p : 0 ≤ δ ^ 4 := by positivity
  rw [← h4, abs_of_nonneg p] at hd
  have g := c.G0; have z := c.Z0
  have u1 := mul_le_mul_of_nonneg_right (z6_up_le 55230000000000 4410 (by norm_num)) g
  have u2 := mul_le_mul_of_nonneg_right (z6_up_le 71 4410 (by norm_num)) z
  unfold up at u1 u2
  have k1 : ((55230000000000 : ℕ) : ℝ) / (4410 : ℕ) * G = (55230000000000 : ℕ) * G / 4410 := by push_cast; ring
  have k2 : ((71 : ℕ) : ℝ) / (4410 : ℕ) * Z = (71 : ℕ) * Z / 4410 := by push_cast; ring
  rw [k1] at u1; rw [k2] at u2
  have : δ ^ 4 / 4410 ≤ ((55230000000000 : ℕ) * G + (71 : ℕ) * Z) / 4410 := by gcongr
  rw [add_div] at this
  exact h.trans (this.trans (add_le_add u1 u2))

/-- Everything that the inverse computes at the latitude `φ₁` of the z6_foot, against the checked polynomials at `φ`. -/
theorem z6_foot {φ ψ φ1 w ε e con t Z X : ℝ} (c0 : 0 < cos φ) (e0 : 0 ≤ e) (e1 : e ≤ 1 / 125) (hcon : con = 1 - e * sin φ ^ 2)
    (hε : ε = e / (1 - e)) (w0 : 0 ≤ w) (hw : w ≤ 1 / 25) (hZ : Z = 1 / 10 ^ 21 / cos φ) (Z1 : Z ≤ 1 / 10 ^ 12)
    (hψ : ψ = φ + sin φ * cos φ * w * (1 + ε * cos φ ^ 2) * t / 2) (d1 : |ψ - φ| ≤ 2 / 7 * w) (h1 : |φ1 - ψ| ≤ 45 / 10 ^ 17)
    (ht : Fr φ w ε Z t tT) (hX : Fr φ w ε Z X tX) :
    ∃ C g q I, Fr φ w ε Z C tC ∧ Fr φ w ε Z g tG ∧ Fr φ w ε Z q tQ ∧ Fr φ w ε Z I tI ∧ Fr φ w ε Z ((1 - 4 * q) * (X * X)) tY ∧
      Fr φ w ε Z (ε * cos φ1 ^ 2) tN ∧ Fr φ w ε Z (cos φ ^ 2 * w * ((1 - 4 * q) * (X * X))) tA ∧
      Fr φ w ε Z (sin φ1 ^ 2 * w * ((1 - 4 * q) * (X * X) * (I * I))) tB ∧
      1 - e * sin φ1 ^ 2 = con * (1 - 4 * q) ∧ 0 < cos φ1 ∧ cos φ = I * cos φ1 ∧
      sin ψ = sin φ * C + cos φ * (sin φ * cos φ * w * g / 2) := by
  have sc := sin_sq_add_cos_sq φ
  have s0 := sq_nonneg (sin φ)
  have cc0 := sq_nonneg (cos φ)
  have s1 : sin φ ^ 2 ≤ 1 := by linarith
  have cc1 : cos φ ^ 2 ≤ 1 := by linarith
  have c1 := cos_le_one φ
  have ce : 0 < 1 - e := by linarith
  have ε0 : 0 ≤ ε := by rw [hε]; positivity
  have ε1 : ε ≤ 1 / 100 := by rw [hε, div_le_iff₀ ce]; linarith
  have con0 : 124 / 125 ≤ con := by rw [hcon]; nlinarith
  have cp : 0 < con := by linarith
  have Z0 : 0 ≤ Z := by rw [hZ]; positivity
  have Zc : Z * cos φ = 1 / 10 ^ 21 := by rw [hZ]; field_simp
  have Zm : 1 / 10 ^ 21 ≤ Z := by rw [← Zc]; nlinarith
  have cx := z6_ctx_of cc0 s0 (by linarith : cos φ ^ 2 + sin φ ^ 2 = 1) w0 ε0 (by linarith) Z0 Z1
  unfold Fr at *
  set a := cos φ ^ 2 * (w / 5040) with ha
  set b := sin φ ^ 2 * (w / 5040) with hb
  set n := cos φ ^ 2 * (ε / 5040) with hn
  set m := sin φ ^ 2 * (ε / 5040) with hm
  set G := (w / 5040) ^ 2 * (w / 5040 + ε / 5040) ^ 2 with hG
  have tA0 : z6_ap a b n m G Z (cos φ ^ 2 * w) tmA := by unfold z6_ap tmA; simp only [ev]; rw [ha]; simp; ring_nf
  have tB0 : z6_ap a b n m G Z (sin φ ^ 2 * w) tmB := by unfold z6_ap tmB; simp only [ev]; rw [hb]; simp; ring_nf
  have tN0 : z6_ap a b n m G Z (ε * cos φ ^ 2) tmN := by unfold z6_ap tmN; simp only [ev]; rw [hn]; simp; ring_nf
  have tM0 : z6_ap a b n m G Z (ε * sin φ ^ 2) tmM := by unfold z6_ap tmM; simp only [ev]; rw [hm]; simp; ring_nf
  have Ab : |cos φ ^ 2 * w| ≤ 1 / 10 := by rw [abs_of_nonneg (by positivity)]; nlinarith
  have Bb : |sin φ ^ 2 * w| ≤ 1 / 10 := by rw [abs_of_nonneg (by positivity)]; nlinarith
  have a2 : z6_ap a b n m G Z (cos φ ^ 2 * w / 2) (tmA.div 2) := tA0.over cx Zm 2 (by norm_num) Ab (by decide +kernel) (by norm_num)
  have a4 : z6_ap a b n m G Z (cos φ ^ 2 * w / 4) (tmA.div 4) := tA0.over cx Zm 4 (by norm_num) Ab (by decide +kernel) (by norm_num)
  have a6 : z6_ap a b n m G Z (cos φ ^ 2 * w / 6) (tmA.div 6) := tA0.over cx Zm 6 (by norm_num) Ab (by decide +kernel) (by norm_num)
  have a20 : z6_ap a b n m G Z (cos φ ^ 2 * w / 20) (tmA.div 20) := tA0.over cx Zm 20 (by norm_num) Ab (by decide +kernel) (by norm_num)
  have b2 : z6_ap a b n m G Z (sin φ ^ 2 * w / 2) (tmB.div 2) := tB0.over cx Zm 2 (by norm_num) Bb (by decide +kernel) (by norm_num)
  have b4 : z6_ap a b n m G Z (sin φ ^ 2 * w / 4) (tmB.div 4) := tB0.over cx Zm 4 (by norm_num) Bb (by decide +kernel) (by norm_num)
  set N := ε * cos φ ^ 2 with hN
  have N0 : 0 ≤ N := by positivity
  set δ := ψ - φ with hδ
  have hδ' : δ = sin φ * cos φ * w * (1 + N) * t / 2 := by rw [hδ, hψ]; ring
  obtain ⟨σ, sσ, bσ, bC⟩ := z6_trig_cut (show |δ| ≤ 1 / 50 by linarith)
  have tU0 := z6_st_U cx tN0 ht
  have rd := z6_st_D cx a2 b2 tU0
  have δ2 : δ ^ 2 = cos φ ^ 2 * w / 2 * (sin φ ^ 2 * w / 2) * ((1 + N) * (1 + N) * (t * t)) := by rw [hδ']; ring
  have tS0 := z6_st_S (σ := σ) cx a6 a20 b4 tU0 (by
    have h := z6_rd_cut cx rd δ2 bσ
    rw [show 1 - δ ^ 2 / 6 + δ ^ 4 / 120 = 1 - cos φ ^ 2 * w / 6 * (sin φ ^ 2 * w / 4) * ((1 + N) * (1 + N) * (t * t)) +
      cos φ ^ 2 * w / 6 * (sin φ ^ 2 * w / 4) * ((1 + N) * (1 + N) * (t * t)) *
        (cos φ ^ 2 * w / 20 * (sin φ ^ 2 * w / 4) * ((1 + N) * (1 + N) * (t * t))) by
        rw [show δ ^ 4 = δ ^ 2 * δ ^ 2 by ring, δ2]; ring] at h
    exact h)
  have tC0 := z6_st_C (κ := cos δ) cx a2 a4 a6 b4 tU0 (by
    have h := z6_rd_cut cx rd δ2 bC
    rw [show 1 - δ ^ 2 / 2 + δ ^ 4 / 24 = 1 - cos φ ^ 2 * w / 2 * (sin φ ^ 2 * w / 4) * ((1 + N) * (1 + N) * (t * t)) +
      cos φ ^ 2 * w / 4 * (sin φ ^ 2 * w / 4) * ((1 + N) * (1 + N) * (t * t)) *
        (cos φ ^ 2 * w / 6 * (sin φ ^ 2 * w / 4) * ((1 + N) * (1 + N) * (t * t))) by
        rw [show δ ^ 4 = δ ^ 2 * δ ^ 2 by ring, δ2]; ring] at h
    exact h)
  have tR0 := z6_st_R cx ht tS0
  have tG0 := z6_st_G cx tN0 tR0
  set g := (1 + N) * (t * σ) with hg
  have sδ : sin δ = sin φ * cos φ * w * g / 2 := by rw [sσ, hδ', hg]; ring
  have ψδ : ψ = φ + δ := by rw [hδ]; ring
  have sψ : sin ψ = sin φ * cos δ + cos φ * (sin φ * cos φ * w * g / 2) := by rw [ψδ, sin_add, sδ]
  have cψ : cos ψ = cos φ * (cos δ - sin φ ^ 2 * w / 2 * g) := by rw [ψδ, cos_add, sδ]; ring
  have dS : |sin φ1 - sin ψ| ≤ 45 / 10 ^ 17 := (z6_sin_lip _ _).trans h1
  have dC : |cos φ1 - cos ψ| ≤ 45 / 10 ^ 17 := by
    have := z6_sin_lip (π / 2 - φ1) (π / 2 - ψ)
    rw [sin_pi_div_two_sub, sin_pi_div_two_sub] at this
    refine this.trans (le_trans (le_of_eq ?_) h1)
    rw [abs_sub_comm φ1 ψ]; congr 1; ring
  have dS2 : |sin φ1 ^ 2 - sin ψ ^ 2| ≤ 90 / 10 ^ 17 := by
    rw [show sin φ1 ^ 2 - sin ψ ^ 2 = (sin φ1 - sin ψ) * (sin φ1 + sin ψ) by ring, abs_mul]
    have : |sin φ1 + sin ψ| ≤ 2 := (abs_add_le _ _).trans (by linarith [abs_sin_le_one φ1, abs_sin_le_one ψ])
    calc |sin φ1 - sin ψ| * |sin φ1 + sin ψ| ≤ 45 / 10 ^ 17 * 2 := by gcongr
      _ = _ := by norm_num
  have tK0 := z6_st_K (κ := cos φ1 / cos φ) cx b2 tC0 tG0 (by
    rw [show cos φ1 / cos φ - (cos δ - sin φ ^ 2 * w / 2 * g) = (cos φ1 - cos ψ) / cos φ by rw [cψ]; field_simp,
      abs_div, abs_of_pos c0, div_le_iff₀ c0]
    refine dC.trans (le_of_eq ?_)
    push_cast
    rw [zero_mul, zero_add, mul_assoc, Zc]; norm_num)
  obtain ⟨k0, kb, tI0⟩ := z6_st_I cx tK0
  have cφ1 : 0 < cos φ1 := by
    have h := tK0.bound cx 1100000 (by decide +kernel)
    have h2 : |cos φ1 / cos φ - 1| ≤ 1 / 5 := by
      have e1 : z6_ap a b n m G Z (cos φ1 / cos φ - 1) (tK.add (Tm.num 1).neg) := tK0.sub z6_ap.one
      exact (z6_ap.bound cx (e1.le cx ⟨(addP tK.p [(-1, 0, 0, 0, 0)]).filter (fun x => x.1 != 0), tK.r, tK.z⟩ (by decide +kernel)) 100000
        (by decide +kernel)).trans (by norm_num)
    have : 0 < cos φ1 / cos φ := by linarith [(abs_le.mp h2).1]
    have := mul_pos this c0
    rwa [div_mul_cancel₀ _ c0.ne'] at this
  have eE : e / con * (1 + N) = ε := by
    have onN : con = (1 - e) * (1 + N) := by
      rw [hcon, hN, hε]; field_simp; linear_combination -e * sc
    have : 1 + N ≠ 0 := by linarith
    rw [onN, hε]; field_simp
  have E0 : 0 ≤ e / con := by positivity
  have E1 : e / con ≤ 1 / 100 := by rw [div_le_iff₀ cp]; linarith
  have tQ0 := z6_st_Q (q := e / con * (sin φ1 ^ 2 - sin φ ^ 2) / 4) cx a4 b4 tN0 tM0 tC0 tR0 tG0 (by
    have e2 : e / con * (sin φ1 ^ 2 - sin φ ^ 2) / 4 - (N * (sin φ ^ 2 * w / 4) * (t * σ * cos δ) +
        (N - ε * sin φ ^ 2) * (cos φ ^ 2 * w / 4 * (sin φ ^ 2 * w / 4)) * (t * σ * g)) =
        e / con * (sin φ1 ^ 2 - sin ψ ^ 2) / 4 := by
      have z1 : sin ψ ^ 2 - sin φ ^ 2 = 2 * (sin φ * cos φ) * (sin φ * cos φ * w * g / 2) * cos δ +
          (cos φ ^ 2 - sin φ ^ 2) * (sin φ * cos φ * w * g / 2) ^ 2 := by
        rw [sψ]
        have := sin_sq_add_cos_sq δ
        rw [sδ] at this
        linear_combination sin φ ^ 2 * this
      have z2 : e / con * (sin ψ ^ 2 - sin φ ^ 2) = ε * (2 * (sin φ * cos φ) * (sin φ * cos φ * w * (t * σ) / 2) * cos δ +
          (cos φ ^ 2 - sin φ ^ 2) * (sin φ * cos φ * w / 2) ^ 2 * (g * (t * σ))) := by
        rw [z1, ← eE, hg]; ring
      rw [show sin φ1 ^ 2 - sin φ ^ 2 = (sin φ1 ^ 2 - sin ψ ^ 2) + (sin ψ ^ 2 - sin φ ^ 2) by ring, mul_add, z2, hN]; ring
    rw [e2, abs_div, abs_mul, abs_of_nonneg E0]
    calc e / con * |sin φ1 ^ 2 - sin ψ ^ 2| / |4| ≤ 1 / 100 * (90 / 10 ^ 17) / |4| := by gcongr
      _ ≤ 450000 * (1 / 10 ^ 21) := by norm_num
      _ ≤ _ := by push_cast; rw [zero_mul, zero_add]; gcongr)
  set q := e / con * (sin φ1 ^ 2 - sin φ ^ 2) / 4 with hq
  have tY0 := z6_st_Y cx tQ0 hX
  refine ⟨cos δ, g, q, 1 / (cos φ1 / cos φ), tC0, tG0, tQ0, tI0, tY0, ?_, z6_st_A cx tA0 tY0, ?_, ?_, cφ1, ?_, sψ⟩
  · have := z6_st_N cx tN0 tK0
    rwa [show N * (cos φ1 / cos φ * (cos φ1 / cos φ)) = ε * cos φ1 ^ 2 by rw [hN]; field_simp] at this
  · refine z6_st_B (v := sin φ1 ^ 2 * w) cx tA0 a2 tB0 b2 tC0 tG0 tY0 tI0 ?_
    have e3 : sin φ1 ^ 2 * w - (sin φ ^ 2 * w * (cos δ * cos δ) + cos φ ^ 2 * w * (sin φ ^ 2 * w) * (g * cos δ) +
        cos φ ^ 2 * w * (cos φ ^ 2 * w / 2 * (sin φ ^ 2 * w / 2)) * (g * g)) = (sin φ1 ^ 2 - sin ψ ^ 2) * w := by
      rw [sψ]; ring
    rw [e3, abs_mul, abs_of_nonneg w0]
    calc |sin φ1 ^ 2 - sin ψ ^ 2| * w ≤ 90 / 10 ^ 17 * (1 / 25) := by gcongr
      _ ≤ 450000 * (1 / 10 ^ 21) := by norm_num
      _ ≤ _ := by push_cast; rw [zero_mul, zero_add]; gcongr
  · rw [hq]; field_simp; rw [hcon]; ring
  · field_simp

theorem z6_whole : (3.0 : ℝ) = 3 ∧ (5.0 : ℝ) = 5 ∧ (6.0 : ℝ) = 6 ∧ (8.0 : ℝ) = 8 ∧ (9.0 : ℝ) = 9 ∧ (14.0 : ℝ) = 14 ∧ (18.0 : ℝ) = 18 ∧ (24.0 : ℝ) =
    24 ∧ (28.0 : ℝ) = 28 ∧ (45.0 : ℝ) = 45 ∧ (46.0 : ℝ) = 46 ∧ (58.0 : ℝ) = 58 ∧ (61.0 : ℝ) = 61 ∧ (90.0 : ℝ) = 90 ∧ (179.0 : ℝ) = 179 ∧ (252.0 :
    ℝ) = 252 ∧ (270.0 : ℝ) = 270 ∧ (330.0 : ℝ) = 330 ∧ (479.0 : ℝ) = 479 ∧ (543.0 : ℝ) = 543 ∧ (662.0 : ℝ) = 662 ∧ (720.0 : ℝ) = 720 ∧ (1320.0 :
    ℝ) = 1320 ∧ (1385.0 : ℝ) = 1385 ∧ (1575.0 : ℝ) = 1575 ∧ (3111.0 : ℝ) = 3111 ∧ (3633.0 : ℝ) = 3633 ∧ (4095.0 : ℝ) = 4095 := by norm_num

/-- What the forward computes, with its polynomials gathered. -/
theorem z6_fwd_eq (o : ApproxTmerc ℝ) {lam phi : ℝ} (hl : |lam| ≤ 1 / 5) (c0 : 1 / 10 ^ 6 ≤ cos phi) :
    ApproxTmerc.fwd_unit o lam phi = .ok
      (o.k0 * (cos phi * lam / √(1 - o.es * sin phi ^ 2)) * polyX 0.16666666666666666666 0.05 0.02380952380952380952 (cos phi ^ 2 * lam ^ 2)
        (sin phi ^ 2 * lam ^ 2) (o.esp * cos phi ^ 2),
      o.k0 * (Meridian.forward o.meridian phi - o.ml0 + sin phi * cos phi * lam ^ 2 / √(1 - o.es * sin phi ^ 2) / 2 *
        polyY 0.08333333333333333333 0.03333333333333333333 0.01785714285714285714 (cos phi ^ 2 * lam ^ 2)
          (sin phi ^ 2 * lam ^ 2) (o.esp * cos phi ^ 2))) := by
  have hp := pi_gt_three
  have b := abs_le.mp hl
  have cp : 0 < cos phi := lt_of_lt_of_le (by norm_num) c0
  have cn : (10e-11 : ℝ) < |cos phi| := by rw [abs_of_pos cp]; exact lt_of_lt_of_le (by norm_num) c0
  unfold ApproxTmerc.fwd_unit
  num_goal
  simp only [FC1, FC2, FC3, FC4, FC5, FC6, FC7, FC8]
  num_goal
  rw [ite_eq_right (by rw [not_or, not_lt, not_lt]; constructor <;> linarith)]
  simp only [ite_eq_left cn]
  rw [show o.es * sin phi * sin phi = o.es * sin phi ^ 2 by ring]
  generalize √(1 - o.es * sin phi ^ 2) = R
  obtain ⟨T, hT⟩ : ∃ T, T = sin phi / cos phi := ⟨_, rfl⟩
  have hs : sin phi = T * cos phi := by rw [hT]; field_simp
  rw [← hT, hs]
  generalize cos phi = c
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24, l25, l26, l27⟩ :=
    z6_whole
  simp only [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24, l25, l26, l27]
  generalize (0.16666666666666666666 : ℝ) = f3
  generalize (0.08333333333333333333 : ℝ) = f4
  generalize (0.05 : ℝ) = f5
  generalize (0.03333333333333333333 : ℝ) = f6
  generalize (0.02380952380952380952 : ℝ) = f7
  generalize (0.01785714285714285714 : ℝ) = f8
  unfold polyX polyY
  refine congrArg Except.ok (Prod.ext ?_ ?_) <;> simp only <;> ring

/-- What the inverse computes at the latitude of the z6_foot, with its polynomials gathered. -/
theorem z6_inv_eq (o : ApproxTmerc ℝ) {x y p : ℝ} (hp : Meridian.inverse o.meridian (o.ml0 + y / o.k0) = p) (h2 : |p| < π / 2)
    (c0 : 1 / 10 ^ 8 ≤ cos p) :
    ApproxTmerc.inv_unit o x y =
      (x * √(1 - o.es * sin p ^ 2) / o.k0 * (1 - polyL 0.16666666666666666666 0.05 0.02380952380952380952
          ((x * √(1 - o.es * sin p ^ 2) / o.k0) ^ 2) ((sin p / cos p) ^ 2 * (x * √(1 - o.es * sin p ^ 2) / o.k0) ^ 2) (o.esp * cos p ^ 2)) / cos p,
        p - (1 - o.es * sin p ^ 2) * (sin p / cos p) * (x * √(1 - o.es * sin p ^ 2) / o.k0) ^ 2 / (1 - o.es) / 2 *
          (1 - polyP 0.08333333333333333333 0.03333333333333333333 0.01785714285714285714
            ((x * √(1 - o.es * sin p ^ 2) / o.k0) ^ 2) ((sin p / cos p) ^ 2 * (x * √(1 - o.es * sin p ^ 2) / o.k0) ^ 2) (o.esp * cos p ^ 2))) := by
  have cp : 0 < cos p := lt_of_lt_of_le (by norm_num) c0
  have cn : (10e-11 : ℝ) < |cos p| := by rw [abs_of_pos cp]; exact lt_of_lt_of_le (by norm_num) c0
  unfold ApproxTmerc.inv_unit
  simp only [Id.run]
  num_goal
  simp only [FC1, FC2, FC3, FC4, FC5, FC6, FC7, FC8]
  num_goal
  rw [hp, ite_eq_right (not_le.mpr h2)]
  simp only [ite_eq_left cn]
  rw [show o.es * sin p * sin p = o.es * sin p ^ 2 by ring]
  generalize x * √(1 - o.es * sin p ^ 2) / o.k0 = d
  generalize sin p / cos p = T
  obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24, l25, l26, l27⟩ :=
    z6_whole
  simp only [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24, l25, l26, l27]
  generalize (0.16666666666666666666 : ℝ) = f3
  generalize (0.08333333333333333333 : ℝ) = f4
  generalize (0.05 : ℝ) = f5
  generalize (0.03333333333333333333 : ℝ) = f6
  generalize (0.02380952380952380952 : ℝ) = f7
  generalize (0.01785714285714285714 : ℝ) = f8
  unfold polyL polyP
  refine Prod.ext ?_ ?_ <;> simp only <;> ring

theorem z6_half_sc (φ : ℝ) : |sin φ * cos φ| ≤ 1 / 2 := by
  have sc := sin_sq_add_cos_sq φ
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (sin φ + cos φ), sq_nonneg (sin φ - cos φ)]

/-- The term of the sixth power of `d` that the inverse leaves out. -/
theorem z6_foot_drop (φ : ℝ) {w ε : ℝ} (w0 : 0 ≤ w) (ε0 : 0 ≤ ε) :
    |sin φ * cos φ * w / 2 * (cos φ ^ 2 * w / 2 * (sin φ ^ 2 * w / 2) * (ε * sin φ ^ 2))| ≤ w ^ 3 * ε / 100 := by
  have cub : cos φ ^ 2 * sin φ ^ 4 ≤ 4 / 27 := by
    have s0 := sq_nonneg (sin φ)
    have : cos φ ^ 2 = 1 - sin φ ^ 2 := by linarith [sin_sq_add_cos_sq φ]
    rw [this, show sin φ ^ 4 = (sin φ ^ 2) ^ 2 by ring]
    nlinarith [mul_nonneg (show 0 ≤ 1 / 3 + sin φ ^ 2 by linarith) (sq_nonneg (sin φ ^ 2 - 2 / 3))]
  have w3 : 0 ≤ w ^ 3 * ε := by positivity
  rw [show sin φ * cos φ * w / 2 * (cos φ ^ 2 * w / 2 * (sin φ ^ 2 * w / 2) * (ε * sin φ ^ 2)) =
    sin φ * cos φ * ((cos φ ^ 2 * sin φ ^ 4) * (w ^ 3 * ε / 8)) by ring, abs_mul,
    abs_of_nonneg (show 0 ≤ cos φ ^ 2 * sin φ ^ 4 * (w ^ 3 * ε / 8) by positivity)]
  calc |sin φ * cos φ| * (cos φ ^ 2 * sin φ ^ 4 * (w ^ 3 * ε / 8)) ≤ 1 / 2 * (4 / 27 * (w ^ 3 * ε / 8)) := by
        gcongr; exact z6_half_sc φ
    _ ≤ _ := by linarith

theorem z6_foot_rest {φ w ε Z F : ℝ} (c0 : 0 < cos φ) (w0 : 0 ≤ w) (hw : w ≤ 1 / 25) (ε0 : 0 ≤ ε) (Zc : Z * cos φ = 1 / 10 ^ 21)
    (bF : |F| ≤ w ^ 2 * (2 / 5 * w ^ 2 + 6 / 5 * (w * ε) + 5 / 3 * ε ^ 2) + 4000000 * Z) :
    |sin φ * cos φ * w / 2 * F| ≤ w ^ 3 * (w ^ 2 / 10 + 3 / 10 * (w * ε) + 5 / 12 * ε ^ 2) + 1 / 10 ^ 16 := by
  have scb := z6_half_sc φ
  set B := w ^ 2 * (2 / 5 * w ^ 2 + 6 / 5 * (w * ε) + 5 / 3 * ε ^ 2) with hB
  have B0 : 0 ≤ B := by positivity
  have z1 : |sin φ * cos φ * w / 2 * F| ≤ |sin φ * cos φ| * w / 2 * (B + 4000000 * Z) := by
    rw [abs_mul, abs_div, abs_mul, abs_of_nonneg w0, abs_two]; gcongr
  have z2 : |sin φ * cos φ| * w / 2 * B ≤ 1 / 2 * w / 2 * B := by gcongr
  have z3 : |sin φ * cos φ| * Z ≤ 1 / 10 ^ 21 := by
    rw [abs_mul, abs_of_pos c0, mul_assoc, mul_comm (cos φ), Zc]
    calc |sin φ| * (1 / 10 ^ 21) ≤ 1 * (1 / 10 ^ 21) := by gcongr; exact abs_sin_le_one φ
      _ = _ := one_mul _
  have z4 : w * (|sin φ * cos φ| * Z) ≤ 1 / 25 * (1 / 10 ^ 21) := mul_le_mul hw z3
    (mul_nonneg (abs_nonneg _) (by by_contra h; rw [not_le] at h; nlinarith [show (0 : ℝ) < 1 / 10 ^ 21 by positivity])) (by norm_num)
  have z5 : 1 / 2 * w / 2 * B = w ^ 3 * (w ^ 2 / 10 + 3 / 10 * (w * ε) + 5 / 12 * ε ^ 2) := by rw [hB]; ring
  have z6 : |sin φ * cos φ| * w / 2 * (B + 4000000 * Z) = |sin φ * cos φ| * w / 2 * B + 2000000 * (w * (|sin φ * cos φ| * Z)) := by ring
  have z7 : (2000000 : ℝ) * (1 / 25 * (1 / 10 ^ 21)) ≤ 1 / 10 ^ 16 := by norm_num
  linarith

set_option maxHeartbeats 6000000 in
/-- The two answers of the inverse at the z6_foot, against what the forward received. -/
theorem z6_foot_back {φ ψ φ1 w ε e con t Z X lam U V : ℝ} (c0 : 0 < cos φ) (e0 : 0 ≤ e) (e1 : e ≤ 1 / 125) (hcon : con = 1 - e * sin φ ^ 2)
    (hε : ε = e / (1 - e)) (hlam : w = lam ^ 2) (hw : w ≤ 1 / 25) (hZ : Z = 1 / 10 ^ 21 / cos φ) (Z1 : Z ≤ 1 / 10 ^ 12)
    (hψ : ψ = φ + sin φ * cos φ * w * (1 + ε * cos φ ^ 2) * t / 2) (d1 : |ψ - φ| ≤ 2 / 7 * w) (h1 : |φ1 - ψ| ≤ 45 / 10 ^ 17)
    (ht : Fr φ w ε Z t tT) (hX : Fr φ w ε Z X tX) (hU : U = (cos φ * lam / √con * X * √(1 - e * sin φ1 ^ 2)) ^ 2)
    (hV : V = (sin φ1 / cos φ1) ^ 2 * U) :
    0 < cos φ1 ∧ 99 / 100 * cos φ ≤ 11 / 10 * cos φ1 ∧
    |cos φ * lam / √con * X * √(1 - e * sin φ1 ^ 2) * (1 - polyL 0.16666666666666666666 0.05 0.02380952380952380952 U V (ε * cos φ1 ^ 2)) /
        cos φ1 - lam| ≤ |lam| * (w ^ 2 * (3 / 10 * w ^ 2 + 1 / 3 * (w * ε) + 3 / 10 * ε ^ 2) + 2000000 * Z) ∧
    |φ1 - (1 - e * sin φ1 ^ 2) * (sin φ1 / cos φ1) * U / (1 - e) / 2 *
        (1 - polyP 0.08333333333333333333 0.03333333333333333333 0.01785714285714285714 U V (ε * cos φ1 ^ 2)) - φ| ≤
      w ^ 3 * ε / 100 + w ^ 3 * (w ^ 2 / 10 + 3 / 10 * (w * ε) + 5 / 12 * ε ^ 2) + 1 / 10 ^ 15 := by
  have w0 : 0 ≤ w := by rw [hlam]; positivity
  obtain ⟨C, g, q, I, tC0, tG0, tQ0, tI0, tY0, tN0, tA0, tB0, hc1, cφ1, hI, sψ⟩ :=
    z6_foot c0 e0 e1 hcon hε w0 hw hZ Z1 hψ d1 h1 ht hX
  have sc := sin_sq_add_cos_sq φ
  have s0 := sq_nonneg (sin φ)
  have cc0 := sq_nonneg (cos φ)
  have cl := cos_le_one φ
  have ce : 0 < 1 - e := by linarith
  have ε0 : 0 ≤ ε := by rw [hε]; positivity
  have ε1 : ε ≤ 1 / 100 := by rw [hε, div_le_iff₀ ce]; linarith
  have cp : 0 < con := by rw [hcon]; nlinarith
  have Z0 : 0 ≤ Z := by rw [hZ]; positivity
  have Zc : Z * cos φ = 1 / 10 ^ 21 := by rw [hZ]; field_simp
  have Zm : 1 / 10 ^ 21 ≤ Z := by rw [← Zc]; nlinarith
  have cx := z6_ctx_of cc0 s0 (by linarith : cos φ ^ 2 + sin φ ^ 2 = 1) w0 ε0 (by linarith) Z0 Z1
  have qb : |q| ≤ 1 / 100 := (tQ0.bound cx 1000 (by decide +kernel)).trans (by norm_num)
  have Yb : |(1 - 4 * q) * (X * X)| ≤ 6 / 5 := (tY0.bound cx 1100000 (by decide +kernel)).trans (by norm_num)
  have Ib : |I| ≤ 11 / 10 := (tI0.bound cx 1050000 (by decide +kernel)).trans (by norm_num)
  have Ub : |cos φ ^ 2 * w * ((1 - 4 * q) * (X * X))| ≤ 1 / 10 := (tA0.bound cx 60000 (by decide +kernel)).trans (by norm_num)
  have Vb : |sin φ1 ^ 2 * w * ((1 - 4 * q) * (X * X) * (I * I))| ≤ 1 / 10 := (tB0.bound cx 60000 (by decide +kernel)).trans (by norm_num)
  have nb : |ε * cos φ1 ^ 2| ≤ 1 / 10 := (tN0.bound cx 60000 (by decide +kernel)).trans (by norm_num)
  have q4 : 0 < 1 - 4 * q := by linarith [(abs_le.mp qb).2]
  have root : √(1 - e * sin φ1 ^ 2) = √con * √(1 - 4 * q) := by rw [hc1, sqrt_mul cp.le]
  have rc : √con ≠ 0 := (sqrt_pos.mpr cp).ne'
  have hd : cos φ * lam / √con * X * √(1 - e * sin φ1 ^ 2) = cos φ * lam * X * √(1 - 4 * q) := by rw [root]; field_simp
  have hU' : U = cos φ ^ 2 * w * ((1 - 4 * q) * (X * X)) := by
    rw [hU, hd, hlam]
    have := sq_sqrt q4.le
    linear_combination cos φ ^ 2 * lam ^ 2 * X ^ 2 * this
  have hV' : V = sin φ1 ^ 2 * w * ((1 - 4 * q) * (X * X) * (I * I)) := by
    rw [hV, hU', hI]; field_simp
  rw [← hU'] at tA0 Ub
  rw [← hV'] at tB0 Vb
  set n1 := ε * cos φ1 ^ 2 with hn1
  set Y := (1 - 4 * q) * (X * X) with hY
  have tL0 := z6_st_L cx (tA0.scale cx Zm 6 (by norm_num) Ub z6_dec3 (by decide +kernel))
    (tA0.scale cx Zm 20 (by norm_num) Ub z6_dec5 (by decide +kernel))
    (tA0.scale cx Zm 42 (by norm_num) Ub z6_dec7 (by decide +kernel)) (tB0.scale cx Zm 6 (by norm_num) Vb z6_dec3 (by decide +kernel))
    (tB0.scale cx Zm 20 (by norm_num) Vb z6_dec5 (by decide +kernel)) (tB0.scale cx Zm 42 (by norm_num) Vb z6_dec7 (by decide +kernel)) tN0
  have tP0 := z6_st_P cx (tA0.scale cx Zm 12 (by norm_num) Ub z6_dec4 (by decide +kernel))
    (tA0.scale cx Zm 30 (by norm_num) Ub z6_dec6 (by decide +kernel))
    (tA0.scale cx Zm 56 (by norm_num) Ub z6_dec8 (by decide +kernel)) (tB0.scale cx Zm 12 (by norm_num) Vb z6_dec4 (by decide +kernel))
    (tB0.scale cx Zm 30 (by norm_num) Vb z6_dec6 (by decide +kernel)) (tB0.scale cx Zm 56 (by norm_num) Vb z6_dec8 (by decide +kernel)) tN0
  change z6_ap _ _ _ _ _ _ (polyL 0.16666666666666666666 0.05 0.02380952380952380952 U V n1) tL at tL0
  change z6_ap _ _ _ _ _ _ (polyP 0.08333333333333333333 0.03333333333333333333 0.01785714285714285714 U V n1) tP at tP0
  set L := polyL 0.16666666666666666666 0.05 0.02380952380952380952 U V n1
  set P := polyP 0.08333333333333333333 0.03333333333333333333 0.01785714285714285714 U V n1
  have Pb : |P| ≤ 1 / 10 := (tP0.bound cx 60000 (by decide +kernel)).trans (by norm_num)
  have tE0 := z6_st_E cx hX (z6_st_W cx tQ0) tL0 tI0
  have bE := z6_final_bound cc0 s0 (by linarith : cos φ ^ 2 + sin φ ^ 2 = 1) w0 ε0 (by linarith) Z0 tE0 z6_part_E
  refine ⟨cφ1, ?_, ?_, ?_⟩
  · rw [hI]; nlinarith [(abs_le.mp Ib).2]
  · have e5 : cos φ * lam / √con * X * √(1 - e * sin φ1 ^ 2) * (1 - L) / cos φ1 - lam = lam * (X * √(1 - 4 * q) * (1 - L) * I - 1) := by
      rw [hd, hI]; field_simp
    rw [e5, abs_mul]
    refine mul_le_mul_of_nonneg_left (bE.trans (le_of_eq ?_)) (abs_nonneg _)
    norm_num
  · have tA2 : Fr φ w ε Z (cos φ ^ 2 * w / 2) (tmA.div 2) := by
      have tA1 : Fr φ w ε Z (cos φ ^ 2 * w) tmA := by unfold Fr z6_ap tmA; simp only [ev]; simp; ring_nf
      exact tA1.over cx Zm 2 (by norm_num) (by rw [abs_of_nonneg (by positivity)]; nlinarith) (by decide +kernel) (by norm_num)
    have tB2 : Fr φ w ε Z (sin φ ^ 2 * w / 2) (tmB.div 2) := by
      have tB1 : Fr φ w ε Z (sin φ ^ 2 * w) tmB := by unfold Fr z6_ap tmB; simp only [ev]; simp; ring_nf
      exact tB1.over cx Zm 2 (by norm_num) (by rw [abs_of_nonneg (by positivity)]; nlinarith) (by decide +kernel) (by norm_num)
    have tN1 : Fr φ w ε Z (ε * cos φ ^ 2) tmN := by unfold Fr z6_ap tmN; simp only [ev]; simp; ring_nf
    have tM1 : Fr φ w ε Z (ε * sin φ ^ 2) tmM := by unfold Fr z6_ap tmM; simp only [ev]; simp; ring_nf
    have tF0 := z6_st_F cx tA2 tB2 tN1 tM1 ht tN0 tY0 tI0 tC0 tG0 tP0
    have bF := z6_final_bound cc0 s0 (by linarith : cos φ ^ 2 + sin φ ^ 2 = 1) w0 ε0 (by linarith) Z0 tF0 z6_part_F
    set F := (1 + ε * cos φ ^ 2) * t - (1 + n1) * (Y * I * (C + cos φ ^ 2 * w / 2 * g)) * (1 - P) +
      cos φ ^ 2 * w / 2 * (sin φ ^ 2 * w / 2) * (ε * sin φ ^ 2) with hF
    have n1e : 1 + n1 = (1 - e * sin φ1 ^ 2) / (1 - e) := by
      rw [hn1, hε]; field_simp; linear_combination e * sin_sq_add_cos_sq φ1
    have e6 : φ1 - (1 - e * sin φ1 ^ 2) * (sin φ1 / cos φ1) * U / (1 - e) / 2 * (1 - P) - φ =
        (φ1 - ψ) + sin φ * cos φ * w / 2 * F - sin φ * cos φ * w / 2 * (cos φ ^ 2 * w / 2 * (sin φ ^ 2 * w / 2) * (ε * sin φ ^ 2)) -
          (1 + n1) / 2 * (sin φ1 - sin ψ) * cos φ * w * Y * I * (1 - P) := by
      have x1 : (1 - e * sin φ1 ^ 2) * (sin φ1 / cos φ1) * U / (1 - e) = (1 + n1) * (sin φ1 * cos φ * w * Y * I) := by
        rw [n1e, hU']
        have : cos φ ^ 2 = cos φ * (I * cos φ1) := by rw [← hI]; ring
        rw [this]; field_simp
      rw [x1, hF, sψ, hψ]; ring
    have dS : |sin φ1 - sin ψ| ≤ 45 / 10 ^ 17 := (z6_sin_lip _ _).trans h1
    have x2 : |(1 + n1) / 2 * (sin φ1 - sin ψ) * cos φ * w * Y * I * (1 - P)| ≤
        11 / 10 / 2 * (45 / 10 ^ 17) * 1 * (1 / 25) * (6 / 5) * (11 / 10) * (11 / 10) := by
      have y1 : |(1 + n1) / 2| ≤ 11 / 10 / 2 := by
        rw [abs_div, abs_two]; gcongr; exact (abs_add_le _ _).trans (by rw [abs_one]; linarith)
      have y2 : |1 - P| ≤ 11 / 10 := (abs_sub _ _).trans (by rw [abs_one]; linarith)
      have y3 : |cos φ| ≤ 1 := abs_cos_le_one φ
      have y4 : |w| ≤ 1 / 25 := by rwa [abs_of_nonneg w0]
      simp only [abs_mul]
      gcongr
    have x3 := z6_foot_drop φ w0 ε0
    have x4 : |sin φ * cos φ * w / 2 * F| ≤ w ^ 3 * (w ^ 2 / 10 + 3 / 10 * (w * ε) + 5 / 12 * ε ^ 2) + 1 / 10 ^ 16 := by
      refine z6_foot_rest c0 w0 hw ε0 Zc (bF.trans (le_of_eq ?_))
      norm_num
    rw [e6]
    have a1 := abs_sub ((φ1 - ψ) + sin φ * cos φ * w / 2 * F - sin φ * cos φ * w / 2 * (cos φ ^ 2 * w / 2 * (sin φ ^ 2 * w / 2) * (ε * sin φ ^ 2)))
      ((1 + n1) / 2 * (sin φ1 - sin ψ) * cos φ * w * Y * I * (1 - P))
    have a2 := abs_sub ((φ1 - ψ) + sin φ * cos φ * w / 2 * F) (sin φ * cos φ * w / 2 * (cos φ ^ 2 * w / 2 * (sin φ ^ 2 * w / 2) * (ε * sin φ ^ 2)))
    have a3 := abs_add_le (φ1 - ψ) (sin φ * cos φ * w / 2 * F)
    have a4 : (11 / 10 / 2 * (45 / 10 ^ 17) * 1 * (1 / 25) * (6 / 5) * (11 / 10) * (11 / 10) : ℝ) ≤ 1 / 10 ^ 16 := by norm_num
    have a5 : (45 : ℝ) / 10 ^ 17 + 1 / 10 ^ 16 + 1 / 10 ^ 16 ≤ 1 / 10 ^ 15 := by norm_num
    linarith

/-- How far the longitude may come back from `lam`: `λ⁴ (3/10 λ⁴ + 1/3 λ² e'² + 3/10 e'⁴) + 2e-15 / cos φ` of itself, with
`e'² = es / (1 - es)`. -/
noncomputable def lonOff (es lam phi : ℝ) : ℝ :=
  |lam| * (lam ^ 4 * (3 / 10 * lam ^ 4 + 1 / 3 * (lam ^ 2 * (es / (1 - es))) + 3 / 10 * (es / (1 - es)) ^ 2) + 2 / 10 ^ 15 / cos phi)

/-- How far the latitude may come back: `λ⁶ (e'² / 100 + λ⁴ / 10 + 3/10 λ² e'² + 5/12 e'⁴) + 1e-15` rad. -/
noncomputable def latOff (es lam : ℝ) : ℝ :=
  lam ^ 6 * (es / (1 - es) / 100 + lam ^ 4 / 10 + 3 / 10 * (lam ^ 2 * (es / (1 - es))) + 5 / 12 * (es / (1 - es)) ^ 2) + 1 / 10 ^ 15

/-- **Round trip of the approximate kernel off the central meridian.** On an ellipsoid of third flattening up to `1/500` (the Earth's is `1/596`),
for any `k0` but 0, any origin, a longitude within `1/5` rad (11.4°) of the central meridian and a latitude between the poles of cosine at least
`1e-6`: the forward answers, and the inverse of what it drew is within `lonOff` of the longitude and `latOff` of the latitude. -/
theorem z6_kernel_back (ell : Gen.ellipsoid.Ellipsoid ℝ) (hv : ell.Valid) (hn : ell.n ≤ 1 / 500) (lam0 phi0 k0 x0 y0 : ℝ) (hk : k0 ≠ 0) {lam phi : ℝ}
    (hl : |lam| ≤ 1 / 5) (hp : |phi| ≤ π / 2) (hc : 1 / 10 ^ 6 ≤ cos phi) :
    ∃ x y lam' phi', ApproxTmerc.fwd_unit (ApproxTmerc.from_radians ell lam0 phi0 k0 x0 y0) lam phi = .ok (x, y) ∧
      ApproxTmerc.inv_unit (ApproxTmerc.from_radians ell lam0 phi0 k0 x0 y0) x y = (lam', phi') ∧
      |lam' - lam| ≤ lonOff ell.es lam phi ∧ |phi' - phi| ≤ latOff ell.es lam := by
  obtain ⟨o, ho⟩ : ∃ o, o = ApproxTmerc.from_radians ell lam0 phi0 k0 x0 y0 := ⟨_, rfl⟩
  have o1 : o.es = ell.es := by rw [ho]; rfl
  have o2 : o.esp = ell.es / (1 - ell.es) := by
    rw [ho]; show ell.es / ((1.0 : ℝ) - ell.es) = _; norm_num
  have o3 : o.meridian = Meridian.new ell.n := by rw [ho]; rfl
  have o4 : o.k0 = k0 := by rw [ho]; rfl
  rw [← ho]
  have f0 := hv.f0
  have f1 := hv.f1
  have n0 : 0 ≤ ell.n := by rw [hv.n]; exact div_nonneg f0 (by linarith)
  have en : ell.es = 4 * ell.n / (1 + ell.n) ^ 2 := by
    rw [hv.es_f, hv.n]
    have : 2 - ell.f ≠ 0 := by linarith
    field_simp; ring
  obtain ⟨e0, e1⟩ := z6_ecc n0 hn en
  have c0 : 0 < cos phi := lt_of_lt_of_le (by norm_num) hc
  have sc := sin_sq_add_cos_sq phi
  have s0 := sq_nonneg (sin phi)
  have cc0 := sq_nonneg (cos phi)
  have w0 : 0 ≤ lam ^ 2 := sq_nonneg lam
  have hw : lam ^ 2 ≤ 1 / 25 := by rw [← sq_abs]; calc |lam| ^ 2 ≤ (1 / 5) ^ 2 := by gcongr
      _ = _ := by norm_num
  have ce : 0 < 1 - ell.es := by linarith
  obtain ⟨e, he⟩ : ∃ e, e = ell.es := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = e / (1 - e) := ⟨_, rfl⟩
  rw [← he] at o1 o2 en e0 e1 ce
  rw [← hε] at o2
  have ε0 : 0 ≤ ε := by rw [hε]; positivity
  have ε1 : ε ≤ 1 / 100 := by rw [hε, div_le_iff₀ ce]; linarith
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 1 / 10 ^ 21 / cos phi := ⟨_, rfl⟩
  have Z0 : 0 ≤ Z := by rw [hZ]; positivity
  have Z1 : Z ≤ 1 / 10 ^ 12 := by
    rw [hZ, div_le_iff₀ c0]; calc (1 : ℝ) / 10 ^ 21 ≤ 1 / 10 ^ 12 * (1 / 10 ^ 6) := by norm_num
      _ ≤ _ := by gcongr
  have Zm : 1 / 10 ^ 21 ≤ Z := by
    rw [hZ, le_div_iff₀ c0]; nlinarith [cos_le_one phi, show (0 : ℝ) < 1 / 10 ^ 21 by positivity]
  have cx := z6_ctx_of cc0 s0 (by linarith : cos phi ^ 2 + sin phi ^ 2 = 1) w0 ε0 (by linarith) Z0 Z1
  have tA0 : Fr phi (lam ^ 2) ε Z (cos phi ^ 2 * lam ^ 2) tmA := by unfold Fr z6_ap tmA; simp only [ev]; simp; ring_nf
  have tB0 : Fr phi (lam ^ 2) ε Z (sin phi ^ 2 * lam ^ 2) tmB := by unfold Fr z6_ap tmB; simp only [ev]; simp; ring_nf
  have tN0 : Fr phi (lam ^ 2) ε Z (ε * cos phi ^ 2) tmN := by unfold Fr z6_ap tmN; simp only [ev]; simp; ring_nf
  have tM0 : Fr phi (lam ^ 2) ε Z (ε * sin phi ^ 2) tmM := by unfold Fr z6_ap tmM; simp only [ev]; simp; ring_nf
  have Ab : |cos phi ^ 2 * lam ^ 2| ≤ 1 / 10 := by rw [abs_of_nonneg (by positivity)]; nlinarith
  have Bb : |sin phi ^ 2 * lam ^ 2| ≤ 1 / 10 := by rw [abs_of_nonneg (by positivity)]; nlinarith
  have tX0 : Fr phi (lam ^ 2) ε Z (polyX 0.16666666666666666666 0.05 0.02380952380952380952 (cos phi ^ 2 * lam ^ 2)
      (sin phi ^ 2 * lam ^ 2) (ε * cos phi ^ 2)) tX :=
    z6_st_X cx (tA0.scale cx Zm 6 (by norm_num) Ab z6_dec3 (by decide +kernel))
      (tA0.scale cx Zm 20 (by norm_num) Ab z6_dec5 (by decide +kernel))
      (tA0.scale cx Zm 42 (by norm_num) Ab z6_dec7 (by decide +kernel)) (tB0.scale cx Zm 6 (by norm_num) Bb z6_dec3 (by decide +kernel))
      (tB0.scale cx Zm 20 (by norm_num) Bb z6_dec5 (by decide +kernel)) (tB0.scale cx Zm 42 (by norm_num) Bb z6_dec7 (by decide +kernel)) tN0
  have tY0 : Fr phi (lam ^ 2) ε Z (polyY 0.08333333333333333333 0.03333333333333333333 0.01785714285714285714 (cos phi ^ 2 * lam ^ 2)
      (sin phi ^ 2 * lam ^ 2) (ε * cos phi ^ 2)) tYq :=
    z6_st_Yq cx (tA0.scale cx Zm 12 (by norm_num) Ab z6_dec4 (by decide +kernel))
      (tA0.scale cx Zm 30 (by norm_num) Ab z6_dec6 (by decide +kernel))
      (tA0.scale cx Zm 56 (by norm_num) Ab z6_dec8 (by decide +kernel)) (tB0.scale cx Zm 12 (by norm_num) Bb z6_dec4 (by decide +kernel))
      (tB0.scale cx Zm 30 (by norm_num) Bb z6_dec6 (by decide +kernel)) (tB0.scale cx Zm 56 (by norm_num) Bb z6_dec8 (by decide +kernel)) tN0
  set X := polyX 0.16666666666666666666 0.05 0.02380952380952380952 (cos phi ^ 2 * lam ^ 2) (sin phi ^ 2 * lam ^ 2) (ε * cos phi ^ 2) with hXd
  set Y := polyY 0.08333333333333333333 0.03333333333333333333 0.01785714285714285714 (cos phi ^ 2 * lam ^ 2) (sin phi ^ 2 * lam ^ 2)
    (ε * cos phi ^ 2) with hYd
  have Yb : |Y| ≤ 21 / 20 := (z6_ap.bound cx tY0 1040000 (by decide +kernel)).trans (by norm_num)
  have fw := z6_fwd_eq o hl hc
  rw [o1, o2, o3, o4, ← hXd, ← hYd] at fw
  obtain ⟨con, hcon⟩ : ∃ con, con = 1 - e * sin phi ^ 2 := ⟨_, rfl⟩
  have cp : 0 < con := by rw [hcon]; nlinarith
  rw [← hcon] at fw
  obtain ⟨ψ, t, hψ, hψt, dψ, tV⟩ := z6_arc_solve (G := (lam ^ 2 / 5040) ^ 2 * (lam ^ 2 / 5040 + ε / 5040) ^ 2) n0 hn en hcon hε w0 hw Yb
    (by ring) Zm
  have tT0 : ∃ t', ψ = phi + sin phi * cos phi * lam ^ 2 * (1 + ε * cos phi ^ 2) * t' / 2 ∧ Fr phi (lam ^ 2) ε Z t' tT := by
    by_cases hz : sin phi * cos phi * lam ^ 2 = 0
    · refine ⟨_, ?_, z6_ap.le cx (z6_ap.exact tT) tT (by decide +kernel)⟩
      rw [hψt, hz]; ring
    · obtain ⟨t1, t2⟩ := tV hz
      exact ⟨t, hψt, z6_st_T cx (tA0.over cx Zm 2 (by norm_num) Ab (by decide +kernel) (by norm_num))
        (tB0.over cx Zm 2 (by norm_num) Bb (by decide +kernel) (by norm_num))
        (tB0.over cx Zm 4 (by norm_num) Bb (by decide +kernel) (by norm_num)) tN0 tM0 tY0 t1 t2⟩
  obtain ⟨t', hψt', tT1⟩ := tT0
  obtain ⟨p, hpd⟩ : ∃ p, p = Meridian.inverse (Meridian.new ell.n) (Meridian.forward (Meridian.new ell.n) ψ) := ⟨_, rfl⟩
  have h1 : |p - ψ| ≤ 45 / 10 ^ 17 := by
    rw [hpd]
    refine (flat_meridian_back (by rw [abs_of_nonneg n0]; linarith) ψ).trans ?_
    rw [abs_of_nonneg n0]
    calc 3500 * ell.n ^ 7 ≤ 3500 * (1 / 500) ^ 7 := by gcongr
      _ ≤ _ := by norm_num
  obtain ⟨r1, r2, r3, r4⟩ := z6_foot_back (φ1 := p) c0 e0 e1 hcon hε rfl hw hZ Z1 hψt' dψ h1 tT1 tX0 rfl rfl
  have pb : |p| < π / 2 := by
    have hpi := pi_gt_three
    have q1 : |p| ≤ π / 2 + 1 := by
      have a1 := abs_add_le (p - ψ) (ψ - phi)
      have a2 := abs_add_le (p - ψ + (ψ - phi)) phi
      rw [show p - ψ + (ψ - phi) + phi = p by ring] at a2
      have : (45 : ℝ) / 10 ^ 17 ≤ 1 / 2 := by norm_num
      linarith
    by_contra h
    rw [not_lt] at h
    have := cos_nonpos_of_pi_div_two_le_of_le h (by linarith : |p| ≤ π + π / 2)
    rw [cos_abs] at this
    linarith
  have cb : 1 / 10 ^ 8 ≤ cos p := by
    have : (1 : ℝ) / 10 ^ 8 ≤ 1 / 2 * (1 / 10 ^ 6) := by norm_num
    linarith
  refine ⟨_, _, _, _, fw, z6_inv_eq o (p := p) ?_ pb cb, ?_, ?_⟩
  · rw [o3, o4, mul_div_cancel_left₀ _ hk, hpd, hψ]
    congr 1; ring
  · have x1 : k0 * (cos phi * lam / √con) * X * √(1 - o.es * sin p ^ 2) / o.k0 = cos phi * lam / √con * X * √(1 - e * sin p ^ 2) := by
      rw [o1, o4]; field_simp
    rw [x1, o2]
    refine r3.trans (le_of_eq ?_)
    unfold lonOff
    rw [← he, ← hε, hZ]
    ring
  · have x1 : k0 * (cos phi * lam / √con) * X * √(1 - o.es * sin p ^ 2) / o.k0 = cos phi * lam / √con * X * √(1 - e * sin p ^ 2) := by
      rw [o1, o4]; field_simp
    rw [x1, o1, o2]
    refine r4.trans (le_of_eq ?_)
    unfold latOff
    rw [← he, ← hε]
    ring

/-- Within `0.0524` rad (3.002°, more than half a zone of 6°) of the central meridian and `3/2` rad (85.9°) of latitude, on an ellipsoid with
`es ≤ 0.0068` (WGS84, GRS80, International, Clarke 1866): `1e-11` rad for the longitude (0.07 mm) and `2e-12` rad for the latitude. -/
theorem z6_half_zone {es lam phi : ℝ} (e0 : 0 ≤ es) (e1 : es ≤ 0.0068) (hl : |lam| ≤ 0.0524) (hp : |phi| ≤ 3 / 2) :
    1 / 10 ^ 6 ≤ cos phi ∧ lonOff es lam phi ≤ 1 / 10 ^ 11 ∧ latOff es lam ≤ 2 / 10 ^ 12 := by
  have hpi := pi_gt_d4
  have c0 : 1 / 25 ≤ cos phi := by
    have h := one_sub_mul_le_cos (abs_nonneg phi) (by linarith : |phi| ≤ π / 2)
    rw [cos_abs] at h
    refine le_trans ?_ h
    have : 2 / π * |phi| ≤ 24 / 25 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; norm_num at hpi; linarith
    linarith
  have ce : 0 < 1 - es := by norm_num at e1; linarith
  have ε0 : 0 ≤ es / (1 - es) := by positivity
  have ε1 : es / (1 - es) ≤ 0.00685 := by rw [div_le_iff₀ ce]; norm_num at e1 ⊢; linarith
  have l0 := abs_nonneg lam
  have l2 : lam ^ 2 ≤ 0.0524 ^ 2 := by rw [← sq_abs]; gcongr
  have l4 : lam ^ 4 ≤ 0.0524 ^ 4 := by
    calc lam ^ 4 = (lam ^ 2) ^ 2 := by ring
      _ ≤ (0.0524 ^ 2) ^ 2 := by gcongr
      _ = _ := by norm_num
  have l6 : lam ^ 6 ≤ 0.0524 ^ 6 := by
    calc lam ^ 6 = (lam ^ 2) ^ 3 := by ring
      _ ≤ (0.0524 ^ 2) ^ 3 := by gcongr
      _ = _ := by norm_num
  have l4' : 0 ≤ lam ^ 4 := by positivity
  have l6' : 0 ≤ lam ^ 6 := by positivity
  refine ⟨le_trans (by norm_num) c0, ?_, ?_⟩
  · unfold lonOff
    have c1 : 0 ≤ cos phi := by linarith
    refine le_trans (b := 0.0524 * (0.0524 ^ 4 * (3 / 10 * 0.0524 ^ 4 + 1 / 3 * (0.0524 ^ 2 * 0.00685) + 3 / 10 * 0.00685 ^ 2) +
      2 / 10 ^ 15 / (1 / 25))) ?_ (by norm_num)
    gcongr
  · unfold latOff
    calc _ ≤ (0.0524 : ℝ) ^ 6 * (0.00685 / 100 + 0.0524 ^ 4 / 10 + 3 / 10 * (0.0524 ^ 2 * 0.00685) + 5 / 12 * 0.00685 ^ 2) + 1 / 10 ^ 15 := by
          gcongr
      _ ≤ _ := by norm_num

end ProjModel.Z6TmercApprox

namespace ProjModel

open LotC Real Gen Gen.engine Z6TmercApprox

/-- There and back through a step: the height and the time come back exactly, the longitude within `E` rad of itself up to `k` z6_whole turns, the
latitude within `F` rad. With `+over`, `k = 0`; without it, what comes back is in the turn around 0. -/
def Z6Within (st : Step ℝ) (f : Frame ℝ) (c d : Coord ℝ) (E F : ℝ) : Prop :=
  ∃ (x' phi' : ℝ) (k : ℤ), st.inverse d = .ok { c with x := x', y := phi' } ∧ |x' - (c.x + 2 * π * k)| ≤ E ∧ |phi' - c.y| ≤ F ∧
    (f.over = true → k = 0) ∧ (f.over = false → |x'| < π + 1.0e-12)

/-- The step that the approximate algorithm gives, in any frame without `+geoc`: any `+lon_0`, `+pm`, `+lon_wrap`, with or without `+over`.
`z3_lam f c.x` is the longitude from the central meridian. -/
theorem z6_classic_approx (f : Frame ℝ) (he : f.earth.Valid) (hn : f.earth.n ≤ 1 / 500) (hk : f.k0 ≠ 0)
    (hu : f.fr_meter * f.to_meter = 1) (hv : f.vfr_meter * f.vto_meter = 1) (hr : f.prepare = .Run) (hg : f.geoc = false)
    (c d : Coord ℝ) (hy : |c.y| ≤ π / 2) (hc : 1 / 10 ^ 6 ≤ cos c.y) (hl : |z3_lam f c.x| ≤ 1 / 5) (ok : (classic_approx f).forward c = .ok d) :
    Z6Within (classic_approx f) f c d (lonOff f.earth.es (z3_lam f c.x) c.y) (latOff f.earth.es (z3_lam f c.x)) := by
  obtain ⟨X, Y, lam', phi', f1, f2, e1, e2⟩ := z6_kernel_back f.earth he hn 0.0 f.phi0 f.k0 0.0 0.0 hk hl hy hc
  obtain ⟨K, hK⟩ : ∃ K, K = tmerc_approx.ApproxTmerc.from_radians f.earth 0.0 f.phi0 f.k0 0.0 0.0 := ⟨_, rfl⟩
  have es : classic_approx f = classic_step f K.toKernel := by rw [hK]; rfl
  rw [← hK] at f1 f2
  rw [es] at ok ⊢
  obtain ⟨x', k, inv, near, h1, h2⟩ := z6_back f (by rw [mul_comm]; exact he.ra) hu hv hr hg K.toKernel c d hy ok lam' phi' (by
    intro x y h
    have kf : K.toKernel.forward (z3_lam f c.x) c.y = .ok (X, Y) := by
      show Except.mapError _ (tmerc_approx.ApproxTmerc.fwd_unit K _ c.y) = _
      rw [f1]; rfl
    rw [kf] at h
    cases h
    show Except.ok (tmerc_approx.ApproxTmerc.inv_unit K X Y) = _
    rw [f2])
  exact ⟨x', phi', k, inv, by rw [near]; exact e1, e2, h1, h2⟩

/-- `+approx`, without `+algo`, is the approximate algorithm. -/
theorem z6_algo (params : Params) (h : Params.flag (α := ℝ) params "algo" = false) (ha : Params.is_on (α := ℝ) params "approx" = true) :
    tmerc_algo (α := ℝ) params = .ok .Evenden := by
  unfold tmerc_algo
  simp [h, ha, bind, Except.bind, pure, Except.pure]

/-- `+proj=tmerc +approx` (or `+algo=evenden_snyder`) on an ellipsoid, from the parameters. -/
theorem z6_tmerc_approx (params : Params) (f : Frame ℝ) (st : Step ℝ) (hf : Frame.from_params params = .ok f)
    (hb : build_tmerc params f = .ok st) (ha : tmerc_algo (α := ℝ) params = .ok .Evenden) (hes : f.earth.es ≠ 0)
    (hn : f.earth.n ≤ 1 / 500) (hg : f.geoc = false) (c d : Coord ℝ) (hy : |c.y| ≤ π / 2) (hc : 1 / 10 ^ 6 ≤ cos c.y)
    (hl : |z3_lam f c.x| ≤ 1 / 5) (ok : st.forward c = .ok d) :
    Z6Within st f c d (lonOff f.earth.es (z3_lam f c.x) c.y) (latOff f.earth.es (z3_lam f c.x)) := by
  obtain ⟨v, hk, -, -, hu, hv, -, -, hr⟩ := Frame.from_params_sound params f hf
  have z : ¬ Num.eq (ellipsoid.Ellipsoid.es' (α := ℝ) f.earth) (0.0 : ℝ) := by
    rw [num_eq]; show ¬ f.earth.es = 0.0
    rw [show (0.0 : ℝ) = 0 by norm_num]; exact hes
  unfold build_tmerc at hb
  simp only [ha, bind, Except.bind, pure, Except.pure] at hb
  erw [if_neg z] at hb
  cases hb
  exact z6_classic_approx f v hn (ne_of_gt hk) hu hv hr hg c d hy hc hl ok

/-- `+proj=utm +approx` from the parameters: `lam0` and `y0` are the central meridian and the false northing of the zone. -/
theorem z6_utm_approx (params : Params) (f : Frame ℝ) (st : Step ℝ) (hf : Frame.from_params params = .ok f)
    (hb : build_utm params f = .ok st) (ha : tmerc_algo (α := ℝ) params = .ok .Evenden) (hn : f.earth.n ≤ 1 / 500) (hg : f.geoc = false) :
    ∃ lam0 y0 : ℝ, st = classic_approx { f with lam0 := lam0, phi0 := 0, k0 := 0.9996, x0 := 500000.0, y0 := y0 } ∧
      ∀ c d : Coord ℝ, |c.y| ≤ π / 2 → 1 / 10 ^ 6 ≤ cos c.y → |z3_lam { f with lam0 := lam0 } c.x| ≤ 1 / 5 → st.forward c = .ok d →
        Z6Within st { f with lam0 := lam0 } c d (lonOff f.earth.es (z3_lam { f with lam0 := lam0 } c.x) c.y)
          (latOff f.earth.es (z3_lam { f with lam0 := lam0 } c.x)) := by
  obtain ⟨v, -, -, -, hu, hv, -, -, hr⟩ := Frame.from_params_sound params f hf
  have b : ∃ lam0 y0 : ℝ, st = classic_approx { f with lam0 := lam0, phi0 := 0, k0 := 0.9996, x0 := 500000.0, y0 := y0 } := by
    have z : (0.0 : ℝ) = 0 := by norm_num
    unfold build_utm at hb
    simp only [ha, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hb
    repeat' split at hb
    all_goals first
      | (cases hb; done)
      | (cases hb; exact ⟨_, _, by rw [z]⟩)
  obtain ⟨lam0, y0, rfl⟩ := b
  exact ⟨lam0, y0, rfl, fun c d hy hc hl ok => z6_classic_approx
    { f with lam0 := lam0, phi0 := 0, k0 := 0.9996, x0 := 500000.0, y0 := y0 } v hn (by norm_num) hu hv hr hg c d hy hc hl ok⟩

/-- **The half zone.** `+proj=utm +approx` on an ellipsoid with `es ≤ 0.0068`, for a point within `0.0524` rad (3.002°) of the central meridian
of the zone and `3/2` rad (85.9°) of latitude: there and back within `1e-11` rad of longitude and `2e-12` rad of latitude. -/
theorem z6_utm_approx_zone (params : Params) (f : Frame ℝ) (st : Step ℝ) (hf : Frame.from_params params = .ok f)
    (hb : build_utm params f = .ok st) (ha : tmerc_algo (α := ℝ) params = .ok .Evenden) (hn : f.earth.n ≤ 1 / 500)
    (hes : f.earth.es ≤ 0.0068) (hg : f.geoc = false) :
    ∃ lam0 y0 : ℝ, st = classic_approx { f with lam0 := lam0, phi0 := 0, k0 := 0.9996, x0 := 500000.0, y0 := y0 } ∧
      ∀ c d : Coord ℝ, |c.y| ≤ 3 / 2 → |z3_lam { f with lam0 := lam0 } c.x| ≤ 0.0524 → st.forward c = .ok d →
        Z6Within st { f with lam0 := lam0 } c d (1 / 10 ^ 11) (2 / 10 ^ 12) := by
  obtain ⟨v, -⟩ := Frame.from_params_sound params f hf
  obtain ⟨lam0, y0, e, h⟩ := z6_utm_approx params f st hf hb ha hn hg
  refine ⟨lam0, y0, e, fun c d hy hl ok => ?_⟩
  have hpi := Real.pi_gt_d4
  obtain ⟨b0, b1, b2⟩ := z6_half_zone (by rw [v.es]; positivity) hes hl hy
  obtain ⟨x', p', k, i1, i2, i3, i4⟩ := h c d (hy.trans (by norm_num at hpi; linarith)) b0 (hl.trans (by norm_num)) ok
  exact ⟨x', p', k, i1, i2.trans b1, i3.trans b2, i4⟩

end ProjModel
