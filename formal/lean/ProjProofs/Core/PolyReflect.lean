import ProjProofs.Core.SeriesRoundTrip

/-! # Polynomials in two variables, compared at one point

`left` of twelve polynomials has some four hundred terms; `ring` writes a proof as large as the calculation. Here two
expressions are compared at one place of whole numbers, so far apart that the digits of the answer are the coefficients:
the kernel does some thousand products of whole numbers. The polynomials themselves are lists that no one computes. -/

namespace ProjModel.Gen.projmath.Reflect

/-- The sum, term by term, of two lists of coefficients. -/
def addL {R : Type} (add : R → R → R) : List R → List R → List R
  | [], m => m
  | a :: l, [] => a :: l
  | a :: l, b :: m => add a b :: addL add l m

/-- The product of two lists of coefficients. -/
def mulL {R : Type} (add mul : R → R → R) (zero : R) : List R → List R → List R
  | [], _ => []
  | a :: l, m => addL add (m.map (mul a)) (zero :: mulL add mul zero l m)

/-- The value at `x`, each coefficient having the value `e`. -/
def evL {R S : Type} [CommRing S] (e : R → S) (x : S) : List R → S
  | [] => 0
  | a :: l => e a + x * evL e x l

section
variable {R S : Type} [CommRing S] (add mul : R → R → R) (zero : R) (e : R → S) (x : S)

theorem evL_add (h : ∀ a b, e (add a b) = e a + e b) (l m : List R) :
    evL e x (addL add l m) = evL e x l + evL e x m := by
  induction l generalizing m with
  | nil => simp [addL, evL]
  | cons a l ih =>
    cases m with
    | nil => simp [addL, evL]
    | cons b m => simp only [addL, evL, h, ih]; ring

theorem evL_map (h : ∀ a b, e (mul a b) = e a * e b) (a : R) (m : List R) :
    evL e x (m.map (mul a)) = e a * evL e x m := by
  induction m with
  | nil => simp [evL]
  | cons b m ih => simp only [List.map_cons, evL, h, ih]; ring

theorem evL_mul (ha : ∀ a b, e (add a b) = e a + e b) (hm : ∀ a b, e (mul a b) = e a * e b) (h0 : e zero = 0)
    (l m : List R) : evL e x (mulL add mul zero l m) = evL e x l * evL e x m := by
  induction l with
  | nil => simp [mulL, evL]
  | cons a l ih => simp only [mulL, evL_add add e x ha, evL_map mul e x hm, evL, h0, ih]; ring

theorem evL_zero (l : List R) (h : ∀ a ∈ l, e a = 0) : evL e x l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [evL, h a (List.mem_cons_self ..), ih fun b hb => h b (List.mem_cons_of_mem _ hb)]; ring

end

/-! ## The size of the coefficients -/

/-- The sum of the weights. -/
def sumL {R : Type} (w : R → ℕ) (l : List R) : ℕ := (l.map w).sum

section
variable {R : Type} (add mul : R → R → R) (zero : R) (w : R → ℕ)

theorem sumL_add (h : ∀ a b, w (add a b) ≤ w a + w b) (l m : List R) : sumL w (addL add l m) ≤ sumL w l + sumL w m := by
  induction l generalizing m with
  | nil => simp [addL, sumL]
  | cons a l ih =>
    cases m with
    | nil => simp [addL, sumL]
    | cons b m =>
      have := ih m
      have := h a b
      simp only [addL, sumL, List.map_cons, List.sum_cons] at *
      omega

theorem sumL_map (h : ∀ a b, w (mul a b) ≤ w a * w b) (a : R) (m : List R) :
    sumL w (m.map (mul a)) ≤ w a * sumL w m := by
  induction m with
  | nil => simp [sumL]
  | cons b m ih =>
    have := h a b
    simp only [sumL, List.map_cons, List.sum_cons, Nat.mul_add] at *
    omega

theorem sumL_mul (ha : ∀ a b, w (add a b) ≤ w a + w b) (hm : ∀ a b, w (mul a b) ≤ w a * w b) (h0 : w zero = 0)
    (l m : List R) : sumL w (mulL add mul zero l m) ≤ sumL w l * sumL w m := by
  induction l with
  | nil => simp [mulL, sumL]
  | cons a l ih =>
    refine (sumL_add add w ha _ _).trans ?_
    have h1 := sumL_map mul w hm a m
    have h2 : sumL w (zero :: mulL add mul zero l m) = sumL w (mulL add mul zero l m) := by simp [sumL, h0]
    have h3 : sumL w (a :: l) = w a + sumL w l := by simp [sumL]
    rw [h2, h3, Nat.add_mul]
    omega

theorem length_add (l m : List R) : (addL add l m).length ≤ max l.length m.length := by
  induction l generalizing m with
  | nil => simp [addL]
  | cons a l ih =>
    cases m with
    | nil => simp [addL]
    | cons b m => have := ih m; simp only [addL, List.length_cons]; omega

theorem length_mul (l m : List R) : (mulL add mul zero l m).length ≤ l.length + m.length := by
  induction l with
  | nil => simp [mulL]
  | cons a l ih =>
    refine (length_add add _ _).trans ?_
    simp only [List.length_map, List.length_cons]
    omega

end

/-- A polynomial in `n` whose coefficients are polynomials in `c`, over the whole numbers. -/
abbrev Poly := List (List ℤ)

def addP : Poly → Poly → Poly := addL (addL (· + ·))
def mulP : Poly → Poly → Poly := mulL (addL (· + ·)) (mulL (· + ·) (· * ·) 0) []

/-- The value of a polynomial. -/
def ev {S : Type} [CommRing S] (n c : S) : Poly → S := evL (evL (fun z : ℤ => (z : S)) c) n

/-- The sum of the absolute values of the coefficients. -/
def size : Poly → ℕ := sumL (sumL Int.natAbs)

section
variable {S : Type} [CommRing S] (n c : S)

theorem ev_add (p q : Poly) : ev n c (addP p q) = ev n c p + ev n c q :=
  evL_add _ _ _ (evL_add _ _ _ fun a b => Int.cast_add a b) p q

theorem ev_mul (p q : Poly) : ev n c (mulP p q) = ev n c p * ev n c q :=
  evL_mul _ _ _ _ _ (evL_add _ _ _ fun a b => Int.cast_add a b)
    (evL_mul _ _ _ _ _ (fun a b => Int.cast_add a b) (fun a b => Int.cast_mul a b) Int.cast_zero) rfl p q

theorem size_add (p q : Poly) : size (addP p q) ≤ size p + size q :=
  sumL_add _ _ (sumL_add _ _ Int.natAbs_add_le) p q

theorem size_mul (p q : Poly) : size (mulP p q) ≤ size p * size q :=
  sumL_mul _ _ _ _ (sumL_add _ _ Int.natAbs_add_le)
    (sumL_mul _ _ _ _ Int.natAbs_add_le (fun a b => (Int.natAbs_mul a b).le) rfl) rfl p q

/-- Every coefficient has at most `d` terms. -/
def Short (d : ℕ) (p : Poly) : Prop := ∀ l ∈ p, l.length ≤ d

theorem short_add {d : ℕ} {p q : Poly} (hp : Short d p) (hq : Short d q) : Short d (addP p q) := by
  induction p generalizing q with
  | nil => exact hq
  | cons a p ih =>
    cases q with
    | nil => exact hp
    | cons b q =>
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact (length_add _ _ _).trans (max_le (hp a (List.mem_cons_self ..)) (hq b (List.mem_cons_self ..)))
      · exact ih (fun l h => hp l (List.mem_cons_of_mem _ h)) (fun l h => hq l (List.mem_cons_of_mem _ h)) l hl

theorem short_mul {d k : ℕ} {p q : Poly} (hp : Short d p) (hq : Short k q) : Short (d + k) (mulP p q) := by
  induction p with
  | nil => intro l hl; cases hl
  | cons a p ih =>
    refine short_add ?_ ?_
    · intro l hl
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hl
      exact (length_mul _ _ _ _ _).trans (Nat.add_le_add (hp a (List.mem_cons_self ..)) (hq b hb))
    · intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact Nat.zero_le _
      · exact ih (fun l h => hp l (List.mem_cons_of_mem _ h)) l hl

end

/-! ## One point is enough -/

theorem small (X : ℕ) (l : List ℤ) (h : ∀ a ∈ l, a.natAbs < X) :
    (evL (fun z : ℤ => (Int.cast z : ℤ)) (X : ℤ) l).natAbs < X ^ l.length := by
  induction l with
  | nil => simp [evL]
  | cons a l ih =>
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [evL, List.length_cons, pow_succ]
    refine lt_of_le_of_lt (Int.natAbs_add_le _ _) ?_
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    have h3 : X * (evL (fun z : ℤ => (Int.cast z : ℤ)) (X : ℤ) l).natAbs + X ≤ X * X ^ l.length := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left X h2
    rw [Int.cast_id, Nat.mul_comm (X ^ l.length)]
    omega

theorem first_zero {X : ℕ} {a r : ℤ} (h : a.natAbs < X) (z : a + X * r = 0) : a = 0 ∧ r = 0 := by
  have d : (X : ℤ) ∣ a := ⟨-r, by linarith⟩
  have a0 : a = 0 := Int.eq_zero_of_abs_lt_dvd d (by rw [Int.abs_eq_natAbs]; exact_mod_cast h)
  refine ⟨a0, ?_⟩
  rw [a0, zero_add] at z
  have X0 : (X : ℤ) ≠ 0 := by omega
  exact (mul_eq_zero.mp z).resolve_left X0

/-- A polynomial with coefficients under `X` that is nothing at `c = X`, `n = X ^ d` is nothing everywhere. -/
theorem nothing (X d : ℕ) (p : Poly) (hs : size p < X) (hd : Short d p) (h : ev ((X ^ d : ℕ) : ℤ) (X : ℤ) p = 0) :
    ∀ l ∈ p, ∀ a ∈ l, a = 0 := by
  have inner : ∀ l : List ℤ, (∀ a ∈ l, a.natAbs < X) → evL (fun z : ℤ => (Int.cast z : ℤ)) (X : ℤ) l = 0 → ∀ a ∈ l, a = 0 := by
    intro l
    induction l with
    | nil => intro _ _ a ha; cases ha
    | cons b l ih =>
      intro hb z a ha
      rw [evL, Int.cast_id] at z
      obtain ⟨z1, z2⟩ := first_zero (hb b (List.mem_cons_self ..)) z
      rcases List.mem_cons.mp ha with rfl | ha
      · exact z1
      · exact ih (fun c hc => hb c (List.mem_cons_of_mem _ hc)) z2 a ha
  have low : ∀ l ∈ p, ∀ a ∈ l, a.natAbs < X := by
    intro l hl a ha
    have h1 : a.natAbs ≤ sumL Int.natAbs l := List.le_sum_of_mem (List.mem_map_of_mem ha)
    have h2 : sumL Int.natAbs l ≤ size p := List.le_sum_of_mem (List.mem_map_of_mem hl)
    omega
  have X0 : 0 < X := by omega
  clear hs
  induction p with
  | nil => intro l hl; cases hl
  | cons b p ih =>
    have hb := small X b (low b (List.mem_cons_self ..))
    have hb' := hb.trans_le (Nat.pow_le_pow_right X0 (hd b (List.mem_cons_self ..)))
    obtain ⟨z1, z2⟩ := first_zero hb' h
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact inner _ (low _ (List.mem_cons_self ..)) z1
    · exact ih (fun l h => hd l (List.mem_cons_of_mem _ h)) z2 (fun l h => low l (List.mem_cons_of_mem _ h)) l hl

/-! ## Expressions -/

/-- An expression in `n` and `c`. -/
inductive E where
  | q (v : ℚ)
  | n
  | c
  | add (a b : E)
  | sub (a b : E)
  | mul (a b : E)
  | pow (a : E) (k : ℕ)
  | terms (l : List (ℤ × ℕ × ℕ))

/-- The value of an expression. -/
noncomputable def E.val (x y : ℝ) : E → ℝ
  | .q v => v
  | .n => x
  | .c => y
  | .add a b => a.val x y + b.val x y
  | .sub a b => a.val x y - b.val x y
  | .mul a b => a.val x y * b.val x y
  | .pow a k => a.val x y ^ k
  | .terms l => evalList l x y

/-- The denominator of an expression. -/
def E.den : E → ℕ
  | .q v => v.den
  | .add a b => Nat.lcm a.den b.den
  | .sub a b => Nat.lcm a.den b.den
  | .mul a b => a.den * b.den
  | .pow a k => a.den ^ k
  | _ => 1

/-- The value at `x`, `y` of the numerator. -/
def E.at (x y : ℤ) : E → ℤ
  | .q v => v.num
  | .n => x
  | .c => y
  | .add a b => (Nat.lcm a.den b.den / a.den : ℕ) * a.at x y + (Nat.lcm a.den b.den / b.den : ℕ) * b.at x y
  | .sub a b => (Nat.lcm a.den b.den / a.den : ℕ) * a.at x y - (Nat.lcm a.den b.den / b.den : ℕ) * b.at x y
  | .mul a b => a.at x y * b.at x y
  | .pow a k => a.at x y ^ k
  | .terms l => l.foldr (fun t r => t.1 * (x ^ t.2.1 * y ^ t.2.2) + r) 0

/-- A bound of the sum of the absolute values of the coefficients of the numerator. -/
def E.big : E → ℕ
  | .q v => v.num.natAbs
  | .n => 1
  | .c => 1
  | .add a b => Nat.lcm a.den b.den / a.den * a.big + Nat.lcm a.den b.den / b.den * b.big
  | .sub a b => Nat.lcm a.den b.den / a.den * a.big + Nat.lcm a.den b.den / b.den * b.big
  | .mul a b => a.big * b.big
  | .pow a k => a.big ^ k
  | .terms l => l.foldr (fun t r => t.1.natAbs + r) 0

/-- A bound of the number of terms in `c`. -/
def E.long : E → ℕ
  | .q _ => 1
  | .n => 1
  | .c => 2
  | .add a b => max a.long b.long
  | .sub a b => max a.long b.long
  | .mul a b => a.long + b.long
  | .pow a k => 1 + k * a.long
  | .terms l => l.foldr (fun t r => max (t.2.2 + 1) r) 0

/-- What the numerator `p` of `e` has to be. -/
def Numerator (e : E) (p : Poly) : Prop := e.den ≠ 0 ∧ (∀ x y : ℝ, ev x y p / e.den = e.val x y) ∧
  (∀ x y : ℤ, ev x y p = e.at x y) ∧ size p ≤ e.big ∧ Short e.long p

theorem scaled (k : ℤ) (p : Poly) (d : ℕ) (hd : Short d p) : ∃ q : Poly, (∀ x y : ℝ, ev x y q = k * ev x y p) ∧
    (∀ x y : ℤ, ev x y q = k * ev x y p) ∧ size q ≤ k.natAbs * size p ∧ Short d q := by
  refine ⟨p.map (List.map (k * ·)), ?_, ?_, ?_, ?_⟩
  · intro x y
    induction p with
    | nil => simp [ev, evL]
    | cons l p ih =>
      have h := evL_map (· * ·) (fun z : ℤ => (z : ℝ)) y (fun a b => Int.cast_mul a b) k l
      rw [List.map_cons, ev, evL, ← ev, ih fun l h => hd l (List.mem_cons_of_mem _ h), h, ev, evL]; ring
  · intro x y
    induction p with
    | nil => simp [ev, evL]
    | cons l p ih =>
      have h := evL_map (· * ·) (fun z : ℤ => (Int.cast z : ℤ)) y (fun a b => Int.cast_mul a b) k l
      rw [List.map_cons, ev, evL, ← ev, ih fun l h => hd l (List.mem_cons_of_mem _ h), h, ev, evL, Int.cast_id]; ring
  · clear hd
    induction p with
    | nil => simp [size, sumL]
    | cons l p ih =>
      have h := sumL_map (· * ·) Int.natAbs (fun a b => (Int.natAbs_mul a b).le) k l
      have e : size (l :: p) = sumL Int.natAbs l + size p := by simp [size, sumL]
      have e' : size ((l :: p).map (List.map (k * ·))) = sumL Int.natAbs (l.map (k * ·)) + size (p.map (List.map (k * ·))) := by
        simp [size, sumL]
      rw [e, e', Nat.mul_add]
      omega
  · intro l hl
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
    rw [List.length_map]; exact hd m hm

theorem joined (a b : E) (p q : Poly) (hp : Numerator a p) (hq : Numerator b q) (s : ℤ) (hs : s.natAbs = 1) :
    ∃ r : Poly, (∀ x y : ℝ, ev x y r / (Nat.lcm a.den b.den : ℕ) = a.val x y + s * b.val x y) ∧
      (∀ x y : ℤ, ev x y r = (Nat.lcm a.den b.den / a.den : ℕ) * a.at x y + s * ((Nat.lcm a.den b.den / b.den : ℕ) * b.at x y)) ∧
      size r ≤ Nat.lcm a.den b.den / a.den * a.big + Nat.lcm a.den b.den / b.den * b.big ∧ Short (max a.long b.long) r := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := hp
  obtain ⟨q1, q2, q3, q4, q5⟩ := hq
  obtain ⟨u, hu⟩ := Nat.dvd_lcm_left a.den b.den
  obtain ⟨v, hv⟩ := Nat.dvd_lcm_right a.den b.den
  have hl : Nat.lcm a.den b.den ≠ 0 := Nat.lcm_ne_zero p1 q1
  have qu : Nat.lcm a.den b.den / a.den = u := by rw [hu]; exact Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero p1)
  have qv : Nat.lcm a.den b.den / b.den = v := by rw [hv]; exact Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero q1)
  obtain ⟨r1, a1, a2, a3, a4⟩ := scaled u p _ p5
  obtain ⟨r2, b1, b2, b3, b4⟩ := scaled (s * v) q _ q5
  refine ⟨addP r1 r2, ?_, ?_, ?_, short_add (fun l h => (a4 l h).trans (le_max_left ..)) fun l h => (b4 l h).trans (le_max_right ..)⟩
  · intro x y
    have a0 : (a.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p1
    have b0 : (b.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q1
    have l0 : (Nat.lcm a.den b.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl
    have la : (Nat.lcm a.den b.den : ℝ) = a.den * u := by exact_mod_cast hu
    have lb : (Nat.lcm a.den b.den : ℝ) = b.den * v := by exact_mod_cast hv
    rw [ev_add, a1, b1, ← p2, ← q2, add_div]
    push_cast
    congr 1
    · rw [div_eq_div_iff l0 a0, la]; ring
    · rw [← mul_div_assoc, div_eq_div_iff l0 b0, lb]; ring
  · intro x y; rw [ev_add, a2, b2, p3, q3, qu, qv]; push_cast; ring
  · refine (size_add r1 r2).trans (Nat.add_le_add ?_ ?_)
    · rw [qu]; exact (a3.trans_eq (by rw [Int.natAbs_natCast])).trans (Nat.mul_le_mul_left u p4)
    · rw [qv]
      exact (b3.trans_eq (by rw [Int.natAbs_mul, hs, one_mul, Int.natAbs_natCast])).trans (Nat.mul_le_mul_left v q4)

theorem evL_shift {R S : Type} [CommRing S] (e : R → S) (x : S) (z : R) (hz : e z = 0) (k : ℕ) (a : R) :
    evL e x (List.replicate k z ++ [a]) = x ^ k * e a := by
  induction k with
  | zero => simp [evL]
  | succ k ih => rw [List.replicate_succ, List.cons_append, evL, hz, ih, pow_succ]; ring

theorem numerator (e : E) : ∃ p, Numerator e p := by
  induction e with
  | q v =>
    refine ⟨[[v.num]], v.den_ne_zero, fun x y => ?_, fun x y => ?_, ?_, ?_⟩
    · simp only [E.den, E.val, ev, evL, mul_zero, add_zero]; exact (Rat.cast_def v).symm
    · simp [E.at, ev, evL]
    · simp [size, sumL, E.big]
    · simp [Short, E.long]
  | n => refine ⟨[[], [1]], ?_, fun x y => ?_, fun x y => ?_, ?_, ?_⟩ <;>
      simp [E.den, E.val, E.at, E.big, E.long, ev, evL, size, sumL, Short]
  | c => refine ⟨[[0, 1]], ?_, fun x y => ?_, fun x y => ?_, ?_, ?_⟩ <;>
      simp [E.den, E.val, E.at, E.big, E.long, ev, evL, size, sumL, Short]
  | add a b ha hb =>
    obtain ⟨p, hp⟩ := ha
    obtain ⟨q, hq⟩ := hb
    obtain ⟨r, r1, r2, r3, r4⟩ := joined a b p q hp hq 1 rfl
    exact ⟨r, Nat.lcm_ne_zero hp.1 hq.1, fun x y => by rw [E.den, r1, E.val]; simp, fun x y => by rw [r2, E.at]; simp, r3, r4⟩
  | sub a b ha hb =>
    obtain ⟨p, hp⟩ := ha
    obtain ⟨q, hq⟩ := hb
    obtain ⟨r, r1, r2, r3, r4⟩ := joined a b p q hp hq (-1) rfl
    exact ⟨r, Nat.lcm_ne_zero hp.1 hq.1, fun x y => by rw [E.den, r1, E.val]; push_cast; ring,
      fun x y => by rw [r2, E.at]; ring, r3, r4⟩
  | mul a b ha hb =>
    obtain ⟨p, p1, p2, p3, p4, p5⟩ := ha
    obtain ⟨q, q1, q2, q3, q4, q5⟩ := hb
    refine ⟨mulP p q, Nat.mul_ne_zero p1 q1, fun x y => ?_, fun x y => ?_, (size_mul p q).trans (Nat.mul_le_mul p4 q4),
      short_mul p5 q5⟩
    · rw [E.val, ← p2, ← q2, E.den, ev_mul, Nat.cast_mul, mul_div_mul_comm]
    · rw [ev_mul, p3, q3, E.at]
  | pow a k ha =>
    obtain ⟨p, p1, p2, p3, p4, p5⟩ := ha
    induction k with
    | zero => refine ⟨[[1]], ?_, fun x y => ?_, fun x y => ?_, ?_, ?_⟩ <;>
        simp [E.den, E.val, E.at, E.big, E.long, ev, evL, size, sumL, Short]
    | succ k ih =>
      obtain ⟨q, q1, q2, q3, q4, q5⟩ := ih
      refine ⟨mulP q p, pow_ne_zero _ p1, fun x y => ?_, fun x y => ?_, ?_, ?_⟩
      · have := q2 x y
        rw [E.val, E.den, Nat.cast_pow] at this
        rw [E.val, E.den, Nat.cast_pow, ev_mul, pow_succ, mul_div_mul_comm, this, p2, pow_succ]
      · rw [ev_mul, q3, p3, E.at, E.at, pow_succ]
      · refine (size_mul q p).trans ((Nat.mul_le_mul q4 p4).trans_eq ?_)
        rw [E.big, E.big, pow_succ]
      · intro l hl
        refine (short_mul q5 p5 l hl).trans_eq ?_
        rw [E.long, E.long]; ring
  | terms l =>
    induction l with
    | nil => refine ⟨[], ?_, fun x y => ?_, fun x y => ?_, ?_, ?_⟩ <;>
        simp [E.den, E.val, E.at, E.big, E.long, ev, evL, size, sumL, Short, evalList]
    | cons t l ih =>
      obtain ⟨q, q1, q2, q3, q4, q5⟩ := ih
      refine ⟨addP (List.replicate t.2.1 [] ++ [List.replicate t.2.2 0 ++ [t.1]]) q, one_ne_zero, fun x y => ?_, fun x y => ?_,
        ?_, short_add ?_ ?_⟩
      · have h := q2 x y
        simp only [E.den, E.val, Nat.cast_one, div_one] at h ⊢
        rw [ev_add, h]
        unfold ev
        rw [evL_shift (evL (fun z : ℤ => (z : ℝ)) y) x [] rfl, evL_shift (fun z : ℤ => (z : ℝ)) y 0 Int.cast_zero]
        simp only [evalList, List.map_cons, List.sum_cons]
        ring
      · rw [ev_add, q3]
        unfold ev
        rw [evL_shift (evL (fun z : ℤ => (Int.cast z : ℤ)) y) x [] rfl, evL_shift (fun z : ℤ => (Int.cast z : ℤ)) y 0 Int.cast_zero]
        simp only [E.at, List.foldr_cons, Int.cast_id]
        ring
      · refine (size_add _ q).trans ?_
        rw [E.big, List.foldr_cons, ← E.big]
        refine Nat.add_le_add (le_of_eq ?_) q4
        simp [size, sumL, List.sum_replicate]
      · intro m hm
        rcases List.mem_append.mp hm with hm | hm
        · rw [(List.mem_replicate.mp hm).2]; exact Nat.zero_le _
        · rw [List.mem_singleton.mp hm]
          simp [E.long]
      · intro m hm
        exact (q5 m hm).trans (by rw [E.long, E.long, List.foldr_cons]; exact le_max_right ..)

/-- **Two expressions that agree at one place far enough have one value everywhere.** -/
theorem same (a b : E) (h : (E.sub a b).at (((E.sub a b).big + 1) ^ (E.sub a b).long : ℕ) ((E.sub a b).big + 1 : ℕ) = 0)
    (x y : ℝ) : a.val x y = b.val x y := by
  obtain ⟨p, -, p2, p3, p4, p5⟩ := numerator (E.sub a b)
  have z := nothing _ _ p (Nat.lt_succ_of_le p4) p5 ((p3 _ _).trans h)
  have v := p2 x y
  have w : ev x y p = 0 := evL_zero _ _ _ fun l hl => evL_zero _ _ _ fun q hq => by rw [z l hl q hq, Int.cast_zero]
  rw [w, zero_div, E.val] at v
  linarith

/-! ## `left` -/

/-- The multiples of `sin 2φ` over `sin 2φ`, as polynomials of `c`. -/
def u2 : E := .mul (.q 2) .c
def u3 : E := .sub (.mul (.q 4) (.pow .c 2)) (.q 1)
def u4 : E := .sub (.mul (.q 8) (.pow .c 3)) (.mul (.q 4) .c)
def u5 : E := .add (.sub (.mul (.q 16) (.pow .c 4)) (.mul (.q 12) (.pow .c 2))) (.q 1)
def u6 : E := .add (.sub (.mul (.q 32) (.pow .c 5)) (.mul (.q 32) (.pow .c 3))) (.mul (.q 6) .c)

/-- What the first series moves, over `sin 2φ`. -/
def first (f1 f2 f3 f4 f5 f6 : E) : E :=
  .add (.add (.add (.add (.add f1 (.mul f2 u2)) (.mul f3 u3)) (.mul f4 u4)) (.mul f5 u5)) (.mul f6 u6)

/-- `left`, from what the first series moves, its double, and the square of what it turns. -/
def second (A t q g1 g2 g3 g4 g5 g6 : E) : E :=
  .add (.add (.add (.add (.add (.add A
    (.mul g1 (.add (.add (.sub (.q 1) (.mul q (.q (1 / 2)))) (.mul (.pow q 2) (.q (1 / 24))))
      (.mul .c (.mul t (.add (.sub (.q 1) (.mul q (.q (1 / 6)))) (.mul (.pow q 2) (.q (1 / 120)))))))))
    (.mul g2 (.add (.mul u2 (.add (.sub (.q 1) (.mul (.q 2) q)) (.mul (.q (2 / 3)) (.pow q 2))))
      (.mul (.sub (.mul (.q 2) (.pow .c 2)) (.q 1)) (.mul (.mul (.q 2) t) (.sub (.q 1) (.mul (.q (2 / 3)) q)))))))
    (.mul g3 (.add (.mul u3 (.sub (.q 1) (.mul (.q (9 / 2)) q)))
      (.mul (.sub (.mul (.q 4) (.pow .c 3)) (.mul (.q 3) .c)) (.mul (.mul (.q 3) t) (.sub (.q 1) (.mul (.q (3 / 2)) q)))))))
    (.mul g4 (.add (.mul u4 (.sub (.q 1) (.mul (.q 8) q)))
      (.mul (.add (.sub (.mul (.q 8) (.pow .c 4)) (.mul (.q 8) (.pow .c 2))) (.q 1)) (.mul (.q 4) t)))))
    (.mul g5 (.add u5 (.mul (.add (.sub (.mul (.q 16) (.pow .c 5)) (.mul (.q 20) (.pow .c 3))) (.mul (.q 5) .c))
      (.mul (.q 5) t)))))
    (.mul g6 u6)

/-- `left` as an expression of its twelve coefficients. -/
def leftE (f1 f2 f3 f4 f5 f6 g1 g2 g3 g4 g5 g6 : E) : E :=
  (fun t : E => second (first f1 f2 f3 f4 f5 f6) t (.mul (.sub (.q 1) (.pow .c 2)) (.pow t 2)) g1 g2 g3 g4 g5 g6)
    (.mul (.q 2) (first f1 f2 f3 f4 f5 f6))

theorem leftE_val (x y : ℝ) (f1 f2 f3 f4 f5 f6 g1 g2 g3 g4 g5 g6 : E) : (leftE f1 f2 f3 f4 f5 f6 g1 g2 g3 g4 g5 g6).val x y =
    left (f1.val x y) (f2.val x y) (f3.val x y) (f4.val x y) (f5.val x y) (f6.val x y) (g1.val x y) (g2.val x y)
      (g3.val x y) (g4.val x y) (g5.val x y) (g6.val x y) y := by
  unfold leftE
  obtain ⟨A, hA⟩ : ∃ A, A = (first f1 f2 f3 f4 f5 f6).val x y := ⟨_, rfl⟩
  dsimp only
  simp only [second, u2, u3, u4, u5, u6, E.val, ← hA]
  simp only [first, u2, u3, u4, u5, u6, E.val] at hA
  push_cast at hA ⊢
  unfold left
  dsimp only
  rw [← hA]
  generalize (1 - y ^ 2) * (2 * A) ^ 2 = q
  ring

/-- `n ^ k` times a polynomial of `n`, from its coefficients. -/
def coef (k : ℕ) (l : List ℚ) : E := .mul (.pow .n k) (l.foldr (fun q e => .add (.q q) (.mul .n e)) (.q 0))

/-- The sum of several lists of terms. -/
def total (l : List (List (ℤ × ℕ × ℕ))) : E := .terms l.flatten

theorem total_val (x y : ℝ) (l : List (List (ℤ × ℕ × ℕ))) :
    (total l).val x y = l.foldr (fun t r => evalList t x y + r) 0 := by
  induction l with
  | nil => simp [total, E.val, evalList]
  | cons t l ih =>
    rw [List.foldr_cons, ← ih]
    simp only [total, E.val, evalList, List.flatten_cons, List.map_append, List.sum_append]

end ProjModel.Gen.projmath.Reflect
