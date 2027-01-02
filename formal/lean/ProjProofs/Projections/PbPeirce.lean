import ProjProofs.Reals
import ProjModel.Gen.projections.peirce.s01

/-! # `peirce_q`: the quarter turns of the map, what is refused, the answers of the inverse -/

namespace ProjModel.Gen.projections.peirce

open Real

set_option linter.unusedSimpArgs false

private theorem zero : (0.0 : ℝ) = 0 := by norm_num
private theorem one : (1.0 : ℝ) = 1 := by norm_num
private theorem fracPi4 : (Rs.fracPi4 : ℝ) = π / 4 := by
  show π / (4.0 : ℝ) = π / 4
  norm_num

private noncomputable def far (v : ℝ) : Bool := decide (|v| > 1.00000000000001)

private theorem far_neg (v : ℝ) : far (-v) = far v := by unfold far; rw [abs_neg]

/-- `aacos` is the arc cosine; its flag is up exactly beyond the tolerance. -/
theorem pb_aacos (v : ℝ) : aacos v = (arccos v, decide (|v| > 1.00000000000001)) := by
  unfold aacos ONE_TOL
  simp only [num_abs, num_pi, num_acos, zero, one]
  by_cases h : 1 ≤ |v|
  · rw [ite_eq_left h]
    congr 1
    by_cases h0 : v < 0
    · rw [ite_eq_left h0, arccos_of_le_neg_one (by rw [abs_of_neg h0] at h; linarith)]
    · rw [ite_eq_right h0, arccos_of_one_le (by rwa [abs_of_nonneg (not_lt.mp h0)] at h)]
  · rw [ite_eq_right h]
    congr 1
    symm
    rw [decide_eq_false_iff_not]
    intro h2
    exact h (le_of_lt (lt_trans (by norm_num) h2))

/-- `aasin` is the arc sine; its flag is up exactly beyond the tolerance. -/
theorem pb_aasin (v : ℝ) : aasin v = (arcsin v, decide (|v| > 1.00000000000001)) := by
  unfold aasin ONE_TOL
  simp only [num_abs, fracPi2_real, num_asin, zero, one]
  by_cases h : 1 ≤ |v|
  · rw [ite_eq_left h]
    congr 1
    by_cases h0 : v < 0
    · rw [ite_eq_left h0, arcsin_of_le_neg_one (by rw [abs_of_neg h0] at h; linarith)]
    · rw [ite_eq_right h0, arcsin_of_one_le (by rwa [abs_of_nonneg (not_lt.mp h0)] at h)]
  · rw [ite_eq_right h]
    congr 1
    symm
    rw [decide_eq_false_iff_not]
    intro h2
    exact h (le_of_lt (lt_trans (by norm_num) h2))

private theorem cpp_max_eq (a b : ℝ) : cpp_max a b = max a b := by
  unfold cpp_max
  split
  · next h => rw [max_eq_right (le_of_lt h)]
  · next h => rw [max_eq_left (not_lt.mp h)]

private theorem cpp_min_eq (a b : ℝ) : cpp_min a b = min a b := by
  unfold cpp_min
  split
  · next h => rw [min_eq_right (le_of_lt h)]
  · next h => rw [min_eq_left (not_lt.mp h)]

/-! ## `conformal`, in closed form -/

private noncomputable def amp (c : ℝ) : ℝ := arcsin √(1 + min 0 c)
private noncomputable def bmp (c : ℝ) : ℝ := arcsin √|1 - max 0 c|

private theorem bmp_neg {c : ℝ} (hc : |c| ≤ 1) : bmp (-c) = amp c := by
  unfold amp bmp
  obtain ⟨h1, h2⟩ := abs_le.mp hc
  congr 2
  rcases le_total 0 c with h | h
  · rw [max_eq_left (by linarith), min_eq_left h]; norm_num
  · rw [max_eq_right (by linarith), min_eq_right h, abs_of_nonneg (by linarith)]; ring

private theorem amp_neg {c : ℝ} (hc : |c| ≤ 1) : amp (-c) = bmp c := by
  rw [← bmp_neg (by rwa [abs_neg]), neg_neg]

private theorem sqrt_flag {v : ℝ} (h : v ≤ 1) : decide (|√v| > 1.00000000000001) = false := by
  rw [decide_eq_false_iff_not, abs_of_nonneg (sqrt_nonneg v), not_lt]
  exact (sqrt_le_one.mpr h).trans (by norm_num)

private theorem amp_flag (c : ℝ) : decide (|√(1 + min 0 c)| > 1.00000000000001) = false :=
  sqrt_flag (by linarith [min_le_left 0 c])

private theorem bmp_flag {c : ℝ} (hc : |c| ≤ 1) : decide (|(√|1 - max 0 c|)| > 1.00000000000001) = false := by
  obtain ⟨h1, h2⟩ := abs_le.mp hc
  refine sqrt_flag (abs_le.mpr ⟨?_, ?_⟩)
  · linarith [max_le (zero_le_one) h2]
  · linarith [le_max_left 0 c]

private theorem arc_flag (cp s c : ℝ) (h1 : cp ^ 2 ≤ 1) (h2 : s ^ 2 + c ^ 2 = 1) :
    decide (|cp * (s + c) * RSQRT2| > 1.00000000000001) = false := by
  rw [decide_eq_false_iff_not, not_lt, abs_mul]
  have hR : |(RSQRT2 : ℝ)| = 0.7071067811865475244008443620 := by unfold RSQRT2; norm_num [abs_of_pos]
  have hb : |cp * (s + c)| ≤ 1.4142135623730951 := by
    refine abs_le_of_sq_le_sq (le_trans (b := 2) ?_ (by norm_num)) (by norm_num)
    rw [mul_pow]
    nlinarith [sq_nonneg (s - c), sq_nonneg (s + c), sq_nonneg cp]
  rw [hR]
  calc |cp * (s + c)| * 0.7071067811865475244008443620 ≤ 1.4142135623730951 * 0.7071067811865475244008443620 := by gcongr
    _ ≤ _ := by norm_num

private noncomputable def sg (b : Bool) (v : ℝ) : ℝ := if b then -v else v

private theorem conformal_form (lam phi : ℝ) : conformal lam phi =
    (let a := arccos (cos phi * (sin lam + cos lam) * RSQRT2)
     let b := arccos (cos phi * (sin lam - cos lam) * RSQRT2)
     (ell_int_5 (sg (decide (sin lam < 0)) (amp (cos (a + b)))), ell_int_5 (sg (decide (cos lam > 0)) (bmp (cos (a - b)))), false)) := by
  unfold conformal
  have f1 := arc_flag (cos phi) (sin lam) (cos lam) (cos_sq_le_one phi) (sin_sq_add_cos_sq lam)
  have f2 := arc_flag (cos phi) (sin lam) (-cos lam) (cos_sq_le_one phi) (by rw [neg_sq]; exact sin_sq_add_cos_sq lam)
  rw [← sub_eq_add_neg] at f2
  simp only [pb_aasin, pb_aacos, cpp_max_eq, cpp_min_eq, Id.run, zero, one, num_cos, num_sin, num_sqrt,
    num_abs, pure, Bool.or_false, amp_flag, bmp_flag (abs_cos_le_one _), f1, f2]
  unfold sg amp bmp
  by_cases h1 : sin lam < 0 <;> by_cases h2 : cos lam > 0 <;> simp [h1, h2]

private theorem ell_neg (t : ℝ) : ell_int_5 (-t) = -ell_int_5 t := by
  unfold ell_int_5
  simp only [neg_mul, mul_neg, neg_neg]
  rfl

private theorem ell_zero : ell_int_5 (0 : ℝ) = 0 := by
  have := ell_neg 0
  rw [neg_zero] at this
  linarith

private theorem amp_pi : amp (cos π) = 0 := by unfold amp; rw [cos_pi]; norm_num
private theorem bmp_zero : bmp (cos 0) = 0 := by unfold bmp; rw [cos_zero]; norm_num

private theorem sg_flip {u M : ℝ} (h : u = 0 → M = 0) : sg (decide (-u < 0)) M = -sg (decide (u < 0)) M := by
  unfold sg
  rcases lt_trichotomy u 0 with h1 | h1 | h1
  · simp [h1, not_lt.mpr (le_of_lt h1)]
  · simp [h1, h h1]
  · simp [h1, not_lt.mpr (le_of_lt h1)]

private theorem sg_flip' {u M : ℝ} (h : u = 0 → M = 0) : sg (decide (u > 0)) M = -sg (decide (u < 0)) M := by
  rw [← sg_flip h]
  congr 1
  simp

private theorem amp_edge {cp s c : ℝ} (h : s = 0) :
    amp (cos (arccos (cp * (s + c) * RSQRT2) + arccos (cp * (s - c) * RSQRT2))) = 0 := by
  rw [h, show cp * (0 - c) * RSQRT2 = -(cp * (0 + c) * RSQRT2) by ring, arccos_neg, add_sub_cancel]
  exact amp_pi

private theorem bmp_edge {cp s c : ℝ} (h : c = 0) :
    bmp (cos (arccos (cp * (s + c) * RSQRT2) - arccos (cp * (s - c) * RSQRT2))) = 0 := by
  rw [h, add_zero, sub_zero, sub_self]
  exact bmp_zero

/-! ## Symmetries of one hemisphere -/

/-- A quarter turn of the globe about its axis is a quarter turn of the map: the quincunx. -/
theorem pb_quarter_turn (lam phi : ℝ) :
    conformal (lam + π / 2) phi = (-(conformal lam phi).2.1, (conformal lam phi).1, false) := by
  rw [conformal_form, conformal_form, sin_add_pi_div_two, cos_add_pi_div_two]
  have e1 := @amp_edge (cos phi) (sin lam) (cos lam)
  have e2 := @bmp_edge (cos phi) (sin lam) (cos lam)
  generalize sin lam = s at *
  generalize cos lam = c at *
  dsimp only
  rw [show cos phi * (c + -s) * RSQRT2 = -(cos phi * (s - c) * RSQRT2) by ring,
    show cos phi * (c - -s) * RSQRT2 = cos phi * (s + c) * RSQRT2 by ring, arccos_neg]
  generalize arccos (cos phi * (s + c) * RSQRT2) = A at *
  generalize arccos (cos phi * (s - c) * RSQRT2) = B at *
  rw [show π - B + A = (A - B) + π by ring, show π - B - A = π - (A + B) by ring, cos_add_pi, cos_pi_sub,
    amp_neg (abs_cos_le_one _), bmp_neg (abs_cos_le_one _), sg_flip' e2, ell_neg, neg_neg]
  congr 3
  simp

/-- The map is symmetric about the central meridian. -/
theorem pb_conformal_neg_lam (lam phi : ℝ) :
    conformal (-lam) phi = (-(conformal lam phi).1, (conformal lam phi).2.1, false) := by
  rw [conformal_form, conformal_form, sin_neg, cos_neg]
  have e1 := @amp_edge (cos phi) (sin lam) (cos lam)
  generalize sin lam = s at *
  generalize cos lam = c at *
  dsimp only
  rw [show cos phi * (-s + c) * RSQRT2 = -(cos phi * (s - c) * RSQRT2) by ring,
    show cos phi * (-s - c) * RSQRT2 = -(cos phi * (s + c) * RSQRT2) by ring, arccos_neg, arccos_neg]
  generalize arccos (cos phi * (s + c) * RSQRT2) = A at *
  generalize arccos (cos phi * (s - c) * RSQRT2) = B at *
  rw [show π - B + (π - A) = 2 * π - (A + B) by ring, show π - B - (π - A) = A - B by ring, cos_two_pi_sub, sg_flip e1, ell_neg]

/-- One hemisphere is the mirror of the other: `conformal` does not see the sign of the latitude. -/
theorem pb_conformal_neg_phi (lam phi : ℝ) : conformal lam (-phi) = conformal lam phi := by
  rw [conformal_form, conformal_form, cos_neg]

/-- The pole is the origin, whatever the longitude. -/
theorem pb_conformal_pole (lam : ℝ) : conformal lam (π / 2) = (0, 0, false) := by
  rw [conformal_form, cos_pi_div_two]
  dsimp only
  simp only [zero_mul, arccos_zero, sub_self]
  rw [bmp_zero, show π / 2 + π / 2 = π by ring, amp_pi]
  unfold sg
  simp [ell_zero]

/-! ## What the forward refuses -/

private theorem forward_eq (self : PeirceQ ℝ) (lam phi : ℝ) (h : hemisphere_rejected self.shape phi = false) :
    PeirceQ.forward self lam phi = .ok ((PeirceQ.project self lam phi).1, (PeirceQ.project self lam phi).2.1) := by
  unfold PeirceQ.forward PeirceQ.project
  simp only [h, conformal_form, Bool.false_eq_true, ite_false]
  rfl

/-- The two hemisphere shapes refuse the other hemisphere, with a tolerance of `1e-9` rad, and nothing else is refused. -/
theorem PeirceQ.pb_refused_iff (self : PeirceQ ℝ) (lam phi : ℝ) :
    PeirceQ.forward self lam phi = .error .OutsideDomain ↔
      (self.shape = .North ∧ phi < -1.0e-9) ∨ (self.shape = .South ∧ -1.0e-9 < phi) := by
  by_cases h : hemisphere_rejected self.shape phi = true
  · have e : PeirceQ.forward self lam phi = .error .OutsideDomain := by
      unfold PeirceQ.forward
      simp only [h, ite_true]
      rfl
    simp only [e, true_iff]
    unfold hemisphere_rejected TOL at h
    revert h
    cases self.shape <;> simp
  · rw [forward_eq self lam phi (by simpa using h)]
    unfold hemisphere_rejected TOL at h
    revert h
    cases self.shape <;> simp

/-- On the northern shape a quarter turn of the globe is a quarter turn of the plane. -/
theorem PeirceQ.pb_north_quarter_turn (self : PeirceQ ℝ) (hs : self.shape = .North) (lam phi : ℝ) :
    PeirceQ.forward self (lam + π / 2) phi = (PeirceQ.forward self lam phi).map (fun p => (-p.2, p.1)) := by
  have ha (l p x y : ℝ) : PeirceQ.arrange self l p x y = (x, y) := by unfold PeirceQ.arrange; simp [hs, Id.run, pure]
  have hp (l p : ℝ) : PeirceQ.project self l p = ((conformal l p).1, (conformal l p).2.1, (conformal l p).2.2) := by
    unfold PeirceQ.project; simp only [ha]
  by_cases h : hemisphere_rejected self.shape phi = true
  · unfold PeirceQ.forward
    simp only [h, ite_true]
    rfl
  · rw [forward_eq self _ phi (by simpa using h), forward_eq self _ phi (by simpa using h), hp, hp, pb_quarter_turn]
    rfl

/-! ## The answers of the inverse -/

private theorem array_inv_mem {ι σ ε : Type} (l : Array ι) (f : ι → σ → Except ε (ForInStep σ)) (P : σ → Prop)
    (hf : ∀ a ∈ l, ∀ s, P s → ∀ s', f a s = .ok (.yield s') ∨ f a s = .ok (.done s') → P s') (s r : σ) (hs : P s)
    (h : forIn l s f = .ok r) : P r := by
  rw [← Array.forIn_toList] at h
  have hf' : ∀ a ∈ l.toList, ∀ s, P s → ∀ s', f a s = .ok (.yield s') ∨ f a s = .ok (.done s') → P s' :=
    fun a ha => hf a (Array.mem_toList_iff.mp ha)
  clear hf
  generalize l.toList = l at h hf'
  induction l generalizing s with
  | nil => rw [List.forIn_nil] at h; cases h; exact hs
  | cons a l ih =>
    rw [List.forIn_cons] at h
    have here := hf' a (List.mem_cons_self ..) s hs
    match e : f a s with
    | .error _ => rw [e] at h; cases h
    | .ok (.done s') => rw [e] at h; cases h; exact here _ (.inr e)
    | .ok (.yield s') => rw [e] at h; exact ih s' (here _ (.inl e)) h (fun b hb => hf' b (List.mem_cons_of_mem _ hb))

private theorem array_inv {ι σ ε : Type} (l : Array ι) (f : ι → σ → Except ε (ForInStep σ)) (P : σ → Prop)
    (hf : ∀ a s, P s → ∀ s', f a s = .ok (.yield s') ∨ f a s = .ok (.done s') → P s') (s r : σ) (hs : P s)
    (h : forIn l s f = .ok r) : P r := array_inv_mem l f P (fun a _ => hf a) s r hs h

private theorem clamp_le (x : ℝ) {b : ℝ} (h : 0 ≤ b) : |Rs.clampF x (-b) b| ≤ b := by
  unfold Rs.clampF
  split_ifs with h1 h2
  · rw [abs_neg, abs_of_nonneg h]
  · rw [abs_of_nonneg h]
  · exact abs_le.mpr ⟨not_lt.mp h1, not_lt.mp h2⟩

private theorem generic_near (x y lam phi tol : ℝ) (forward : ℝ → ℝ → ℝ × ℝ) (hl : |lam| ≤ π) (hp : |phi| ≤ π / 2) (q : ℝ × ℝ)
    (h : generic_inverse x y lam phi tol forward = .ok q) :
    (|(forward q.1 q.2).1 - x| < tol ∧ |(forward q.1 q.2).2 - y| < tol) ∧ |q.1| ≤ π ∧ |q.2| ≤ π / 2 := by
  have pp := pi_pos
  unfold generic_inverse at h
  simp only [num_abs, num_pi, fracPi2_real] at h
  generalize hm : (forIn (Rs.rangeI 0 15) _ _ : Except Gen.engine.TransformError _) = m at h
  rcases m with e | s
  · cases h
  have inv := array_inv _ _ (fun s => (∀ q, s.1 = some q →
      (|(forward q.1 q.2).1 - x| < tol ∧ |(forward q.1 q.2).2 - y| < tol) ∧ |q.1| ≤ π ∧ |q.2| ≤ π / 2) ∧ |s.2.1| ≤ π ∧ |s.2.2.1| ≤ π / 2)
    ?_ _ s ⟨(by intro q hq; cases hq), hl, hp⟩ hm
  · match s, inv with
    | (some q, _), inv => cases h; exact inv.1 _ rfl
    | (none, _), _ => cases h
  · intro a s hs s' e
    beta_reduce at e
    split at e
    · next h => rcases e with e | e <;> cases e; exact ⟨by intro q hq; cases hq; exact ⟨h, hs.2⟩, hs.2⟩
    · split_ifs at e <;> (rcases e with e | e <;> cases e) <;>
        exact ⟨(by intro q hq; cases hq), clamp_le _ pp.le, clamp_le _ (by linarith)⟩

/-- The start of the diamond is on the sphere; an exact answer is the pole, at the origin. -/
theorem pb_diamond_start (x y : ℝ) : (diamond_start x y = .Exact 0 (π / 2) ∧ x = 0 ∧ y = 0) ∨
    ∃ l p, diamond_start x y = .Guess l p ∧ |l| ≤ π ∧ |p| ≤ π / 2 := by
  have pp := pi_pos
  unfold diamond_start
  have a1 : |π / 4| ≤ π := by rw [abs_of_pos (by linarith)]; linarith
  have a2 : |π / 2| ≤ π := by rw [abs_of_pos (by linarith)]; linarith
  have a3 : |3 * π / 4| ≤ π := by rw [abs_of_pos (by linarith)]; linarith
  have a4 : |(-3) * π / 4| ≤ π := by rw [abs_of_neg (by linarith)]; linarith
  have a5 : |(-π) / 4| ≤ π := by rw [abs_of_neg (by linarith)]; linarith
  have a6 : |(-π) / 2| ≤ π := by rw [abs_of_neg (by linarith)]; linarith
  have a7 : |π * 0.9| ≤ π := by rw [abs_of_pos (by linarith)]; linarith
  have a8 : |(-π) * 0.9| ≤ π := by rw [abs_of_neg (by linarith)]; linarith
  have a9 : |(0 : ℝ)| ≤ π := by rw [abs_zero]; exact pp.le
  have b0 : |(0 : ℝ)| ≤ π / 2 := by rw [abs_zero]; linarith
  have b1 : |π / 4| ≤ π / 2 := by rw [abs_of_pos (by linarith)]; linarith
  have b2 : |(-π) / 4| ≤ π / 2 := by rw [abs_of_neg (by linarith)]; linarith
  simp only [Id.run, pure, bind, num_eq, num_abs, num_pi, zero, show (4.0 : ℝ) = 4 by norm_num, show (2.0 : ℝ) = 2 by norm_num,
    show (3.0 : ℝ) = 3 by norm_num, show (-3.0 : ℝ) = -3 by norm_num]
  split_ifs <;> first
    | exact .inl ⟨rfl, by tauto⟩
    | exact .inr ⟨_, _, rfl, by assumption, by assumption⟩

/-- The start of the square is on the sphere where the square is (`|x| ≤ 2.63`); an exact answer is the pole, at the origin. -/
theorem pb_square_start (x y : ℝ) (hx : |x| ≤ 5) : (square_start x y = .Exact 0 (π / 2) ∧ x = 0 ∧ y = 0) ∨
    ∃ l p, square_start x y = .Guess l p ∧ |l| ≤ π ∧ |p| ≤ π / 2 := by
  have pp := pi_pos
  unfold square_start
  have a1 : |π / 4| ≤ π := by rw [abs_of_pos (by linarith)]; linarith
  have a2 : |π / 2| ≤ π := by rw [abs_of_pos (by linarith)]; linarith
  have a3 : |3 * π / 4| ≤ π := by rw [abs_of_pos (by linarith)]; linarith
  have a4 : |(-3) * π / 4| ≤ π := by rw [abs_of_neg (by linarith)]; linarith
  have a5 : |(-π) / 4| ≤ π := by rw [abs_of_neg (by linarith)]; linarith
  have a6 : |(-π) / 2| ≤ π := by rw [abs_of_neg (by linarith)]; linarith
  have a7 : |π * 0.9| ≤ π := by rw [abs_of_pos (by linarith)]; linarith
  have a8 : |(-π) * 0.9| ≤ π := by rw [abs_of_neg (by linarith)]; linarith
  have a9 : |(0 : ℝ)| ≤ π := by rw [abs_zero]; exact pp.le
  have b0 : |(0 : ℝ)| ≤ π / 2 := by rw [abs_zero]; linarith
  have b1 : |π / 4| ≤ π / 2 := by rw [abs_of_pos (by linarith)]; linarith
  have b2 : |(-π) / 4| ≤ π / 2 := by rw [abs_of_neg (by linarith)]; linarith
  simp only [Id.run, pure, bind, num_eq, num_abs, num_pi, zero, show (4.0 : ℝ) = 4 by norm_num, show (2.0 : ℝ) = 2 by norm_num,
    show (3.0 : ℝ) = 3 by norm_num, show (-3.0 : ℝ) = -3 by norm_num]
  obtain ⟨x1, x2⟩ := abs_le.mp hx
  split_ifs <;> first
    | exact .inl ⟨rfl, by tauto⟩
    | exact .inr ⟨_, _, rfl, by assumption, by assumption⟩
    | (refine .inr ⟨_, _, rfl, by assumption, ?_⟩
       have hS : (SQUARE_NEG_X : ℝ) = 2.622057574224 := rfl
       have hx0 : x < 0 := by tauto
       have e : π / 2 / SQUARE_NEG_X * x + π / 2 = π / 2 * (1 + x / SQUARE_NEG_X) := by ring
       rw [e, abs_mul, abs_of_pos (by linarith : 0 < π / 2)]
       have : |1 + x / (SQUARE_NEG_X : ℝ)| ≤ 1 := by
         rw [hS, abs_le]
         constructor
         · have : -2 ≤ x / 2.622057574224 := by rw [le_div_iff₀ (by norm_num)]; linarith
           linarith
         · have : x / 2.622057574224 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx0.le (by norm_num)
           linarith
       nlinarith)

/-- What every point the search may answer has, an answer of the inverse has. -/
private theorem inverse_rule (self : PeirceQ ℝ) (x y : ℝ) (q : ℝ × ℝ) (P : ℝ × ℝ → Prop) (hs : self.shape = .Square ∨ self.shape = .Diamond)
    (hx : self.shape = .Square → |x| ≤ 5)
    (near : ∀ (lam0 phi0 : ℝ) (r : ℝ × ℝ), |lam0| ≤ π → |phi0| ≤ π / 2 → generic_inverse x y lam0 phi0 (1.0e-10 : ℝ) (fun lam'7 phi'8 =>
      ((PeirceQ.project self lam'7 phi'8).1, (PeirceQ.project self lam'7 phi'8).2.1)) = .ok r → P r)
    (pole : x = 0 → y = 0 → P (0, π / 2)) (h : PeirceQ.inverse self x y = .ok q) : P q := by
  have pp := pi_pos
  have st (step phi' : ℝ) (h1 : |step| ≤ 4) (h2 : |phi'| ≤ π / 4) (r : ℝ × ℝ)
      (h : generic_inverse x y (step * (Rs.fracPi4 : ℝ)) phi' (1.0e-10 : ℝ) (fun lam'7 phi'8 =>
        ((PeirceQ.project self lam'7 phi'8).1, (PeirceQ.project self lam'7 phi'8).2.1)) = .ok r) : P r := by
    refine near _ _ r ?_ (h2.trans (by linarith)) h
    rw [fracPi4, abs_mul, abs_of_pos (by linarith : 0 < π / 4)]
    nlinarith
  have f1 : |-(Rs.fracPi4 : ℝ)| ≤ π / 4 := by rw [fracPi4, abs_neg, abs_of_pos (by linarith)]
  have f2 : |(Rs.fracPi4 : ℝ)| ≤ π / 4 := by rw [fracPi4, abs_of_pos (by linarith)]
  unfold PeirceQ.inverse at h
  rcases hs with hs | hs
  · simp only [hs] at h
    rcases pb_square_start x y (hx hs) with ⟨hst, h1, h2⟩ | ⟨l0, p0, hst, h1, h2⟩
    · simp only [hst] at h
      change Except.ok (0, π / 2) = _ at h
      cases h; exact pole h1 h2
    · simp only [hst] at h
      split at h
      · next e =>
        cases h
        exact near l0 p0 q h1 h2 e
      · generalize hm : (forIn #[-(Rs.fracPi4 : ℝ), (Rs.fracPi4 : ℝ)] _ _ : Except Gen.engine.TransformError _) = m at h
        rcases m with e' | s
        · cases h
        have inv := array_inv_mem _ _ (fun s : Option (ℝ × ℝ) × Unit => ∀ q, s.1 = some q → P q) ?_ _ s (by intro q hq; cases hq) hm
        · match s, inv with
          | (some q, _), inv => cases h; exact inv _ rfl
          | (none, _), _ => cases h
        · intro phi' hphi s hs' s' e1
          have hphi' : |phi'| ≤ π / 4 := by
            simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hphi
            rcases hphi with rfl | rfl <;> assumption
          beta_reduce at e1
          generalize hm2 : (forIn #[(-3.0 : ℝ), (-2.0 : ℝ), (-1.0 : ℝ), (0.0 : ℝ), (1.0 : ℝ), (2.0 : ℝ), (3.0 : ℝ), (4.0 : ℝ)] _ _ : Except Gen.engine.TransformError _) = m2 at e1
          rcases m2 with e' | s2
          · rcases e1 with e1 | e1 <;> cases e1
          have inv2 := array_inv_mem _ _ (fun s : Option (ℝ × ℝ) × Unit => ∀ q, s.1 = some q → P q) ?_ _ s2 (by intro q hq; cases hq) hm2
          · match s2, inv2 with
            | (some q, _), inv2 => rcases e1 with e1 | e1 <;> cases e1; intro r hr; cases hr; exact inv2 _ rfl
            | (none, _), _ => rcases e1 with e1 | e1 <;> cases e1; intro r hr; cases hr
          · intro step hstep s hs'' s' e2
            have hstep' : |step| ≤ 4 := by
              simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hstep
              rcases hstep with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [abs_le]
            beta_reduce at e2
            split at e2
            · next point he => rcases e2 with e2 | e2 <;> cases e2; intro r hr; cases hr; exact st step phi' hstep' hphi' _ he
            · rcases e2 with e2 | e2 <;> cases e2; intro r hr; cases hr
  · simp only [hs] at h
    rcases pb_diamond_start x y with ⟨hst, h1, h2⟩ | ⟨l0, p0, hst, h1, h2⟩
    · simp only [hst] at h
      change Except.ok (0, π / 2) = _ at h
      cases h; exact pole h1 h2
    · simp only [hst] at h
      split at h
      · next e =>
        cases h
        exact near l0 p0 q h1 h2 e
      · generalize hm : (forIn #[-(Rs.fracPi4 : ℝ), (Rs.fracPi4 : ℝ)] _ _ : Except Gen.engine.TransformError _) = m at h
        rcases m with e' | s
        · cases h
        have inv := array_inv_mem _ _ (fun s : Option (ℝ × ℝ) × Unit => ∀ q, s.1 = some q → P q) ?_ _ s (by intro q hq; cases hq) hm
        · match s, inv with
          | (some q, _), inv => cases h; exact inv _ rfl
          | (none, _), _ => cases h
        · intro phi' hphi s hs' s' e1
          have hphi' : |phi'| ≤ π / 4 := by
            simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hphi
            rcases hphi with rfl | rfl <;> assumption
          beta_reduce at e1
          generalize hm2 : (forIn #[(-3.0 : ℝ), (-2.0 : ℝ), (-1.0 : ℝ), (0.0 : ℝ), (1.0 : ℝ), (2.0 : ℝ), (3.0 : ℝ), (4.0 : ℝ)] _ _ : Except Gen.engine.TransformError _) = m2 at e1
          rcases m2 with e' | s2
          · rcases e1 with e1 | e1 <;> cases e1
          have inv2 := array_inv_mem _ _ (fun s : Option (ℝ × ℝ) × Unit => ∀ q, s.1 = some q → P q) ?_ _ s2 (by intro q hq; cases hq) hm2
          · match s2, inv2 with
            | (some q, _), inv2 => rcases e1 with e1 | e1 <;> cases e1; intro r hr; cases hr; exact inv2 _ rfl
            | (none, _), _ => rcases e1 with e1 | e1 <;> cases e1; intro r hr; cases hr
          · intro step hstep s hs'' s' e2
            have hstep' : |step| ≤ 4 := by
              simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hstep
              rcases hstep with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [abs_le]
            beta_reduce at e2
            split at e2
            · next point he => rcases e2 with e2 | e2 <;> cases e2; intro r hr; cases hr; exact st step phi' hstep' hphi' _ he
            · rcases e2 with e2 | e2 <;> cases e2; intro r hr; cases hr

private theorem pole_near (self : PeirceQ ℝ) (hs : self.shape = .Square ∨ self.shape = .Diamond) :
    PeirceQ.project self 0 (π / 2) = (0, 0, false) := by
  have pp := pi_pos
  unfold PeirceQ.project
  rw [pb_conformal_pole]
  unfold PeirceQ.arrange
  have : ¬ π / 2 < 0 := by linarith
  rcases hs with hs | hs <;> simp [hs, Id.run, zero, this, pure]

private def Near (self : PeirceQ ℝ) (x y : ℝ) (q : ℝ × ℝ) : Prop :=
  (|(PeirceQ.project self q.1 q.2).1 - x| < 1.0e-10 ∧ |(PeirceQ.project self q.1 q.2).2.1 - y| < 1.0e-10) ∧ |q.1| ≤ π ∧ |q.2| ≤ π / 2

/-- The square and the diamond: an answer of the inverse is a point of the sphere that the forward sends within `1e-10` of
the point asked for, whatever the start and the restarts of the search. `|x| ≤ 5` holds the whole square, whose half side
is 2.63. -/
theorem PeirceQ.pb_inverse_ok (self : PeirceQ ℝ) (x y lam phi : ℝ) (hx : self.shape = .Square → |x| ≤ 5)
    (h : PeirceQ.inverse self x y = .ok (lam, phi)) :
    (∃ px py, PeirceQ.forward self lam phi = .ok (px, py) ∧ |px - x| < 1.0e-10 ∧ |py - y| < 1.0e-10) ∧ |lam| ≤ π ∧ |phi| ≤ π / 2 := by
  have hs : self.shape = .Square ∨ self.shape = .Diamond := by
    revert h
    unfold PeirceQ.inverse
    rcases self.shape <;> intro h <;> first | exact .inl rfl | exact .inr rfl | cases h
  have hr : hemisphere_rejected self.shape phi = false := by rcases hs with hs | hs <;> rw [hs] <;> rfl
  have g : Near self x y (lam, phi) := by
    refine inverse_rule self x y (lam, phi) (Near self x y) hs hx ?_ ?_ h
    · intro lam0 phi0 r h1 h2 e
      exact generic_near x y lam0 phi0 _ _ h1 h2 r e
    · rintro rfl rfl
      unfold Near
      dsimp only
      rw [pole_near self hs]
      refine ⟨by norm_num, by rw [abs_zero]; exact pi_pos.le, (abs_of_pos (by linarith [pi_pos])).le⟩
  unfold Near at g
  dsimp only at g
  rw [forward_eq self lam phi hr]
  exact ⟨⟨_, _, rfl, g.1⟩, g.2⟩

end ProjModel.Gen.projections.peirce
