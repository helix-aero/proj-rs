import ProjProofs.Projections.Z6GeodInverseB

/-! # `geodesic`: the rounds of `inverse_solution` -/

set_option linter.all false
set_option linter.deprecated false

namespace ProjModel.Z6Geod

open Real LotC Gen.geodesic X3Geodesic

theorem z6_norm2_east {x y : ℝ} (h : ¬ x ≤ 0) : 0 < (norm2 x y).1 ∧ (norm2 x y).1 ^ 2 + (norm2 x y).2 ^ 2 = 1 := by
  have h' := not_le.mp h
  have p : 0 < x ^ 2 + y ^ 2 := by positivity
  simp only [norm2, id_run, id_pure, num_hypot, num_div]
  refine ⟨div_pos h' (sqrt_pos.mpr p), ?_⟩
  rw [div_pow, div_pow, sq_sqrt p.le, ← add_div, div_self p.ne']

set_option maxHeartbeats 4000000 in
/-- The first azimuth of the solver goes toward the east. -/
theorem z6_start_east (g : Geodesic ℝ) (s1 c1 d1 s2 c2 d2 lam sl cl : ℝ) {c : Array ℝ} (hc : c.size = 7) :
    let r := g.inverse_start s1 c1 d1 s2 c2 d2 lam sl cl c
    r.2.size = 7 ∧ 0 < r.1.salp1 ∧ r.1.salp1 ^ 2 + r.1.calp1 ^ 2 = 1 := by
  intro r
  have size (e y : ℝ) (x1 x2 : Sig ℝ) (z : ℝ × ℝ) (w : ℤ) := z6_lengths_size g e y x1 x2 z w hc
  obtain ⟨P, hP⟩ : ∃ P : Start ℝ × Array ℝ → Prop, P = fun r => r.2.size = 7 ∧ 0 < r.1.salp1 ∧ r.1.salp1 ^ 2 + r.1.calp1 ^ 2 = 1 := ⟨_, rfl⟩
  have last (sig x y sa ca dnm : ℝ) (b : Array ℝ) (hb : b.size = 7) :
      P (if ¬ x ≤ 0 then ({ sig12 := sig, salp1 := (norm2 x y).1, calp1 := (norm2 x y).2, salp2 := sa, calp2 := ca, dnm := dnm }, b)
        else ({ sig12 := sig, salp1 := 1, calp1 := 0, salp2 := sa, calp2 := ca, dnm := dnm }, b)) := by
    rw [hP]
    split_ifs with h
    · exact ⟨hb, by norm_num, by norm_num⟩
    · exact ⟨hb, z6_norm2_east h⟩
  have cut (q : Prop) [Decidable q] (x y : Start ℝ × Array ℝ) (h1 : P x) (h2 : P y) : P (if q then x else y) := by
    split_ifs <;> assumption
  have goal : P r := by
    simp only [r]
    clear r
    unfold Geodesic.inverse_start
    simp only [id_run, id_pure, id_bind, num_le, zero_lit, one_lit]
    clear hP
    repeat' first
      | exact last _ _ _ _ _ _ _ hc
      | exact last _ _ _ _ _ _ _ (size _ _ _ _ _ _)
      | apply cut
  rw [hP] at goal
  exact goal

noncomputable section

/-- What the rounds of the solver leave, with the two ends of the last bracket of azimuths. -/
structure Rounds where
  lam : Lambda ℝ
  salp1 : ℝ
  calp1 : ℝ
  ca : Array ℝ
  numit : ℤ
  tripb : Bool
  salp1a : ℝ
  calp1a : ℝ
  salp1b : ℝ
  calp1b : ℝ

/-- The rounds of `inverse_solution`, from a first azimuth. -/
def rounds (self : Geodesic ℝ) (sbet1 cbet1 dn1 sbet2 cbet2 dn2 slam12 clam12 salp1' calp1' : ℝ) (ca' : Array ℝ) : Rounds := Id.run do
  let mut calp1 := calp1'
  let mut salp1 := salp1'
  let mut ca := ca'
  let mut numit := (0 : Int)
  let (salp1a, calp1a, salp1b, calp1b) := (Gen.geodesic.tiny (α := ℝ), (1.0 : ℝ), Gen.geodesic.tiny (α := ℝ), (-1.0 : ℝ))
  let mut salp1a := salp1a
  let mut calp1a := calp1a
  let mut salp1b := salp1b
  let mut calp1b := calp1b
  let mut tripn := false
  let mut tripb := false
  let mut t'14 : (Gen.geodesic.Lambda ℝ) := default
  for _ in [0:Rs.loopFuel] do
    let (t'15, t'16) := Gen.geodesic.Geodesic.lambda12 (α := ℝ) self sbet1 cbet1 dn1 sbet2 cbet2 dn2 salp1 calp1 slam12 clam12
        (if numit < (Gen.geodesic.MAXIT1 (α := ℝ) : Int) then Gen.geodesic.Slope.Compute else Gen.geodesic.Slope.Skip) ca
    ca := t'16
    let lam := t'15
    let v := lam.lam12
    let dv := lam.dlam12
    if ((tripb = true) ∨ (¬ ((Num.abs v) ≥ ((if tripn = true then (8.0 : ℝ) else (1.0 : ℝ)) * (Gen.geodesic.TOL0 (α := ℝ) : ℝ))))) ∨
        (numit = (Gen.geodesic.MAXIT2 (α := ℝ) : Int)) then
      t'14 := lam
      break
    if (v > (0.0 : ℝ)) ∧ ((numit > (Gen.geodesic.MAXIT1 (α := ℝ) : Int)) ∨ ((calp1 / salp1) > (calp1b / salp1b))) then
      salp1b := salp1
      calp1b := calp1
    else
      if (v < (0.0 : ℝ)) ∧ ((numit > (Gen.geodesic.MAXIT1 (α := ℝ) : Int)) ∨ ((calp1 / salp1) < (calp1a / salp1a))) then
        salp1a := salp1
        calp1a := calp1
    if (numit < (Gen.geodesic.MAXIT1 (α := ℝ) : Int)) ∧ (dv > (0.0 : ℝ)) then
      let dalp1 := (-v) / dv
      if (Num.abs dalp1) < (Num.pi : ℝ) then
        let sdalp1 := Num.sin dalp1
        let cdalp1 := Num.cos dalp1
        let nsalp1 := (salp1 * cdalp1) + (calp1 * sdalp1)
        if nsalp1 > (0.0 : ℝ) then
          calp1 := (calp1 * cdalp1) - (salp1 * sdalp1)
          salp1 := nsalp1
          let (t'18, t'19) := Gen.geodesic.norm2 (α := ℝ) salp1 calp1
          salp1 := t'18
          calp1 := t'19
          tripn := decide ((Num.abs v) ≤ ((16.0 : ℝ) * (Gen.geodesic.TOL0 (α := ℝ) : ℝ)))
          numit := numit + (1 : Int)
          continue
    salp1 := (salp1a + salp1b) / (2.0 : ℝ)
    calp1 := (calp1a + calp1b) / (2.0 : ℝ)
    let (t'21, t'22) := Gen.geodesic.norm2 (α := ℝ) salp1 calp1
    salp1 := t'21
    calp1 := t'22
    tripn := false
    tripb := (decide (((Num.abs (salp1a - salp1)) + (Num.abs (calp1a - calp1))) < (Gen.geodesic.TOLB (α := ℝ) : ℝ))) ||
        (decide (((Num.abs (salp1 - salp1b)) + (Num.abs (calp1 - calp1b))) < (Gen.geodesic.TOLB (α := ℝ) : ℝ)))
    numit := numit + (1 : Int)
  return { lam := t'14, salp1 := salp1, calp1 := calp1, ca := ca, numit := numit, tripb := tripb,
           salp1a := salp1a, calp1a := calp1a, salp1b := salp1b, calp1b := calp1b }

end

set_option maxHeartbeats 4000000 in
/-- **How the rounds end.** They end on an azimuth toward the east, with the numbers of `lambda12` for it, and either the residual of the longitude
is under `8 * 2^-52`, or the bracket is closed, or 83 rounds were made. -/
theorem z6_rounds_end (g : Geodesic ℝ) (s1 c1 d1 s2 c2 d2 sl cl sa ca : ℝ) {c : Array ℝ} (hc : c.size = 7) (hs : 0 < sa) (one : sa ^ 2 + ca ^ 2 = 1)
    (size : ∀ (sa' ca' : ℝ) (slope : Slope) (c' : Array ℝ), 0 < sa' → sa' ^ 2 + ca' ^ 2 = 1 → c'.size = 7 →
      (g.lambda12 s1 c1 d1 s2 c2 d2 sa' ca' sl cl slope c').2.size = 7) :
    let R := rounds g s1 c1 d1 s2 c2 d2 sl cl sa ca c
    0 < R.salp1 ∧ R.salp1 ^ 2 + R.calp1 ^ 2 = 1 ∧ R.ca.size = 7 ∧
      (∃ (slope : Slope) (c' : Array ℝ), c'.size = 7 ∧ R.lam = (g.lambda12 s1 c1 d1 s2 c2 d2 R.salp1 R.calp1 sl cl slope c').1) ∧
      (|R.lam.lam12| < 8 * 2 ^ (-52 : ℤ) ∨ R.tripb = true ∨ R.numit = 83) := by
  intro R
  have t0 : (0 : ℝ) < tiny := by
    unfold tiny
    exact sqrt_pos.mpr (by set_option exponentiation.threshold 400 in norm_num [num_ofScientific])
  have tol : (TOL0 : ℝ) = 2 ^ (-52 : ℤ) := rfl
  have tp : (0 : ℝ) < 2 ^ (-52 : ℤ) := by positivity
  have it1 : (MAXIT1 (α := ℝ)) = 20 := rfl
  have it2 : (MAXIT2 (α := ℝ)) = 83 := rfl
  have l8 : (8.0 : ℝ) = 8 := by norm_num
  have l2 : (2.0 : ℝ) = 2 := by norm_num
  simp only [R]
  clear R
  unfold rounds
  simp only [id_run, id_pure, id_bind, it1, it2, tol, l8, l2, zero_lit, one_lit]
  refine while_inv Rs.loopFuel _ _
    (fun S : ℝ × ℝ × Array ℝ × ℤ × ℝ × ℝ × ℝ × ℝ × Bool × Bool × Lambda ℝ => 0 < S.2.1 ∧ S.2.1 ^ 2 + S.1 ^ 2 = 1 ∧ S.2.2.1.size = 7 ∧
      0 ≤ S.2.2.2.1 ∧ S.2.2.2.1 ≤ 83 ∧ 0 < S.2.2.2.2.1 ∧ 0 < S.2.2.2.2.2.2.1)
    (fun S : ℝ × ℝ × Array ℝ × ℤ × ℝ × ℝ × ℝ × ℝ × Bool × Bool × Lambda ℝ => 0 < S.2.1 ∧ S.2.1 ^ 2 + S.1 ^ 2 = 1 ∧ S.2.2.1.size = 7 ∧
      (∃ (slope : Slope) (c' : Array ℝ), c'.size = 7 ∧ S.2.2.2.2.2.2.2.2.2.2 = (g.lambda12 s1 c1 d1 s2 c2 d2 S.2.1 S.1 sl cl slope c').1) ∧
      (|S.2.2.2.2.2.2.2.2.2.2.lam12| < 8 * 2 ^ (-52 : ℤ) ∨ S.2.2.2.2.2.2.2.2.2.1 = true ∨ S.2.2.2.1 = 83))
    (fun S => (83 - S.2.2.2.1).toNat) ⟨hs, one, hc, le_rfl, by norm_num, t0, t0⟩ (by simp [Rs.loopFuel]) ?_
  rintro i ⟨y, x, b, k, xa, ya, xb, yb, tn, tb, lm⟩ ⟨h1, h2, h3, h4, h5, h6, h7⟩
  simp only at h1 h2 h3 h4 h5 h6 h7
  have keep := fun slope => size x y slope b h1 h2 h3
  simp only
  by_cases out : (tb = true ∨ ¬ Num.abs (g.lambda12 s1 c1 d1 s2 c2 d2 x y sl cl (if k < 20 then Slope.Compute else Slope.Skip) b).1.lam12 ≥
      (if tn = true then (8 : ℝ) else 1) * 2 ^ (-52 : ℤ)) ∨ k = 83
  · refine Or.inl ⟨_, if_pos out, h1, h2, keep _, ⟨_, b, h3, rfl⟩, ?_⟩
    rcases out with (o | o) | o
    · exact Or.inr (Or.inl o)
    · left
      rw [num_abs, ge_iff_le, not_le] at o
      refine lt_of_lt_of_le o ?_
      split_ifs <;> linarith
    · exact Or.inr (Or.inr o)
  · right
    have k83 : k ≠ 83 := fun z => out (Or.inr z)
    have low : (83 - (k + 1)).toNat < (83 - k).toNat := by omega
    have up : 0 ≤ k + 1 ∧ k + 1 ≤ 83 := by omega
    have mid (p q r t : ℝ) (hp : 0 < p) (hq : 0 < q) := z6_norm2_east (x := (p + q) / 2) (y := (r + t) / 2) (by
      rw [not_le]; positivity)
    simp only [if_neg out]
    split_ifs with q1 q2 q3 q4 q5 q6 q7 q8 <;>
      first
        | exact ⟨_, rfl, ⟨(z6_norm2_east (not_le.mpr (by assumption))).1, (z6_norm2_east (not_le.mpr (by assumption))).2, keep _, up.1, up.2,
            by assumption, by assumption⟩, low⟩
        | exact ⟨_, rfl, ⟨(mid _ _ _ _ (by assumption) (by assumption)).1, (mid _ _ _ _ (by assumption) (by assumption)).2, keep _, up.1, up.2,
            by assumption, by assumption⟩, low⟩

end ProjModel.Z6Geod
