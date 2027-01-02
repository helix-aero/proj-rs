import ProjProofs.LemmasC
import ProjModel.Gen.tmerc.s02
import ProjModel.Gen.tmerc.s03

/-! # Transverse Mercator on columns: the lanes give what one point gives -/

set_option linter.unusedSectionVars false

namespace ProjModel.N8Tmerc

open ProjModel Gen.tmerc LotC

theorem via {σ β : Type} (x : Id σ) (k : σ → Id β) (G : β → Prop) (Q : σ → Prop) (h : Q (Id.run x))
    (g : ∀ s, Q s → G (Id.run (k s))) : G (Id.run (x >>= k)) := g _ h

/-- The four lanes are done. -/
def Lanes {σ : Type} (Sz : σ → Prop) (Good : ℤ → σ → Prop) (s : σ) : Prop := Sz s ∧ ∀ k, 0 ≤ k → k < 4 → Good k s

/-- Four lanes filled one by one: lane `k` holds `Good k` once it is treated, and `Old k` until then. -/
theorem fill {σ : Type} (init : σ) (f : ℤ → σ → Id (ForInStep σ)) (Sz : σ → Prop) (Old Good : ℤ → σ → Prop)
    (h0 : Sz init) (h1 : ∀ k, 0 ≤ k → k < 4 → Old k init)
    (step : ∀ k s, 0 ≤ k → k < 4 → Sz s → Old k s → ∃ s', f k s = .yield s' ∧ Sz s' ∧ Good k s' ∧
      ∀ j, 0 ≤ j → j < 4 → j ≠ k → (Good j s → Good j s') ∧ (Old j s → Old j s')) :
    Lanes Sz Good (Id.run (forIn (Rs.rangeI 0 4) init f)) := by
  refine range_inv 0 4 (by norm_num) init f
    (fun i s => Sz s ∧ (∀ k, 0 ≤ k → k < i → Good k s) ∧ ∀ k, i ≤ k → k < 4 → Old k s)
    (Lanes Sz Good) ⟨h0, fun k a b => by omega, h1⟩ (fun s h => ⟨h.1, h.2.1⟩) ?_
  rintro i s i0 i4 ⟨a, b, c⟩
  obtain ⟨s', e, a', g, o⟩ := step i s i0 i4 a (c i le_rfl i4)
  refine Or.inr ⟨s', e, a', fun k k0 ki => ?_, fun k ki k4 => ?_⟩
  · rcases (by omega : k < i ∨ k = i) with q | rfl
    · exact (o k k0 (by omega) (by omega)).1 (b k k0 q)
    · exact g
  · exact (o k (by omega) k4 (by omega)).2 (c k (by omega) k4)

theorem put_self {β : Type} [Inhabited β] (a : Array β) (k : ℤ) (v : β) (h : a.size = 4) (k0 : 0 ≤ k) (k4 : k < 4) :
    Rs.idx (Rs.setIdx a k v) k = v := by
  rw [idx_setIdx _ _ _ _ k0 k0 (by omega)]; simp

theorem put_other {β : Type} [Inhabited β] (a : Array β) (j k : ℤ) (v : β) (h : a.size = 4) (k0 : 0 ≤ k) (k4 : k < 4) (j0 : 0 ≤ j)
    (jk : j ≠ k) : Rs.idx (Rs.setIdx a k v) j = Rs.idx a j := by
  rw [idx_setIdx _ _ _ _ k0 j0 (by omega), ite_eq_right (Ne.symm jk)]

/-! The kernel, one name for each lane array. -/

noncomputable def okF (x y : ℝ) : Bool :=
  Num.isFinite (Rs.toRadians x) && Num.isFinite (Rs.toRadians y) && decide (Num.abs (Rs.toRadians y) ≤ Rs.fracPi2 + 1.0e-12)
noncomputable def phiF (y : ℝ) : ℝ := Rs.clampF (Rs.toRadians y) (-Rs.fracPi2) Rs.fracPi2
noncomputable def lamF (t : Tmerc ℝ) (x y : ℝ) : ℝ :=
  if okF x y = true then Gen.angle.adjlon (Gen.angle.adjlon (Rs.toRadians x) - t.lam0) else 0.0
noncomputable def cn0 (t : Tmerc ℝ) (y : ℝ) : ℝ := Gen.projmath.auxlat_convert (phiF y) t.cbg
noncomputable def cccF (t : Tmerc ℝ) (x y : ℝ) : ℝ := Num.cos (cn0 t y) * Num.cos (lamF t x y)
noncomputable def cn1 (t : Tmerc ℝ) (x y : ℝ) : ℝ := Num.atan2 (Num.sin (cn0 t y)) (cccF t x y)
noncomputable def invF (t : Tmerc ℝ) (x y : ℝ) : ℝ := 1.0 / Gen.fmath.hypot (Num.sin (cn0 t y)) (cccF t x y)
noncomputable def tanF (t : Tmerc ℝ) (x y : ℝ) : ℝ := Num.sin (lamF t x y) * Num.cos (cn0 t y) * invF t x y
noncomputable def ce1 (t : Tmerc ℝ) (x y : ℝ) : ℝ := Gen.fmath.asinh (tanF t x y)
noncomputable def saF (t : Tmerc ℝ) (x y : ℝ) : ℝ := Num.sin (cn0 t y) * (cccF t x y * (2.0 * invF t x y * invF t x y))
noncomputable def caF (t : Tmerc ℝ) (x y : ℝ) : ℝ := cccF t x y * (cccF t x y * (2.0 * invF t x y * invF t x y)) - 1.0
noncomputable def shF (t : Tmerc ℝ) (x y : ℝ) : ℝ := tanF t x y * (2.0 * invF t x y)
noncomputable def chF (t : Tmerc ℝ) (x y : ℝ) : ℝ := 2.0 * invF t x y * invF t x y - 1.0
noncomputable def sumF (t : Tmerc ℝ) (x y : ℝ) : ℝ × ℝ := clenshaw_complex t.gtu (saF t x y) (caF t x y) (shF t x y) (chF t x y)
noncomputable def cn2 (t : Tmerc ℝ) (x y : ℝ) : ℝ := cn1 t x y + (sumF t x y).1
noncomputable def ce2 (t : Tmerc ℝ) (x y : ℝ) : ℝ := ce1 t x y + (sumF t x y).2

/-- What `forward` gives for one point, not a number when it refuses. -/
noncomputable def row (t : Tmerc ℝ) (x y : ℝ) : ℝ × ℝ :=
  match t.forward x y with
  | .ok p => (p.east, p.north)
  | .error _ => (Num.nan, Num.nan)

theorem row_ok (t : Tmerc ℝ) (x y : ℝ) (h : okF x y = true) :
    row t x y = if Num.abs (ce2 t x y) ≤ CE_LIMIT then (t.a * (t.qn * ce2 t x y) + t.x0, t.a * (t.qn * cn2 t x y + t.zb) + t.y0)
      else (Num.nan, Num.nan) := by
  have hl : lamF t x y = Gen.angle.adjlon (Gen.angle.adjlon (Rs.toRadians x) - t.lam0) := ite_eq_left h
  simp only [okF, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have h3' : ¬ Num.abs (Rs.toRadians y) > Rs.fracPi2 + (1.0e-12 : ℝ) := not_lt.2 h3
  have e : t.forward x y = if Num.abs (ce2 t x y) ≤ CE_LIMIT then
      .ok ⟨t.a * (t.qn * ce2 t x y) + t.x0, t.a * (t.qn * cn2 t x y + t.zb) + t.y0⟩ else .error Gen.error.ProjectionError.OutsideDomain := by
    unfold Tmerc.forward Tmerc.forward_rad
    simp only [h1, h2, h3', not_true_eq_false, false_or, ite_false]
    rw [← hl]
    have u : t.fwd_unit (lamF t x y) (phiF y) = if Num.abs (ce2 t x y) ≤ CE_LIMIT then .ok (t.qn * ce2 t x y, t.qn * cn2 t x y + t.zb)
        else .error Gen.error.ProjectionError.OutsideDomain := rfl
    by_cases q : Num.abs (ce2 t x y) ≤ CE_LIMIT
    · rw [ite_eq_left q] at u ⊢
      have := congrArg (fun r => r >>= fun s => Except.ok (⟨t.a * s.1 + t.x0, t.a * s.2 + t.y0⟩ : Gen.coord.Projected ℝ)) u
      exact this
    · rw [ite_eq_right q] at u ⊢
      have := congrArg (fun r => r >>= fun s => Except.ok (⟨t.a * s.1 + t.x0, t.a * s.2 + t.y0⟩ : Gen.coord.Projected ℝ)) u
      exact this
  unfold row
  rw [e]
  split_ifs <;> rfl

/-- The rows before `i` are done. -/
def Rows (t : Tmerc ℝ) (lo la : Array ℝ) (i : ℤ) (e n : Array ℝ) : Prop :=
  e.size = lo.size ∧ n.size = lo.size ∧ ∀ j : ℤ, 0 ≤ j → j < i → (Rs.idx e j, Rs.idx n j) = row t (Rs.idx lo j) (Rs.idx la j)

theorem Rows.push {t : Tmerc ℝ} {lo la e n : Array ℝ} {i : ℤ} (h : Rows t lo la i e n) (i0 : 0 ≤ i) (hi : i < lo.size) (a b : ℝ)
    (hr : (a, b) = row t (Rs.idx lo i) (Rs.idx la i)) : Rows t lo la (i + 1) (Rs.setIdx e i a) (Rs.setIdx n i b) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simpa using h1, by simpa using h2, fun j j0 j1 => ?_⟩
  rw [idx_setIdx _ _ _ _ i0 j0 (by omega), idx_setIdx _ _ _ _ i0 j0 (by omega)]
  by_cases q : i = j
  · subst q; simpa using hr
  · simp only [q, ite_false]; exact h3 j j0 (by omega)

theorem num_nan_row (t : Tmerc ℝ) (x y : ℝ) (h : ∀ p, t.forward x y ≠ .ok p) : (Num.nan, Num.nan) = row t x y := by
  unfold row
  split
  · next p q => exact absurd q (h p)
  · rfl

/-- The state of the loop over the blocks. -/
def Upto (t : Tmerc ℝ) (lo la : Array ℝ) (s : Array ℝ × Array ℝ × ℤ) : Prop :=
  0 ≤ s.2.2 ∧ s.2.2 ≤ lo.size ∧ Rows t lo la s.2.2 s.1 s.2.1

/-- One block more. -/
def Next (t : Tmerc ℝ) (lo la : Array ℝ) (i : ℤ) (r : ForInStep (Array ℝ × Array ℝ × ℤ)) : Prop :=
  ∃ s', r = .yield s' ∧ Upto t lo la s' ∧ (lo.size - s'.2.2).toNat < (lo.size - i).toNat

/-- The state after a block. -/
def Block (t : Tmerc ℝ) (lo la : Array ℝ) (i : ℤ) (s : Array ℝ × Array ℝ) : Prop := Rows t lo la (i + 4) s.1 s.2

def All (t : Tmerc ℝ) (lo la : Array ℝ) (r : Array ℝ × Array ℝ) : Prop := Rows t lo la lo.size r.1 r.2

def All3 (t : Tmerc ℝ) (lo la : Array ℝ) (s : Array ℝ × Array ℝ × ℤ) : Prop := Rows t lo la lo.size s.1 s.2.1

/-- The four lanes, for columns of the same length under a million rows: each row holds what `forward` gives for this
row alone, or not a number in both columns when it refuses. -/
theorem n8_forward_batch_portable (t : Tmerc ℝ) (lo la e n : Array ℝ) (h1 : la.size = lo.size) (h2 : e.size = lo.size)
    (h3 : n.size = lo.size) (hf : lo.size < 1000000) :
    Rows t lo la lo.size (t.forward_batch_portable lo la e n).1 (t.forward_batch_portable lo la e n).2 := by
  change All t lo la _
  unfold Tmerc.forward_batch_portable
  dsimp only
  refine via _ _ (All t lo la) (Upto t lo la)
    (while_inv Rs.loopFuel _ _ (Upto t lo la) _
      (fun s => (lo.size - s.2.2).toNat) ?_ ?_ ?_) ?_
  · exact ⟨le_rfl, by simp, h2, h3, fun j a b => by dsimp only at b; omega⟩
  · simpa [Rs.loopFuel] using hf
  · rintro - ⟨e, n, i⟩ ⟨i0, i1, hr⟩
    dsimp only at i0 i1 hr ⊢
    by_cases q : i + 4 ≤ Int.ofNat lo.size
    swap
    · rw [ite_eq_left q]; exact Or.inl ⟨_, rfl, i0, i1, hr⟩
    rw [ite_eq_right (not_not.2 q)]
    refine Or.inr ?_
    simp only [Int.ofNat_eq_natCast] at q
    generalize hx : (fun k : ℤ => Rs.idx lo (i + k)) = X
    generalize hy : (fun k : ℤ => Rs.idx la (i + k)) = Y
    have ex : ∀ k, Rs.idx lo (i + k) = X k := fun k => congrFun hx k
    have ey : ∀ k, Rs.idx la (i + k) = Y k := fun k => congrFun hy k
    simp only [ex, ey]
    refine via _ _ (Next t lo la i) _
      (fill _ _ (fun s : Array Bool × Array ℝ × Array ℝ => s.1.size = 4 ∧ s.2.1.size = 4 ∧ s.2.2.size = 4) (fun _ _ => True)
        (fun k s => Rs.idx s.1 k = okF (X k) (Y k) ∧ Rs.idx s.2.1 k = phiF (Y k) ∧ Rs.idx s.2.2 k = lamF t (X k) (Y k)) ?_ ?_ ?_) ?_
    · simp
    · exact fun _ _ _ => trivial
    · rintro k ⟨a, b, c⟩ k0 k4 ⟨sa, sb, sc⟩ -
      dsimp only at sa sb sc
      refine ⟨_, rfl, by simp [sa, sb, sc], ?_, fun j j0 j4 jk => ⟨fun hg => ?_, id⟩⟩
      · simp only [put_self, sa, sb, sc, k0, k4]
        exact ⟨rfl, rfl, rfl⟩
      · simpa only [put_other, sa, sb, sc, k0, k4, j0, jk, ne_eq, not_false_eq_true] using hg
    rintro ⟨ok, phi, lam⟩ ⟨-, g1⟩
    dsimp only at g1 ⊢
    refine via _ _ (Next t lo la i) _
      (fill _ _ (fun s : Array ℝ => s.size = 4) (fun _ _ => True) (fun k s => Rs.idx s k = cn0 t (Y k)) (by simp) (fun _ _ _ => trivial) ?_) ?_
    · rintro k a k0 k4 sa -
      refine ⟨_, rfl, by simp [sa], ?_, fun j j0 j4 jk => ⟨fun hg => ?_, id⟩⟩
      · simp only [put_self, sa, k0, k4, (g1 k k0 k4).2.1]; rfl
      · simpa only [put_other, sa, k0, k4, j0, jk, ne_eq, not_false_eq_true] using hg
    rintro cn ⟨g2s, g2⟩
    dsimp only at g2 ⊢
    refine via _ _ (Next t lo la i) _
      (fill _ _ (fun s : Array ℝ × Array ℝ × Array ℝ × Array ℝ => s.1.size = 4 ∧ s.2.1.size = 4 ∧ s.2.2.1.size = 4 ∧ s.2.2.2.size = 4) (fun _ _ => True)
        (fun k s => Rs.idx s.1 k = Num.sin (cn0 t (Y k)) ∧ Rs.idx s.2.1 k = Num.cos (cn0 t (Y k)) ∧
          Rs.idx s.2.2.1 k = Num.sin (lamF t (X k) (Y k)) ∧ Rs.idx s.2.2.2 k = Num.cos (lamF t (X k) (Y k))) (by simp) (fun _ _ _ => trivial) ?_) ?_
    · rintro k ⟨a, b, c, d⟩ k0 k4 ⟨sa, sb, sc, sd⟩ -
      dsimp only at sa sb sc sd
      refine ⟨_, rfl, by simp [sa, sb, sc, sd], ?_, fun j j0 j4 jk => ⟨fun hg => ?_, id⟩⟩
      · simp only [put_self, sa, sb, sc, sd, k0, k4, (g1 k k0 k4).2.2, g2 k k0 k4, true_and]
      · simpa only [put_other, sa, sb, sc, sd, k0, k4, j0, jk, ne_eq, not_false_eq_true] using hg
    rintro ⟨sn, cs, se, ce⟩ ⟨-, g3⟩
    dsimp only at g3 ⊢
    refine via _ _ (Next t lo la i) _
      (fill _ _ (fun s : Array ℝ × Array ℝ × Array ℝ × Array ℝ × Array ℝ =>
          s.1.size = 4 ∧ s.2.1.size = 4 ∧ s.2.2.1.size = 4 ∧ s.2.2.2.1.size = 4 ∧ s.2.2.2.2.size = 4) (fun _ _ => True)
        (fun k s => Rs.idx s.1 k = cn1 t (X k) (Y k) ∧ Rs.idx s.2.1 k = cccF t (X k) (Y k) ∧
          Rs.idx s.2.2.1 k = invF t (X k) (Y k) ∧ Rs.idx s.2.2.2.1 k = tanF t (X k) (Y k) ∧ Rs.idx s.2.2.2.2 k = ce1 t (X k) (Y k))
        ⟨g2s, by simp⟩ (fun _ _ _ => trivial) ?_) ?_
    · rintro k ⟨a, b, c, d, e⟩ k0 k4 ⟨sa, sb, sc, sd, se'⟩ -
      dsimp only at sa sb sc sd se'
      obtain ⟨q1, q2, q3, q4⟩ := g3 k k0 k4
      refine ⟨_, rfl, by simp [sa, sb, sc, sd, se'], ?_, fun j j0 j4 jk => ⟨fun hg => ?_, id⟩⟩
      · simp only [put_self, sa, sb, sc, sd, se', k0, k4, q1, q2, q3, q4]
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · simpa only [put_other, sa, sb, sc, sd, se', k0, k4, j0, jk, ne_eq, not_false_eq_true] using hg
    rintro ⟨cn', ccc, inv, tce, ce'⟩ ⟨⟨z1, -, -, -, z2⟩, g4⟩
    dsimp only at z1 z2 g4 ⊢
    refine via _ _ (Next t lo la i) _
      (fill _ _ (fun s : Array ℝ × Array ℝ × Array ℝ × Array ℝ => s.1.size = 4 ∧ s.2.1.size = 4 ∧ s.2.2.1.size = 4 ∧ s.2.2.2.size = 4) (fun _ _ => True)
        (fun k s => Rs.idx s.1 k = saF t (X k) (Y k) ∧ Rs.idx s.2.1 k = caF t (X k) (Y k) ∧
          Rs.idx s.2.2.1 k = shF t (X k) (Y k) ∧ Rs.idx s.2.2.2 k = chF t (X k) (Y k)) (by simp) (fun _ _ _ => trivial) ?_) ?_
    · rintro k ⟨a, b, c, d⟩ k0 k4 ⟨sa, sb, sc, sd⟩ -
      dsimp only at sa sb sc sd
      obtain ⟨-, q2, q3, q4, -⟩ := g4 k k0 k4
      refine ⟨_, rfl, by simp [sa, sb, sc, sd], ?_, fun j j0 j4 jk => ⟨fun hg => ?_, id⟩⟩
      · simp only [put_self, sa, sb, sc, sd, k0, k4, q2, q3, q4, (g3 k k0 k4).1]
        exact ⟨rfl, rfl, rfl, rfl⟩
      · simpa only [put_other, sa, sb, sc, sd, k0, k4, j0, jk, ne_eq, not_false_eq_true] using hg
    rintro ⟨sa', ca', sh', ch'⟩ ⟨-, g5⟩
    dsimp only at g5 ⊢
    refine via _ _ (Next t lo la i) _
      (fill _ _ (fun s : Array ℝ × Array ℝ => s.1.size = 4 ∧ s.2.size = 4)
        (fun k s => Rs.idx s.1 k = cn1 t (X k) (Y k) ∧ Rs.idx s.2 k = ce1 t (X k) (Y k))
        (fun k s => Rs.idx s.1 k = cn2 t (X k) (Y k) ∧ Rs.idx s.2 k = ce2 t (X k) (Y k))
        ⟨z1, z2⟩ (fun k k0 k4 => ⟨(g4 k k0 k4).1, (g4 k k0 k4).2.2.2.2⟩) ?_) ?_
    · rintro k ⟨a, b⟩ k0 k4 ⟨sa, sb⟩ ⟨o1, o2⟩
      dsimp only at sa sb o1 o2
      obtain ⟨q1, q2, q3, q4⟩ := g5 k k0 k4
      refine ⟨_, rfl, by simp [sa, sb], ?_, fun j j0 j4 jk => ⟨fun hg => ?_, fun hg => ?_⟩⟩
      · simp only [put_self, sa, sb, k0, k4, q1, q2, q3, q4, o1, o2]
        exact ⟨rfl, rfl⟩
      · simpa only [put_other, sa, sb, k0, k4, j0, jk, ne_eq, not_false_eq_true] using hg
      · simpa only [put_other, sa, sb, k0, k4, j0, jk, ne_eq, not_false_eq_true] using hg
    rintro ⟨cn'', ce''⟩ ⟨-, g6⟩
    dsimp only at g6 ⊢
    refine via _ _ (Next t lo la i) (Block t lo la i) (range_inv 0 4 (by norm_num) _ _
      (fun (k : ℤ) (s : Array ℝ × Array ℝ) => Rows t lo la (i + k) s.1 s.2) (Block t lo la i) (by simpa using hr) (fun _ h => h) ?_) ?_
    · rintro k ⟨e, n⟩ k0 k4 hr
      dsimp only at hr ⊢
      have ha : i + (k + 1) = i + k + 1 := by ring
      rw [ha]
      right
      by_cases ho : okF (X k) (Y k) = true
      · rw [ite_eq_right (by rw [(g1 k k0 k4).1, not_not]; exact ho)]
        have hrow := row_ok t (X k) (Y k) ho
        rw [(g6 k k0 k4).1, (g6 k k0 k4).2]
        by_cases q : Num.abs (ce2 t (X k) (Y k)) ≤ CE_LIMIT
        · rw [ite_eq_left q] at hrow ⊢
          exact ⟨_, rfl, hr.push (by omega) (by omega) _ _ (by rw [ex, ey, hrow])⟩
        · rw [ite_eq_right q] at hrow ⊢
          exact ⟨_, rfl, hr.push (by omega) (by omega) _ _ (by rw [ex, ey, hrow])⟩
      · rw [ite_eq_left (by rw [(g1 k k0 k4).1]; exact ho)]
        split
        · next p hp => exact ⟨_, rfl, hr.push (by omega) (by omega) _ _ (by unfold row; rw [ex, ey, hp])⟩
        · next hp => exact ⟨_, rfl, hr.push (by omega) (by omega) _ _ (by rw [ex, ey]; exact num_nan_row t _ _ (fun p e => hp p e))⟩
    · rintro ⟨e, n⟩ hb
      exact ⟨_, rfl, ⟨by dsimp only; omega, by dsimp only; omega, hb⟩, by dsimp only; omega⟩
  · rintro ⟨e, n, i⟩ ⟨i0, i1, hr⟩
    dsimp only at i0 i1 hr ⊢
    refine via _ _ (All t lo la) (All3 t lo la)
      (while_inv Rs.loopFuel _ _ (Upto t lo la) _
        (fun s => (lo.size - s.2.2).toNat) ⟨i0, i1, hr⟩ ?_ ?_) (fun _ h => h)
    · dsimp only; unfold Rs.loopFuel; omega
    · rintro - ⟨e, n, i⟩ ⟨i0, i1, hr⟩
      dsimp only at i0 i1 hr ⊢
      by_cases q : i < Int.ofNat lo.size
      · rw [ite_eq_right (not_not.2 q)]
        simp only [Int.ofNat_eq_natCast] at q
        right
        split
        · next p hp =>
          exact ⟨_, rfl, ⟨by dsimp only; omega, by dsimp only; omega, hr.push i0 q _ _ (by unfold row; rw [hp])⟩, by dsimp only; omega⟩
        · next hp =>
          exact ⟨_, rfl, ⟨by dsimp only; omega, by dsimp only; omega, hr.push i0 q _ _ (num_nan_row t _ _ (fun p e => hp p e))⟩, by dsimp only; omega⟩
      · rw [ite_eq_left q]
        simp only [Int.ofNat_eq_natCast] at q
        have : i = lo.size := by omega
        subst this
        exact Or.inl ⟨_, rfl, hr⟩

/-- `Tmerc::forward_batch`, whatever the processor (vector lanes or not), for columns of the same length under a million rows:
the lengths are kept, and each row holds what `forward` gives for this row alone, or not a number in both columns when it refuses. -/
theorem n8_forward_batch (t : Tmerc ℝ) (lo la e n : Array ℝ) (h1 : la.size = lo.size) (h2 : e.size = lo.size)
    (h3 : n.size = lo.size) (hf : lo.size < 1000000) :
    (t.forward_batch lo la e n).1.size = lo.size ∧ (t.forward_batch lo la e n).2.size = lo.size ∧
      ∀ j : ℤ, 0 ≤ j → j < lo.size →
        (Rs.idx (t.forward_batch lo la e n).1 j, Rs.idx (t.forward_batch lo la e n).2 j)
          = match t.forward (Rs.idx lo j) (Rs.idx la j) with
            | .ok p => (p.east, p.north)
            | .error _ => (Num.nan, Num.nan) := by
  change All t lo la _
  unfold Tmerc.forward_batch
  dsimp only
  split
  · refine via _ _ (All t lo la) (All t lo la) (range_inv 0 _ (by simp) _ _ (fun (k : ℤ) (s : Array ℝ × Array ℝ) => Rows t lo la k s.1 s.2) (All t lo la)
      ⟨h2, h3, fun j a b => by omega⟩ (fun _ h => h) ?_) (fun _ h => h)
    rintro k ⟨e, n⟩ k0 k1 hr
    refine Or.inr ⟨_, rfl, hr.push k0 k1 _ _ ?_⟩
    unfold Gen.tmerc.batch.Forward.point row
    cases t.forward (Rs.idx lo k) (Rs.idx la k) <;> rfl
  · exact n8_forward_batch_portable t lo la e n h1 h2 h3 hf

end ProjModel.N8Tmerc
