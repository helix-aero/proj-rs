import ProjProofs.Projections.Z3Steps
import ProjProofs.Core.Z1Turns

/-! # From the round trip of a kernel to the round trip of its step, for every longitude

The frame built from any parameters without `+geoc`: any `+lon_0`, `+pm`, units and `+lon_wrap`, with or without `+over`. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel

open LotC Real Gen Gen.engine

/-- The longitude that a kernel receives: from the prime and the central meridians, in the turn around 0 unless `+over`. A longitude beyond
`π` is reduced before too. -/
noncomputable def z3_lam (f : Frame ℝ) (x : ℝ) : ℝ :=
  if f.over = true then x - f.from_greenwich - f.lam0
  else angle.adjlon ((if π < |x| then angle.adjlon x else x) - f.from_greenwich - f.lam0)

/-- It is what `prepare_forward` gives. -/
theorem z3_lam_prepare (f : Frame ℝ) (x y lam phi : ℝ) (hr : f.prepare = .Run) (ok : prepare_forward f x y = .ok (lam, phi)) :
    lam = z3_lam f x := by
  have ten := (z2_wrap_enter f x y lam phi hr ok).1
  have ten' : ¬ (10.0 : ℝ) < |x| := by norm_num; exact ten
  unfold prepare_forward at ok
  unfold z3_lam
  simp only [num_isFinite, not_true, or_self, if_false, hr, reduceCtorEq, num_abs, num_gt, num_pi, num_sub, num_ofScientific] at ok
  cases hl : latitude_gate y with
  | error e => rw [hl] at ok; cases ok
  | ok t =>
    rw [hl] at ok
    simp only [bind, Except.bind, pure, Except.pure] at ok
    by_cases p : π < |x| <;> by_cases g : f.geoc = true <;> by_cases ho : f.over = true <;>
      simp only [p, ten', ho, g, if_true, if_false, Bool.false_eq_true, not_false_eq_true, not_true_eq_false, Except.ok.injEq,
        Prod.mk.injEq] at ok ⊢ <;> exact ok.1.symm

/-- It lies in the turn around 0 without `+over`, the `1e-12` rad that `adjlon` lets pass included. -/
theorem z3_lam_range (f : Frame ℝ) (x : ℝ) (ho : f.over = false) : |z3_lam f x| < π + 1.0e-12 := by
  unfold z3_lam
  rw [if_neg (by simp [ho])]
  exact angle.adjlon_range _

/-- `d` comes back through the inverse of `st` as `c`, its latitude `phi'`, its longitude a name of itself (`Z3Own`), its height and time as
they were. -/
def Z3Comes (st : Step ℝ) (f : Frame ℝ) (c d : Coord ℝ) (phi' : ℝ) : Prop :=
  ∃ x', st.inverse d = .ok { c with x := x', y := phi' } ∧ Z3Own f c.x x'

/-- In the turn around 0, and for any longitude with `+over`, that is the longitude itself. -/
theorem z3_comes_exact (st : Step ℝ) (f : Frame ℝ) (c d : Coord ℝ) (phi' : ℝ) (h : Z3Comes st f c d phi')
    (hx : f.over = true ∨ |c.x| < π - 1.0e-12) : st.inverse d = .ok { c with y := phi' } := by
  obtain ⟨x', e, n⟩ := h
  have same : x' = c.x := by
    refine z3_name_exact _ 0 c.x x' n ?_
    unfold Z2WrapInTurn
    rcases hx with ho | hx
    · rw [if_pos (show ({ f with lon_wrap := none } : Frame ℝ).over = true from ho)]
      intro w hw; cases hw
    · split_ifs with ho
      · intro w hw; cases hw
      · exact hx
  rw [e, same]

/-- A projection that answers was given by its frame the longitude `z3_lam`, and the latitude itself when it is between the poles. -/
theorem z3_entered {f : Frame ℝ} {K : Kernel ℝ} {c d : Coord ℝ} (hr : f.prepare = .Run) (hg : f.geoc = false) (hy : |c.y| ≤ π / 2)
    (ok : (classic_step f K).forward c = .ok d) : prepare_forward f c.x c.y = .ok (z3_lam f c.x, c.y) := by
  change (Classic.new f K).forward c = .ok d at ok
  unfold Classic.forward Classic.new at ok
  simp only [num_isNan, num_refuse_infinite_then, Bool.false_eq_true, or_self, if_false] at ok
  cases hp : prepare_forward f c.x c.y with
  | error e => simp only [hp, bind, Except.bind] at ok; cases ok
  | ok p =>
    obtain ⟨lam, phi⟩ := p
    obtain ⟨-, -, -, t, ht, hphi⟩ := z2_wrap_enter f c.x c.y lam phi hr hp
    rw [latitude_gate_ok c.y hy] at ht
    cases ht
    rw [z3_lam_prepare f _ _ _ _ hr hp, hphi]
    simp [z2_wrap_lat_in, hg]

/-- Any kernel in any frame with units and a radius that have an inverse, where it gives back the longitude that it received. -/
theorem z3_classic_frame (f : Frame ℝ) (ha : f.earth.a * f.earth.ra = 1) (hu : f.fr_meter * f.to_meter = 1)
    (hv : f.vfr_meter * f.vto_meter = 1) (hr : f.prepare = .Run) (hg : f.geoc = false) (K : Kernel ℝ) (c d : Coord ℝ) (phi' : ℝ)
    (hy : |c.y| ≤ π / 2) (ok : (classic_step f K).forward c = .ok d)
    (hk : ∀ x y, K.forward (z3_lam f c.x) c.y = .ok (x, y) → x = (f.to_meter * d.x - f.x0) * f.earth.ra →
      y = (f.to_meter * d.y - f.y0) * f.earth.ra → K.inverse x y = .ok (z3_lam f c.x, phi')) :
    Z3Comes (classic_step f K) f c d phi' := by
  refine z3_projection f K ha hu hv hr hg c d phi' hy ok fun lam X Y hp hF ex ey => ⟨0, ?_, fun _ => rfl⟩
  rw [z3_lam_prepare f _ _ _ _ hr hp] at hF ⊢
  rw [hk X Y hF ex ey]
  simp

/-- The same in a frame built from parameters. -/
theorem z3_full (params : Params) (f : Frame ℝ) (hf : Frame.from_params params = .ok f) (hg : f.geoc = false) (K : Kernel ℝ)
    (c d : Coord ℝ) (phi' : ℝ) (hy : |c.y| ≤ π / 2) (ok : (classic_step f K).forward c = .ok d)
    (hk : ∀ x y, K.forward (z3_lam f c.x) c.y = .ok (x, y) → x = (f.to_meter * d.x - f.x0) * f.earth.ra →
      y = (f.to_meter * d.y - f.y0) * f.earth.ra → K.inverse x y = .ok (z3_lam f c.x, phi')) :
    Z3Comes (classic_step f K) f c d phi' := by
  obtain ⟨v, -, -, -, hu, hv, -, -, hr⟩ := Frame.from_params_sound params f hf
  exact z3_classic_frame f (by rw [mul_comm]; exact v.ra) hu hv hr hg K c d phi' hy ok hk

/-- What a built frame satisfies besides. -/
theorem z3_frame_facts (params : Params) (f : Frame ℝ) (hf : Frame.from_params params = .ok f) :
    0 < f.k0 ∧ |f.phi0| ≤ π / 2 ∧ 0 ≤ f.earth.e ∧ f.earth.e < 1 ∧ f.earth.es = f.earth.e * f.earth.e := by
  obtain ⟨v, hk, hp, -⟩ := Frame.from_params_sound params f hf
  exact ⟨hk, hp, v.e0, v.e1, by rw [v.es, sq]⟩

/-- Any kernel whose forward sees the longitude only up to whole turns, where it gives back a longitude of `(-π, π]`. So the edge of the turn
needs no condition. With `+over` the longitude must be within half a turn of the central meridian. -/
theorem z3_full_turns (params : Params) (f : Frame ℝ) (hf : Frame.from_params params = .ok f) (hg : f.geoc = false) (K : Kernel ℝ)
    (c d : Coord ℝ) (phi' : ℝ) (hy : |c.y| ≤ π / 2)
    (hl : f.over = true → -π < c.x - f.from_greenwich - f.lam0 ∧ c.x - f.from_greenwich - f.lam0 ≤ π)
    (turn : ∀ l : ℝ, ∀ i : ℤ, K.forward (l + i * (2 * π)) c.y = K.forward l c.y) (ok : (classic_step f K).forward c = .ok d)
    (hk : ∀ l x y, (∃ i : ℤ, l = z3_lam f c.x + i * (2 * π)) → -π < l → l ≤ π → K.forward l c.y = .ok (x, y) →
      x = (f.to_meter * d.x - f.x0) * f.earth.ra → y = (f.to_meter * d.y - f.y0) * f.earth.ra → K.inverse x y = .ok (l, phi')) :
    Z3Comes (classic_step f K) f c d phi' := by
  obtain ⟨v, -, -, -, hu, hv, -, -, hr⟩ := Frame.from_params_sound params f hf
  refine z3_projection f K (by rw [mul_comm]; exact v.ra) hu hv hr hg c d phi' hy ok fun lam X Y hp hF ex ey => ?_
  have e := z3_lam_prepare f _ _ _ _ hr hp
  obtain ⟨i, i1, i2⟩ : ∃ i : ℤ, (-π < lam + 2 * π * i ∧ lam + 2 * π * i ≤ π) ∧ (f.over = true → i = 0) := by
    by_cases ho : f.over = true
    · have : lam = c.x - f.from_greenwich - f.lam0 := by rw [e]; simp [z3_lam, ho]
      exact ⟨0, by rw [this]; simpa using hl ho, fun _ => rfl⟩
    · obtain ⟨i, a, b⟩ := z2_wrap_name lam
      exact ⟨i, ⟨a, b⟩, fun h => absurd h ho⟩
  have r : lam + 2 * π * i = lam + i * (2 * π) := by ring
  rw [r] at i1
  exact ⟨i, by rw [r]; exact hk _ X Y ⟨i, by rw [e]⟩ i1.1 i1.2 (by rw [turn]; exact hF) ex ey, i2⟩

/-- Without `+over`, any statement of the round trip proved for the longitudes of `(-π, π)` holds for every longitude up to 10 rad: what comes
back is that place, named in `(-π, π)`. Only the last `1e-12` rad before the edges of the two turns are left out, of the turn around 0 and of
the one around the central meridian. This carries over every round trip of the other files, exact or not: `back` is their conclusion. -/
theorem z3_classic_any (f : Frame ℝ) (K : Kernel ℝ) (hr : f.prepare = .Run) (ho : f.over = false) (c d : Coord ℝ) (ten : |c.x| ≤ 10)
    (h0 : |angle.adjlon c.x| < π - 1.0e-12) (h1 : |angle.adjlon (c.x - f.from_greenwich - f.lam0)| < π - 1.0e-12)
    (ok : (classic_step f K).forward c = .ok d) (back : Coord ℝ → Except TransformError (Coord ℝ) → Prop)
    (known : ∀ b : Coord ℝ, |b.x| < π - 1.0e-12 → (classic_step f K).forward b = .ok d → back b ((classic_step f K).inverse d)) :
    back { c with x := angle.adjlon c.x } ((classic_step f K).inverse d) ∧ Z3Own f c.x (angle.adjlon c.x) := by
  obtain ⟨k, hk⟩ := angle.adjlon_congr c.x
  have e : angle.adjlon c.x = c.x + 2 * π * ((-k : ℤ) : ℝ) := by rw [hk]; push_cast; ring
  refine ⟨known _ h0 ?_, z3_name_of_turn _ 0 _ _ (-k) ho ten e (angle.adjlon_range _)⟩
  have same := z1_classic_turns f K c (-k) hr ho ten (by rw [← e]; have := pi_lt_four; norm_num at h0; linarith) h1
  rw [← e] at same
  exact same.trans ok

end ProjModel
