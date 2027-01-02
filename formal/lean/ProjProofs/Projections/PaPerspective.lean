import ProjProofs.Reals
import ProjModel.Gen.projections.nsper.s01

/-!
# `nsper +ellipsoidal`: the perspective of the ellipsoid (EPSG 9838)

The point drawn is where the line from the eye to the place meets the plane tangent at the origin; a place is refused when
the eye is under its horizon; what the inverse answers is on that line, at the height asked.
-/

namespace ProjModel.PaPersp

open Real

section ops
variable (a b : ℝ)
theorem nadd : @HAdd.hAdd ℝ ℝ ℝ (@instHAdd ℝ Num.toAdd) a b = a + b := rfl
theorem nsub : @HSub.hSub ℝ ℝ ℝ (@instHSub ℝ Num.toSub) a b = a - b := rfl
theorem nmul : @HMul.hMul ℝ ℝ ℝ (@instHMul ℝ Num.toMul) a b = a * b := rfl
theorem ndiv : @HDiv.hDiv ℝ ℝ ℝ (@instHDiv ℝ Num.toDiv) a b = a / b := rfl
theorem nneg : @Neg.neg ℝ Num.toNeg a = -a := rfl
theorem nlt : @LT.lt ℝ Num.toLT a b = (a < b) := rfl
theorem nle : @LE.le ℝ Num.toLE a b = (a ≤ b) := rfl
theorem ngt : @GT.gt ℝ Num.toLT a b = (b < a) := rfl
theorem nge : @GE.ge ℝ Num.toLE a b = (b ≤ a) := rfl
theorem lit0 : (0.0 : ℝ) = 0 := by norm_num
theorem lit1 : (1.0 : ℝ) = 1 := by norm_num
theorem lit2 : (2.0 : ℝ) = 2 := by norm_num
theorem lit05 : (0.5 : ℝ) = 1 / 2 := by norm_num
end ops

theorem fracPi4_real : (Rs.fracPi4 : ℝ) = π / 4 := by
  show π / (4.0 : ℝ) = π / 4
  norm_num

/-- Reads the generated term over `ℝ`. -/
macro "pa_per" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp (maxSteps := 2000000) only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, nadd, nsub,
    nmul, ndiv, nneg, nlt, nle, ngt, nge, num_ofScientific, lit0, lit1, lit2, lit05, num_eq, num_ofInt, num_pi, num_sqrt,
    num_sin, num_cos, num_tan, num_asin, num_acos, num_atan, num_atan2, num_hypot, num_abs, num_powf, num_powi, num_copysign, fracPi2_real,
    fracPi4_real, not_true_eq_false, not_false_eq_true, reduceCtorEq, Bool.false_eq_true, false_or, or_false, true_and,
    and_true, ite_false, ite_true] $[$loc]?)

@[simp] theorem idx0 (a b c : ℝ) : Rs.idx #[a, b, c] 0 = a := rfl
@[simp] theorem idx1 (a b c : ℝ) : Rs.idx #[a, b, c] 1 = b := rfl
@[simp] theorem idx2 (a b c : ℝ) : Rs.idx #[a, b, c] 2 = c := rfl

theorem ite_error {ε β : Type} {p : Prop} [Decidable p] {e : ε} {b : Except ε β} {o : β}
    (h : (if p then .error e else b) = .ok o) : b = .ok o := by
  split at h
  · cases h
  · exact h

theorem ite_or {β : Type} {p : Prop} [Decidable p] {a b c : β} (h : (if p then a else b) = c) :
    p ∧ a = c ∨ ¬ p ∧ b = c := by
  split at h
  · exact .inl ⟨‹_›, h⟩
  · exact .inr ⟨‹_›, h⟩

theorem list_inv {ι σ ε : Type} (l : List ι) (f : ι → σ → Except ε (ForInStep σ)) (P Q : σ → Prop)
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

/-- `for x in l`, with an invariant that counts the elements seen. -/
theorem walk {β σ : Type} (l : List β) (f : β → σ → Id (ForInStep σ)) (P : Nat → σ → Prop) (Q : σ → Prop)
    (step : ∀ i (h : i < l.length) s, P i s → (∃ s', f l[i] s = .done s' ∧ Q s') ∨ (∃ s', f l[i] s = .yield s' ∧ P (i + 1) s'))
    (last : ∀ s, P l.length s → Q s) (init : σ) (h0 : P 0 init) : Q (Id.run (forIn l init f)) := by
  induction l generalizing init P with
  | nil => exact last _ h0
  | cons a l ih =>
    rw [List.forIn_cons]
    rcases step 0 (by simp) init h0 with ⟨s', h, hq⟩ | ⟨s', h, hp⟩
    · simp only [List.getElem_cons_zero] at h; rw [h]; exact hq
    · simp only [List.getElem_cons_zero] at h; rw [h]
      exact ih (fun i s => P (i + 1) s) (fun i hi s hs => step (i + 1) (by simpa using hi) s hs)
        (fun s hs => last s (by simpa using hs)) s' hp

/-- What `meet` answers, `F` being the height read at a point of the line: the height is the one asked within `1e-7` m, or there is, within `1e-7` m
along the line, a point on the other side of it. `G` is what is known of the points on the way. -/
structure Met (F : ℝ → ℝ) (z len low top : ℝ) (G : ℝ → Prop) (r : ℝ) : Prop where
  way : G r
  near : |F r - z| < 1e-7 ∨ ∃ t, |r - t| * len < 1e-7 ∧
    (F r ≤ z ∧ (t = top ∨ G t ∧ z < F t) ∨ z < F r ∧ G t ∧ (t = low ∨ F t ≤ z))

/-- The state of the loop after `i` rounds. -/
structure Going (F : ℝ → ℝ) (z len low top : ℝ) (G : ℝ → Prop) (i : Nat) (u o x : ℝ) : Prop where
  gu : G u
  hu : u = low ∨ F u ≤ z
  ho : o = top ∨ G o ∧ z < F o
  open' : 1 ≤ i → 1e-7 ≤ |o - u| * len
  width : |o - u| * len * 2 ^ (i - 11) ≤ 6e19
  within : ∃ s, 0 < s ∧ s ≤ 1 ∧ x = o + s * (u - o)
  middle : 11 ≤ i → x = 1 / 2 * (u + o)

theorem going_next {F : ℝ → ℝ} {D z len low top : ℝ} {G : ℝ → Prop} {i : Nat} {u o x u' o' : ℝ} (len0 : 0 ≤ len)
    (mid : ∀ u o s, G u → (o = top ∨ G o) → 0 < s → s ≤ 1 → G (o + s * (u - o)))
    (g : Going F z len low top G i u o x) (new : F x ≤ z ∧ u' = x ∧ o' = o ∨ z < F x ∧ u' = u ∧ o' = x)
    (big : 1e-7 ≤ |o' - u'| * len) :
    Going F z len low top G (i + 1) u' o' (if (i : Int) < 10 ∧ (D - u') * (D - o') < 0 then D else 1 / 2 * (u' + o')) := by
  obtain ⟨gu, hu, ho, -, width, ⟨s, s0, s1, hx⟩, middle⟩ := g
  have gx : G x := hx ▸ mid u o s gu (ho.imp id And.left) s0 s1
  have less : |o' - u'| ≤ |o - u| ∧ (11 ≤ i → |o' - u'| = |o - u| / 2) := by
    rcases new with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · constructor
      · rw [hx, show o' - (o' + s * (u - o')) = s * (o' - u) by ring, abs_mul, abs_of_pos s0]
        exact mul_le_of_le_one_left (abs_nonneg _) s1
      · intro h
        rw [middle h, show o' - 1 / 2 * (u + o') = 1 / 2 * (o' - u) by ring, abs_mul, abs_of_pos (by norm_num)]; ring
    · constructor
      · rw [hx, show o + s * (u' - o) - u' = (1 - s) * (o - u') by ring, abs_mul, abs_of_nonneg (by linarith)]
        exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
      · intro h
        rw [middle h, show 1 / 2 * (u' + o) - u' = 1 / 2 * (o - u') by ring, abs_mul, abs_of_pos (by norm_num)]; ring
  refine ⟨?_, ?_, ?_, fun _ => big, ?_, ?_, ?_⟩
  · rcases new with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
    exacts [gx, gu]
  · rcases new with ⟨h, rfl, -⟩ | ⟨-, rfl, -⟩
    exacts [.inr h, hu]
  · rcases new with ⟨-, -, rfl⟩ | ⟨h, -, rfl⟩
    exacts [ho, .inr ⟨gx, h⟩]
  · rcases Nat.lt_or_ge i 11 with h | h
    · rw [show i + 1 - 11 = 0 by omega]
      rw [show i - 11 = 0 by omega] at width
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right less.1 len0) (by positivity)).trans width
    · rw [less.2 h, show i + 1 - 11 = (i - 11) + 1 by omega, pow_succ]
      refine le_of_eq_of_le ?_ width
      ring
  · split_ifs with h
    · obtain ⟨-, h⟩ := h
      have ne : u' - o' ≠ 0 := by
        intro e
        rw [show D - u' = D - o' by linarith] at h
        nlinarith [mul_self_nonneg (D - o')]
      refine ⟨(D - o') / (u' - o'), ?_, ?_, by field_simp; ring⟩
      · rcases ne.lt_or_gt with k | k
        · exact div_pos_of_neg_of_neg (by by_contra q; nlinarith) k
        · exact div_pos (by by_contra q; nlinarith) k
      · rcases ne.lt_or_gt with k | k
        · rw [div_le_one_of_neg k]; by_contra q; nlinarith
        · rw [div_le_one k]; by_contra q; nlinarith
    · exact ⟨1 / 2, by norm_num, by norm_num, by ring⟩
  · intro h
    rw [ite_eq_right (by omega)]

theorem rounds (F D : ℝ → ℝ) (z len low top : ℝ) (G : ℝ → Prop) (len0 : 0 ≤ len) (far : |top - low| * len ≤ 6e19) (g0 : G low)
    (mid : ∀ u o s, G u → (o = top ∨ G o) → 0 < s → s ≤ 1 → G (o + s * (u - o))) :
    ∃ r, (Id.run (forIn (Rs.rangeI 0 100) ((none : Option ℝ), low, top, low) fun round s =>
        if z < F s.2.2.2 then
          if |F s.2.2.2 - z| < 1.0e-7 ∨ |s.2.2.2 - s.2.1| * len < 1.0e-7 then
            (ForInStep.done (some s.2.2.2, s.2.1, s.2.2.2, s.2.2.2) : Id _)
          else ForInStep.yield (none, s.2.1, s.2.2.2,
            if round < 10 ∧ (D s.2.2.2 - s.2.1) * (D s.2.2.2 - s.2.2.2) < 0 then D s.2.2.2 else 1 / 2 * (s.2.1 + s.2.2.2))
        else
          if |F s.2.2.2 - z| < 1.0e-7 ∨ |s.2.2.1 - s.2.2.2| * len < 1.0e-7 then
            ForInStep.done (some s.2.2.2, s.2.2.2, s.2.2.1, s.2.2.2)
          else ForInStep.yield (none, s.2.2.2, s.2.2.1,
            if round < 10 ∧ (D s.2.2.2 - s.2.2.2) * (D s.2.2.2 - s.2.2.1) < 0 then D s.2.2.2 else 1 / 2 * (s.2.2.2 + s.2.2.1)))).1 =
      some r ∧ Met F z len low top G r := by
  have h7 : (1.0e-7 : ℝ) = 1e-7 := by norm_num
  rw [h7, ← Array.forIn_toList]
  refine walk _ _ (fun i (s : Option ℝ × ℝ × ℝ × ℝ) => s.1 = none ∧ Going F z len low top G i s.2.1 s.2.2.1 s.2.2.2)
    (fun s : Option ℝ × ℝ × ℝ × ℝ => ∃ r, s.1 = some r ∧ Met F z len low top G r) ?_ ?_ _ ?_
  · rintro i hi ⟨_, u, o, x⟩ ⟨-, g⟩
    have hi' : (Rs.rangeI 0 100).toList[i] = (i : Int) := by simp [Rs.rangeI]
    rw [hi']
    simp only at g ⊢
    have gx : G x := by
      obtain ⟨s, s0, s1, hx⟩ := g.within
      exact hx ▸ mid u o s g.gu (g.ho.imp id And.left) s0 s1
    by_cases h1 : z < F x
    · rw [ite_eq_left h1]
      by_cases h2 : |F x - z| < 1e-7 ∨ |x - u| * len < 1e-7
      · rw [ite_eq_left h2]
        exact .inl ⟨_, rfl, x, rfl, gx, h2.imp id fun h => ⟨u, h, .inr ⟨h1, g.gu, g.hu⟩⟩⟩
      · rw [ite_eq_right h2]
        exact .inr ⟨_, rfl, rfl, going_next len0 mid g (.inr ⟨h1, rfl, rfl⟩) (not_lt.mp (not_or.mp h2).2)⟩
    · rw [ite_eq_right h1]
      by_cases h2 : |F x - z| < 1e-7 ∨ |o - x| * len < 1e-7
      · rw [ite_eq_left h2]
        exact .inl ⟨_, rfl, x, rfl, gx, h2.imp id fun h => ⟨o, by rwa [abs_sub_comm], .inl ⟨not_lt.mp h1, g.ho⟩⟩⟩
      · rw [ite_eq_right h2]
        exact .inr ⟨_, rfl, rfl, going_next len0 mid g (.inl ⟨not_lt.mp h1, rfl, rfl⟩) (not_lt.mp (not_or.mp h2).2)⟩
  · rintro ⟨_, u, o, x⟩ ⟨-, g⟩
    have n : (Rs.rangeI 0 100).toList.length = 100 := by simp [Rs.rangeI]
    rw [n] at g
    have w := g.width
    have b := mul_le_mul_of_nonneg_right (g.open' (by norm_num)) (by positivity : (0 : ℝ) ≤ 2 ^ (100 - 11))
    simp only at w b
    norm_num at w b
    linarith
  · exact ⟨rfl, g0, .inl rfl, .inl rfl, fun h => by omega, by simpa using far, ⟨1, one_pos, le_rfl, by ring⟩, fun h => by omega⟩

end ProjModel.PaPersp

namespace ProjModel.Gen.projections.nsper

open Real PaPersp

/-- The perspective is refused exactly for a height of the eye that is not above 0. -/
theorem Perspective.pa_new_refused (frame : engine.Frame ℝ) (h z : ℝ) :
    (∃ e, Perspective.new frame h z = .error e) ↔ h ≤ 0 := by
  unfold Perspective.new
  pa_per
  by_cases hh : 0 < h
  · simp [hh, not_le.mpr hh]
  · simp [hh, not_lt.mp hh]

/-- What `new` stores, for the two directions of the local frame. -/
theorem Perspective.pa_new_unit (frame : engine.Frame ℝ) (h z : ℝ) (p : Perspective ℝ)
    (ok : Perspective.new frame h z = .ok p) :
    0 < p.h ∧ p.sin_phi0 ^ 2 + p.cos_phi0 ^ 2 = 1 ∧ p.frame = frame ∧ ∃ a b c, p.origin = #[a, b, c] := by
  unfold Perspective.new at ok
  pa_per at ok
  split at ok
  · cases ok
  rename_i hh
  simp only [Except.ok.injEq] at ok
  subst ok
  exact ⟨by simpa using hh, sin_sq_add_cos_sq _, rfl, _, _, _, rfl⟩

/-- East, north, up to geocentric is a rigid motion that takes 0 to the origin of the projection. -/
theorem Perspective.pa_geocentric_rigid (p : Perspective ℝ) (hu : p.sin_phi0 ^ 2 + p.cos_phi0 ^ 2 = 1)
    (e n u e' n' u' : ℝ) :
    let a := Perspective.geocentric p #[e, n, u]
    let b := Perspective.geocentric p #[e', n', u']
    (Rs.idx a 0 - Rs.idx b 0) ^ 2 + (Rs.idx a 1 - Rs.idx b 1) ^ 2 + (Rs.idx a 2 - Rs.idx b 2) ^ 2 =
        (e - e') ^ 2 + (n - n') ^ 2 + (u - u') ^ 2 ∧
      Perspective.geocentric p #[0, 0, 0] = #[Rs.idx p.origin 0, Rs.idx p.origin 1, Rs.idx p.origin 2] := by
  unfold Perspective.geocentric
  simp only [Id.run, idx0, idx1, idx2]
  pa_per
  constructor
  · simp only [idx0, idx1, idx2]
    linear_combination ((n - n') ^ 2 + (u - u') ^ 2) * hu
  · simp

/-- A place whose coordinates `prepare_forward` accepts is refused exactly when the eye does not see it. -/
theorem Perspective.pa_forward_refused (p : Perspective ℝ) (coord : engine.Coord ℝ) (lam phi X Y Z : ℝ)
    (hp : engine.prepare_forward p.frame coord.x coord.y = .ok (lam, phi))
    (hP : engine.geodetic_to_cartesian p.frame.earth lam phi coord.z = (X, Y, Z)) :
    Perspective.forward p coord = .error .OutsideDomain ↔ Perspective.sees p #[X, Y, Z] (vertical lam phi) = false := by
  unfold Perspective.forward
  simp only [hp]
  pa_per
  simp only [hP]
  split
  · rename_i h; simpa using h
  · rename_i h; simpa using h

/-- The geometry of the projection: the eye, the place and the point drawn, put back in the plane tangent at the origin,
are on one line. `k` is where on that line, the place being at 1; the only case left out is a place at the very height of
the eye, whose line never meets the plane. -/
theorem Perspective.pa_forward_central (p : Perspective ℝ) (hu : p.sin_phi0 ^ 2 + p.cos_phi0 ^ 2 = 1)
    (hm : p.frame.to_meter * p.frame.fr_meter = 1)
    (coord out : engine.Coord ℝ) (lam phi X Y Z : ℝ)
    (hp : engine.prepare_forward p.frame coord.x coord.y = .ok (lam, phi))
    (hP : engine.geodetic_to_cartesian p.frame.earth lam phi coord.z = (X, Y, Z))
    (ok : Perspective.forward p coord = .ok out) :
    let up := (X - Rs.idx p.origin 0) * p.cos_phi0 + (Z - Rs.idx p.origin 2) * p.sin_phi0
    let eye := p.viewpoint
    let drawn := Perspective.geocentric p #[p.frame.to_meter * out.x - p.frame.x0, p.frame.to_meter * out.y - p.frame.y0, 0]
    let k := p.h / (p.h - up)
    up ≠ p.h →
      Rs.idx drawn 0 = Rs.idx eye 0 + k * (X - Rs.idx eye 0) ∧ Rs.idx drawn 1 = Rs.idx eye 1 + k * (Y - Rs.idx eye 1) ∧
        Rs.idx drawn 2 = Rs.idx eye 2 + k * (Z - Rs.idx eye 2) := by
  intro up eye drawn k hne
  unfold Perspective.forward Perspective.up at ok
  simp only [hp] at ok
  pa_per at ok
  simp only [hP, idx0, idx1, idx2] at ok
  split at ok
  · cases ok
  simp only [Except.ok.injEq] at ok
  have hk : k * (p.h - up) = p.h := div_mul_cancel₀ _ (sub_ne_zero.mpr hne.symm)
  have hx : p.frame.to_meter * out.x - p.frame.x0 = k * (Y - Rs.idx p.origin 1) := by
    rw [← ok]; linear_combination (k * (Y - Rs.idx p.origin 1) + p.frame.x0) * hm
  have hy : p.frame.to_meter * out.y - p.frame.y0 =
      k * ((Z - Rs.idx p.origin 2) * p.cos_phi0 - (X - Rs.idx p.origin 0) * p.sin_phi0) := by
    rw [← ok]
    linear_combination (k * ((Z - Rs.idx p.origin 2) * p.cos_phi0 - (X - Rs.idx p.origin 0) * p.sin_phi0) + p.frame.y0) * hm
  have he : eye = Perspective.viewpoint p := rfl
  have hd : drawn = Perspective.geocentric p #[k * (Y - Rs.idx p.origin 1),
      k * ((Z - Rs.idx p.origin 2) * p.cos_phi0 - (X - Rs.idx p.origin 0) * p.sin_phi0), 0] := by
    rw [← hx, ← hy]
  rw [he, hd]
  unfold Perspective.viewpoint Perspective.geocentric
  simp only [Id.run]
  pa_per
  simp only [idx0, idx1, idx2]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination p.cos_phi0 * hk + k * (X - Rs.idx p.origin 0) * hu
  · ring
  · linear_combination p.sin_phi0 * hk + k * (Z - Rs.idx p.origin 2) * hu

/-- `meet`, when what it is given is not more than `6e19` m long: the hundred rounds are enough, whatever Newton proposes. -/
theorem Perspective.pa_meet (p : Perspective ℝ) (eye ray : Array ℝ) (z low top : ℝ) (G : ℝ → Prop)
    (far : |top - low| * √(dot ray ray) ≤ 6e19) (g0 : G low)
    (mid : ∀ u o s, G u → (o = top ∨ G o) → 0 < s → s ≤ 1 → G (o + s * (u - o))) :
    Met (fun t => (engine.cartesian_to_geodetic p.frame.earth (Rs.idx (point eye ray t) 0) (Rs.idx (point eye ray t) 1)
      (Rs.idx (point eye ray t) 2)).2.2) z √(dot ray ray) low top G (p.meet eye ray z low top) := by
  obtain ⟨r, h, m⟩ := rounds (fun t => (engine.cartesian_to_geodetic p.frame.earth (Rs.idx (point eye ray t) 0) (Rs.idx (point eye ray t) 1)
      (Rs.idx (point eye ray t) 2)).2.2)
    (fun t => t - ((engine.cartesian_to_geodetic p.frame.earth (Rs.idx (point eye ray t) 0) (Rs.idx (point eye ray t) 1)
      (Rs.idx (point eye ray t) 2)).2.2 - z) / dot (vertical (engine.cartesian_to_geodetic p.frame.earth (Rs.idx (point eye ray t) 0)
        (Rs.idx (point eye ray t) 1) (Rs.idx (point eye ray t) 2)).1 (engine.cartesian_to_geodetic p.frame.earth (Rs.idx (point eye ray t) 0)
        (Rs.idx (point eye ray t) 1) (Rs.idx (point eye ray t) 2)).2.1) ray) z √(dot ray ray) low top G (sqrt_nonneg _) far g0 mid
  have e : p.meet eye ray z low top = r := by
    unfold Perspective.meet
    have b : ∀ {β γ : Type} (x : Id β) (k : β → Id γ), (x >>= k) = k (Id.run x) := fun _ _ => rfl
    have q : ∀ {β : Type} (a : β), (pure a : Id β) = a := fun _ => rfl
    have q' : ∀ {β : Type} (a : Id β), Id.run a = a := fun _ => rfl
    simp only [b, q]
    pa_per
    simp only [q'] at h ⊢
    clear m far g0 mid
    split
    · rename_i v hv
      refine Option.some.inj (hv.symm.trans (Eq.trans ?_ h))
      congr!
    · rename_i hv
      refine absurd (hv.symm.trans (Eq.trans ?_ h)) (by simp)
      congr!
  rw [e]
  exact m
/-- The product `u v` scaled by the half-axes `A`, `A`, `B`. -/
noncomputable def scaled (A B : ℝ) (u v : Array ℝ) : ℝ := (Rs.idx u 0 * Rs.idx v 0 + Rs.idx u 1 * Rs.idx v 1) / A ^ 2 +
    Rs.idx u 2 * Rs.idx v 2 / B ^ 2

/-- The line of sight of a point of the map, from the eye to the plane tangent at the origin. -/
noncomputable def Perspective.ray (p : Perspective ℝ) (coord : engine.Coord ℝ) : Array ℝ :=
  let plane := Perspective.geocentric p #[p.frame.to_meter * coord.x - p.frame.x0, p.frame.to_meter * coord.y - p.frame.y0, 0]
  #[Rs.idx plane 0 - Rs.idx p.viewpoint 0, Rs.idx plane 1 - Rs.idx p.viewpoint 1, Rs.idx plane 2 - Rs.idx p.viewpoint 2]

/-- What the line of the eye `eye` and the ray `ray` has under the root, for the surface of half-axes `A`, `A`, `B`. -/
noncomputable def root (A B : ℝ) (eye ray : Array ℝ) : ℝ := scaled A B eye ray * scaled A B eye ray - scaled A B ray ray * (scaled A B eye eye - 1)

/-- Where `meet` starts: on the surface of half-axes `a + z`, `b + z`. -/
noncomputable def Perspective.low (p : Perspective ℝ) (ray : Array ℝ) (z : ℝ) : ℝ :=
  let A := p.frame.earth.a + z
  let B := Gen.ellipsoid.Ellipsoid.b p.frame.earth + z
  if z < p.eye_height then (-scaled A B p.viewpoint ray - √(root A B p.viewpoint ray)) / scaled A B ray ray
  else (-scaled A B p.viewpoint ray + √(root A B p.viewpoint ray)) / scaled A B ray ray

/-- The other end that is given to `meet`: the eye, or a point out of the surface. -/
noncomputable def Perspective.top (p : Perspective ℝ) (ray : Array ℝ) (z : ℝ) : ℝ :=
  if z < p.eye_height then 0 else (√(dot p.viewpoint p.viewpoint) + (p.frame.earth.a + z)) / √(dot ray ray)

/-- What the inverse does, step by step: it answers exactly when the line meets the surface of half-axes `a + z`, `b + z`, and when the eye sees the
point found by `meet`. -/
theorem Perspective.pa_inverse_iff (p : Perspective ℝ) (coord out : engine.Coord ℝ) :
    let z := p.frame.vto_meter * coord.z - p.frame.z0
    let ray := p.ray coord
    let spot := point p.viewpoint ray (p.meet p.viewpoint ray z (p.low ray z) (p.top ray z))
    let g := engine.cartesian_to_geodetic p.frame.earth (Rs.idx spot 0) (Rs.idx spot 1) (Rs.idx spot 2)
    p.inverse coord = .ok out ↔ 0 ≤ root (p.frame.earth.a + z) (Gen.ellipsoid.Ellipsoid.b p.frame.earth + z) p.viewpoint ray ∧
      p.sees spot (vertical g.1 g.2.1) = true ∧
      out = ⟨(engine.finish_angular p.frame g.1 g.2.1).1, (engine.finish_angular p.frame g.1 g.2.1).2, z, coord.t⟩ := by
  intro z ray spot g
  have s (A B : ℝ) (u v : Array ℝ) : Rs.idx u 0 * (1 / A) * (Rs.idx v 0 * (1 / A)) + Rs.idx u 1 * (1 / A) * (Rs.idx v 1 * (1 / A)) +
      Rs.idx u 2 * (1 / B) * (Rs.idx v 2 * (1 / B)) = scaled A B u v := by unfold scaled; ring
  have hr : ray = p.ray coord := rfl
  unfold Perspective.ray at hr
  simp only at hr
  unfold Perspective.inverse
  pa_per
  rw [← hr]
  simp only [spot, g, Perspective.low, Perspective.top, root, dot, idx0, idx1, idx2, s, Gen.ellipsoid.Ellipsoid.a', apply_ite Prod.fst,
      apply_ite Prod.snd]
  clear_value ray
  have key : ∀ (R : Prop) [Decidable R] (S : Bool) (X : engine.Coord ℝ), ((if ¬ R then Except.error engine.TransformError.OutsideDomain else
      if ¬ S = true then Except.error engine.TransformError.OutsideDomain else Except.ok X) = Except.ok out) ↔ R ∧ S = true ∧ out = X := by
    intro R _ S X
    by_cases h1 : R <;> by_cases h2 : S = true <;> simp [h1, h2, eq_comm]
  exact key _ _ _

theorem scaled_point (A B : ℝ) (eye ray : Array ℝ) (t : ℝ) : scaled A B (point eye ray t) (point eye ray t) =
    scaled A B ray ray * t ^ 2 + 2 * scaled A B eye ray * t + scaled A B eye eye := by
  unfold scaled point
  simp only [idx0, idx1, idx2]
  pa_per
  ring

/-- The line of sight of a point of the map goes down by `h` from the eye to the plane tangent at the origin. -/
theorem Perspective.pa_ray_down (p : Perspective ℝ) (hu : p.sin_phi0 ^ 2 + p.cos_phi0 ^ 2 = 1) (coord : engine.Coord ℝ) :
    p.cos_phi0 * Rs.idx (p.ray coord) 0 + p.sin_phi0 * Rs.idx (p.ray coord) 2 = -p.h := by
  unfold Perspective.ray Perspective.viewpoint Perspective.geocentric
  simp only [Id.run, idx0, idx1, idx2]
  pa_per
  simp only [idx0, idx1, idx2]
  linear_combination (-p.h) * hu

theorem Perspective.pa_ray_pos (p : Perspective ℝ) (hu : p.sin_phi0 ^ 2 + p.cos_phi0 ^ 2 = 1) (hh : 0 < p.h) (coord : engine.Coord ℝ) {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) : 0 < scaled A B (p.ray coord) (p.ray coord) := by
  have d := p.pa_ray_down hu coord
  unfold scaled
  generalize Rs.idx (p.ray coord) 0 = x at *
  generalize Rs.idx (p.ray coord) 1 = y at *
  generalize Rs.idx (p.ray coord) 2 = w at *
  have y0 := mul_self_nonneg y
  rcases eq_or_ne x 0 with hx | hx
  · have hw : w ≠ 0 := by rintro rfl; rw [hx] at d; linarith
    exact add_pos_of_nonneg_of_pos (div_nonneg (add_nonneg (mul_self_nonneg x) y0) (sq_nonneg A)) (div_pos (mul_self_pos.mpr hw) (pow_pos hB 2))
  · exact add_pos_of_pos_of_nonneg (div_pos (add_pos_of_pos_of_nonneg (mul_self_pos.mpr hx) y0) (pow_pos hA 2))
      (div_nonneg (mul_self_nonneg w) (sq_nonneg B))

/-- `meet` starts on the surface of half-axes `a + z`, `b + z`. -/
theorem Perspective.pa_low_on (p : Perspective ℝ) (ray : Array ℝ) (z : ℝ)
    (pos : 0 < scaled (p.frame.earth.a + z) (p.frame.earth.b + z) ray ray)
    (real : 0 ≤ root (p.frame.earth.a + z) (p.frame.earth.b + z) p.viewpoint ray) :
    scaled (p.frame.earth.a + z) (p.frame.earth.b + z) (point p.viewpoint ray (p.low ray z)) (point p.viewpoint ray (p.low ray z)) = 1 := by
  rw [scaled_point]
  have r := mul_self_sqrt real
  unfold Perspective.low
  unfold root at r ⊢
  generalize p.frame.earth.a + z = A at *
  generalize p.frame.earth.b + z = B at *
  simp only
  generalize √_ = w at *
  generalize scaled A B ray ray = m at *
  split_ifs <;> · field_simp; linear_combination r

/-- The way given to `meet` is not long. -/
theorem Perspective.pa_way (p : Perspective ℝ) (ray : Array ℝ) (z : ℝ) (hA : 0 < p.frame.earth.a + z) (hB : 0 < p.frame.earth.b + z)
    (pos : 0 < scaled (p.frame.earth.a + z) (p.frame.earth.b + z) ray ray)
    (real : 0 ≤ root (p.frame.earth.a + z) (p.frame.earth.b + z) p.viewpoint ray) :
    |p.top ray z - p.low ray z| * √(dot ray ray) ≤
      3 * √(dot p.viewpoint p.viewpoint) + 3 * (p.frame.earth.a + z) + 2 * (p.frame.earth.b + z) := by
  have on := p.pa_low_on ray z pos real
  have top : |p.top ray z| * √(dot ray ray) ≤ √(dot p.viewpoint p.viewpoint) + (p.frame.earth.a + z) := by
    unfold Perspective.top
    have n := sqrt_nonneg (dot p.viewpoint p.viewpoint)
    split_ifs
    · rw [abs_zero, zero_mul]; linarith
    · rw [abs_of_nonneg (div_nonneg (by linarith) (sqrt_nonneg _))]
      rcases (sqrt_nonneg (dot ray ray)).eq_or_lt with h | h
      · rw [← h, mul_zero]; linarith
      · rw [div_mul_cancel₀ _ h.ne']
  have low : |p.low ray z| * √(dot ray ray) ≤
      2 * (√(dot p.viewpoint p.viewpoint) + (p.frame.earth.a + z) + (p.frame.earth.b + z)) := by
    generalize p.low ray z = t at *
    generalize p.frame.earth.a + z = A at *
    generalize p.frame.earth.b + z = B at *
    obtain ⟨T, hT⟩ : ∃ T, T = √(dot p.viewpoint p.viewpoint) := ⟨_, rfl⟩
    have T0 : 0 ≤ T := hT ▸ sqrt_nonneg _
    have pd : ∀ v : Array ℝ, 0 ≤ dot v v := fun v => by
      unfold dot
      pa_per
      nlinarith [mul_self_nonneg (Rs.idx v 0), mul_self_nonneg (Rs.idx v 1), mul_self_nonneg (Rs.idx v 2)]
    have T2 : T ^ 2 = dot p.viewpoint p.viewpoint := by rw [hT, sq_sqrt (pd _)]
    rw [← hT]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, sq_abs, sq_sqrt (pd _)]
    unfold scaled at on
    unfold dot at T2 ⊢
    have h0 : Rs.idx (point p.viewpoint ray t) 0 = Rs.idx p.viewpoint 0 + t * Rs.idx ray 0 := rfl
    have h1 : Rs.idx (point p.viewpoint ray t) 1 = Rs.idx p.viewpoint 1 + t * Rs.idx ray 1 := rfl
    have h2 : Rs.idx (point p.viewpoint ray t) 2 = Rs.idx p.viewpoint 2 + t * Rs.idx ray 2 := rfl
    rw [h0, h1, h2] at on
    clear h0 h1 h2
    pa_per at T2 ⊢
    generalize Rs.idx p.viewpoint 0 = e0 at *
    generalize Rs.idx p.viewpoint 1 = e1 at *
    generalize Rs.idx p.viewpoint 2 = e2 at *
    generalize Rs.idx ray 0 = r0 at *
    generalize Rs.idx ray 1 = r1 at *
    generalize Rs.idx ray 2 = r2 at *
    have A2 : (e0 + t * r0) * (e0 + t * r0) + (e1 + t * r1) * (e1 + t * r1) ≤ A ^ 2 := by
      have : 0 ≤ (e2 + t * r2) * (e2 + t * r2) / B ^ 2 := div_nonneg (mul_self_nonneg _) (sq_nonneg _)
      exact (div_le_one (pow_pos hA 2)).mp (by linarith)
    have B2 : (e2 + t * r2) * (e2 + t * r2) ≤ B ^ 2 := by
      have : 0 ≤ ((e0 + t * r0) * (e0 + t * r0) + (e1 + t * r1) * (e1 + t * r1)) / A ^ 2 :=
        div_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (sq_nonneg _)
      exact (div_le_one (pow_pos hB 2)).mp (by linarith)
    have s : t ^ 2 * (r0 * r0 + r1 * r1 + r2 * r2) ≤ 2 * (A ^ 2 + B ^ 2) + 2 * T ^ 2 := by
      nlinarith [sq_nonneg (2 * e0 + t * r0), sq_nonneg (2 * e1 + t * r1), sq_nonneg (2 * e2 + t * r2)]
    nlinarith [mul_nonneg T0 hA.le, mul_nonneg T0 hB.le, mul_pos hA hB, sq_nonneg T, sq_nonneg A, sq_nonneg B]
  have tri := mul_le_mul_of_nonneg_right (abs_sub (p.top ray z) (p.low ray z)) (sqrt_nonneg (dot ray ray))
  linarith

/-- What the inverse answers is the place, read by `cartesian_to_geodetic`, of a point of the line from the eye through the point of the plane that is
asked. The eye sees it. Its height is the one asked to `1e-7` m, or `Met` gives a point within `1e-7` m of it, along the line, on the other side of
the height asked: that point is one whose height is read too, or one of the two ends given to `meet`. The conditions say that the height is not under
the centre of the ellipsoid, and that the eye is at most some `5e18` m away. -/
theorem Perspective.pa_inverse_on_ray (p : Perspective ℝ) (hu : p.sin_phi0 ^ 2 + p.cos_phi0 ^ 2 = 1) (hh : 0 < p.h) (coord out : engine.Coord ℝ)
    (ok : Perspective.inverse p coord = .ok out) :
    let height := p.frame.vto_meter * coord.z - p.frame.z0
    0 < p.frame.earth.a + height → 0 < p.frame.earth.b + height →
    3 * √(dot p.viewpoint p.viewpoint) + 3 * (p.frame.earth.a + height) + 2 * (p.frame.earth.b + height) ≤ 6e19 →
    let read := fun t => engine.cartesian_to_geodetic p.frame.earth (Rs.idx (point p.viewpoint (p.ray coord) t) 0)
      (Rs.idx (point p.viewpoint (p.ray coord) t) 1) (Rs.idx (point p.viewpoint (p.ray coord) t) 2)
    ∃ along, Met (fun t => (read t).2.2) height √(dot (p.ray coord) (p.ray coord)) (p.low (p.ray coord) height) (p.top (p.ray coord) height)
        (fun _ => True) along ∧
      (out.x, out.y) = engine.finish_angular p.frame (read along).1 (read along).2.1 ∧ out.z = height ∧ out.t = coord.t ∧
      p.sees (point p.viewpoint (p.ray coord) along) (vertical (read along).1 (read along).2.1) = true := by
  intro height hA hB far read
  obtain ⟨real, seen, rfl⟩ := (p.pa_inverse_iff coord out).mp ok
  have way := p.pa_way (p.ray coord) height hA hB (p.pa_ray_pos hu hh coord hA hB) real
  exact ⟨_, p.pa_meet _ _ height _ _ (fun _ => True) (way.trans far) trivial (fun _ _ _ _ _ _ _ => trivial), rfl, rfl, rfl, seen⟩

end ProjModel.Gen.projections.nsper
