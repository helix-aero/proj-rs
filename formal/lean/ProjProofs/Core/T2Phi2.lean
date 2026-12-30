import ProjProofs.Core.T2Kernels

/-!
# `phi2`: Newton's rounds on a packet
-/

namespace ProjModel.T2Kernels
open Gen.outside Gen.simd.kernels Gen.simd.math

variable {α ι : Type} [Num α]

theorem t2_sinh_series_lanes : ∃ g : α → α, ∀ l : Array α, sinh_series ⟨l⟩ = ⟨l.map g⟩ := by
  apply Exists.intro
  intro l
  conv_lhs => rw [t2_id l]
  simp only [sinh_series]
  t2_inside
  have := t2_horner l (fun x => x * x) (Rs.slice (Gen.fmath.SINH_COEFFS (α := α)) 0 7).reverse
    (fun _ => Rs.idx (Gen.fmath.SINH_COEFFS (α := α)) 7)
  rw [this]
  simp only [Id.run, pure_bind, t2_fma]
  rfl

theorem t2_sinh_exponential_lanes : ∃ g : α → α, ∀ l : Array α, sinh_exponential ⟨l⟩ = ⟨l.map g⟩ := by
  obtain ⟨E, hE⟩ := t2_exp_lanes (α := α)
  apply Exists.intro
  intro l
  conv_lhs => rw [t2_id l]
  simp only [sinh_exponential]
  rw [hE]
  simp only [Array.map_map]
  t2_inside
  rfl

/-- The three ways of `sinh` give each lane the same number. -/
theorem t2_sinh_lanes : ∃ g : α → α, ∀ l : Array α, Packet.sinh ⟨l⟩ = ⟨l.map g⟩ := by
  obtain ⟨S, hS⟩ := t2_sinh_series_lanes (α := α)
  obtain ⟨X, hX⟩ := t2_sinh_exponential_lanes (α := α)
  apply Exists.intro
  intro l
  have key : ∀ (f : α → α) (b : α → Bool),
      (if PacketMask.all (α := α) ⟨l.map b⟩ = true then (⟨l.map fun x => S (f x)⟩ : Packet α)
        else if ¬ PacketMask.any (α := α) ⟨l.map b⟩ = true then ⟨l.map fun x => X (f x)⟩
        else ⟨l.map fun x => if b x = true then S (f x) else X (f x)⟩) =
      ⟨l.map fun x => if b x = true then S (f x) else X (f x)⟩ := by
    intro f b
    split
    · rename_i h
      rw [t2_all] at h
      congr 1
      exact Array.map_congr_left fun x hx => by rw [ite_eq_left (h x hx)]
    · split
      · rename_i h
        rw [t2_any] at h
        congr 1
        exact Array.map_congr_left fun x hx => by rw [ite_eq_right fun c => h ⟨x, hx, c⟩]
      · rfl
  conv_lhs => rw [t2_id l]
  simp only [Packet.sinh]
  t2_inside
  simp only [hS, hX, Array.map_map, Function.comp_def]
  t2_inside
  rw [key]
  t2_inside
  rw [t2_patch]

/-! ## The rounds -/

/-- One round of `phi2` on `tau` and the lanes still active. -/
def t2_round (tok : PacketToken) (taup stol : Packet α) (e : α) (s : Packet α × PacketMask) : Packet α × PacketMask :=
  let k := fun value => (Packet.splat tok value : Packet α)
  let one := k 1.0
  let e2m := (1.0 : α) - e * e
  let tau1 := (s.1.mul_add s.1 one).sqrt
  let sig := ((k e).mul (((k e).mul s.1).div tau1).atanh).sinh
  let taupa := (sig.mul_add sig one).sqrt.mul_add s.1 (sig.mul tau1).neg
  let dtau := ((taup.sub taupa).mul ((k e2m).mul_add (s.1.mul s.1) one)).div
    (((k e2m).mul tau1).mul (taupa.mul_add taupa one).sqrt)
  (Packet.select s.2 (s.1.add dtau) s.1, s.2.and (α := α) (dtau.abs.ge stol))

theorem t2_atanh_some (l : Array ι) (f : ι → α) : ∃ g : ι → α, Packet.atanh ⟨l.map f⟩ = ⟨l.map g⟩ := by
  obtain ⟨g0, g1, hg⟩ := t2_atanh_lanes (α := α)
  by_cases h : ∀ y ∈ l.map f, Num.abs y < (0.15 : α)
  · exact ⟨g0 ∘ f, by rw [(hg _).1 h, Array.map_map]⟩
  · exact ⟨g1 ∘ f, by rw [(hg _).2 h, Array.map_map]⟩

/-- **A round moves the active lanes and leaves the others alone**, for good: a lane that has stopped never starts again. -/
theorem t2_round_form (tok : PacketToken) (l : Array ι) (h : (l.size : Int) = tok.width) (tp st : ι → α) (e : α)
    (t : ι → α) (a : ι → Bool) : ∃ d : ι → α,
    t2_round tok ⟨l.map tp⟩ ⟨l.map st⟩ e (⟨l.map t⟩, ⟨l.map a⟩) =
      (⟨l.map fun x => if a x = true then t x + d x else t x⟩, ⟨l.map fun x => a x && decide (Num.abs (d x) ≥ st x)⟩) := by
  obtain ⟨S, hS⟩ := t2_sinh_lanes (α := α)
  simp only [t2_round, t2_splat tok l h]
  t2_inside
  obtain ⟨g, hg⟩ := t2_atanh_some l fun x => e * t x / Num.sqrt (Num.fma (t x) (t x) 1.0)
  rw [hg]
  t2_inside
  rw [hS]
  simp only [Array.map_map, Function.comp_def]
  t2_inside
  exact ⟨_, rfl⟩

/-- **`phi2` is five rounds from its start, then `atan`**: leaving the loop early when no lane is active changes nothing. -/
theorem t2_phi2 (tok : PacketToken) (ts : Array α) (e : α) (h : (ts.size : Int) = tok.width) :
    let k := fun value => (Packet.splat tok value : Packet α)
    let taup := (((k 1.0).div ⟨ts⟩).sub ⟨ts⟩).div (k 2.0)
    let stol := (k (Num.sqrt Num.epsilon / 10.0)).mul ((k 1.0).max' taup.abs)
    let tau := Packet.select (taup.abs.gt (k 70.0)) (taup.mul (k (Num.exp (e * Num.atanh e)))) (taup.div (k (1.0 - e * e)))
    phi2 tok ⟨ts⟩ e =
      ((t2_round tok taup stol e)^[5] (tau, tau.abs.lt (k (2.0 / Num.sqrt Num.epsilon)))).1.atan := by
  intro k taup stol tau
  obtain ⟨tp, htp⟩ : ∃ f : α → α, taup = ⟨ts.map f⟩ := by
    simp only [taup, k, t2_splat tok ts h]
    apply Exists.intro
    conv_lhs => rw [t2_id ts]
    simp only [Array.map_map, Function.comp_def]
    t2_inside
    rfl
  obtain ⟨st, hst⟩ : ∃ f : α → α, stol = ⟨ts.map f⟩ := by
    simp only [stol, htp, k, t2_splat tok ts h]
    t2_inside
    exact ⟨_, rfl⟩
  obtain ⟨t0, ht0⟩ : ∃ f : α → α, tau = ⟨ts.map f⟩ := by
    simp only [tau, htp, k, t2_splat tok ts h]
    t2_inside
    exact ⟨_, rfl⟩
  obtain ⟨a0, ha0⟩ : ∃ f : α → Bool, tau.abs.lt (k (2.0 / Num.sqrt Num.epsilon)) = ⟨ts.map f⟩ := by
    simp only [ht0, k, t2_splat tok ts h]
    t2_inside
    exact ⟨_, rfl⟩
  let round := t2_round tok taup stol e
  have form : ∀ n, ∃ (t : α → α) (a : α → Bool),
      round^[n] (tau, tau.abs.lt (k (2.0 / Num.sqrt Num.epsilon))) = (⟨ts.map t⟩, ⟨ts.map a⟩) := by
    intro n
    induction n with
    | zero => exact ⟨t0, a0, by show (tau, _) = _; rw [ha0, ht0]⟩
    | succ n ih =>
      obtain ⟨t, a, ih⟩ := ih
      obtain ⟨d, hd⟩ := t2_round_form tok ts h tp st e t a
      rw [Function.iterate_succ_apply', ih]
      simp only [round, htp, hst]
      exact ⟨_, _, hd⟩
  have loop := LotC.range_inv 0 5 (by norm_num) (tau, tau.abs.lt (k (2.0 / Num.sqrt Num.epsilon)))
    (fun _ s => if ¬ PacketMask.any (α := α) s.2 = true then pure (ForInStep.done s) else pure (ForInStep.yield (round s)))
    (fun n s => s = round^[n.toNat] (tau, tau.abs.lt (k (2.0 / Num.sqrt Num.epsilon))))
    (fun s => s = round^[5] (tau, tau.abs.lt (k (2.0 / Num.sqrt Num.epsilon)))) rfl (fun _ h => h) (by
      rintro n s h0 h1 hs
      by_cases c : PacketMask.any (α := α) s.2 = true
      · right
        refine ⟨round s, by rw [ite_eq_right (not_not.2 c)]; rfl, ?_⟩
        rw [show (n + 1).toNat = n.toNat + 1 by omega, Function.iterate_succ_apply', ← hs]
      · left
        refine ⟨s, by rw [ite_eq_left c]; rfl, ?_⟩
        have fixed : round s = s := by
          obtain ⟨t, a, hta⟩ := form n.toNat
          rw [← hs] at hta
          obtain ⟨d, hd⟩ := t2_round_form tok ts h tp st e t a
          rw [hta] at c ⊢
          rw [t2_any] at c
          simp only [round, htp, hst]
          rw [hd]
          congr 2
          · exact Array.map_congr_left fun x hx => ite_eq_right fun ha => c ⟨x, hx, ha⟩
          · refine Array.map_congr_left fun x hx => ?_
            have : a x = false := by simpa using fun ha => c ⟨x, hx, ha⟩
            rw [this]; rfl
        have : round^[5] (tau, tau.abs.lt (k (2.0 / Num.sqrt Num.epsilon))) = round^[5 - n.toNat] s := by
          rw [hs, ← Function.iterate_add_apply]
          rw [show 5 - n.toNat + n.toNat = 5 by omega]
        rw [this, Function.iterate_fixed fixed])
  rw [← loop]
  rfl

/-- Everything `phi2` starts from, lane by lane. -/
theorem t2_phi2_start (e : α) : ∃ (tp st t0 : α → α) (a0 : α → Bool), ∀ (tok : PacketToken) (ts : Array α),
    (ts.size : Int) = tok.width → phi2 tok ⟨ts⟩ e =
      ((t2_round tok ⟨ts.map tp⟩ ⟨ts.map st⟩ e)^[5] (⟨ts.map t0⟩, ⟨ts.map a0⟩)).1.atan := by
  let tp : α → α := fun x => (1.0 / x - x) / 2.0
  let st : α → α := fun x => Num.sqrt Num.epsilon / 10.0 * (if (1.0 : α) > Num.abs (tp x) then 1.0 else Num.abs (tp x))
  let t0 : α → α := fun x => if decide (Num.abs (tp x) > 70.0) = true then tp x * Num.exp (e * Num.atanh e)
    else tp x / (1.0 - e * e)
  refine ⟨tp, st, t0, fun x => decide (Num.abs (t0 x) < 2.0 / Num.sqrt Num.epsilon), fun tok ts h => ?_⟩
  rw [t2_phi2 tok ts e h]
  have e1 : ((((Packet.splat tok 1.0 : Packet α)).div ⟨ts⟩).sub ⟨ts⟩).div (Packet.splat tok 2.0) = ⟨ts.map tp⟩ := by
    conv_lhs => rw [t2_id ts]
    simp only [t2_splat tok ts h]
    t2_inside
    rfl
  simp only [e1]
  simp only [t2_splat tok ts h]
  t2_inside
  rfl

end ProjModel.T2Kernels
