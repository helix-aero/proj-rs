import ProjProofs.Core.T2Kernels

/-!
# `tsfn` and `phi2`, lane by lane
-/

namespace ProjModel.T2Kernels
open Gen.outside Gen.simd.kernels Gen.simd.math

variable {α ι : Type} [Num α]

/-- `auxlat_convert` is the Clenshaw sum of the coefficients, last first, on each lane. -/
theorem t2_auxlat_convert (tok : PacketToken) (z s c f : Array α) (hz : (z.size : Int) = tok.width)
    (hs : s.size = z.size) (hc : c.size = z.size) :
    auxlat_convert tok ⟨z⟩ ⟨s⟩ ⟨c⟩ f = ⟨((z.zip s).zip c).map fun p =>
      p.1.1 + 2.0 * p.1.2 * p.2 * (f.toList.reverse.foldl
        (fun u k => (Num.fma (2.0 * (p.2 - p.1.2) * (p.2 + p.1.2)) u.1 (k - u.2), u.1)) (0.0, 0.0)).1⟩ := by
  obtain ⟨a1, a2, a3⟩ := t2_pair z s hs
  obtain ⟨b1, b2, b3⟩ := t2_pair (z.zip s) c (by omega)
  have hl : (((z.zip s).zip c).size : Int) = tok.width := by omega
  have a1' : z = ((z.zip s).zip c).map fun p => p.1.1 := by
    conv_lhs => rw [a1, b1]
    simp only [Array.map_map]; rfl
  have a2' : s = ((z.zip s).zip c).map fun p => p.1.2 := by
    conv_lhs => rw [a2, b1]
    simp only [Array.map_map]; rfl
  generalize (z.zip s).zip c = l at *
  subst a1' b2 a2'
  simp only [auxlat_convert, t2_splat tok l hl, t2_zero tok l hl]
  t2_inside
  have loop : ∀ (cs : List α) (u v : (α × α) × α → α),
      (forIn cs ((⟨l.map u⟩, ⟨l.map v⟩) : Packet α × Packet α) (fun k q => pure (ForInStep.yield
        (Packet.mul_add ⟨l.map fun p => 2.0 * (p.2 - p.1.2) * (p.2 + p.1.2)⟩ q.1
          (Packet.with' (⟨l.map fun _ => k⟩ : Packet α) q.2 fun a b => a - b), q.1))) : Id (Packet α × Packet α)) =
      pure (⟨l.map fun p => (cs.foldl (fun u k => (Num.fma (2.0 * (p.2 - p.1.2) * (p.2 + p.1.2)) u.1 (k - u.2), u.1))
          (u p, v p)).1⟩,
        ⟨l.map fun p => (cs.foldl (fun u k => (Num.fma (2.0 * (p.2 - p.1.2) * (p.2 + p.1.2)) u.1 (k - u.2), u.1))
          (u p, v p)).2⟩) := by
    intro cs
    induction cs with
    | nil => intro u v; simp
    | cons k cs ih =>
      intro u v
      have := ih (fun p => Num.fma (2.0 * (p.2 - p.1.2) * (p.2 + p.1.2)) (u p) (k - v p)) u
      simp only [List.forIn_cons, List.foldl_cons, t2_with, t2_fma] at this ⊢
      exact this
  have := loop f.toList.reverse (fun _ => 0.0) (fun _ => 0.0)
  rw [← Array.forIn_toList, Array.toList_reverse, this]
  simp only [Id.run, pure_bind, t2_with]
  rfl

/-! ## `tsfn` -/

theorem t2_tsfn_lanes (e : α) : ∃ g0 g1 : α × α → α, ∀ (tok : PacketToken) (l : Array (α × α)),
    (l.size : Int) = tok.width →
    ((∀ p ∈ l, Num.abs (e * p.1) < (0.15 : α)) → tsfn tok ⟨l.map fun p => p.1⟩ ⟨l.map fun p => p.2⟩ e = ⟨l.map g0⟩) ∧
    (¬ (∀ p ∈ l, Num.abs (e * p.1) < (0.15 : α)) →
      tsfn tok ⟨l.map fun p => p.1⟩ ⟨l.map fun p => p.2⟩ e = ⟨l.map g1⟩) := by
  obtain ⟨E, hE⟩ := t2_exp_lanes (α := α)
  obtain ⟨A0, A1, hA⟩ := t2_atanh_lanes (α := α)
  apply Exists.intro
  apply Exists.intro
  intro tok l hl
  have c : (∀ y ∈ l.map (fun p => e * p.1), Num.abs y < (0.15 : α)) ↔ ∀ p ∈ l, Num.abs (e * p.1) < (0.15 : α) :=
    t2_mem_map l _ _
  constructor
  · intro h
    simp only [tsfn, t2_splat tok l hl, t2_zero tok l hl]
    t2_inside
    rw [(hA _).1 (c.2 h)]
    simp only [Array.map_map]
    t2_inside
    rw [hE]
    simp only [Array.map_map]
    t2_inside
    rfl
  · intro h
    simp only [tsfn, t2_splat tok l hl, t2_zero tok l hl]
    t2_inside
    rw [(hA _).2 fun t => h (c.1 t)]
    simp only [Array.map_map]
    t2_inside
    rw [hE]
    simp only [Array.map_map]
    t2_inside
    rfl

/-- **`tsfn`, one lane**: the result of lane `i` is what `tsfn` gives alone on the sine and cosine of lane `i`, when all
lanes take the series of `atanh`, or when lane `i` does not. -/
theorem t2_tsfn (tok : PacketToken) (s co : Array α) (e : α) (hs : (s.size : Int) = tok.width) (hc : co.size = s.size)
    (i : ℕ) (hi : i < s.size)
    (h : (∀ y ∈ s, Num.abs (e * y) < (0.15 : α)) ∨ ¬ Num.abs (e * s[i]) < (0.15 : α)) :
    (tsfn tok ⟨s⟩ ⟨co⟩ e).lanes.size = s.size ∧
    (tsfn tok ⟨s⟩ ⟨co⟩ e).lanes[i]? = (tsfn ⟨1⟩ ⟨#[s[i]]⟩ ⟨#[co[i]]⟩ e).lanes[0]? := by
  obtain ⟨g0, g1, hg⟩ := t2_tsfn_lanes e
  obtain ⟨a1, a2, a3⟩ := t2_pair s co hc
  have big := hg tok (s.zip co) (by omega)
  have one := hg ⟨1⟩ #[(s[i], co[i])] rfl
  rw [← a1, ← a2] at big
  simp only [List.map_toArray, List.map] at one
  have hz : (s.zip co)[i]'(by omega) = (s[i], co[i]) := by simp
  have mem : ∀ P : α → Prop, (∀ p ∈ s.zip co, P p.1) ↔ ∀ y ∈ s, P y := by
    intro P
    conv_rhs => rw [a1]
    exact (t2_mem_map _ _ _).symm
  have m := mem fun y => Num.abs (e * y) < (0.15 : α)
  rcases h with h | h
  · have hsi := h s[i] (Array.getElem_mem hi)
    rw [big.1 (m.2 h), one.1 (by simpa using hsi)]
    simp [a3, hi]
  · have no : ¬ ∀ y ∈ s, Num.abs (e * y) < (0.15 : α) := fun t => h (t _ (Array.getElem_mem hi))
    rw [big.2 fun t => no (m.1 t), one.2 (by simpa using h)]
    simp [a3, hi]

/-- Over the reals, with an eccentricity under 0.15 (the Earth's is 0.082) the lanes of `tsfn` never meet. -/
theorem t2_tsfn_earth (tok : PacketToken) (s co : Array ℝ) (e : ℝ) (he : |e| < 0.15) (hs : (s.size : Int) = tok.width)
    (hc : co.size = s.size) (h1 : ∀ y ∈ s, |y| ≤ 1) (i : ℕ) (hi : i < s.size) :
    (tsfn tok ⟨s⟩ ⟨co⟩ e).lanes[i]? = (tsfn ⟨1⟩ ⟨#[s[i]]⟩ ⟨#[co[i]]⟩ e).lanes[0]? := by
  refine (t2_tsfn tok s co e hs hc i hi (Or.inl fun y hy => ?_)).2
  rw [num_abs, abs_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg e) (h1 y hy)) he

end ProjModel.T2Kernels
