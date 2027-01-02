import ProjProofs.LemmasC
import ProjModel.Gen.projections.gridshift.tiles.s00

/-! # `gridshift/tiles`: what `Geometry::new` builds -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.projections.gridshift.tiles

open LotC

private theorem trailing_pow (m : ℕ) (h : m < 64) : Rs.trailingZeros ((2 ^ m : ℕ) : ℤ) = m := by
  unfold Rs.trailingZeros
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Int.toNat_natCast, id_run,
    show (64 - 0 + 1 - 1) / 1 = 64 by rfl]
  interval_cases m <;> rfl

private theorem ceil_covers (w t : ℤ) (hw : 0 < w) (ht : 0 < t) :
    0 < Int.tdiv (w + t - 1) t ∧ w ≤ Int.tdiv (w + t - 1) t * t := by
  rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]
  have h1 := Int.mul_ediv_add_emod (w + t - 1) t
  have h2 := Int.emod_lt_of_pos (w + t - 1) ht
  have h3 := Int.emod_nonneg (w + t - 1) ht.ne'
  have h4 : t * ((w + t - 1) / t) = (w + t - 1) / t * t := mul_comm _ _
  refine ⟨?_, by omega⟩
  exact Int.ediv_pos_of_pos_of_dvd (by omega) ht.le (by exact Int.dvd_refl _) |> fun _ => by
    have : 1 ≤ (w + t - 1) / t := Int.le_ediv_of_mul_le ht (by omega)
    omega

/-- A geometry that `new` accepts (non-negative sizes, as the Rust types give): every dimension is positive, the
tiles cover the image, a plane is a whole number of rows of tiles, the shifts when present are the logarithms of the
tile sizes, and a chunk holds all the samples or one. These are the facts that the lookup of a sample rests on. -/
theorem Geometry.new_spec (size tile : ℤ × ℤ) (layout : Layout) (spp : ℤ) (storage : Storage) (g : Geometry)
    (hspp : 0 ≤ spp) (h : Geometry.new (α := ℝ) size tile layout spp storage = .ok g) :
    g.width = size.1 ∧ g.height = size.2 ∧ g.spp = spp ∧ g.storage = storage ∧ g.layout = layout ∧ g.tile_w = tile.1 ∧
    (0 < g.width ∧ 0 < g.height) ∧ (0 < g.tile_w ∧ 0 < g.tile_h) ∧ (g.width ≤ g.across * g.tile_w ∧ 0 < g.across) ∧
    (∃ down, g.per_plane = g.across * down ∧ g.height ≤ down * g.tile_h) ∧
    (∀ a b, g.shifts = some (a, b) → 0 ≤ a ∧ 0 ≤ b ∧ g.tile_w = 2 ^ a.toNat ∧ g.tile_h = 2 ^ b.toNat) ∧
    0 < g.spp ∧ g.chunk_spp = (match g.storage with | .Chunky => g.spp | .Separate => 1) ∧
    g.tile_w * g.tile_h * g.chunk_spp ≤ 2 ^ 64 - 1 ∧ g.per_plane ≤ 2 ^ 64 - 1 := by
  obtain ⟨sw, sh⟩ := size
  obtain ⟨tw, th⟩ := tile
  unfold Geometry.new at h
  have chk : ∀ v w : ℤ, Except.mapError (fun (_ : Unit) => ()) (if 0 ≤ v ∧ v ≤ 2 ^ 64 - 1 then Except.ok v else Except.error ()) = .ok w
      → w = v ∧ 0 ≤ v ∧ v ≤ 2 ^ 64 - 1 := by
    intro v w hv; split_ifs at hv with c <;> cases hv; exact ⟨rfl, c⟩
  obtain ⟨a1, h1, h⟩ := bind_eq_ok h
  obtain ⟨e1, p1, q1⟩ := chk _ _ h1
  obtain ⟨a2, h2, h⟩ := bind_eq_ok h
  obtain ⟨e2, p2, q2⟩ := chk _ _ h2
  obtain ⟨a3, h3, h⟩ := bind_eq_ok h
  obtain ⟨e3, p3, q3⟩ := chk _ _ h3
  obtain ⟨a4, h4, h⟩ := bind_eq_ok h
  obtain ⟨e4, p4, q4⟩ := chk _ _ h4
  simp only at e1 e2 e3 e4 p1 p2 p3 p4 q1 q2 q3 q4 h
  subst a1 a2 a3 a4
  cases layout <;> simp only at h
  case' Tiles =>
    have T0 : 0 ≤ th ∧ th ≤ 2 ^ 64 - 1 := by omega
    generalize th = T at h T0 ⊢
  case' Strips =>
    have T0 : 0 ≤ Rs.imin th sh ∧ Rs.imin th sh ≤ 2 ^ 64 - 1 := by simp only [Rs.imin]; omega
    generalize Rs.imin th sh = T at h T0 ⊢
  all_goals
    by_cases c : (((sw = 0 ∨ sh = 0) ∨ tw = 0) ∨ T = 0) ∨ spp = 0
    · rw [if_pos c] at h; cases h
    rw [if_neg c] at h
    push Not at c
    obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := c
    try (
      by_cases d : tw = sw
      swap
      · rw [if_pos ⟨trivial, d⟩] at h; cases h
      rw [if_neg (show ¬ (True ∧ tw ≠ sw) from fun x => x.2 d)] at h)
    obtain ⟨pp, hpp, h⟩ := bind_eq_ok h
    obtain ⟨px, hpx, h⟩ := bind_eq_ok h
    have ck : ∀ (o : Option ℤ) (w : ℤ), Rs.okOr o () = .ok w → o = some w := by
      intro o w hw; cases o with
      | none => cases hw
      | some v => cases hw; rfl
    have ck2 : ∀ v w : ℤ, Rs.checkedI 0 (2 ^ 64 - 1) v = some w → w = v ∧ v ≤ 2 ^ 64 - 1 := by
      intro v w hv; unfold Rs.checkedI at hv; split_ifs at hv with c <;> cases hv; exact ⟨rfl, c.2⟩
    obtain ⟨epp, qpp⟩ := ck2 _ _ (ck _ _ hpp)
    have hpx' := ck _ _ hpx
    rw [Option.bind_eq_some_iff] at hpx'
    obtain ⟨m, hm, hm2⟩ := hpx'
    obtain ⟨em, -⟩ := ck2 _ _ hm
    obtain ⟨-, qm2⟩ := ck2 _ _ hm2
    rw [em] at qm2
    cases h
    have A := ceil_covers sw tw (by omega) (by omega)
    have D := ceil_covers sh T (by omega) (by omega)
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨show 0 < sw by omega, show 0 < sh by omega⟩, ⟨show 0 < tw by omega, show 0 < T by omega⟩,
      ⟨A.2, A.1⟩, ⟨_, epp, D.2⟩, ?_, show 0 < spp by omega, rfl, qm2, show pp ≤ 2 ^ 64 - 1 by omega⟩
    intro a b hab
    simp only at hab ⊢
    split_ifs at hab with p
    cases hab
    rw [Bool.and_eq_true] at p
    have pw : ∀ n : ℤ, n ≤ 2 ^ 64 - 1 → Rs.isPowerOfTwo n = true → 0 ≤ Rs.trailingZeros n ∧ n = 2 ^ (Rs.trailingZeros n).toNat := by
      intro n hn hp
      unfold Rs.isPowerOfTwo at hp
      rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
      obtain ⟨n0, e⟩ := hp
      have en : n = ((2 ^ n.toNat.log2 : ℕ) : ℤ) := by rw [e]; omega
      have lt : n.toNat.log2 < 64 := by
        rw [Nat.log2_lt (by omega)]; omega
      have t := trailing_pow _ lt
      rw [← en] at t
      rw [t]
      refine ⟨by omega, ?_⟩
      rw [Int.toNat_natCast]; exact_mod_cast en
    obtain ⟨x1, x2⟩ := pw tw q3 p.1
    obtain ⟨y1, y2⟩ := pw T T0.2 p.2
    exact ⟨x1, y1, x2, y2⟩

end ProjModel.Gen.projections.gridshift.tiles
