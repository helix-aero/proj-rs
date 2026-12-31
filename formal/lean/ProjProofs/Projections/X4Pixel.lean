import ProjProofs.LemmasC
import ProjModel.Gen.projections.gridshift.s06
import ProjModel.Gen.projections.gridshift.geotiff.georef.s02

/-! # A GeoTIFF of `gridshift`: the number written at a pixel is the one given at the place of this pixel -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel.X4Pixel

open Gen.projections.gridshift Gen.projections.gridshift.geotiff.georef Gen.projections.gridshift.geotiff LotC

/-- The file says `v` for the GeoKey `k`: one of its groups of four numbers, after the first group, starts with `k` and ends with `v`. -/
def X4Key (keys : Option (Array ℤ)) (k v : ℤ) : Prop :=
  ∃ a, keys = some a ∧ ∃ j : ℕ, 1 ≤ j ∧ 4 * j + 3 < a.size ∧ Rs.idx a (4 * j) = k ∧ Rs.idx a (4 * j + 3) = v

/-- What the matrix tag gives: nothing when it has not its 16 numbers. -/
def x4_sixteen (m : Option (Array ℝ)) : Option (Array ℝ) := m.filter fun a => decide (Int.ofNat a.size = 16)

/-- The tags of the file, read one after the other: the GeoKeys, the matrix, and the scale and the tie point when there is no matrix. -/
def X4Tags (d : Gen.outside.Decoder) (keys : Option (Array ℤ)) (matrix scale tie : Option (Array ℝ)) : Prop :=
  ∃ d1 d2, tags.optional_u16s (α := ℝ) d (Gen.outside.Tag.from_u16_exhaustive (α := ℝ) (GEO_KEYS (α := ℝ))) = .ok (keys, d1) ∧
    tags.optional_f64s d1 (Gen.outside.Tag.from_u16_exhaustive (α := ℝ) (GEO_MATRIX (α := ℝ))) = .ok (matrix, d2) ∧
    (x4_sixteen matrix = none → ∃ d3 d4, tags.optional_f64s d2 (Gen.outside.Tag.from_u16_exhaustive (α := ℝ) (GEO_PIXEL_SCALE (α := ℝ))) = .ok (scale, d3) ∧
      tags.optional_f64s d3 (Gen.outside.Tag.from_u16_exhaustive (α := ℝ) (GEO_TIE_POINTS (α := ℝ))) = .ok (tie, d4))

/-- The place `(mx, my)` in the units of the file of the point `(px, py)` of the image, columns to the east and rows down: by the matrix of the file when it has
one, else by its tie point and its scale (GeoTIFF 1.1, annex C). -/
def X4Model (matrix scale tie : Option (Array ℝ)) (px py mx my : ℝ) : Prop :=
  (∃ m, x4_sixteen matrix = some m ∧ mx = Rs.idx m 0 * px + Rs.idx m 1 * py + Rs.idx m 3 ∧ my = Rs.idx m 4 * px + Rs.idx m 5 * py + Rs.idx m 7) ∨
  (x4_sixteen matrix = none ∧ ∃ s t, scale = some s ∧ tie = some t ∧ mx = Rs.idx t 3 + (px - Rs.idx t 0) * Rs.idx s 0 ∧ my = Rs.idx t 4 - (py - Rs.idx t 1) * Rs.idx s 1)

/-- What the first `m` groups of keys say: whether one of them is `(k, v)`. -/
def X4Seen (keys : Array ℤ) (k v : ℤ) (m : ℕ) : Prop := ∃ j : ℕ, 1 ≤ j ∧ j ≤ m ∧ 4 * j + 3 < keys.size ∧ Rs.idx keys (4 * j) = k ∧ Rs.idx keys (4 * j + 3) = v

theorem x4_seen_succ (keys : Array ℤ) (k v : ℤ) (m : ℕ) (h : 4 * (m + 1) + 3 < keys.size) :
    X4Seen keys k v (m + 1) ↔ X4Seen keys k v m ∨ (Rs.idx keys (4 + 4 * m) = k ∧ Rs.idx keys (4 + 4 * m + 3) = v) := by
  have e : (4 + 4 * m : ℤ) = 4 * ((m + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e]
  constructor
  · rintro ⟨j, j1, j2, j3, j4, j5⟩
    rcases Nat.lt_or_ge j (m + 1) with c | c
    · exact .inl ⟨j, j1, by omega, j3, j4, j5⟩
    · have : j = m + 1 := by omega
      subst this
      exact .inr ⟨j4, j5⟩
  · rintro (⟨j, j1, j2, j3, j4, j5⟩ | ⟨j4, j5⟩)
    · exact ⟨j, j1, by omega, j3, j4, j5⟩
    · exact ⟨m + 1, by omega, le_refl _, h, j4, j5⟩

theorem x4_seen_all (keys : Array ℤ) (k v : ℤ) (m : ℕ) (h : keys.size ≤ 4 * (m + 1) + 3) : X4Seen keys k v m ↔ ∃ j : ℕ, 1 ≤ j ∧ 4 * j + 3 < keys.size ∧ Rs.idx keys (4 * j) = k ∧ Rs.idx keys (4 * j + 3) = v := by
  constructor
  · rintro ⟨j, j1, j2, j3, j4, j5⟩; exact ⟨j, j1, j3, j4, j5⟩
  · rintro ⟨j, j1, j3, j4, j5⟩; exact ⟨j, j1, by omega, j3, j4, j5⟩

theorem x4_keys (keys : Array ℤ) (fuel : keys.size ≤ 4 * Rs.loopFuel) (s : Bool × Bool × ℤ)
    (h : forIn (m := Except Unit) [:Rs.loopFuel] ((true, false, 4) : Bool × Bool × ℤ) (fun _ s =>
      if ¬s.2.2 + 3 < Int.ofNat keys.size then pure (ForInStep.done (s.1, s.2.1, s.2.2))
      else
        if Rs.idx keys s.2.2 = 1024 then
          if Rs.idx keys (s.2.2 + 3) = 1 then pure (ForInStep.yield (false, s.2.1, s.2.2 + 4))
          else
            if Rs.idx keys (s.2.2 + 3) ≠ 2 then do
              throw ()
              pure (ForInStep.yield (s.1, s.2.1, s.2.2 + 4))
            else pure (ForInStep.yield (s.1, s.2.1, s.2.2 + 4))
        else
          if Rs.idx keys s.2.2 = 1025 ∧ Rs.idx keys (s.2.2 + 3) = 1 then pure (ForInStep.yield (s.1, true, s.2.2 + 4))
          else pure (ForInStep.yield (s.1, s.2.1, s.2.2 + 4))) = .ok s) :
    (s.1 = false ↔ ∃ j : ℕ, 1 ≤ j ∧ 4 * j + 3 < keys.size ∧ Rs.idx keys (4 * j) = 1024 ∧ Rs.idx keys (4 * j + 3) = 1) ∧
      (s.2.1 = true ↔ ∃ j : ℕ, 1 ≤ j ∧ 4 * j + 3 < keys.size ∧ Rs.idx keys (4 * j) = 1025 ∧ Rs.idx keys (4 * j + 3) = 1) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  have sz : ([:Rs.loopFuel] : Std.Legacy.Range).size = Rs.loopFuel := by simp [Std.Legacy.Range.size]
  rw [sz] at h
  have start : ∀ k v, ¬ X4Seen keys k v 0 := by rintro k v ⟨j, j1, j2, -⟩; omega
  generalize hs : ((true, false, 4) : Bool × Bool × ℤ) = s0 at h
  have inv : ∃ m : ℕ, s0.2.2 = 4 + 4 * (m : ℤ) ∧ keys.size ≤ 4 * m + 4 * Rs.loopFuel ∧ (s0.1 = false ↔ X4Seen keys 1024 1 m) ∧ (s0.2.1 = true ↔ X4Seen keys 1025 1 m) := by
    subst hs
    exact ⟨0, by simp, by omega, by simp [start], by simp [start]⟩
  clear hs start sz fuel
  have len : (List.range' ([:Rs.loopFuel] : Std.Legacy.Range).start Rs.loopFuel ([:Rs.loopFuel] : Std.Legacy.Range).step).length = Rs.loopFuel := List.length_range'
  rw [← len] at inv
  clear len
  generalize List.range' ([:Rs.loopFuel] : Std.Legacy.Range).start Rs.loopFuel ([:Rs.loopFuel] : Std.Legacy.Range).step = l at h inv
  induction l generalizing s0 with
  | nil =>
    cases h
    obtain ⟨m, i1, i2, i3, i4⟩ := inv
    rw [List.length_nil] at i2
    rw [x4_seen_all keys _ _ m (by omega)] at i3 i4
    exact ⟨i3, i4⟩
  | cons x l ih =>
    obtain ⟨m, i1, i2, i3, i4⟩ := inv
    rw [List.length_cons] at i2
    obtain ⟨geo, area, i⟩ := s0
    dsimp only at i1 i3 i4
    subst i1
    rw [List.forIn_cons] at h
    dsimp only at h
    have hsz : ∀ q : ℕ, (Int.ofNat keys.size = (q : ℤ)) ↔ keys.size = q := fun q => by simp
    by_cases c : 4 + 4 * (m : ℤ) + 3 < Int.ofNat keys.size
    · have c' : 4 * (m + 1) + 3 < keys.size := by have : 4 + 4 * (m : ℤ) + 3 < (keys.size : ℤ) := c
                                                  omega
      have next : (4 : ℤ) + 4 * m + 4 = 4 + 4 * ((m + 1 : ℕ) : ℤ) := by push_cast; ring
      have sa := x4_seen_succ keys 1024 1 m c'
      have sb := x4_seen_succ keys 1025 1 m c'
      rw [if_neg (not_not.mpr c)] at h
      by_cases k1 : Rs.idx keys (4 + 4 * m) = 1024
      · rw [if_pos k1] at h
        have nb : ¬ (Rs.idx keys (4 + 4 * m) = 1025 ∧ Rs.idx keys (4 + 4 * m + 3) = 1) := by rintro ⟨q, -⟩; rw [k1] at q; norm_num at q
        by_cases k2 : Rs.idx keys (4 + 4 * m + 3) = 1
        · rw [if_pos k2] at h
          exact ih _ h ⟨m + 1, next, by omega, by rw [sa]; simp [k1, k2], by rw [sb, or_iff_left nb]; exact i4⟩
        · rw [if_neg k2] at h
          have na : ¬ (Rs.idx keys (4 + 4 * m) = 1024 ∧ Rs.idx keys (4 + 4 * m + 3) = 1) := fun q => k2 q.2
          split_ifs at h
          · cases h
          · exact ih _ h ⟨m + 1, next, by omega, by rw [sa, or_iff_left na]; exact i3, by rw [sb, or_iff_left nb]; exact i4⟩
      · rw [if_neg k1] at h
        have na : ¬ (Rs.idx keys (4 + 4 * m) = 1024 ∧ Rs.idx keys (4 + 4 * m + 3) = 1) := fun q => k1 q.1
        by_cases k3 : Rs.idx keys (4 + 4 * m) = 1025 ∧ Rs.idx keys (4 + 4 * m + 3) = 1
        · rw [if_pos k3] at h
          exact ih _ h ⟨m + 1, next, by omega, by rw [sa, or_iff_left na]; exact i3, by rw [sb]; simp [k3]⟩
        · rw [if_neg k3] at h
          exact ih _ h ⟨m + 1, next, by omega, by rw [sa, or_iff_left na]; exact i3, by rw [sb, or_iff_left k3]; exact i4⟩
    · rw [if_pos c] at h
      cases h
      have c' : keys.size ≤ 4 * (m + 1) + 3 := by have : ¬ 4 + 4 * (m : ℤ) + 3 < (keys.size : ℤ) := c
                                                  omega
      rw [x4_seen_all keys _ _ m c'] at i3 i4
      exact ⟨i3, i4⟩

def X4Post {β : Type} (Q : β → Prop) (x : Except Unit β) : Prop := ∀ v, x = .ok v → Q v

theorem x4_post_ok {β : Type} {Q : β → Prop} {b : β} (h : Q b) : X4Post Q (.ok b) := fun _ e => by cases e; exact h

theorem x4_post_stop {β γ : Type} {Q : β → Prop} {k : PUnit → Except Unit β} : X4Post Q (throw () >>= k) := fun _ e => by cases e

theorem x4_post_if {β : Type} {Q : β → Prop} {c : Prop} [Decidable c] {x y : Except Unit β} (hx : c → X4Post Q x) (hy : ¬ c → X4Post Q y) : X4Post Q (if c then x else y) := by
  by_cases h : c
  · rw [if_pos h]; exact hx h
  · rw [if_neg h]; exact hy h

theorem x4_post_bind {β γ : Type} {Q : γ → Prop} {x : Except Unit β} {k : β → Except Unit γ} (h : ∀ v, x = .ok v → X4Post Q (k v)) : X4Post Q (x >>= k) := by
  intro v e
  cases hx : x with
  | error w => rw [hx] at e; cases e
  | ok w => rw [hx] at e; exact h w hx v e

/-- The number by which the units of the file become those of the grid: radians for degrees, nothing for metres. -/
noncomputable def x4_unit (geo : Bool) : ℝ := if geo = true then Real.pi / 180 else 1

/-- A sound grid of `w` columns and `h` rows, each node of which is at the place that the file gives to its pixel: column `c` from the west, row `r` of the file from its first row, taken at the
centre of the pixel when `area`, in radians when `geo`. -/
structure X4Placed (matrix scale tie : Option (Array ℝ)) (geo area : Bool) (w h : ℤ) (e : Extent ℝ) (up : Bool) : Prop where
  kind : e.geographic = geo
  stepx : 0 < e.res_x ∧ e.inv_x = 1 / e.res_x
  stepy : 0 < e.res_y ∧ e.inv_y = 1 / e.res_y
  east : 1 ≤ w → w ≤ 2 ^ 32 → e.east = e.west + (w - 1) * e.res_x
  north : 1 ≤ h → h ≤ 2 ^ 32 → e.north = e.south + (h - 1) * e.res_y
  place : ∀ c r mx my : ℝ, X4Model matrix scale tie (c + (if area = true then 1 / 2 else 0)) (r + (if area = true then 1 / 2 else 0)) mx my →
    mx * x4_unit geo = e.west + c * e.res_x ∧ my * x4_unit geo = if up = true then e.south + r * e.res_y else e.north - r * e.res_y

theorem x4_leaf (matrix scale tie : Option (Array ℝ)) (geo area : Bool) (w h : ℤ) (d : Gen.outside.Decoder) (W N H v S T : ℝ)
    (hS : S = if v < 0.0 then N else N - v * f64_u32 (Rs.imax 0 (Rs.imin (2 ^ 32 - 1) (h - 1)))) (hT : T = if v < 0.0 then N - v * f64_u32 (Rs.imax 0 (Rs.imin (2 ^ 32 - 1) (h - 1))) else N)
    (M : ∀ c r mx my : ℝ, X4Model matrix scale tie (c + (if area = true then 1 / 2 else 0)) (r + (if area = true then 1 / 2 else 0)) mx my → mx = W + c * H ∧ my = N - r * v) :
    X4Post (fun o : (Extent ℝ × Bool) × Gen.outside.Decoder => X4Placed matrix scale tie geo area w h o.1.1 o.1.2) (do
      let t ← Extent.try_new (if geo = true then Domain.Geographic else Domain.Projected) (W * if geo = true then Num.pi / 180.0 else 1.0) (S * if geo = true then Num.pi / 180.0 else 1.0)
        ((W + H * f64_u32 (Rs.imax 0 (Rs.imin (2 ^ 32 - 1) (w - 1)))) * if geo = true then Num.pi / 180.0 else 1.0) (T * if geo = true then Num.pi / 180.0 else 1.0)
        (H * if geo = true then Num.pi / 180.0 else 1.0) (Num.abs v * if geo = true then Num.pi / 180.0 else 1.0)
      pure ((t, decide (v < 0.0)), d)) := by
  have u : (if geo = true then (Num.pi : ℝ) / 180.0 else 1.0) = x4_unit geo := by
    unfold x4_unit
    cases geo
    · simp [one_lit]
    · simp only [if_true, num_pi]; norm_num
  have z : (0.0 : ℝ) = 0 := by norm_num
  have fu : ∀ n : ℤ, 1 ≤ n → n ≤ 2 ^ 32 → (f64_u32 (Rs.imax 0 (Rs.imin (2 ^ 32 - 1) (n - 1))) : ℝ) = n - 1 := by
    intro n a b
    have : Rs.imax 0 (Rs.imin (2 ^ 32 - 1) (n - 1)) = n - 1 := by show max 0 (min (2 ^ 32 - 1) _) = _; omega
    rw [this]
    show ((n - 1 : ℤ) : ℝ) = _
    push_cast; ring
  rw [u]
  refine x4_post_bind fun e he => x4_post_ok ?_
  obtain ⟨dom, hd⟩ : ∃ dom, dom = if geo = true then Domain.Geographic else Domain.Projected := ⟨_, rfl⟩
  rw [← hd] at he
  have kd : decide (dom = Domain.Geographic) = geo := by rw [hd]; cases geo <;> rfl
  unfold Extent.try_new at he
  dsimp only at he
  split at he
  · cases he
  · rename_i ok
    rw [not_not] at ok
    obtain ⟨⟨-, r1⟩, r2⟩ := ok
    cases he
    have q0 : 0 < H * x4_unit geo := lt_trans (by norm_num) r1
    have q1 : 0 < Num.abs v * x4_unit geo := lt_trans (by norm_num) r2
    refine ⟨kd, ⟨q0, by simp only [num_div, one_lit]⟩, ⟨q1, by simp only [num_div, one_lit]⟩, fun a b => ?_, fun a b => ?_, fun c r mx my hm => ?_⟩
    · dsimp only; rw [fu w a b]; ring
    · dsimp only; rw [hS, hT, fu h a b, num_abs]
      by_cases c : v < 0.0
      · rw [if_pos c, if_pos c, abs_of_neg (by rwa [z] at c)]; ring
      · rw [if_neg c, if_neg c, abs_of_nonneg (by rw [z] at c; exact not_lt.mp c)]; ring
    · obtain ⟨rfl, rfl⟩ := M c r mx my hm
      dsimp only
      refine ⟨by ring, ?_⟩
      rw [hS, hT, num_abs]
      by_cases c : v < 0.0
      · rw [if_pos c, if_pos c, if_pos (by simpa using c), abs_of_neg (by rwa [z] at c)]; ring
      · rw [if_neg c, if_neg c, if_neg (by simpa using c), abs_of_nonneg (by rw [z] at c; exact not_lt.mp c)]; ring

theorem x4_extent (d : Gen.outside.Decoder) (w h : ℤ) (few : ∀ keys d', tags.optional_u16s (α := ℝ) d (Gen.outside.Tag.from_u16_exhaustive (α := ℝ) (GEO_KEYS (α := ℝ))) = .ok (some keys, d') → keys.size ≤ 4 * Rs.loopFuel) :
    X4Post (fun o : (Extent ℝ × Bool) × Gen.outside.Decoder => ∃ keys matrix scale tie, X4Tags d keys matrix scale tie ∧ ∃ geo area : Bool, (geo = false ↔ X4Key keys 1024 1) ∧ (area = true ↔ X4Key keys 1025 1) ∧
      X4Placed matrix scale tie geo area w h o.1.1 o.1.2) (read_extent d w h) := by
  have z : (0.0 : ℝ) = 0 := by norm_num
  have half : (0.5 : ℝ) = 1 / 2 := by norm_num
  have dir : ∀ matrix scale tie m, x4_sixteen matrix = some m → ¬ (¬Num.eq (Rs.idx m 1) 0.0 ∨ ¬Num.eq (Rs.idx m 4) 0.0) → ∀ px py mx my, X4Model matrix scale tie px py mx my →
      mx = Rs.idx m 3 + px * Rs.idx m 0 ∧ my = Rs.idx m 7 - py * -Rs.idx m 5 := by
    intro matrix scale tie m hm c px py mx my h
    rw [not_or, not_not, not_not, num_eq, num_eq, z] at c
    rcases h with ⟨m', e, rfl, rfl⟩ | ⟨e, -⟩
    · rw [hm] at e; cases e
      rw [c.1, c.2]; exact ⟨by ring, by ring⟩
    · rw [hm] at e; cases e
  have tied : ∀ matrix s t, x4_sixteen matrix = none → ∀ px py mx my, X4Model matrix (some s) (some t) px py mx my →
      mx = Rs.idx t 3 - Rs.idx t 0 * Rs.idx s 0 + px * Rs.idx s 0 ∧ my = Rs.idx t 4 + Rs.idx t 1 * Rs.idx s 1 - py * Rs.idx s 1 := by
    intro matrix s t hm px py mx my h
    rcases h with ⟨m', e, -⟩ | ⟨-, s', t', es', et, rfl, rfl⟩
    · rw [hm] at e; cases e
    · cases es'; cases et
      exact ⟨by ring, by ring⟩
  unfold read_extent
  dsimp only
  refine x4_post_bind fun k hk => ?_
  obtain ⟨keys, d1⟩ := k
  dsimp only
  cases keys with
  | none =>
    have no : ∀ k v, ¬ X4Key none k v := by rintro k v ⟨a, e, -⟩; cases e
    dsimp only
    refine x4_post_bind fun m hm => ?_
    obtain ⟨matrix, d2⟩ := m
    dsimp only
    cases hx : x4_sixteen matrix with
    | some m =>
      rw [show matrix.filter (fun m => decide (Int.ofNat m.size = 16)) = some m from hx]
      dsimp only
      have T : X4Tags d none matrix none none := ⟨d1, d2, hk, hm, fun e => by rw [hx] at e; cases e⟩
      refine x4_post_if (fun _ => x4_post_stop (γ := Unit)) fun c => ?_
      refine x4_post_if (fun a => by cases a) fun a => ?_
      refine x4_post_if (fun v => ?_) fun v => ?_
      · intro o ho
        refine ⟨_, _, _, _, T, true, false, (by simp [no]), (by simp [no]), x4_leaf matrix none none true false w h _ _ _ _ _ _ _ (if_pos v).symm (if_pos v).symm (fun i r mx my h => ?_) o ho⟩
        obtain ⟨rfl, rfl⟩ := dir _ _ _ m hx c _ _ _ _ h
        rw [if_neg Bool.false_ne_true]; exact ⟨by ring, by ring⟩
      · intro o ho
        refine ⟨_, _, _, _, T, true, false, (by simp [no]), (by simp [no]), x4_leaf matrix none none true false w h _ _ _ _ _ _ _ (if_neg v).symm (if_neg v).symm (fun i r mx my h => ?_) o ho⟩
        obtain ⟨rfl, rfl⟩ := dir _ _ _ m hx c _ _ _ _ h
        rw [if_neg Bool.false_ne_true]; exact ⟨by ring, by ring⟩
    | none =>
      rw [show matrix.filter (fun m => decide (Int.ofNat m.size = 16)) = none from hx]
      dsimp only
      refine x4_post_bind fun sc hsc => ?_
      obtain ⟨scale, d3⟩ := sc
      dsimp only
      refine x4_post_bind fun s es => ?_
      cases scale with
      | none => cases es
      | some s' =>
      cases es
      refine x4_post_if (fun _ => x4_post_stop (γ := Unit)) fun _ => ?_
      refine x4_post_bind fun ti hti => ?_
      obtain ⟨tie, d4⟩ := ti
      dsimp only
      refine x4_post_bind fun t et => ?_
      cases tie with
      | none => cases et
      | some t' =>
      cases et
      refine x4_post_if (fun _ => x4_post_stop (γ := Unit)) fun _ => ?_
      have T : X4Tags d none matrix (some s) (some t) := ⟨d1, d2, hk, hm, fun _ => ⟨d3, d4, hsc, hti⟩⟩
      refine x4_post_if (fun a => by cases a) fun a => ?_
      refine x4_post_if (fun v => ?_) fun v => ?_
      · intro o ho
        refine ⟨_, _, _, _, T, true, false, (by simp [no]), (by simp [no]), x4_leaf matrix (some s) (some t) true false w h _ _ _ _ _ _ _ (if_pos v).symm (if_pos v).symm (fun i r mx my h => ?_) o ho⟩
        obtain ⟨rfl, rfl⟩ := tied _ s t hx _ _ _ _ h
        rw [if_neg Bool.false_ne_true]; exact ⟨by ring, by ring⟩
      · intro o ho
        refine ⟨_, _, _, _, T, true, false, (by simp [no]), (by simp [no]), x4_leaf matrix (some s) (some t) true false w h _ _ _ _ _ _ _ (if_neg v).symm (if_neg v).symm (fun i r mx my h => ?_) o ho⟩
        obtain ⟨rfl, rfl⟩ := tied _ s t hx _ _ _ _ h
        rw [if_neg Bool.false_ne_true]; exact ⟨by ring, by ring⟩
  | some keys =>
    dsimp only
    refine x4_post_if (fun _ => x4_post_stop (γ := Unit)) fun _ => ?_
    refine x4_post_bind fun s hs => ?_
    obtain ⟨s2, s3⟩ := x4_keys keys (few keys d1 hk) s hs
    have said : ∀ k v, X4Key (some keys) k v ↔ ∃ j : ℕ, 1 ≤ j ∧ 4 * j + 3 < keys.size ∧ Rs.idx keys (4 * j) = k ∧ Rs.idx keys (4 * j + 3) = v := by
      intro k v
      constructor
      · rintro ⟨a, e, h⟩; cases e; exact h
      · intro h; exact ⟨keys, rfl, h⟩
    rw [← said] at s2 s3
    generalize s.1 = geo at *
    generalize s.2.1 = area at *
    refine x4_post_bind fun m hm => ?_
    obtain ⟨matrix, d2⟩ := m
    dsimp only
    cases hx : x4_sixteen matrix with
    | some m =>
      rw [show matrix.filter (fun m => decide (Int.ofNat m.size = 16)) = some m from hx]
      dsimp only
      have T : X4Tags d (some keys) matrix none none := ⟨d1, d2, hk, hm, fun e => by rw [hx] at e; cases e⟩
      refine x4_post_if (fun _ => x4_post_stop (γ := Unit)) fun c => ?_
      refine x4_post_if (fun a => ?_) fun a => ?_ <;> refine x4_post_if (fun v => ?_) fun v => ?_
      · intro o ho
        refine ⟨_, _, _, _, T, geo, area, s2, s3, x4_leaf matrix none none geo area w h _ _ _ _ _ _ _ (if_pos v).symm (if_pos v).symm (fun i r mx my h => ?_) o ho⟩
        obtain ⟨rfl, rfl⟩ := dir _ _ _ m hx c _ _ _ _ h
        rw [if_pos a, half]; exact ⟨by ring, by ring⟩
      · intro o ho
        refine ⟨_, _, _, _, T, geo, area, s2, s3, x4_leaf matrix none none geo area w h _ _ _ _ _ _ _ (if_neg v).symm (if_neg v).symm (fun i r mx my h => ?_) o ho⟩
        obtain ⟨rfl, rfl⟩ := dir _ _ _ m hx c _ _ _ _ h
        rw [if_pos a, half]; exact ⟨by ring, by ring⟩
      · intro o ho
        refine ⟨_, _, _, _, T, geo, area, s2, s3, x4_leaf matrix none none geo area w h _ _ _ _ _ _ _ (if_pos v).symm (if_pos v).symm (fun i r mx my h => ?_) o ho⟩
        obtain ⟨rfl, rfl⟩ := dir _ _ _ m hx c _ _ _ _ h
        rw [if_neg a]; exact ⟨by ring, by ring⟩
      · intro o ho
        refine ⟨_, _, _, _, T, geo, area, s2, s3, x4_leaf matrix none none geo area w h _ _ _ _ _ _ _ (if_neg v).symm (if_neg v).symm (fun i r mx my h => ?_) o ho⟩
        obtain ⟨rfl, rfl⟩ := dir _ _ _ m hx c _ _ _ _ h
        rw [if_neg a]; exact ⟨by ring, by ring⟩
    | none =>
      rw [show matrix.filter (fun m => decide (Int.ofNat m.size = 16)) = none from hx]
      dsimp only
      refine x4_post_bind fun sc hsc => ?_
      obtain ⟨scale, d3⟩ := sc
      dsimp only
      refine x4_post_bind fun s es => ?_
      cases scale with
      | none => cases es
      | some s' =>
      cases es
      refine x4_post_if (fun _ => x4_post_stop (γ := Unit)) fun _ => ?_
      refine x4_post_bind fun ti hti => ?_
      obtain ⟨tie, d4⟩ := ti
      dsimp only
      refine x4_post_bind fun t et => ?_
      cases tie with
      | none => cases et
      | some t' =>
      cases et
      refine x4_post_if (fun _ => x4_post_stop (γ := Unit)) fun _ => ?_
      have T : X4Tags d (some keys) matrix (some s) (some t) := ⟨d1, d2, hk, hm, fun _ => ⟨d3, d4, hsc, hti⟩⟩
      refine x4_post_if (fun a => ?_) fun a => ?_ <;> refine x4_post_if (fun v => ?_) fun v => ?_
      · intro o ho
        refine ⟨_, _, _, _, T, geo, area, s2, s3, x4_leaf matrix (some s) (some t) geo area w h _ _ _ _ _ _ _ (if_pos v).symm (if_pos v).symm (fun i r mx my h => ?_) o ho⟩
        obtain ⟨rfl, rfl⟩ := tied _ s t hx _ _ _ _ h
        rw [if_pos a, half]; exact ⟨by ring, by ring⟩
      · intro o ho
        refine ⟨_, _, _, _, T, geo, area, s2, s3, x4_leaf matrix (some s) (some t) geo area w h _ _ _ _ _ _ _ (if_neg v).symm (if_neg v).symm (fun i r mx my h => ?_) o ho⟩
        obtain ⟨rfl, rfl⟩ := tied _ s t hx _ _ _ _ h
        rw [if_pos a, half]; exact ⟨by ring, by ring⟩
      · intro o ho
        refine ⟨_, _, _, _, T, geo, area, s2, s3, x4_leaf matrix (some s) (some t) geo area w h _ _ _ _ _ _ _ (if_pos v).symm (if_pos v).symm (fun i r mx my h => ?_) o ho⟩
        obtain ⟨rfl, rfl⟩ := tied _ s t hx _ _ _ _ h
        rw [if_neg a]; exact ⟨by ring, by ring⟩
      · intro o ho
        refine ⟨_, _, _, _, T, geo, area, s2, s3, x4_leaf matrix (some s) (some t) geo area w h _ _ _ _ _ _ _ (if_neg v).symm (if_neg v).symm (fun i r mx my h => ?_) o ho⟩
        obtain ⟨rfl, rfl⟩ := tied _ s t hx _ _ _ _ h
        rw [if_neg a]; exact ⟨by ring, by ring⟩

/-- `floor_i32` is the floor on the whole `i32` range, negative values included. -/
theorem x4_floor (v : ℝ) (h0 : -2147483648 ≤ v) (h1 : v < 2147483647) : floor_i32 v = ⌊v⌋ := by
  by_cases hv : 0 ≤ v
  · have hf0 : (0 : ℤ) ≤ ⌊v⌋ := Int.floor_nonneg.mpr hv
    have hf1 : ⌊v⌋ < 2147483647 := by rw [Int.floor_lt]; exact_mod_cast h1
    have r0 : (0 : ℝ) ≤ (⌊v⌋ : ℝ) := by exact_mod_cast hf0
    have r1 : (⌊v⌋ : ℝ) < 2147483647 := by exact_mod_cast hf1
    unfold floor_i32
    simp only [num_isFinite, not_true, if_false, num_floor, num_le, num_lt, num_ge, num_gt, zero_lit, num_ofInt, if_true, id_run, id_pure,
      show (2147483647.0 : ℝ) = 2147483647 by norm_num]
    rw [if_neg (by simp [r0, r1]), if_neg]
    · exact satInt_int _ _ _ (by omega) (by omega)
    · push Not
      constructor
      · push_cast; linarith
      · push_cast; linarith
  have hf0 : (-2147483648 : ℤ) ≤ ⌊v⌋ := by rw [Int.le_floor]; exact_mod_cast h0
  have hf1 : ⌊v⌋ < 0 := by rw [Int.floor_lt]; push_cast; linarith
  have r0 : (-2147483648 : ℝ) ≤ (⌊v⌋ : ℝ) := by exact_mod_cast hf0
  have r1 : (⌊v⌋ : ℝ) < 0 := by exact_mod_cast hf1
  unfold floor_i32
  simp only [num_isFinite, not_true, if_false, num_floor, num_le, num_lt, num_ge, num_gt, zero_lit, num_ofInt, if_true, id_run, id_pure,
    show (2147483647.0 : ℝ) = 2147483647 by norm_num]
  rw [if_neg (fun h => by linarith [h.2]), if_neg]
  · exact satInt_int _ _ _ (by omega) (by omega)
  · push Not
    constructor
    · push_cast; linarith
    · push_cast; linarith

/-- The number that the file means by the sample `raw` of the band `s`: with the scale and the offset of the band when it has some. -/
noncomputable def x4_written (node : Node ℝ) (s : ℤ) (raw : ℝ) : ℝ := match Rs.getO node.scale s with
  | some k => raw * k + (Rs.getO node.offset s).getD 0
  | none => raw

theorem x4_value (node : Node ℝ) (s c r : ℤ) (raw : ℝ) (c0 : 0 ≤ c) (c1 : c < node.width) (w1 : node.width ≤ 2147483647) (r0 : 0 ≤ r) (r1 : r < node.height) (h1 : node.height ≤ 2147483647) (s1 : s < node.spp)
    (get : node.samples.get c r s node.width node.spp = some raw) (data : node.nodata ≠ some raw) :
    node.value s c (if node.bottom_up = true then r else node.height - 1 - r) = some (x4_written node s raw) := by
  have y : (if node.bottom_up = true then (if node.bottom_up = true then r else node.height - 1 - r) else node.height - 1 - (if node.bottom_up = true then r else node.height - 1 - r)) = r := by
    cases node.bottom_up <;> simp
  have nd : (Option.map (fun nodata : ℝ => decide (decide (Num.eq raw nodata) = true)) node.nodata).getD false = false := by
    cases hn : node.nodata with
    | none => rfl
    | some n =>
      have : raw ≠ n := fun e => data (by rw [hn, e])
      simp [num_eq, this]
  unfold Node.value
  rw [if_neg (by split <;> omega)]
  dsimp only
  rw [y, if_pos ⟨c0, by omega⟩, if_pos ⟨r0, by omega⟩, if_pos ⟨by omega, by omega⟩]
  simp only [Except.toOption, Option.bind_eq_bind, Option.bind_some, get, nd, Bool.false_eq_true, if_false]
  unfold x4_written f32_from_f64
  cases Rs.getO node.scale s <;> simp [num_add, num_mul, zero_lit, Num.toF32]

theorem x4_node (node : Node ℝ) (s c j : ℤ) (V : ℝ) (geo : node.extent.geographic = true) (c0 : 0 ≤ c) (c1 : c < node.width) (w1 : node.width ≤ 2147483647) (j0 : 0 ≤ j) (j1 : j < node.height) (h1 : node.height ≤ 2147483647)
    (stepx : 0 < node.extent.res_x ∧ node.extent.inv_x = 1 / node.extent.res_x) (stepy : 0 < node.extent.res_y ∧ node.extent.inv_y = 1 / node.extent.res_y) (east : node.extent.east = node.extent.west + (node.width - 1) * node.extent.res_x)
    (value : node.value s c j = some V) (data : node.nodata ≠ some V) (all : ∀ a b, 0 ≤ a → a < node.width → 0 ≤ b → b < node.height → ∃ v, node.value s a b = some v) :
    bilinear_sample node s (node.extent.west + c * node.extent.res_x) (node.extent.south + j * node.extent.res_y) = .ok V := by
  have cr : (0 : ℝ) ≤ c := by exact_mod_cast c0
  have cw : (c : ℝ) ≤ node.width - 1 := by exact_mod_cast (show c ≤ node.width - 1 by omega)
  have a1 : ¬ node.extent.west + c * node.extent.res_x < node.extent.west := by have := mul_nonneg cr stepx.1.le; linarith
  have a2 : ¬ node.extent.west + c * node.extent.res_x > node.extent.east := by
    rw [east]; have := mul_le_mul_of_nonneg_right cw stepx.1.le; simp only [gt_iff_lt, not_lt]; linarith
  have gx : (node.extent.west + c * node.extent.res_x - node.extent.west) * node.extent.inv_x = c := by
    rw [stepx.2, add_sub_cancel_left, mul_assoc, mul_one_div_cancel stepx.1.ne', mul_one]
  have gy : (node.extent.south + j * node.extent.res_y - node.extent.south) * node.extent.inv_y = j := by
    rw [stepy.2, add_sub_cancel_left, mul_assoc, mul_one_div_cancel stepy.1.ne', mul_one]
  have fl : ∀ n : ℤ, 0 ≤ n → n < 2147483647 → floor_i32 (n : ℝ) = n := by
    intro n a b
    rw [x4_floor (n : ℝ) (by have : (0 : ℝ) ≤ n := by exact_mod_cast a
                             linarith) (by exact_mod_cast b), Int.floor_intCast]
  have ok : node.nodata_value V = false := by
    unfold Node.nodata_value
    cases hn : node.nodata with
    | none => simp [num_isNan]
    | some n =>
      have : V ≠ n := fun e => data (by rw [hn, e])
      simp [num_eq, this, num_isNan]
  unfold bilinear_sample
  dsimp only
  rw [if_neg (not_not.mpr geo), if_neg a1, if_neg a2]
  simp only [num_sub, num_mul, num_ofInt, gx, gy, fl c c0 (by omega), fl j j0 (by omega), sub_self]
  rw [if_neg (by omega)]
  obtain ⟨x2, hx2, b0, b1⟩ : ∃ x2, x2 = (if c + 1 ≥ node.width then (if node.extent.full_world = true then 0 else node.width - 1) else c + 1) ∧ 0 ≤ x2 ∧ x2 < node.width := ⟨_, rfl, by split_ifs <;> omega, by split_ifs <;> omega⟩
  obtain ⟨y2, hy2, d0, d1⟩ : ∃ y2, y2 = (if j + 1 ≥ node.height then node.height - 1 else j + 1) ∧ 0 ≤ y2 ∧ y2 < node.height := ⟨_, rfl, by split_ifs <;> omega, by split_ifs <;> omega⟩
  obtain ⟨B, hB⟩ := all x2 j b0 b1 j0 j1
  obtain ⟨C, hC⟩ := all c y2 c0 c1 d0 d1
  obtain ⟨D, hD⟩ := all x2 y2 b0 b1 d0 d1
  rw [← hx2, ← hy2, value, hB, hC, hD]
  simp only [Rs.okOr, except_bind_ok, ok]
  have r4 : Rs.rangeI 0 4 = #[0, 1, 2, 3] := by rw [Rs.rangeI, show ((4 : ℤ) - 0).toNat = 4 from rfl]; simp [Array.range, Array.ofFn_succ]
  rw [r4]
  cases node.nodata_value B <;> cases node.nodata_value C <;> cases node.nodata_value D <;> simp [Rs.idx, zero_lit, one_lit, num_add, num_mul, num_sub, num_div, num_eq] <;> rfl

/-- What is written in a GeoTIFF of heights is what is read on the ground: for a grid that is accepted, in longitude and latitude, the number written at the pixel of column `c` and row `r` of the file (with its
scale and its offset) is exactly the answer at the place that GeoTIFF gives to this pixel, whether the file has a matrix or a tie point and a scale, whether a pixel is an area or a point, whether the rows go south or
north, and whether the pixels around hold data or not. -/
theorem x4_pixel (d d' : Gen.outside.Decoder) (node : Node ℝ) (s : ℤ) (ok : read_extent d node.width node.height = .ok ((node.extent, node.bottom_up), d')) (w0 : 1 ≤ node.width) (w1 : node.width ≤ 2147483647) (h0 : 1 ≤ node.height)
    (h1 : node.height ≤ 2147483647) (s1 : s < node.spp) (few : ∀ keys d', tags.optional_u16s (α := ℝ) d (Gen.outside.Tag.from_u16_exhaustive (α := ℝ) (GEO_KEYS (α := ℝ))) = .ok (some keys, d') → keys.size ≤ 4 * Rs.loopFuel)
    (all : ∀ i j, 0 ≤ i → i < node.width → 0 ≤ j → j < node.height → ∃ v, node.value s i j = some v) :
    ∃ keys matrix scale tie, X4Tags d keys matrix scale tie ∧ ∃ area : Bool, (area = true ↔ X4Key keys 1025 1) ∧ (¬ X4Key keys 1024 1 → ∀ (c r : ℤ) (raw mx my : ℝ), 0 ≤ c → c < node.width → 0 ≤ r → r < node.height →
      node.samples.get c r s node.width node.spp = some raw → node.nodata ≠ some raw → node.nodata ≠ some (x4_written node s raw) →
      X4Model matrix scale tie (c + (if area = true then 1 / 2 else 0)) (r + (if area = true then 1 / 2 else 0)) mx my →
      bilinear_sample node s (mx * (Real.pi / 180)) (my * (Real.pi / 180)) = .ok (x4_written node s raw)) := by
  obtain ⟨keys, matrix, scale, tie, T, geo, area, g, a, P⟩ := x4_extent d node.width node.height few _ ok
  refine ⟨keys, matrix, scale, tie, T, area, a, fun lonlat c r raw mx my c0 c1 r0 r1 get n1 n2 m => ?_⟩
  obtain rfl : geo = true := by
    cases geo
    · exact absurd (g.mp rfl) lonlat
    · rfl
  have p := P.place c r mx my m
  simp only [x4_unit, if_true] at p
  rw [p.1, p.2]
  have v := x4_value node s c r raw c0 c1 w1 r0 r1 h1 s1 get n1
  have north := P.north h0 (by omega)
  have e : (if node.bottom_up = true then node.extent.south + r * node.extent.res_y else node.extent.north - r * node.extent.res_y) =
      node.extent.south + ((if node.bottom_up = true then r else node.height - 1 - r : ℤ) : ℝ) * node.extent.res_y := by
    split
    · rfl
    · dsimp only at north
      rw [north]; push_cast; ring
  rw [e]
  exact x4_node node s c _ _ P.kind c0 c1 w1 (by split <;> omega) (by split <;> omega) h1 P.stepx P.stepy (P.east w0 (by omega)) v n2 all

end ProjModel.X4Pixel
