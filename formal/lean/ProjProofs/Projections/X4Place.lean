import ProjProofs.LemmasC
import ProjModel.Gen.projections.models.grid_tiff.s01

/-! # A GeoTIFF of `deformation`: every node at the place that the file says -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel.X4Place

open Gen.projections.models.grid Gen.projections.models.grid_tiff LotC

/-- The file says `v` for the GeoKey `k`: one of its groups of four numbers, after the first group, starts with `k` and ends with `v`. -/
def X4Key (es : Array Entry) (p : Array ℤ) (k v : ℤ) : Prop :=
  ∃ keys, entry_shorts (α := ℝ) es p 34735 = some keys ∧ ∃ j : ℕ, 1 ≤ j ∧ 4 * j + 3 < keys.size ∧ Rs.idx keys (4 * j) = k ∧ Rs.idx keys (4 * j + 3) = v

/-- The place `(mx, my)` in the units of the file of the point `(px, py)` of the image, columns to the east and rows down: by the matrix of the file when it has
one, else by its tie point and its scale (GeoTIFF 1.1, annex C). -/
def X4Model (es : Array Entry) (p : Array ℤ) (px py mx my : ℝ) : Prop :=
  (∃ m, entry_f64s es p 34264 = some m ∧ mx = Rs.idx m 0 * px + Rs.idx m 1 * py + Rs.idx m 3 ∧ my = Rs.idx m 4 * px + Rs.idx m 5 * py + Rs.idx m 7) ∨
  (entry_f64s (α := ℝ) es p 34264 = none ∧ ∃ s t, entry_f64s es p 33550 = some s ∧ entry_f64s es p 33922 = some t ∧
    mx = Rs.idx t 3 + (px - Rs.idx t 0) * Rs.idx s 0 ∧ my = Rs.idx t 4 - (py - Rs.idx t 1) * Rs.idx s 1)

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

theorem x4_keys {γ : Type} (keys : Array ℤ) (fuel : keys.size ≤ 4 * Rs.loopFuel) (s : Option γ × Bool × Bool × ℤ)
    (h : forIn (m := Option) [:Rs.loopFuel] ((none, true, false, 4) : Option γ × Bool × Bool × ℤ) (fun _ s =>
      if ¬s.2.2.2 + 3 < Int.ofNat keys.size then pure (ForInStep.done (none, s.2.1, s.2.2.1, s.2.2.2))
      else
        if Rs.idx keys s.2.2.2 = 1024 then
          if Rs.idx keys (s.2.2.2 + 3) = 1 then pure (ForInStep.yield (none, false, s.2.2.1, s.2.2.2 + 4))
          else
            if Rs.idx keys (s.2.2.2 + 3) ≠ 2 then do
              let r ← none
              pure (ForInStep.done (some r, s.2.1, s.2.2.1, s.2.2.2))
            else pure (ForInStep.yield (none, s.2.1, s.2.2.1, s.2.2.2 + 4))
        else
          if Rs.idx keys s.2.2.2 = 1025 ∧ Rs.idx keys (s.2.2.2 + 3) = 1 then pure (ForInStep.yield (none, s.2.1, true, s.2.2.2 + 4))
          else pure (ForInStep.yield (none, s.2.1, s.2.2.1, s.2.2.2 + 4))) = some s) :
    s.1 = none ∧ (s.2.1 = false ↔ ∃ j : ℕ, 1 ≤ j ∧ 4 * j + 3 < keys.size ∧ Rs.idx keys (4 * j) = 1024 ∧ Rs.idx keys (4 * j + 3) = 1) ∧
      (s.2.2.1 = true ↔ ∃ j : ℕ, 1 ≤ j ∧ 4 * j + 3 < keys.size ∧ Rs.idx keys (4 * j) = 1025 ∧ Rs.idx keys (4 * j + 3) = 1) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  have sz : ([:Rs.loopFuel] : Std.Legacy.Range).size = Rs.loopFuel := by simp [Std.Legacy.Range.size]
  rw [sz] at h
  have start : ∀ k v, ¬ X4Seen keys k v 0 := by rintro k v ⟨j, j1, j2, -⟩; omega
  generalize hs : ((none, true, false, 4) : Option γ × Bool × Bool × ℤ) = s0 at h
  have inv : ∃ m : ℕ, s0.1 = none ∧ s0.2.2.2 = 4 + 4 * (m : ℤ) ∧ keys.size ≤ 4 * m + 4 * Rs.loopFuel ∧ (s0.2.1 = false ↔ X4Seen keys 1024 1 m) ∧ (s0.2.2.1 = true ↔ X4Seen keys 1025 1 m) := by
    subst hs
    exact ⟨0, rfl, by simp, by omega, by simp [start], by simp [start]⟩
  clear hs start sz fuel
  have len : (List.range' ([:Rs.loopFuel] : Std.Legacy.Range).start Rs.loopFuel ([:Rs.loopFuel] : Std.Legacy.Range).step).length = Rs.loopFuel := List.length_range'
  rw [← len] at inv
  clear len
  generalize List.range' ([:Rs.loopFuel] : Std.Legacy.Range).start Rs.loopFuel ([:Rs.loopFuel] : Std.Legacy.Range).step = l at h inv
  induction l generalizing s0 with
  | nil =>
    cases h
    obtain ⟨m, i0, i1, i2, i3, i4⟩ := inv
    rw [List.length_nil] at i2
    rw [x4_seen_all keys _ _ m (by omega)] at i3 i4
    exact ⟨i0, i3, i4⟩
  | cons x l ih =>
    obtain ⟨m, i0, i1, i2, i3, i4⟩ := inv
    rw [List.length_cons] at i2
    obtain ⟨o, geo, area, i⟩ := s0
    dsimp only at i0 i1 i3 i4
    subst i0 i1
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
          exact ih _ h ⟨m + 1, rfl, next, by omega, by rw [sa]; simp [k1, k2], by rw [sb, or_iff_left nb]; exact i4⟩
        · rw [if_neg k2] at h
          have na : ¬ (Rs.idx keys (4 + 4 * m) = 1024 ∧ Rs.idx keys (4 + 4 * m + 3) = 1) := fun q => k2 q.2
          split_ifs at h
          · cases h
          · exact ih _ h ⟨m + 1, rfl, next, by omega, by rw [sa, or_iff_left na]; exact i3, by rw [sb, or_iff_left nb]; exact i4⟩
      · rw [if_neg k1] at h
        have na : ¬ (Rs.idx keys (4 + 4 * m) = 1024 ∧ Rs.idx keys (4 + 4 * m + 3) = 1) := fun q => k1 q.1
        by_cases k3 : Rs.idx keys (4 + 4 * m) = 1025 ∧ Rs.idx keys (4 + 4 * m + 3) = 1
        · rw [if_pos k3] at h
          exact ih _ h ⟨m + 1, rfl, next, by omega, by rw [sa, or_iff_left na]; exact i3, by rw [sb]; simp [k3]⟩
        · rw [if_neg k3] at h
          exact ih _ h ⟨m + 1, rfl, next, by omega, by rw [sa, or_iff_left na]; exact i3, by rw [sb, or_iff_left k3]; exact i4⟩
    · rw [if_pos c] at h
      cases h
      have c' : keys.size ≤ 4 * (m + 1) + 3 := by have : ¬ 4 + 4 * (m : ℤ) + 3 < (keys.size : ℤ) := c
                                                  omega
      rw [x4_seen_all keys _ _ m c'] at i3 i4
      exact ⟨rfl, i3, i4⟩

def X4Post {β : Type} (Q : β → Prop) (x : Option β) : Prop := ∀ v, x = some v → Q v

theorem x4_post_none {β : Type} {Q : β → Prop} : X4Post Q (none : Option β) := fun _ h => by cases h

theorem x4_post_some {β : Type} {Q : β → Prop} {b : β} (h : Q b) : X4Post Q (some b) := fun _ e => by cases e; exact h

theorem x4_post_if {β : Type} {Q : β → Prop} {c : Prop} [Decidable c] {x y : Option β} (hx : c → X4Post Q x) (hy : ¬ c → X4Post Q y) : X4Post Q (if c then x else y) := by
  by_cases h : c
  · rw [if_pos h]; exact hx h
  · rw [if_neg h]; exact hy h

theorem x4_post_bind {β γ : Type} {Q : γ → Prop} {x : Option β} {k : β → Option γ} (h : ∀ v, x = some v → X4Post Q (k v)) : X4Post Q (x >>= k) := by
  intro v e
  cases hx : x with
  | none => rw [hx] at e; cases e
  | some w => rw [hx] at e; exact h w hx v e

/-- Every node of the grid is at the place that the file gives to its pixel: column `i` from the west, row `r` of the file from its first row, taken at the
centre of the pixel when `area`, in degrees when `geo`. -/
def X4Placed (es : Array Entry) (p : Array ℤ) (geo area : Bool) (g : Placed ℝ) : Prop :=
  g.geographic = geo ∧ ∀ i r mx my : ℝ, X4Model es p (i + (if area = true then 1 / 2 else 0)) (r + (if area = true then 1 / 2 else 0)) mx my →
    mx * (if geo = true then Real.pi / 180 else 1) = g.west + i * g.res_x ∧ my * (if geo = true then Real.pi / 180 else 1) = if g.bottom_up = true then g.south + r * g.res_y else g.north - r * g.res_y

theorem x4_leaf (es : Array Entry) (p : Array ℤ) (geo area : Bool) (g : Placed ℝ) (W N h v : ℝ)
    (hg : g.geographic = geo) (hW : g.west = W * (if geo = true then DEG_TO_RAD else 1.0)) (hx : g.res_x = h * (if geo = true then DEG_TO_RAD else 1.0))
    (hy : g.res_y = Num.abs v * (if geo = true then DEG_TO_RAD else 1.0)) (hb : g.bottom_up = decide (v < 0.0))
    (hN : (if v < 0.0 then g.south else g.north) = N * (if geo = true then DEG_TO_RAD else 1.0))
    (M : ∀ i r mx my : ℝ, X4Model es p (i + (if area = true then 1 / 2 else 0)) (r + (if area = true then 1 / 2 else 0)) mx my → mx = W + i * h ∧ my = N - r * v) : X4Placed es p geo area g := by
  have u : (if geo = true then (DEG_TO_RAD : ℝ) else 1.0) = if geo = true then Real.pi / 180 else 1 := by
    cases geo
    · simp [one_lit]
    · simp only [if_true]; unfold DEG_TO_RAD; simp only [num_div, num_pi]; norm_num
  rw [u] at hW hx hy hN
  refine ⟨hg, fun i r mx my hm => ?_⟩
  obtain ⟨rfl, rfl⟩ := M i r mx my hm
  generalize (if geo = true then Real.pi / 180 else 1) = q at *
  rw [hW, hx, hy, hb, num_abs]
  have z : (0.0 : ℝ) = 0 := by norm_num
  refine ⟨by ring, ?_⟩
  by_cases c : v < 0.0
  · rw [if_pos c] at hN
    rw [if_pos (by simpa using c), hN, abs_of_neg (by rw [z] at c; exact c)]; ring
  · rw [if_neg c] at hN
    rw [if_neg (by simpa using c), hN, abs_of_nonneg (by rw [z] at c; exact not_lt.mp c)]; ring

theorem x4_place (es : Array Entry) (p : Array ℤ) (w h : ℤ) (few : ∀ keys, entry_shorts (α := ℝ) es p 34735 = some keys → keys.size ≤ 4 * Rs.loopFuel) :
    X4Post (fun g : Placed ℝ => ∃ geo area : Bool, (geo = false ↔ X4Key es p 1024 1) ∧ (area = true ↔ X4Key es p 1025 1) ∧ X4Placed es p geo area g) (tiff_extent es p w h) := by
  unfold tiff_extent
  dsimp only
  have z : (0.0 : ℝ) = 0 := by norm_num
  have half : (0.5 : ℝ) = 1 / 2 := by norm_num
  have dir : ∀ m, entry_f64s (α := ℝ) es p 34264 = some m → ¬ ((Int.ofNat m.size ≠ 16 ∨ ¬Num.eq (Rs.idx m 1) 0.0) ∨ ¬Num.eq (Rs.idx m 4) 0.0) → ∀ px py mx my, X4Model es p px py mx my →
      mx = Rs.idx m 3 + px * Rs.idx m 0 ∧ my = Rs.idx m 7 - py * -Rs.idx m 5 := by
    intro m hm c px py mx my h
    rw [not_or, not_or, not_not, not_not] at c
    have m1 : Rs.idx m 1 = 0 := by have := c.1.2; rw [num_eq, z] at this; exact this
    have m4 : Rs.idx m 4 = 0 := by have := c.2; rw [num_eq, z] at this; exact not_not.mp this
    rcases h with ⟨m', e, rfl, rfl⟩ | ⟨e, -⟩
    · rw [hm] at e; cases e
      rw [m1, m4]; exact ⟨by ring, by ring⟩
    · rw [hm] at e; cases e
  have tied : ∀ s t, entry_f64s (α := ℝ) es p 34264 = none → entry_f64s es p 33550 = some s → entry_f64s es p 33922 = some t → ∀ px py mx my, X4Model es p px py mx my →
      mx = Rs.idx t 3 - Rs.idx t 0 * Rs.idx s 0 + px * Rs.idx s 0 ∧ my = Rs.idx t 4 + Rs.idx t 1 * Rs.idx s 1 - py * Rs.idx s 1 := by
    intro s t hm hs ht px py mx my h
    rcases h with ⟨m', e, -⟩ | ⟨-, s', t', es', et, rfl, rfl⟩
    · rw [hm] at e; cases e
    · rw [hs] at es'; cases es'
      rw [ht] at et; cases et
      exact ⟨by ring, by ring⟩
  cases hk : entry_shorts (α := ℝ) es p 34735 with
  | none =>
    have no : ∀ k v, ¬ X4Key es p k v := by rintro k v ⟨keys, e, -⟩; rw [hk] at e; cases e
    dsimp only
    cases hm : entry_f64s (α := ℝ) es p 34264 with
    | some m =>
      dsimp only
      refine x4_post_if (fun _ => x4_post_none) fun c => ?_
      refine x4_post_if (fun a => by cases a) fun _ => ?_
      refine x4_post_if (fun v => ?_) fun v => ?_ <;> refine x4_post_if (fun _ => x4_post_none) fun _ => x4_post_some ⟨true, false, by simp [no], by simp [no], ?_⟩
      · refine x4_leaf es p _ _ _ _ _ _ _ rfl rfl rfl rfl rfl (if_pos v) fun i r mx my h => ?_
        simpa using dir m hm c _ _ _ _ h
      · refine x4_leaf es p _ _ _ _ _ _ _ rfl rfl rfl rfl rfl (if_neg v) fun i r mx my h => ?_
        simpa using dir m hm c _ _ _ _ h
    | none =>
      dsimp only
      refine x4_post_bind fun s hs => x4_post_bind fun t ht => ?_
      refine x4_post_if (fun _ => x4_post_none) fun c => ?_
      refine x4_post_if (fun a => by cases a) fun _ => ?_
      refine x4_post_if (fun v => ?_) fun v => ?_ <;> refine x4_post_if (fun _ => x4_post_none) fun _ => x4_post_some ⟨true, false, by simp [no], by simp [no], ?_⟩
      · refine x4_leaf es p _ _ _ _ _ _ _ rfl rfl rfl rfl rfl (if_pos v) fun i r mx my h => ?_
        simpa using tied s t hm hs ht _ _ _ _ h
      · refine x4_leaf es p _ _ _ _ _ _ _ rfl rfl rfl rfl rfl (if_neg v) fun i r mx my h => ?_
        simpa using tied s t hm hs ht _ _ _ _ h
  | some keys =>
    dsimp only
    refine x4_post_if (fun _ => x4_post_none) fun _ => ?_
    refine x4_post_bind fun s hs => ?_
    obtain ⟨s1, s2, s3⟩ := x4_keys keys (few keys hk) s hs
    have said : ∀ k v, X4Key es p k v ↔ ∃ j : ℕ, 1 ≤ j ∧ 4 * j + 3 < keys.size ∧ Rs.idx keys (4 * j) = k ∧ Rs.idx keys (4 * j + 3) = v := by
      intro k v
      constructor
      · rintro ⟨keys', e, h⟩; rw [hk] at e; cases e; exact h
      · intro h; exact ⟨keys, hk, h⟩
    rw [← said] at s2 s3
    rw [s1]
    dsimp only
    generalize s.2.1 = geo at *
    generalize s.2.2.1 = area at *
    cases hm : entry_f64s (α := ℝ) es p 34264 with
    | some m =>
      dsimp only
      refine x4_post_if (fun _ => x4_post_none) fun c => ?_
      refine x4_post_if (fun a => ?_) fun a => ?_ <;> refine x4_post_if (fun v => ?_) fun v => ?_ <;> refine x4_post_if (fun _ => x4_post_none) fun _ => x4_post_some ⟨geo, area, s2, s3, ?_⟩
      · refine x4_leaf es p _ _ _ _ _ _ _ rfl rfl rfl rfl rfl (if_pos v) fun i r mx my h => ?_
        obtain ⟨rfl, rfl⟩ := dir m hm c _ _ _ _ h
        rw [if_pos a, half]; exact ⟨by ring, by ring⟩
      · refine x4_leaf es p _ _ _ _ _ _ _ rfl rfl rfl rfl rfl (if_neg v) fun i r mx my h => ?_
        obtain ⟨rfl, rfl⟩ := dir m hm c _ _ _ _ h
        rw [if_pos a, half]; exact ⟨by ring, by ring⟩
      · refine x4_leaf es p _ _ _ _ _ _ _ rfl rfl rfl rfl rfl (if_pos v) fun i r mx my h => ?_
        obtain ⟨rfl, rfl⟩ := dir m hm c _ _ _ _ h
        rw [if_neg a]; exact ⟨by ring, by ring⟩
      · refine x4_leaf es p _ _ _ _ _ _ _ rfl rfl rfl rfl rfl (if_neg v) fun i r mx my h => ?_
        obtain ⟨rfl, rfl⟩ := dir m hm c _ _ _ _ h
        rw [if_neg a]; exact ⟨by ring, by ring⟩
    | none =>
      dsimp only
      refine x4_post_bind fun s hs => x4_post_bind fun t ht => ?_
      refine x4_post_if (fun _ => x4_post_none) fun c => ?_
      refine x4_post_if (fun a => ?_) fun a => ?_ <;> refine x4_post_if (fun v => ?_) fun v => ?_ <;> refine x4_post_if (fun _ => x4_post_none) fun _ => x4_post_some ⟨geo, area, s2, s3, ?_⟩
      · refine x4_leaf es p _ _ _ _ _ _ _ rfl rfl rfl rfl rfl (if_pos v) fun i r mx my h => ?_
        obtain ⟨rfl, rfl⟩ := tied s t hm hs ht _ _ _ _ h
        rw [if_pos a, half]; exact ⟨by ring, by ring⟩
      · refine x4_leaf es p _ _ _ _ _ _ _ rfl rfl rfl rfl rfl (if_neg v) fun i r mx my h => ?_
        obtain ⟨rfl, rfl⟩ := tied s t hm hs ht _ _ _ _ h
        rw [if_pos a, half]; exact ⟨by ring, by ring⟩
      · refine x4_leaf es p _ _ _ _ _ _ _ rfl rfl rfl rfl rfl (if_pos v) fun i r mx my h => ?_
        obtain ⟨rfl, rfl⟩ := tied s t hm hs ht _ _ _ _ h
        rw [if_neg a]; exact ⟨by ring, by ring⟩
      · refine x4_leaf es p _ _ _ _ _ _ _ rfl rfl rfl rfl rfl (if_neg v) fun i r mx my h => ?_
        obtain ⟨rfl, rfl⟩ := tied s t hm hs ht _ _ _ _ h
        rw [if_neg a]; exact ⟨by ring, by ring⟩

/-- A GeoTIFF that is accepted: each node has the longitude and latitude (or the easting and northing) that GeoTIFF gives to its pixel, by the matrix of the file or
by its tie point and scale; at the centre of the pixel exactly when the file says that a pixel is an area; in degrees unless the file says that its CRS is a
projected one; whichever side the rows of the file start from. At most four million numbers of keys. -/
theorem x4_nodes (es : Array Entry) (p : Array ℤ) (w h : ℤ) (g : Placed ℝ) (few : ∀ keys, entry_shorts (α := ℝ) es p 34735 = some keys → keys.size ≤ 4 * Rs.loopFuel) (ok : tiff_extent es p w h = some g) :
    ∃ geo area : Bool, (geo = false ↔ X4Key es p 1024 1) ∧ (area = true ↔ X4Key es p 1025 1) ∧ X4Placed es p geo area g := x4_place es p w h few g ok

end ProjModel.X4Place
