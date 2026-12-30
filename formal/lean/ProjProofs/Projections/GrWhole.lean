import ProjProofs.Reals
import ProjModel.Gen.projections.models.grid_tiff.s01

/-! # The shift grids of `deformation` read whole: numbers inside the file, a grid full and placed node by node -/

namespace ProjModel.Gen.projections.models.grid_tiff.GrWhole

open ProjModel ProjModel.Gen.projections.models ProjModel.Gen.projections.models.grid_tiff

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

variable {α : Type} [Num α]

/-! ## What a program that answers has gone through -/

def Post {β : Type} (Q : β → Prop) (x : Option β) : Prop := ∀ b, x = some b → Q b

theorem Post.bind {β γ : Type} {Q : γ → Prop} {x : Option β} {k : β → Option γ}
    (h : ∀ b, x = some b → Post Q (k b)) : Post Q (x >>= k) := fun c e => by
  cases x with
  | none => cases e
  | some b => exact h b rfl c e

theorem Post.some {β : Type} {Q : β → Prop} {b : β} (h : Q b) : Post Q (some b) := fun _ e => by cases e; exact h

theorem Post.no {β : Type} {Q : β → Prop} : Post Q (none : Option β) := fun _ h => by cases h

theorem Post.no_bind {β γ : Type} {Q : γ → Prop} {k : β → Option γ} : Post Q ((none : Option β) >>= k) :=
  fun _ h => by cases h

theorem Post.pure {β : Type} {Q : β → Prop} {b : β} (h : Q b) : Post Q (pure b : Option β) := fun _ e => by
  cases e; exact h

theorem Post.ite {β : Type} {Q : β → Prop} {c : Prop} [Decidable c] {x y : Option β} (hx : c → Post Q x)
    (hy : ¬ c → Post Q y) : Post Q (if c then x else y) := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

theorem Post.loop {ι σ : Type} {I : σ → Prop} (r : Array ι) (f : ι → σ → Option (ForInStep σ))
    (step : ∀ a s, I s → Post (fun r => ∃ s', r = .yield s' ∧ I s') (f a s)) (init : σ) (h : I init) :
    Post I (forIn r init f) := by
  rw [← Array.forIn_toList]
  generalize r.toList = l
  induction l generalizing init with
  | nil => exact Post.pure h
  | cons a l ih =>
    rw [List.forIn_cons]
    refine Post.bind fun b hb => ?_
    obtain ⟨s, rfl, hs⟩ := step a init h b hb
    exact ih s hs

/-- A loop that only leaves early with a refusal: its first state is still empty at the end. -/
theorem Post.range_bind {ρ σ γ : Type} {Q : γ → Prop} {n : Nat} {f : Nat → Option ρ × σ → Option (ForInStep (Option ρ × σ))}
    {init : Option ρ × σ} {k : Option ρ × σ → Option γ} (h : init.1 = none)
    (step : ∀ a s, s.1 = none → Post (fun r => match r with | .yield s' => s'.1 = none | .done s' => s'.1 = none) (f a s))
    (hk : ∀ s, s.1 = none → Post Q (k s)) : Post Q (forIn [0:n] init f >>= k) := by
  refine Post.bind fun s hs => hk s ?_
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hs
  generalize List.range' _ _ _ = l at hs
  induction l generalizing init with
  | nil => cases hs; exact h
  | cons a l ih =>
    rw [List.forIn_cons] at hs
    cases hr : f a init with
    | none => rw [hr] at hs; cases hs
    | some r =>
      rw [hr] at hs
      have := step a init h r hr
      cases r with
      | done s' => cases hs; exact this
      | yield s' => exact ih this hs

/-- Values written one by one keep their number. -/
theorem Post.fill_bind {ι β γ : Type} {Q : γ → Prop} {r : Array ι} {n : Nat} {c : β}
    {f : ι → Array β → Option (ForInStep (Array β))} {k : Array β → Option γ}
    (step : ∀ a s, s.size = n → Post (fun r => ∃ s', r = .yield s' ∧ s'.size = n) (f a s))
    (hk : ∀ v, v.size = n → Post Q (k v)) : Post Q (forIn r (Array.replicate n c) f >>= k) :=
  Post.bind fun v hv => hk v (Post.loop (I := fun v => v.size = n) r f step _ (by simp) v hv)

/-! ## Numbers of the file -/

/-- **A 16 bit number is read inside the file, low byte first**, or refused. -/
theorem u16_at_iff (bytes : Array Int) (o v : Int) : u16_at (α := α) bytes o = some v ↔
    o + 2 ≤ bytes.size ∧ v = Rs.idx (Rs.slice bytes o (o + 2)) 0 + 256 * Rs.idx (Rs.slice bytes o (o + 2)) 1 := by
  unfold u16_at
  by_cases c : o + 2 ≤ bytes.size
  · rw [if_pos ⟨by omega, c⟩]
    simp [Rs.leInt, c, eq_comm]
  · rw [if_neg (fun h => c h.2)]
    simp [c]

/-- A list filled by a loop holds one number per turn, each the one read on that turn. -/
theorem filled (get : Int → Option Int) (n : Int) (n0 : 0 ≤ n) (out : Array Int)
    (h : (forIn (Rs.rangeI 0 n) (#[] : Array Int) fun i o => get i >>= fun v => pure (ForInStep.yield (o.push v))) = some out) :
    (out.size : Int) = n ∧ ∀ i : Nat, i < out.size → get i = out[i]? := by
  rw [← Array.forIn_toList] at h
  have gen : ∀ (l : List Int) (k : Nat) (o : Array Int), (∀ i (h : i < l.length), l[i] = k + i) → o.size = k →
      (∀ i : Nat, i < o.size → get i = o[i]?) →
      (forIn l o fun i o => get i >>= fun v => pure (ForInStep.yield (o.push v))) = some out →
      out.size = k + l.length ∧ ∀ i : Nat, i < out.size → get i = out[i]? := by
    intro l
    induction l with
    | nil => intro k o _ sz H e; cases e; exact ⟨by simpa using sz, H⟩
    | cons a l ih =>
      intro k o hl sz H e
      rw [List.forIn_cons] at e
      have ha : a = k := by
        have := hl 0 (by simp)
        rw [List.getElem_cons_zero] at this
        rw [this]; simp
      cases hg : get a with
      | none => rw [hg] at e; cases e
      | some v =>
        rw [hg] at e
        have := ih (k + 1) (o.push v) (fun i hi => by
          have := hl (i + 1) (by simpa using hi)
          simp only [List.getElem_cons_succ] at this
          rw [this]; push_cast; ring) (by simp [sz]) (fun i hi => by
          rw [Array.getElem?_push]
          by_cases c : i = o.size
          · rw [if_pos c, c, sz, ← ha, hg]
          · rw [if_neg c]; exact H i (by simp at hi; omega)) e
        exact ⟨by rw [this.1]; simp; omega, this.2⟩
  have := gen _ 0 #[] (fun i hi => by simp [Rs.rangeI]) rfl (fun i hi => by simp at hi) h
  exact ⟨by rw [this.1]; simp [Rs.rangeI]; omega, this.2⟩

/-- **A list of 32 bit numbers is read whole, inside the file**: number `i` is the one at `raw + 4 i`. -/
theorem entry_u32s_far (entries : Array Entry) (bytes : Array Int) (tag : Int) (e : Entry) (out : Array Int)
    (he : grid_tiff.find (α := α) entries tag = some e) (k4 : e.kind = 4) (n1 : e.n ≠ 1)
    (h : entry_u32s (α := α) entries bytes tag = some out) :
    (out.size : Int) = e.n ∧ ∀ i : Nat, i < out.size → u32_at (α := α) bytes (e.raw + i * 4) = out[i]? := by
  unfold entry_u32s at h
  rw [he] at h
  by_cases n0 : 0 ≤ e.n ∧ e.n ≤ 2 ^ 64 - 1
  swap
  · simp only [Option.bind_eq_bind, Option.bind_some, if_neg n0] at h
    cases h
  by_cases r0 : 0 ≤ e.raw ∧ e.raw ≤ 2 ^ 64 - 1
  swap
  · simp only [Option.bind_eq_bind, Option.bind_some, if_pos n0, if_neg r0, Except.toOption, k4] at h
    rw [if_neg (by decide), if_neg (by decide), if_neg n1] at h
    cases h
  simp only [Option.bind_eq_bind, Option.bind_some, if_pos n0, if_pos r0, Except.toOption, k4] at h
  rw [if_neg (by decide), if_neg (by decide), if_neg n1] at h
  refine filled (fun i => u32_at (α := α) bytes (e.raw + i * 4)) e.n n0.1 out ?_
  have b : ∀ x : Option (Array Int), x.bind (fun s => some s) = x := fun x => by cases x <;> rfl
  rw [b] at h
  exact h

/-! ## The place of the nodes -/

theorem down {m hr vr w n dx dy z t : ℝ} (hz : z = 0) (ht : 0 < t) (hv : vr < z) (a : w * m < (w + hr * dx) * m)
    (b : n * m < (n - vr * dy) * m) (c : t < hr * m) (d : t < |vr| * m) :
    (w + hr * dx) * m = w * m + hr * m * dx ∧ (n - vr * dy) * m = n * m + |vr| * m * dy ∧
      w * m < (w + hr * dx) * m ∧ n * m < (n - vr * dy) * m ∧ 0 < hr * m ∧ 0 < |vr| * m := by
  subst hz
  refine ⟨by ring, ?_, a, b, ht.trans c, ht.trans d⟩
  rw [abs_of_neg hv]; ring

theorem up {m hr vr w n dx dy z t : ℝ} (hz : z = 0) (ht : 0 < t) (hv : ¬ vr < z) (a : w * m < (w + hr * dx) * m)
    (b : (n - vr * dy) * m < n * m) (c : t < hr * m) (d : t < |vr| * m) :
    (w + hr * dx) * m = w * m + hr * m * dx ∧ n * m = (n - vr * dy) * m + |vr| * m * dy ∧
      w * m < (w + hr * dx) * m ∧ (n - vr * dy) * m < n * m ∧ 0 < hr * m ∧ 0 < |vr| * m := by
  subst hz
  refine ⟨by ring, ?_, a, b, ht.trans c, ht.trans d⟩
  rw [abs_of_nonneg (not_lt.1 hv)]; ring

set_option hygiene false in
local macro "leaf" : tactic => `(tactic| (
  rename_i hv sane
  simp only [not_not, Bool.and_eq_true, decide_eq_true_eq] at sane
  obtain ⟨⟨⟨⟨_, a⟩, b⟩, c⟩, d⟩ := sane
  first
    | exact Post.some (down (by rw [num_ofScientific]; norm_num) (by rw [num_ofScientific]; norm_num) hv a b c d)
    | exact Post.some (up (by rw [num_ofScientific]; norm_num) (by rw [num_ofScientific]; norm_num) hv a b c d)))

set_option hygiene false in
local macro "place" : tactic => `(tactic| (
  repeat first
    | exact Post.no
    | exact Post.no_bind
    | (rename_i he; cases he <;> fail)
    | refine Post.ite (fun _ => ?_) (fun _ => ?_)
    | refine Post.bind fun _ _ => ?_
    | leaf
    | split))

/-- **The four sides and the two steps agree**: the last column is `width - 1` steps east of the first, the last row
`height - 1` steps north of the first, the steps are positive and the sides in order; a file laid out any other way is
refused. -/
theorem tiff_extent_spec (entries : Array Entry) (bytes : Array Int) (width height : Int) (p : Placed ℝ)
    (h : tiff_extent entries bytes width height = some p) :
    p.east = p.west + p.res_x * ((width - 1 : Int) : ℝ) ∧ p.north = p.south + p.res_y * ((height - 1 : Int) : ℝ) ∧
      p.west < p.east ∧ p.south < p.north ∧ 0 < p.res_x ∧ 0 < p.res_y := by
  let Q : Placed ℝ → Prop := fun p =>
    p.east = p.west + p.res_x * ((width - 1 : Int) : ℝ) ∧ p.north = p.south + p.res_y * ((height - 1 : Int) : ℝ) ∧
      p.west < p.east ∧ p.south < p.north ∧ 0 < p.res_x ∧ 0 < p.res_y
  revert p
  change Post Q _
  unfold tiff_extent
  dsimp only
  split
  · refine Post.ite (fun _ => Post.no) (fun _ => ?_)
    refine Post.range_bind rfl ?_ ?_
    · intro a s hs
      repeat first
        | exact Post.no_bind
        | exact Post.pure hs
        | exact Post.pure rfl
        | refine Post.ite (fun _ => ?_) (fun _ => ?_)
    · rintro ⟨s1, geo, area, i⟩ hs
      cases hs
      place
  · place

/-! ## A grid opened -/

theorem usize_ok {ε : Type} {x v : Int} {e : ε}
    (h : (if 0 ≤ x ∧ x ≤ 2 ^ 64 - 1 then Except.ok x else Except.error e).toOption = some v) : 0 ≤ v := by
  split at h
  · cases h; exact (‹_ ∧ _›).1
  · cases h

theorem entry_usize_nonneg {entries : Array Entry} {bytes : Array Int} {tag v : Int}
    (h : entry_usize (α := α) entries bytes tag = some v) : 0 ≤ v := by
  revert v
  change Post (fun v => 0 ≤ v) _
  unfold entry_usize
  dsimp only
  repeat first
    | exact fun _ h => usize_ok h
    | refine Post.ite (fun _ => ?_) (fun _ => ?_)
    | refine Post.bind fun _ _ => ?_

theorem entry_usize_getD (entries : Array Entry) (bytes : Array Int) (tag : Int) :
    0 ≤ (entry_usize (α := α) entries bytes tag).getD 1 := by
  cases h : entry_usize (α := α) entries bytes tag with
  | none => simp
  | some v => exact entry_usize_nonneg h

theorem Post.side {γ : Type} {Q : γ → Prop} {entries : Array Entry} {bytes : Array Int} {tag : Int} {k : Int → Option γ}
    (h : ∀ v, 0 ≤ v → Post Q (k v)) : Post Q (entry_usize (α := α) entries bytes tag >>= k) :=
  Post.bind fun v hv => h v (entry_usize_nonneg hv)

theorem full_leaf {w h s : Int} {v : Array α} (hv : v.size = ((w * h) * s).toNat) (w0 : 0 ≤ w) (h0 : 0 ≤ h) (s0 : 0 ≤ s)
    (c : ¬ (((w = 0 ∨ h = 0) ∨ w > 100000) ∨ h > 100000)) (d : ¬ (s = 0 ∨ s > 16)) :
    1 ≤ w ∧ w ≤ 100000 ∧ 1 ≤ h ∧ h ≤ 100000 ∧ 1 ≤ s ∧ s ≤ 16 ∧ (v.size : Int) = w * h * s := by
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
  rw [hv, Int.toNat_of_nonneg (by positivity)]

/-- **A grid opened is full**: its sides are between 1 and 100000, it has 1 to 16 bands, and as many values as nodes
times bands. -/
theorem open_tiff_full (bytes : Array Int) (g : grid.Grid α) (h : open_tiff bytes = some g) :
    1 ≤ g.width ∧ g.width ≤ 100000 ∧ 1 ≤ g.height ∧ g.height ≤ 100000 ∧ 1 ≤ g.samples ∧ g.samples ≤ 16 ∧
      (g.values.size : Int) = g.width * g.height * g.samples := by
  let Q : grid.Grid α → Prop := fun g =>
    1 ≤ g.width ∧ g.width ≤ 100000 ∧ 1 ≤ g.height ∧ g.height ≤ 100000 ∧ 1 ≤ g.samples ∧ g.samples ≤ 16 ∧
      (g.values.size : Int) = g.width * g.height * g.samples
  revert g
  change Post Q _
  unfold open_tiff
  dsimp only
  repeat first
    | exact Post.no
    | exact Post.no_bind
    | refine Post.ite (fun _ => ?_) (fun _ => ?_)
    | refine Post.side fun _ _ => ?_
    | (refine Post.fill_bind ?_ ?_
       · intro y s hs
         refine Post.bind fun v hv => Post.pure ⟨v, rfl, Post.loop (I := fun v => v.size = _) _ _ ?_ _ hs v hv⟩
         intro x s hs
         refine Post.bind fun v hv => Post.pure ⟨v, rfl, Post.loop (I := fun v => v.size = _) _ _ ?_ _ hs v hv⟩
         intro b s hs
         refine Post.bind fun _ _ => Post.bind fun _ _ => Post.pure ⟨_, rfl, ?_⟩
         exact Array.size_setIfInBounds.trans hs
       · intro v hv
         exact Post.some (full_leaf hv (by assumption) (by assumption) (entry_usize_getD _ _ _) (by assumption) (by assumption)))
    | refine Post.bind fun _ _ => ?_
    | split


/-! ## The sample of a node -/

theorem Post.count {σ : Type} {n : Int} (n0 : 0 ≤ n) (P : Int → σ → Prop) (f : Int → σ → Option (ForInStep σ))
    (step : ∀ i s, 0 ≤ i → i < n → P i s → Post (fun r => ∃ s', r = .yield s' ∧ P (i + 1) s') (f i s))
    (init : σ) (h : P 0 init) : Post (P n) (forIn (Rs.rangeI 0 n) init f) := by
  rw [← Array.forIn_toList]
  have gen : ∀ (l : List Int) (k : Int), 0 ≤ k → k + l.length = n → (∀ i (h : i < l.length), l[i] = k + i) →
      ∀ init, P k init → Post (P n) (forIn l init f) := by
    intro l
    induction l with
    | nil => intro k _ e _ init h; simp at e; subst e; exact Post.pure h
    | cons a l ih =>
      intro k k0 e hl init h
      rw [List.forIn_cons]
      have ha : a = k := by
        have := hl 0 (by simp)
        rw [List.getElem_cons_zero] at this
        rw [this]; simp
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at e
      refine Post.bind fun b hb => ?_
      obtain ⟨s, rfl, hs⟩ := step a init (by omega) (by omega) (ha ▸ h) b hb
      refine ih (k + 1) (by omega) (by omega) (fun i hi => ?_) s (ha ▸ hs)
      have := hl (i + 1) (by simpa using hi)
      rw [List.getElem_cons_succ] at this
      rw [this]; push_cast; ring
  exact gen _ 0 le_rfl (by simp [Rs.rangeI]; omega) (fun i hi => by simp [Rs.rangeI]) init h

theorem idx_set (a : Array α) (b : α) (i j : Int) (h0 : 0 ≤ i) (h1 : 0 ≤ j)
    (h : i < a.size) : Rs.idx (Rs.setIdx a i b) j = if j = i then b else Rs.idx a j := by
  unfold Rs.idx Rs.setIdx
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases c : j = i
  · subst c; simp [show j.toNat < a.size by omega]
  · rw [if_neg (by omega), if_neg c]

/-- What is written before row `r`, column `x`, band `b`: each node has the value read for it. -/
def Held {β : Type} (h w n : Int) (N : Nat) (A : Int → Int → Int → Option β) (B : Int → Int → Int → β → Option α)
    (S : Int → Int → Int → Int) (r x b : Int) (v : Array α) : Prop :=
  v.size = N ∧ ∀ r' x' b' : Int, 0 ≤ r' → r' < h → 0 ≤ x' → x' < w → 0 ≤ b' → b' < n →
    (r' < r ∨ (r' = r ∧ (x' < x ∨ (x' = x ∧ b' < b)))) →
    ∃ c, A r' x' b' = some c ∧ B r' x' b' c = some (Rs.idx v (S r' x' b'))

theorem nodes_bind {β γ : Type} {Q : γ → Prop} {h w n : Int} {N : Nat} {z : α} {A : Int → Int → Int → Option β}
    {B : Int → Int → Int → β → Option α} {S : Int → Int → Int → Int} {T : Int → α → α} {k : Array α → Option γ}
    (h0 : 0 ≤ h) (w0 : 0 ≤ w) (n0 : 0 ≤ n)
    (fit : ∀ r x b, 0 ≤ r → r < h → 0 ≤ x → x < w → 0 ≤ b → b < n → 0 ≤ S r x b ∧ S r x b < N)
    (inj : ∀ r x b r' x' b', 0 ≤ r → r < h → 0 ≤ x → x < w → 0 ≤ b → b < n → 0 ≤ r' → r' < h → 0 ≤ x' → x' < w →
      0 ≤ b' → b' < n → S r x b = S r' x' b' → r = r' ∧ x = x' ∧ b = b')
    (hk : ∀ v, Held h w n N A (fun r x b c => (B r x b c).map (T b)) S h 0 0 v → Post Q (k v)) :
    Post Q ((forIn (Rs.rangeI 0 h) (Array.replicate N z) fun r s =>
      (forIn (Rs.rangeI 0 w) s fun x s => (forIn (Rs.rangeI 0 n) s fun b s =>
        A r x b >>= fun c => B r x b c >>= fun v => pure (ForInStep.yield (Rs.setIdx s (S r x b) (T b v)))) >>= fun s =>
          pure (ForInStep.yield s)) >>= fun s => pure (ForInStep.yield s)) >>= k) := by
  refine Post.bind fun v hv => hk v (Post.count h0 (fun r => Held h w n N A (fun r x b c => (B r x b c).map (T b)) S r 0 0) _ ?_ _ ?_ v hv)
  swap
  · exact ⟨by simp, fun r' x' b' a b c d e f g => by omega⟩
  intro r s r0 r1 H
  refine Post.bind fun v hv => Post.pure ⟨v, rfl, ?_⟩
  have R := Post.count w0 (fun x => Held h w n N A (fun r x b c => (B r x b c).map (T b)) S r x 0) _ ?_ s H v hv
  · exact ⟨R.1, fun r' x' b' a b c d e f g => R.2 r' x' b' a b c d e f (by omega)⟩
  intro x s x0 x1 H
  refine Post.bind fun v hv => Post.pure ⟨v, rfl, ?_⟩
  have R := Post.count n0 (fun b => Held h w n N A (fun r x b c => (B r x b c).map (T b)) S r x b) _ ?_ s H v hv
  · exact ⟨R.1, fun r' x' b' a b c d e f g => R.2 r' x' b' a b c d e f (by omega)⟩
  intro b s b0 b1 H
  refine Post.bind fun c hc => Post.bind fun u hu => Post.pure ⟨_, rfl, ?_⟩
  refine ⟨by rw [← H.1]; exact Array.size_setIfInBounds, fun r' x' b' a1 a2 a3 a4 a5 a6 g => ?_⟩
  have F := fit r x b r0 r1 x0 x1 b0 b1
  rw [idx_set _ _ _ _ F.1 (fit r' x' b' a1 a2 a3 a4 a5 a6).1 (by rw [H.1]; exact F.2)]
  by_cases eq : S r' x' b' = S r x b
  · obtain ⟨q1, q2, q3⟩ := inj _ _ _ _ _ _ a1 a2 a3 a4 a5 a6 r0 r1 x0 x1 b0 b1 eq
    subst q1 q2 q3
    rw [if_pos rfl]
    exact ⟨c, hc, by simp only [hu, Option.map_some]⟩
  · rw [if_neg eq]
    refine H.2 r' x' b' a1 a2 a3 a4 a5 a6 ?_
    by_contra no
    exact eq (by rw [show r' = r by omega, show x' = x by omega, show b' = b by omega])

/-- The slot of a node, rows counted from the south. -/
def slot (up : Bool) (h w n r x b : Int) : Int := ((if up = true then r else h - 1 - r) * w + x) * n + b

theorem digits (m a b i j : Int) (i0 : 0 ≤ i) (i1 : i < m) (j0 : 0 ≤ j) (j1 : j < m) (h : a * m + i = b * m + j) :
    a = b ∧ i = j := by
  have q : (a - b) * m = j - i := by linarith [sub_mul a b m]
  have : a - b = 0 := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with l | l <;> nlinarith
  constructor
  · omega
  · rw [this] at q; omega

theorem slot_inj (up : Bool) (h w n r x b r' x' b' : Int) (x0 : 0 ≤ x) (x1 : x < w) (b0 : 0 ≤ b) (b1 : b < n)
    (x0' : 0 ≤ x') (x1' : x' < w) (b0' : 0 ≤ b') (b1' : b' < n) (e : slot up h w n r x b = slot up h w n r' x' b') :
    r = r' ∧ x = x' ∧ b = b' := by
  obtain ⟨e1, e2⟩ := digits n _ _ _ _ b0 b1 b0' b1' e
  obtain ⟨e3, e4⟩ := digits w _ _ _ _ x0 x1 x0' x1' e1
  refine ⟨?_, e4, e2⟩
  split at e3 <;> omega

theorem slot_fit (up : Bool) (h w n r x b : Int) (r0 : 0 ≤ r) (r1 : r < h) (x0 : 0 ≤ x) (x1 : x < w) (b0 : 0 ≤ b)
    (b1 : b < n) : 0 ≤ slot up h w n r x b ∧ slot up h w n r x b < ((w * h * n).toNat : Int) := by
  unfold slot
  have hy : 0 ≤ (if up = true then r else h - 1 - r) ∧ (if up = true then r else h - 1 - r) < h := by split <;> omega
  generalize (if up = true then r else h - 1 - r) = y at hy ⊢
  have a1 : 0 ≤ y * w := mul_nonneg hy.1 (by omega)
  have a2 : (y + 1) * w ≤ h * w := mul_le_mul_of_nonneg_right (by omega) (by omega)
  have a3 : 0 ≤ (y * w + x) * n := mul_nonneg (by omega) (by omega)
  have a4 : (y * w + x + 1) * n ≤ (h * w) * n := mul_le_mul_of_nonneg_right (by nlinarith) (by omega)
  have a5 : (y * w + x + 1) * n = (y * w + x) * n + n := by ring
  have a6 : h * w * n = w * h * n := by ring
  rw [Int.toNat_of_nonneg (by omega)]
  omega

/-- The bytes of the block listed at a place of the file. -/
def blockOf (bytes : Array Int) (e : Int × Int) : Array Int := Rs.slice bytes e.1 (e.1 + e.2)

theorem conv_ok {x v : Int} (h : (if 0 ≤ x ∧ x ≤ 2 ^ 64 - 1 then Except.ok x else Except.error ()).toOption = some v) :
    v = x := by
  split at h
  · cases h; rfl
  · cases h

theorem blocks_bind {γ : Type} {Q : γ → Prop} {l : Array (Int × Int)} {bytes : Array Int} {comp : Int}
    {k : Array (Array Int) → Option γ}
    (hk : ∀ bs, (comp = 1 → bs = l.map (blockOf bytes)) → Post Q (k bs)) :
    Post Q ((forIn l (#[] : Array (Array Int)) fun x s =>
      (if 0 ≤ x.1 ∧ x.1 ≤ 2 ^ 64 - 1 then Except.ok x.1 else Except.error ()).toOption >>= fun a =>
      (if 0 ≤ x.2 ∧ x.2 ≤ 2 ^ 64 - 1 then Except.ok x.2 else Except.error ()).toOption >>= fun n =>
      if a ≤ a + n ∧ a + n ≤ Int.ofNat bytes.size then
        some (Rs.slice bytes a (a + n)) >>= fun raw =>
          if comp = 8 then inflate.zlib_decode (α := α) raw >>= fun d => pure (ForInStep.yield (s.push d))
          else pure (ForInStep.yield (s.push raw))
      else (none : Option (Array Int)) >>= fun raw =>
          if comp = 8 then inflate.zlib_decode (α := α) raw >>= fun d => pure (ForInStep.yield (s.push d))
          else pure (ForInStep.yield (s.push raw))) >>= k) := by
  refine Post.bind fun bs hbs => hk bs fun c => ?_
  subst c
  rw [← Array.forIn_toList] at hbs
  have gen : ∀ (m : List (Int × Int)) (o : Array (Array Int)), Post (fun bs => bs.toList = o.toList ++ m.map (blockOf bytes))
      (forIn m o fun x s =>
      (if 0 ≤ x.1 ∧ x.1 ≤ 2 ^ 64 - 1 then Except.ok x.1 else Except.error ()).toOption >>= fun a =>
      (if 0 ≤ x.2 ∧ x.2 ≤ 2 ^ 64 - 1 then Except.ok x.2 else Except.error ()).toOption >>= fun n =>
      if a ≤ a + n ∧ a + n ≤ Int.ofNat bytes.size then
        some (Rs.slice bytes a (a + n)) >>= fun raw =>
          if (1 : Int) = 8 then inflate.zlib_decode (α := α) raw >>= fun d => pure (ForInStep.yield (s.push d))
          else pure (ForInStep.yield (s.push raw))
      else (none : Option (Array Int)) >>= fun raw =>
          if (1 : Int) = 8 then inflate.zlib_decode (α := α) raw >>= fun d => pure (ForInStep.yield (s.push d))
          else pure (ForInStep.yield (s.push raw))) := by
    intro m
    induction m with
    | nil => intro o; exact Post.pure (by simp)
    | cons e m ih =>
      intro o
      rw [List.forIn_cons]
      refine Post.bind fun r hr => ?_
      have : r = ForInStep.yield (o.push (blockOf bytes e)) := by
        refine (?_ : Post (fun r => r = ForInStep.yield (o.push (blockOf bytes e))) _) r hr
        refine Post.bind fun a ha => Post.bind fun n hn => ?_
        rw [conv_ok ha, conv_ok hn]
        refine Post.ite (fun _ => ?_) (fun _ => Post.no_bind)
        refine Post.bind fun raw hraw => ?_
        cases hraw
        rw [if_neg (by decide)]
        exact Post.pure rfl
      subst this
      intro bs hbs
      have := ih _ bs hbs
      rw [this]; simp
  have := gen _ _ bs hbs
  apply Array.ext'
  rw [this]; simp

theorem tile_yes {a b : Option Int} {x y : Int} (h : (a, b) = (some x, some y)) : a = some x ∧ b = some y :=
  ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩

/-- In a file without compression nor predictor, the blocks are the very bytes at the places the file lists, for its
tiles or for its strips. -/
def Laid (entries : Array Entry) (bytes : Array Int) (blocks : Array (Array Int)) : Prop :=
  (entry_u16 (α := α) entries 259).getD 1 = 1 → (entry_u16 (α := α) entries 317).getD 1 = 1 →
    ∃ offsets counts : Array Int, blocks = (offsets.zip counts).map (blockOf bytes) ∧
      ((entry_u32s (α := α) entries bytes 324 = some offsets ∧ entry_u32s (α := α) entries bytes 325 = some counts) ∨
        (entry_u32s (α := α) entries bytes 273 = some offsets ∧ entry_u32s (α := α) entries bytes 279 = some counts))

/-- What a sample of the file becomes in the grid: itself when it is the nodata of the file, and otherwise the value
after the scale and the offset of its band. -/
abbrev stored (entries : Array Entry) (bytes : Array Int) (samples b : Int) (value : α) : α :=
  if (grid.Missing.beq (α := α) (.Tiff (gdal_nodata (α := α) entries bytes)) (.Tiff (some value))) = true then value
  else scaled value (Rs.idx (gdal_bands (α := α) entries bytes samples).scale b) (Rs.idx (gdal_bands (α := α) entries bytes samples).offset b)

/-- **The value of a node is the sample the file holds for it**, through `stored`: the one at the column and band asked
for, on the row of the file which is the row asked for counted from the side where the file starts, in the block that
covers them. -/
theorem open_tiff_node (bytes : Array Int) (g : grid.Grid α) (h : open_tiff bytes = some g) :
    ∃ (entries : Array Entry) (p : Placed α) (blocks : Array (Array Int)) (bw bh across per planar : Int),
      Laid (α := α) entries bytes blocks ∧
      (bw = g.width ∨ (entry_usize (α := α) entries bytes 322 = some bw ∧ entry_usize (α := α) entries bytes 323 = some bh)) ∧
      planar = (entry_u16 (α := α) entries 284).getD 1 ∧
      across = Int.tdiv (g.width + bw - 1) bw ∧ per = across * Int.tdiv (g.height + bh - 1) bh ∧
      tiff_extent entries bytes g.width g.height = some p ∧ g.west = p.west ∧ g.south = p.south ∧
      g.res_x = p.res_x ∧ g.res_y = p.res_y ∧
      ∀ r x b : Int, 0 ≤ r → r < g.height → 0 ≤ x → x < g.width → 0 ≤ b → b < g.samples →
        ∃ block, Rs.getO blocks (if planar = 2 then b * per + (Int.tdiv r bh * across + Int.tdiv x bw)
            else Int.tdiv r bh * across + Int.tdiv x bw) = some block ∧
          (grid.f32_at (α := α) block (if planar = 2 then (Int.tmod r bh * bw + Int.tmod x bw) * 4
            else (Int.tmod r bh * bw + Int.tmod x bw) * g.samples * 4 + b * 4) true).map (stored entries bytes g.samples b) =
            some (Rs.idx g.values (slot p.bottom_up g.height g.width g.samples r x b)) := by
  revert g
  change Post _ _
  unfold open_tiff
  dsimp only
  repeat first
    | exact Post.no
    | exact Post.no_bind
    | refine Post.ite (fun _ => ?_) (fun _ => ?_)
    | refine Post.side fun _ _ => ?_
    | (refine nodes_bind (S := fun r x b => slot _ _ _ _ r x b) (T := fun b v => stored _ _ _ b v) (by assumption) (by assumption) (entry_usize_getD _ _ _)
         (fun r x b a1 a2 a3 a4 a5 a6 => slot_fit _ _ _ _ r x b a1 a2 a3 a4 a5 a6)
         (fun r x b r' x' b' _ _ a3 a4 a5 a6 _ _ b3 b4 b5 b6 e => slot_inj _ _ _ _ r x b r' x' b' a3 a4 a5 a6 b3 b4 b5 b6 e) ?_
       intro v hv
       refine Post.some ⟨_, _, _, _, _, _, _, _, ?_,
         by first | exact Or.inl rfl | exact Or.inr (tile_yes (by assumption)), rfl, rfl, rfl, by assumption, rfl, rfl, rfl, rfl,
         fun r x b a1 a2 a3 a4 a5 a6 => hv.2 r x b a1 a2 a3 a4 a5 a6 (Or.inl a2)⟩
       exact fun c p => by first | exact ⟨_, _, hb c, by first | exact Or.inl ⟨by assumption, by assumption⟩ | exact Or.inr ⟨by assumption, by assumption⟩⟩ | (exfalso; omega))
    | (refine blocks_bind (α := α) ?_; intro bs hb)
    | refine Post.bind fun _ _ => ?_
    | split

end ProjModel.Gen.projections.models.grid_tiff.GrWhole
