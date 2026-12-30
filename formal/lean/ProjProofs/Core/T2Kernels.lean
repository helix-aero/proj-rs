import ProjProofs.LemmasC
import ProjModel.Gen.simd.kernels.s01
import ProjModel.Gen.simd.kernels.s03
import ProjModel.Gen.simd.kernels.s05
import ProjModel.Gen.angle
import ProjModel.Gen.lcc.s00

/-!
# The kernels, lane by lane

A packet written `⟨l.map f⟩` has one lane for each element of `l`; an operation that does not mix the lanes gives a
packet of the same form. `SERIES_LIMIT` is the one place where the lanes meet: `atanh` takes its series when all
lanes are under it.
-/

namespace ProjModel.T2Kernels
open Gen.outside Gen.simd.kernels Gen.simd.math

variable {α ι : Type} [Num α]

theorem t2_zip {β γ : Type} (l : Array ι) (f : ι → β) (g : ι → γ) :
    (l.map f).zip (l.map g) = l.map fun x => (f x, g x) := by
  apply Array.ext <;> simp

theorem t2_mem_map {β : Type} (l : Array ι) (f : ι → β) (P : β → Prop) : (∀ y ∈ l.map f, P y) ↔ ∀ x ∈ l, P (f x) :=
  ⟨fun h _ hx => h _ (Array.mem_map_of_mem hx), fun h y hy => by
    obtain ⟨x, hx, rfl⟩ := Array.mem_map.1 hy; exact h x hx⟩

theorem t2_const {β : Type} (l : Array ι) (v : β) (n : ℕ) (h : l.size = n) : Array.replicate n v = l.map fun _ => v := by
  subst h
  apply Array.ext <;> simp

theorem t2_with (l : Array ι) (f g : ι → α) (F : α → α → α) :
    Packet.with' (⟨l.map f⟩ : Packet α) ⟨l.map g⟩ F = ⟨l.map fun x => F (f x) (g x)⟩ := by
  simp [Packet.with', t2_zip, Function.comp_def]

theorem t2_each (l : Array ι) (f : ι → α) (F : α → α) : Packet.each (⟨l.map f⟩ : Packet α) F = ⟨l.map fun x => F (f x)⟩ := by
  simp [Packet.each, Function.comp_def]

theorem t2_test (l : Array ι) (f g : ι → α) (F : α → α → Bool) :
    Packet.test (⟨l.map f⟩ : Packet α) ⟨l.map g⟩ F = ⟨l.map fun x => F (f x) (g x)⟩ := by
  simp [Packet.test, t2_zip, Function.comp_def]

theorem t2_fma (l : Array ι) (f g h : ι → α) :
    Packet.mul_add (⟨l.map f⟩ : Packet α) ⟨l.map g⟩ ⟨l.map h⟩ = ⟨l.map fun x => Num.fma (f x) (g x) (h x)⟩ := by
  simp [Packet.mul_add, t2_zip, Function.comp_def]

theorem t2_pick (l : Array ι) (m : ι → Bool) (f g : ι → α) :
    Packet.select ⟨l.map m⟩ (⟨l.map f⟩ : Packet α) ⟨l.map g⟩ = ⟨l.map fun x => if m x = true then f x else g x⟩ := by
  simp [Packet.select, t2_zip, Function.comp_def]

theorem t2_like (l : Array ι) (f : ι → α) (v : α) : Packet.splat_like (⟨l.map f⟩ : Packet α) v = ⟨l.map fun _ => v⟩ := by
  simp only [Packet.splat_like, Array.size_map]
  rw [t2_const l v _ (by simp)]

theorem t2_finite (l : Array ι) (f : ι → α) : Packet.is_finite (⟨l.map f⟩ : Packet α) =
    ⟨l.map fun x => decide (Num.abs (f x) ≤ (1.7976931348623157e308 : α))⟩ := by
  simp [Packet.is_finite, Function.comp_def]

theorem t2_signs (l : Array ι) (f : ι → α) : Packet.sign_mask (⟨l.map f⟩ : Packet α) =
    ⟨l.map fun x => Num.isSignNegative (f x)⟩ := by
  simp [Packet.sign_mask, Function.comp_def]

theorem t2_mask_and (l : Array ι) (f g : ι → Bool) :
    PacketMask.and (α := α) ⟨l.map f⟩ ⟨l.map g⟩ = ⟨l.map fun x => f x && g x⟩ := by
  simp [PacketMask.and, t2_zip, Function.comp_def]

theorem t2_mask_not (l : Array ι) (f : ι → Bool) : PacketMask.not (α := α) ⟨l.map f⟩ = ⟨l.map fun x => !(f x)⟩ := by
  simp [PacketMask.not, Function.comp_def]

/-- Moves the operations of a packet inside `map`. -/
macro "t2_inside" : tactic => `(tactic| simp only [Packet.add, Packet.sub, Packet.mul, Packet.div, Packet.neg, Packet.abs,
  Packet.sqrt, Packet.floor, Packet.round, Packet.copysign, Packet.scale_pow2, Packet.split_exponent, Packet.lt, Packet.le,
  Packet.gt, Packet.ge, Packet.eq, Packet.max', Packet.min', t2_with, t2_each, t2_test, t2_fma, t2_pick, t2_like,
  t2_finite, t2_signs, t2_mask_and, t2_mask_not])

/-! ## Lanes sent to the scalar function -/

def t2_value : List Bool → ℕ
  | [] => 0
  | b :: t => b.toNat + 2 * t2_value t

theorem t2_packed (l : Array Bool) : packed (α := α) l = (t2_value l.toList : Int) := by
  have key : ∀ (t : List Bool) (o w : Int), (Id.run (forIn t (o, w) fun test s =>
      (if test = true then pure (ForInStep.yield (s.1 + s.2, s.2 * 2)) else pure (ForInStep.yield (s.1, s.2 * 2)) :
        Id (ForInStep (Int × Int))))).1 = o + w * t2_value t := by
    intro t
    induction t with
    | nil => intro o w; simp [t2_value]
    | cons b t ih =>
      intro o w
      cases b
      · simp only [List.forIn_cons, Bool.false_eq_true, ite_false]
        refine (ih o (w * 2)).trans ?_
        simp only [t2_value, Bool.toNat_false]; push_cast; ring
      · simp only [List.forIn_cons, ite_true]
        refine (ih (o + w) (w * 2)).trans ?_
        simp only [t2_value, Bool.toNat_true]; push_cast; ring
  have := key l.toList 0 1
  rw [zero_add, one_mul] at this
  rw [← this]
  simp only [packed, ← Array.forIn_toList]
  congr 2

theorem t2_value_bit (t : List Bool) (i : ℕ) (h : i < t.length) : t2_value t / 2 ^ i % 2 = t[i].toNat := by
  induction t generalizing i with
  | nil => simp at h
  | cons b t ih =>
    rcases i with _ | i
    · cases b <;> simp [t2_value]
    · simp only [List.getElem_cons_succ]
      rw [← ih i (by simpa using h), pow_succ', ← Nat.div_div_eq_div_mul]
      congr 2
      cases b
      · simp [t2_value]
      · simp [t2_value]
        omega

theorem t2_patch2 (l : Array ι) (f g r : ι → α) (b : ι → Bool) (F : α → α → α) :
    patch2 (⟨l.map f⟩ : Packet α) ⟨l.map g⟩ ⟨l.map r⟩ ⟨l.map b⟩ F =
      ⟨l.map fun x => if b x = true then F (f x) (g x) else r x⟩ := by
  have bit : ∀ i (h : i < l.size), (Rs.bitAnd (Rs.shr (packed (α := α) (l.map b)) (i : Int)) 1 = 1) ↔ b l[i] = true := by
    intro i h
    rw [t2_packed]
    have e := t2_value_bit (l.map b).toList i (by simpa using h)
    have e2 : (l.map b).toList[i]'(by simpa using h) = b l[i] := by simp
    rw [e2] at e
    have e3 : Rs.bitAnd (Rs.shr (t2_value (l.map b).toList : Int) (i : Int)) 1 = ((b l[i]).toNat : Int) := by
      rw [← e]
      simp only [Rs.bitAnd, Rs.shr, Int.toNat_natCast]
      have h1 : ((t2_value (l.map b).toList : Int) / 2 ^ i).toNat = t2_value (l.map b).toList / 2 ^ i := by
        rw [show ((2 : Int) ^ i) = ((2 ^ i : ℕ) : Int) by push_cast; rfl, ← Int.natCast_ediv, Int.toNat_natCast]
      rw [h1]
      exact congrArg Int.ofNat (Nat.and_one_is_mod _)
    rw [e3]
    cases b l[i] <;> simp
  unfold patch2
  split
  · simp only [patch2_lanes, PacketMask.bits, Packet.to_array, Packet.reload]
    refine LotC.range_inv 0 (Int.ofNat (l.map r).size) (Int.natCast_nonneg _) (l.map r) _
      (fun k s => ∃ hs : s.size = l.size, ∀ i (h : i < l.size), s[i] =
        if (i : Int) < k ∧ b l[i] = true then F (f l[i]) (g l[i]) else r l[i])
      (fun s => (⟨s⟩ : Packet α) = ⟨l.map fun x => if b x = true then F (f x) (g x) else r x⟩) ?_ ?_ ?_
    · refine ⟨by simp, fun i h => ?_⟩
      rw [ite_eq_right (by omega)]
      simp
    · rintro s ⟨hs, h⟩
      congr 1
      apply Array.ext
      · simp [hs]
      · intro i h1 h2
        rw [h i (by omega)]
        have : (i : Int) < Int.ofNat (l.map r).size := by simp; omega
        simp only [this, true_and, Array.getElem_map]
    · rintro k s h0 h1 ⟨hs, h⟩
      right
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
      have hn : n < l.size := by simpa using h1
      have hf : Rs.idx (l.map f) (n : Int) = f l[n] := by simp [Rs.idx, hn]
      have hg : Rs.idx (l.map g) (n : Int) = g l[n] := by simp [Rs.idx, hn]
      by_cases hb : b l[n] = true
      · refine ⟨Rs.setIdx s n (F (f l[n]) (g l[n])), ?_, by simp [Rs.setIdx, hs], fun i hi => ?_⟩
        · exact (ite_eq_left ((bit n hn).2 hb)).trans (by rw [hf, hg]; rfl)
        · simp only [Rs.setIdx, Int.toNat_natCast]
          rw [Array.getElem_setIfInBounds (by omega)]
          by_cases e : n = i
          · subst e
            rw [ite_eq_left rfl, ite_eq_left ⟨by omega, hb⟩]
          · rw [ite_eq_right e, h i hi]
            congr 1
            apply propext
            constructor <;> rintro ⟨u, v⟩ <;> exact ⟨by omega, v⟩
      · refine ⟨s, ?_, hs, fun i hi => ?_⟩
        · exact ite_eq_right (fun c => hb ((bit n hn).1 c))
        · rw [h i hi]
          congr 1
          apply propext
          constructor
          · rintro ⟨u, v⟩; exact ⟨by omega, v⟩
          · rintro ⟨u, v⟩
            refine ⟨?_, v⟩
            by_contra c
            have : i = n := by omega
            subst this
            exact hb v
  · rename_i hany
    congr 1
    apply Array.ext
    · simp
    · intro i h1 h2
      have h3 : i < l.size := by simpa using h1
      have : ¬ b l[i] = true := by
        intro c
        apply hany
        simp only [PacketMask.any]
        rw [Array.any_eq_true]
        exact ⟨i, by simpa using h3, by simpa using c⟩
      simp [this]

theorem t2_patch (l : Array ι) (f r : ι → α) (b : ι → Bool) (F : α → α) :
    patch (⟨l.map f⟩ : Packet α) ⟨l.map r⟩ ⟨l.map b⟩ F = ⟨l.map fun x => if b x = true then F (f x) else r x⟩ :=
  t2_patch2 l f f r b fun x _ => F x

/-! ## The kernels -/

theorem t2_splat (tok : PacketToken) (l : Array ι) (h : (l.size : Int) = tok.width) (v : α) :
    Packet.splat tok v = ⟨l.map fun _ => v⟩ := by
  simp only [Packet.splat]
  rw [t2_const l v _ (by omega)]

theorem t2_zero (tok : PacketToken) (l : Array ι) (h : (l.size : Int) = tok.width) :
    (Packet.zero tok : Packet α) = ⟨l.map fun _ => 0.0⟩ := t2_splat tok l h 0.0

omit [Num α] in
theorem t2_id (l : Array α) : l = l.map fun x => x := by simp

omit [Num α] in
theorem t2_pair {β : Type} (a : Array α) (b : Array β) (h : b.size = a.size) :
    a = (a.zip b).map (fun p => p.1) ∧ b = (a.zip b).map (fun p => p.2) ∧ (a.zip b).size = a.size := by
  refine ⟨?_, ?_, by simp [h]⟩ <;> apply Array.ext <;> simp [h]

/-- `adjlon` is the scalar `adjlon` on each lane. -/
theorem t2_adjlon (tok : PacketToken) (x : Array α) (h : (x.size : Int) = tok.width) :
    adjlon tok ⟨x⟩ = ⟨x.map Gen.angle.adjlon⟩ := by
  conv_lhs => rw [t2_id x]
  simp only [adjlon, t2_splat tok x h]
  t2_inside
  congr 2
  funext y
  simp only [Gen.angle.adjlon, decide_eq_true_eq]
  by_cases c : Num.abs y < Num.pi + 1.0e-12
  · rw [ite_eq_left c, ite_eq_left c]; rfl
  · rw [ite_eq_right c, ite_eq_right c]; rfl

/-- The two domain tests, lane by lane. -/
theorem t2_domains (tok : PacketToken) (x : Array α) (h : (x.size : Int) = tok.width) :
    latitude_in_domain tok ⟨x⟩ = ⟨x.map fun y => decide (Num.abs y ≤ (1.7976931348623157e308 : α)) &&
      decide (Num.abs y ≤ Rs.fracPi2 + (1.0e-12 : α))⟩ ∧
    asin_in_domain tok ⟨x⟩ = ⟨x.map fun y => decide (Num.abs y ≤ (0.97 : α))⟩ := by
  constructor
  · conv_lhs => rw [t2_id x]
    simp only [latitude_in_domain, t2_splat tok x h]
    t2_inside
  · conv_lhs => rw [t2_id x]
    simp only [asin_in_domain, t2_splat tok x h, ASIN_LIMIT]
    t2_inside

theorem t2_atan2_lanes : ∃ g : α × α → α, ∀ l : Array (α × α),
    Packet.atan2 (⟨l.map fun p => p.1⟩ : Packet α) ⟨l.map fun p => p.2⟩ = ⟨l.map g⟩ := by
  apply Exists.intro
  intro l
  simp only [Packet.atan2, atan_rational, estrin4, estrin5_monic]
  t2_inside
  rw [t2_patch2]

/-- `asin`: lane `i` of the result is what the vector `atan2` gives alone on `x` and `sqrt ((1 - x) (1 + x))`, for the
`x` of lane `i`. -/
theorem t2_asin (tok : PacketToken) (x : Array α) (h : (x.size : Int) = tok.width) (i : ℕ) (hi : i < x.size) :
    (asin tok ⟨x⟩).lanes.size = x.size ∧
    (asin tok ⟨x⟩).lanes[i]? =
      (Packet.atan2 (⟨#[x[i]]⟩ : Packet α) ⟨#[Num.sqrt ((1.0 - x[i]) * (1.0 + x[i]))]⟩).lanes[0]? := by
  obtain ⟨g, hg⟩ := t2_atan2_lanes (α := α)
  have e : asin tok ⟨x⟩ = ⟨x.map fun y => g (y, Num.sqrt ((1.0 - y) * (1.0 + y)))⟩ := by
    conv_lhs => rw [t2_id x]
    simp only [asin, t2_splat tok x h]
    t2_inside
    have := hg (x.map fun y => (y, Num.sqrt ((1.0 - y) * (1.0 + y))))
    simpa [Function.comp_def] using this
  have e1 := hg #[(x[i], Num.sqrt ((1.0 - x[i]) * (1.0 + x[i])))]
  simp only [List.map_toArray, List.map] at e1
  rw [e, e1]
  simp [hi]

theorem t2_exp_lanes : ∃ g : α → α, ∀ l : Array α, Packet.exp ⟨l⟩ = ⟨l.map g⟩ := by
  apply Exists.intro
  intro l
  conv_lhs => rw [t2_id l]
  simp only [Packet.exp, exp_reduced, estrin12]
  t2_inside
  rw [t2_patch]

theorem t2_log_lanes : ∃ g : α → α, ∀ l : Array α, Packet.log ⟨l⟩ = ⟨l.map g⟩ := by
  apply Exists.intro
  intro l
  conv_lhs => rw [t2_id l]
  simp only [Packet.log, positive_normal, centered_mantissa, estrin5, estrin5_monic]
  t2_inside
  rw [t2_patch]

theorem t2_all (l : Array ι) (f : ι → Bool) :
    PacketMask.all (α := α) ⟨l.map f⟩ = true ↔ ∀ x ∈ l, f x = true := by
  unfold PacketMask.all
  rw [Array.all_eq_true]
  simp only [Array.size_map, Array.getElem_map, Array.mem_iff_getElem]
  constructor
  · rintro h x ⟨i, hi, rfl⟩; exact h i hi
  · intro h i hi; exact h _ ⟨i, hi, rfl⟩

theorem t2_any (l : Array ι) (f : ι → Bool) :
    PacketMask.any (α := α) ⟨l.map f⟩ = true ↔ ∃ x ∈ l, f x = true := by
  unfold PacketMask.any
  rw [Array.any_eq_true]
  simp only [Array.size_map, Array.getElem_map, Array.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, h⟩; exact ⟨_, ⟨i, hi, rfl⟩, h⟩
  · rintro ⟨x, ⟨i, hi, rfl⟩, h⟩; exact ⟨i, hi, h⟩

theorem t2_horner (l : Array ι) (z : ι → α) (cs : Array α) : ∀ q : ι → α,
    (forIn cs (⟨l.map q⟩ : Packet α) (fun c q => pure (ForInStep.yield
      (Packet.mul_add ⟨l.map z⟩ q (⟨l.map fun _ => c⟩ : Packet α)))) : Id (Packet α)) =
      pure ⟨l.map fun x => cs.foldl (fun q c => Num.fma (z x) q c) (q x)⟩ := by
  rcases cs with ⟨cs⟩
  induction cs with
  | nil => intro q; simp
  | cons c cs ih =>
    intro q
    have := ih fun x => Num.fma (z x) (q x) c
    simp only [List.forIn_toArray, List.foldl_toArray, List.forIn_cons, List.foldl_cons, t2_fma] at this ⊢
    exact this

/-- `atanh` has two formulas, and the whole packet takes one: the series when all lanes are under `SERIES_LIMIT`. -/
theorem t2_atanh_lanes : ∃ g0 g1 : α → α, ∀ l : Array α,
    ((∀ y ∈ l, Num.abs y < (0.15 : α)) → Packet.atanh ⟨l⟩ = ⟨l.map g0⟩) ∧
    (¬ (∀ y ∈ l, Num.abs y < (0.15 : α)) → Packet.atanh ⟨l⟩ = ⟨l.map g1⟩) := by
  obtain ⟨L, hL⟩ := t2_log_lanes (α := α)
  apply Exists.intro
  apply Exists.intro
  intro l
  have c : PacketMask.all (α := α) ⟨l.map fun x => decide (Num.abs x < SERIES_LIMIT (α := α))⟩ = true ↔
      ∀ y ∈ l, Num.abs y < (0.15 : α) := by
    rw [t2_all]
    simp only [decide_eq_true_eq]
    exact Iff.rfl
  constructor
  · intro h
    conv_lhs => rw [t2_id l]
    simp only [Packet.atanh, log1p_from]
    t2_inside
    rw [ite_eq_left (c.2 h)]
    have := t2_horner l (fun x => x * x) (Rs.slice (Gen.fmath.ATANH_TAIL (α := α)) 0 11).reverse
      (fun _ => Rs.idx (Gen.fmath.ATANH_TAIL (α := α)) 11)
    rw [this]
    simp only [Id.run, pure_bind, t2_fma]
    rfl
  · intro h
    conv_lhs => rw [t2_id l]
    simp only [Packet.atanh, log1p_from]
    t2_inside
    rw [ite_eq_right fun t => h (c.1 t), hL]
    simp only [Array.map_map]
    t2_inside
    rw [t2_patch]
    rfl

end ProjModel.T2Kernels
