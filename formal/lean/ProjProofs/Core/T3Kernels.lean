import ProjProofs.Core.T3Branch
import ProjModel.Gen.simd.kernels.s01
import ProjModel.Gen.simd.kernels.s03
import ProjModel.Gen.simd.kernels.s05

namespace ProjModel

open Gen.outside

/-! ## Loops that stop early -/

theorem t3_for_hom {β γ δ : Type} (h : β → γ) (f : δ → β → β) (g : δ → γ → γ) (l : Array δ) (s : β)
    (hs : ∀ x s, h (f x s) = g x (h s)) :
    h (forIn (m := Id) l s fun x r => ForInStep.yield (f x r))
      = forIn (m := Id) l (h s) fun x r => ForInStep.yield (g x r) := by
  rw [t3_for_fold, t3_for_fold]
  exact t3_foldl_map h _ _ (fun s x => hs x s) _ _

/-- What a `for` without `break` keeps, holds at its end. -/
theorem t3_for_inv {β δ : Type} (P : β → Prop) (f : δ → β → β) (l : Array δ) (s : β) (h0 : P s)
    (hs : ∀ x s, P s → P (f x s)) : P (forIn (m := Id) l s fun x r => ForInStep.yield (f x r)) := by
  rw [t3_for_fold]
  generalize l.toList = l
  induction l generalizing s with
  | nil => exact h0
  | cons a l ih => exact ih _ (hs _ _ h0)

/-- A `break` at the head of a round changes nothing when the rounds after it would change nothing. -/
theorem t3_break_before {β δ : Type} (P : β → Prop) (c : β → Prop) [DecidablePred c] (f : δ → β → β) (l : Array δ)
    (s : β) (h0 : P s) (hs : ∀ x s, P s → P (f x s)) (hc : ∀ x s, P s → c s → f x s = s) :
    (forIn (m := Id) l s fun x r => if c r then ForInStep.done r else ForInStep.yield (f x r))
      = forIn (m := Id) l s fun x r => ForInStep.yield (f x r) := by
  rw [← Array.forIn_toList, ← Array.forIn_toList]
  generalize l.toList = l
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons, List.forIn_cons]
    by_cases hc' : c s
    · have key : ∀ l : List δ, (forIn (m := Id) l s fun x r => ForInStep.yield (f x r)) = s := by
        intro l
        induction l with
        | nil => rfl
        | cons b l ih2 =>
          rw [List.forIn_cons]
          show (forIn (m := Id) l (f b s) fun x r => ForInStep.yield (f x r)) = s
          rw [hc b s h0 hc']; exact ih2
      rw [ite_eq_left hc']
      show s = forIn (m := Id) l (f a s) fun x r => ForInStep.yield (f x r)
      rw [hc a s h0 hc']; exact (key l).symm
    · rw [ite_eq_right hc']
      exact ih _ (hs _ _ h0)

/-- A `break` at the end of a round changes nothing when the rounds after it would change nothing. -/
theorem t3_break_after {β δ : Type} (P : β → Prop) (c : β → Prop) [DecidablePred c] (f : δ → β → β) (l : Array δ)
    (s : β) (h0 : P s) (hs : ∀ x s, P s → P (f x s)) (hc : ∀ x s, P s → c s → f x s = s) :
    (forIn (m := Id) l s fun x r => if c (f x r) then ForInStep.done (f x r) else ForInStep.yield (f x r))
      = forIn (m := Id) l s fun x r => ForInStep.yield (f x r) := by
  rw [← Array.forIn_toList, ← Array.forIn_toList]
  generalize l.toList = l
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons, List.forIn_cons]
    by_cases hc' : c (f a s)
    · have key : ∀ l : List δ, (forIn (m := Id) l (f a s) fun x r => ForInStep.yield (f x r)) = f a s := by
        intro l
        induction l with
        | nil => rfl
        | cons b l ih2 =>
          rw [List.forIn_cons]
          show (forIn (m := Id) l (f b (f a s)) fun x r => ForInStep.yield (f x r)) = f a s
          rw [hc b _ (hs _ _ h0) hc']; exact ih2
      rw [ite_eq_left hc']
      exact (key l).symm
    · rw [ite_eq_right hc']
      exact ih _ (hs _ _ h0)

section
variable {α : Type} [Num α] (i n : Nat)

/-! ## `kernels.rs` -/

variable {w : Nat}

theorem t3_cut_adjlon (h : i + n ≤ w) (p : Packet α) :
    t3Cut i n (Gen.simd.kernels.adjlon ⟨(w : Int)⟩ p) = Gen.simd.kernels.adjlon ⟨(n : Int)⟩ (t3Cut i n p) := by
  unfold Gen.simd.kernels.adjlon; t3_cuts [t3_cut_splat i n h]
theorem t3_size_adjlon (p : Packet α) :
    (Gen.simd.kernels.adjlon ⟨(w : Int)⟩ p).lanes.size = min p.lanes.size w := by
  unfold Gen.simd.kernels.adjlon; t3_sizes []; try omega

theorem t3_cut_latitude (h : i + n ≤ w) (p : Packet α) :
    t3CutM i n (Gen.simd.kernels.latitude_in_domain ⟨(w : Int)⟩ p)
      = Gen.simd.kernels.latitude_in_domain ⟨(n : Int)⟩ (t3Cut i n p) := by
  unfold Gen.simd.kernels.latitude_in_domain; t3_cuts [t3_cut_splat i n h]
theorem t3_size_latitude (p : Packet α) :
    (Gen.simd.kernels.latitude_in_domain ⟨(w : Int)⟩ p).lanes.size = min p.lanes.size w := by
  unfold Gen.simd.kernels.latitude_in_domain; t3_sizes []; try omega

theorem t3_cut_asin_dom (h : i + n ≤ w) (p : Packet α) :
    t3CutM i n (Gen.simd.kernels.asin_in_domain ⟨(w : Int)⟩ p)
      = Gen.simd.kernels.asin_in_domain ⟨(n : Int)⟩ (t3Cut i n p) := by
  unfold Gen.simd.kernels.asin_in_domain; t3_cuts [t3_cut_splat i n h]
theorem t3_size_asin_dom (p : Packet α) :
    (Gen.simd.kernels.asin_in_domain ⟨(w : Int)⟩ p).lanes.size = min p.lanes.size w := by
  unfold Gen.simd.kernels.asin_in_domain; t3_sizes []; try omega

theorem t3_cut_asin (h : i + n ≤ w) (p : Packet α) :
    t3Cut i n (Gen.simd.kernels.asin ⟨(w : Int)⟩ p) = Gen.simd.kernels.asin ⟨(n : Int)⟩ (t3Cut i n p) := by
  unfold Gen.simd.kernels.asin; t3_cuts [t3_cut_splat i n h, t3_cut_atan2]
theorem t3_size_asin (p : Packet α) :
    (Gen.simd.kernels.asin ⟨(w : Int)⟩ p).lanes.size = min p.lanes.size w := by
  unfold Gen.simd.kernels.asin; t3_sizes [t3_size_atan2]; omega

theorem t3_cut_auxlat (h : i + n ≤ w) (p s c : Packet α) (f : Array α) :
    t3Cut i n (Gen.simd.kernels.auxlat_convert ⟨(w : Int)⟩ p s c f)
      = Gen.simd.kernels.auxlat_convert ⟨(n : Int)⟩ (t3Cut i n p) (t3Cut i n s) (t3Cut i n c) f := by
  unfold Gen.simd.kernels.auxlat_convert
  simp only [Id.run, bind, pure]
  t3_cuts [t3_cut_splat i n h]
  congr 2
  refine (congrArg Prod.fst (t3_for_hom (fun r : Packet α × Packet α => (t3Cut i n r.1, t3Cut i n r.2)) _
    (fun coefficient r => ((((Packet.splat ⟨(n : Int)⟩ 2.0).mul ((t3Cut i n c).sub (t3Cut i n s))).mul
      ((t3Cut i n c).add (t3Cut i n s))).mul_add r.1 ((Packet.splat ⟨(n : Int)⟩ coefficient).sub r.2), r.1)) _ _
    ?_)).trans ?_
  · intro x r; t3_cuts [t3_cut_splat i n h]
  · simp only [t3_cut_zero i n h]
theorem t3_size_auxlat (p s c : Packet α) (f : Array α) :
    (Gen.simd.kernels.auxlat_convert ⟨(w : Int)⟩ p s c f).lanes.size
      = min p.lanes.size (min s.lanes.size (min c.lanes.size w)) := by
  unfold Gen.simd.kernels.auxlat_convert
  simp only [Id.run, bind, pure]
  have := t3_for_inv (fun r : Packet α × Packet α => min s.lanes.size (min c.lanes.size w) ≤ r.1.lanes.size ∧
      min s.lanes.size (min c.lanes.size w) ≤ r.2.lanes.size)
    (fun coefficient r => ((((Packet.splat ⟨(w : Int)⟩ 2.0).mul (c.sub s)).mul (c.add s)).mul_add r.1
      ((Packet.splat ⟨(w : Int)⟩ coefficient).sub r.2), r.1)) f.reverse
    (Packet.zero ⟨(w : Int)⟩, Packet.zero ⟨(w : Int)⟩) (by simp only [t3_size_zero]; omega)
    (by intro x r hr; t3_sizes []; omega)
  t3_sizes []
  omega

theorem t3_size_tsfn (s c : Packet α) (e : α) :
    (Gen.simd.kernels.tsfn ⟨(w : Int)⟩ s c e).lanes.size = min s.lanes.size (min c.lanes.size w) := by
  unfold Gen.simd.kernels.tsfn; t3_sizes [t3_size_exp, t3_size_atanh]; omega

/-- Lanes of `tsfn` alone, when `atanh` makes the same choice for the window as for the whole packet. -/
theorem t3_cut_tsfn (h : i + n ≤ w) (s c : Packet α) (e : α)
    (hb : t3AllBelow Gen.simd.math.SERIES_LIMIT ((Packet.splat ⟨(n : Int)⟩ e).mul (t3Cut i n s))
      = t3AllBelow Gen.simd.math.SERIES_LIMIT ((Packet.splat ⟨(w : Int)⟩ e).mul s)) :
    t3Cut i n (Gen.simd.kernels.tsfn ⟨(w : Int)⟩ s c e)
      = Gen.simd.kernels.tsfn ⟨(n : Int)⟩ (t3Cut i n s) (t3Cut i n c) e := by
  unfold Gen.simd.kernels.tsfn
  have e1 : (Packet.splat ⟨(n : Int)⟩ e).mul (t3Cut i n s) = t3Cut i n ((Packet.splat ⟨(w : Int)⟩ e).mul s) := by
    t3_cuts [t3_cut_splat i n h]
  rw [e1] at hb
  t3_cuts [t3_cut_splat i n h, t3_cut_zero i n h, t3_cut_exp]
  rw [t3_cut_atanh _ _ _ hb, ← e1]

theorem t3_for_hom' {β γ δ : Type} (h : β → γ) (f : δ → β → β) (g : δ → γ → γ) (l : Array δ) (s : β) (s' : γ)
    (h0 : h s = s') (hs : ∀ x s, h (f x s) = g x (h s)) :
    h (forIn (m := Id) l s fun x r => ForInStep.yield (f x r))
      = forIn (m := Id) l s' fun x r => ForInStep.yield (g x r) := by
  rw [← h0]; exact t3_for_hom h f g l s hs

end

/-! ## Kernels that may give the packet back -/

section
variable {α : Type} [Num α] {w : Nat}

/-- What a kernel gives for a packet of `w` lanes (`o`), against what it gives for each lane alone (`os i`): it refuses
the packet exactly when it refuses one of the lanes; else the two results have `w` lanes, and lane `i` of them is the
result for lane `i` alone. -/
def t3LaneWise (w : Nat) (o : Option (Packet α × Packet α)) (os : Nat → Option (Packet α × Packet α)) : Prop :=
  (o = none ↔ ∃ i < w, os i = none) ∧ ∀ u v, o = some (u, v) →
    u.lanes.size = w ∧ v.lanes.size = w ∧ ∀ i < w, os i = some (t3Cut i 1 u, t3Cut i 1 v)

/-- `t3LaneWise` for three results. -/
def t3LaneWise3 (w : Nat) (o : Option (Packet α × Packet α × Packet α))
    (os : Nat → Option (Packet α × Packet α × Packet α)) : Prop :=
  (o = none ↔ ∃ i < w, os i = none) ∧ ∀ u v z, o = some (u, v, z) →
    u.lanes.size = w ∧ v.lanes.size = w ∧ z.lanes.size = w ∧
      ∀ i < w, os i = some (t3Cut i 1 u, t3Cut i 1 v, t3Cut i 1 z)

theorem t3_all_lanes (m : PacketMask) (hm : m.lanes.size = w) :
    PacketMask.all (α := α) m = true ↔ ∀ i < w, PacketMask.all (α := α) (t3CutM i 1 m) = true := by
  unfold PacketMask.all t3CutM
  simp only [Array.all_eq_true]
  constructor
  · intro h i hi k hk
    simp at hk ⊢
    exact h (i + k) (by omega)
  · intro h i hi
    have := h i (by omega) 0 (by simp; omega)
    simpa using this

omit [Num α] in
theorem t3_wise_some (u v : Packet α) (us vs : Nat → Packet α) (hu : u.lanes.size = w) (hv : v.lanes.size = w)
    (h : ∀ i < w, t3Cut i 1 u = us i ∧ t3Cut i 1 v = vs i) :
    t3LaneWise w (some (u, v)) (fun i => some (us i, vs i)) := by
  refine ⟨by simp, ?_⟩
  intro a b hab
  cases hab
  exact ⟨hu, hv, fun i hi => by rw [(h i hi).1, (h i hi).2]⟩

omit [Num α] in
theorem t3_wise3_some (u v z : Packet α) (us vs zs : Nat → Packet α) (hu : u.lanes.size = w) (hv : v.lanes.size = w)
    (hz : z.lanes.size = w) (h : ∀ i < w, t3Cut i 1 u = us i ∧ t3Cut i 1 v = vs i ∧ t3Cut i 1 z = zs i) :
    t3LaneWise3 w (some (u, v, z)) (fun i => some (us i, vs i, zs i)) := by
  refine ⟨by simp, ?_⟩
  intro a b c hab
  cases hab
  exact ⟨hu, hv, hz, fun i hi => by rw [(h i hi).1, (h i hi).2.1, (h i hi).2.2]⟩

theorem t3_wise_guard (m : PacketMask) (ms : Nat → PacketMask) (o : Option (Packet α × Packet α))
    (os : Nat → Option (Packet α × Packet α)) (hm : m.lanes.size = w) (h : ∀ i < w, t3CutM i 1 m = ms i)
    (ho : PacketMask.all (α := α) m = true → t3LaneWise w o os) :
    t3LaneWise w (if ¬ (PacketMask.all (α := α) m = true) then none else o)
      (fun i => if ¬ (PacketMask.all (α := α) (ms i) = true) then none else os i) := by
  have key := t3_all_lanes (α := α) m hm
  by_cases hc : PacketMask.all (α := α) m = true
  · have h1 : ∀ i < w, PacketMask.all (α := α) (ms i) = true := fun i hi => by rw [← h i hi]; exact key.mp hc i hi
    obtain ⟨a, b⟩ := ho hc
    simp only [hc, not_true_eq_false, ite_false]
    refine ⟨a.trans ⟨?_, ?_⟩, fun u v huv => ?_⟩
    · rintro ⟨i, hi, e⟩; exact ⟨i, hi, by simp only [h1 i hi, not_true_eq_false, ite_false, e]⟩
    · rintro ⟨i, hi, e⟩; exact ⟨i, hi, by simpa only [h1 i hi, not_true_eq_false, ite_false] using e⟩
    · obtain ⟨p, q, r⟩ := b u v huv
      exact ⟨p, q, fun i hi => by simp only [h1 i hi, not_true_eq_false, ite_false, r i hi]⟩
  · simp only [hc, not_false_eq_true, ite_true]
    refine ⟨⟨fun _ => ?_, fun _ => rfl⟩, by simp⟩
    rw [key] at hc
    push Not at hc
    obtain ⟨i, hi, e⟩ := hc
    rw [h i hi] at e
    exact ⟨i, hi, by simp only [e]; rfl⟩

theorem t3_wise3_guard (m : PacketMask) (ms : Nat → PacketMask) (o : Option (Packet α × Packet α × Packet α))
    (os : Nat → Option (Packet α × Packet α × Packet α)) (hm : m.lanes.size = w) (h : ∀ i < w, t3CutM i 1 m = ms i)
    (ho : PacketMask.all (α := α) m = true → t3LaneWise3 w o os) :
    t3LaneWise3 w (if ¬ (PacketMask.all (α := α) m = true) then none else o)
      (fun i => if ¬ (PacketMask.all (α := α) (ms i) = true) then none else os i) := by
  have key := t3_all_lanes (α := α) m hm
  by_cases hc : PacketMask.all (α := α) m = true
  · have h1 : ∀ i < w, PacketMask.all (α := α) (ms i) = true := fun i hi => by rw [← h i hi]; exact key.mp hc i hi
    obtain ⟨a, b⟩ := ho hc
    simp only [hc, not_true_eq_false, ite_false]
    refine ⟨a.trans ⟨?_, ?_⟩, fun u v z huv => ?_⟩
    · rintro ⟨i, hi, e⟩; exact ⟨i, hi, by simp only [h1 i hi, not_true_eq_false, ite_false, e]⟩
    · rintro ⟨i, hi, e⟩; exact ⟨i, hi, by simpa only [h1 i hi, not_true_eq_false, ite_false] using e⟩
    · obtain ⟨p, q, q', r⟩ := b u v z huv
      exact ⟨p, q, q', fun i hi => by simp only [h1 i hi, not_true_eq_false, ite_false, r i hi]⟩
  · simp only [hc, not_false_eq_true, ite_true]
    refine ⟨⟨fun _ => ?_, fun _ => rfl⟩, by simp⟩
    rw [key] at hc
    push Not at hc
    obtain ⟨i, hi, e⟩ := hc
    rw [h i hi] at e
    exact ⟨i, hi, by simp only [e]; rfl⟩

theorem t3_ite_flip {β : Type} (c : Prop) [Decidable c] (a b : β) : (if c then a else b) = if ¬ c then b else a := by
  split <;> simp_all

end

/-- `t3_cuts` with the functions of `math.rs` and `kernels.rs` that need no hypothesis on the lanes. -/
macro "t3_kcuts" "[" h:term:max "," ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| t3_cuts [t3_cut_splat _ _ $h,
  t3_cut_zero _ _ $h, t3_cut_sin, t3_cut_cos, t3_cut_tan, t3_cut_exp, t3_cut_log, t3_cut_powf, t3_cut_hypot, t3_cut_atan2,
  t3_cut_sinh, t3_cut_adjlon _ _ $h, t3_cut_latitude _ _ $h, t3_cut_asin_dom _ _ $h, t3_cut_asin _ _ $h,
  t3_cut_auxlat _ _ $h, $ts,*])

/-- `t3_sizes` with the functions of `math.rs` and `kernels.rs`. -/
macro "t3_ksizes" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| t3_sizes [t3_size_sin_cos, t3_size_tan,
  t3_size_exp, t3_size_log, t3_size_powf, t3_size_hypot, t3_size_atan2, t3_size_sinh, t3_size_atan, t3_size_asinh,
  t3_size_atanh, t3_size_adjlon, t3_size_latitude, t3_size_asin_dom, t3_size_asin, t3_size_auxlat, t3_size_tsfn, $ts,*])

end ProjModel
