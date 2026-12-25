import ProjProofs.Reals
import ProjModel.Text

/-! # Lemmas shared by the non projective proofs -/

namespace ProjModel.LotC

/-! The operators of `Num ℝ`, turned into those of Mathlib. -/

section ops
variable (a b : ℝ)
@[simp] theorem num_add : (@HAdd.hAdd ℝ ℝ ℝ (@instHAdd ℝ Num.toAdd) a b) = a + b := rfl
@[simp] theorem num_sub : (@HSub.hSub ℝ ℝ ℝ (@instHSub ℝ Num.toSub) a b) = a - b := rfl
@[simp] theorem num_mul : (@HMul.hMul ℝ ℝ ℝ (@instHMul ℝ Num.toMul) a b) = a * b := rfl
@[simp] theorem num_div : (@HDiv.hDiv ℝ ℝ ℝ (@instHDiv ℝ Num.toDiv) a b) = a / b := rfl
@[simp] theorem num_neg : (@Neg.neg ℝ Num.toNeg a) = -a := rfl
@[simp] theorem num_lt : (@LT.lt ℝ Num.toLT a b) ↔ a < b := Iff.rfl
@[simp] theorem num_le : (@LE.le ℝ Num.toLE a b) ↔ a ≤ b := Iff.rfl
@[simp] theorem num_gt : (@GT.gt ℝ Num.toLT a b) ↔ b < a := Iff.rfl
@[simp] theorem num_ge : (@GE.ge ℝ Num.toLE a b) ↔ b ≤ a := Iff.rfl
end ops

@[simp] theorem id_pure {β : Type} (a : β) : (pure a : Id β) = a := rfl
@[simp] theorem id_run {β : Type} (a : Id β) : Id.run a = a := rfl
/-- What follows a loop, applied to what the loop gives. -/
theorem id_bind {β γ : Type} (x : Id β) (k : β → Id γ) : (x >>= k) = k (Id.run x) := rfl
theorem one_lit : (1.0 : ℝ) = 1 := by norm_num
theorem zero_lit : (0.0 : ℝ) = 0 := by norm_num

section idx
variable {β : Type} [Inhabited β] (a b c d : β) (l : List β)
@[simp] theorem idx0 : Rs.idx (⟨a :: l⟩ : Array β) 0 = a := rfl
@[simp] theorem idx1 : Rs.idx (⟨a :: b :: l⟩ : Array β) 1 = b := rfl
@[simp] theorem idx2 : Rs.idx (⟨a :: b :: c :: l⟩ : Array β) 2 = c := rfl
@[simp] theorem idx3 : Rs.idx (⟨a :: b :: c :: d :: l⟩ : Array β) 3 = d := rfl
end idx

@[simp] theorem tau_real : (Rs.tau : ℝ) = 2 * Real.pi := by simp [Rs.tau]; norm_num

/-! ## Loops -/

section loops
variable {σ β : Type}

/-- A Rust `while` or `loop`: the invariant `P` holds at each round, a measure `m` smaller than the fuel goes
down at each round, and `Q` holds at each way out. Then `Q` holds after the loop: the fuel is never what stops it. -/
theorem while_inv (n : Nat) (init : σ) (f : Nat → σ → Id (ForInStep σ)) (P Q : σ → Prop) (m : σ → Nat)
    (h0 : P init) (hm : m init < n)
    (step : ∀ i s, P s → (∃ s', f i s = .done s' ∧ Q s') ∨ (∃ s', f i s = .yield s' ∧ P s' ∧ m s' < m s)) :
    Q (Id.run (forIn [0:n] init f)) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size]
  have : ∀ (l : List Nat) (s : σ), P s → m s < l.length → Q (Id.run (forIn l s f)) := by
    intro l
    induction l with
    | nil => intro s _ h; simp at h
    | cons a l ih =>
      intro s hs hl
      rw [List.forIn_cons]
      rcases step a s hs with ⟨s', h, hq⟩ | ⟨s', h, hp, hlt⟩
      · rw [h]; exact hq
      · rw [h]; exact ih s' hp (by simp at hl; omega)
  exact this _ _ h0 (by simpa using hm)

/-- `for x in l`, with an invariant that counts the elements seen. -/
theorem list_inv (l : List β) (init : σ) (f : β → σ → Id (ForInStep σ)) (P : Nat → σ → Prop) (Q : σ → Prop)
    (h0 : P 0 init) (hQ : ∀ s, P l.length s → Q s)
    (step : ∀ i (h : i < l.length) s, P i s →
      (∃ s', f l[i] s = .done s' ∧ Q s') ∨ (∃ s', f l[i] s = .yield s' ∧ P (i + 1) s')) :
    Q (Id.run (forIn l init f)) := by
  induction l generalizing init P with
  | nil => exact hQ _ h0
  | cons a l ih =>
    rw [List.forIn_cons]
    rcases step 0 (by simp) init h0 with ⟨s', h, hq⟩ | ⟨s', h, hp⟩
    · simp only [List.getElem_cons_zero] at h; rw [h]; exact hq
    · simp only [List.getElem_cons_zero] at h; rw [h]
      refine ih s' (fun i s => P (i + 1) s) hp (fun s hs => hQ s (by simpa using hs)) ?_
      intro i hi s hs
      have := step (i + 1) (by simpa using hi) s hs
      simpa using this

theorem array_inv (a : Array β) (init : σ) (f : β → σ → Id (ForInStep σ)) (P : Nat → σ → Prop) (Q : σ → Prop)
    (h0 : P 0 init) (hQ : ∀ s, P a.size s → Q s)
    (step : ∀ i (h : i < a.size) s, P i s →
      (∃ s', f a[i] s = .done s' ∧ Q s') ∨ (∃ s', f a[i] s = .yield s' ∧ P (i + 1) s')) :
    Q (Id.run (forIn a init f)) := by
  rw [← Array.forIn_toList]
  exact list_inv a.toList init f P Q h0 (by simpa using hQ) (by simpa using step)

@[simp] theorem rangeI_size (lo hi : Int) : (Rs.rangeI lo hi).size = (hi - lo).toNat := by simp [Rs.rangeI]
@[simp] theorem rangeI_get (lo hi : Int) (i : Nat) (h : i < (Rs.rangeI lo hi).size) :
    (Rs.rangeI lo hi)[i] = lo + i := by simp [Rs.rangeI]

/-- `for i in lo..hi`. -/
theorem range_inv (lo hi : Int) (hle : lo ≤ hi) (init : σ) (f : Int → σ → Id (ForInStep σ)) (P : Int → σ → Prop)
    (Q : σ → Prop) (h0 : P lo init) (hQ : ∀ s, P hi s → Q s)
    (step : ∀ i s, lo ≤ i → i < hi → P i s →
      (∃ s', f i s = .done s' ∧ Q s') ∨ (∃ s', f i s = .yield s' ∧ P (i + 1) s')) :
    Q (Id.run (forIn (Rs.rangeI lo hi) init f)) := by
  refine array_inv _ init f (fun k s => P (lo + k) s) Q (by simpa using h0) ?_ ?_
  · intro s hs
    rw [rangeI_size, Int.toNat_of_nonneg (by omega)] at hs
    exact hQ s (by simpa using hs)
  · intro i hi' s hs
    rw [rangeI_get]
    have := rangeI_size lo hi
    have := step (lo + i) s (by omega) (by omega) hs
    simpa [add_assoc] using this

theorem rangeI_nil (lo hi : Int) (h : hi ≤ lo) : Rs.rangeI lo hi = #[] := by
  apply Array.eq_empty_of_size_eq_zero; simp; omega

theorem rangeI_cons (lo hi : Int) (h : lo < hi) : Rs.rangeI lo hi = #[lo] ++ Rs.rangeI (lo + 1) hi := by
  apply Array.ext
  · simp; omega
  · intro i h1 h2
    rw [rangeI_get]
    rcases i with _ | i
    · simp
    · rw [Array.getElem_append_right (by simp)]
      simp; ring

theorem range4 : Rs.rangeI 0 4 = #[0, 1, 2, 3] := by
  rw [rangeI_cons _ _ (by norm_num), rangeI_cons _ _ (by norm_num), rangeI_cons _ _ (by norm_num),
    rangeI_cons _ _ (by norm_num), rangeI_nil _ _ (by norm_num)]
  rfl
section except
variable {ε : Type}

/-- A loop that can fail: what is known when it did not. -/
theorem list_inv_e (l : List β) (init r : σ) (f : β → σ → Except ε (ForInStep σ)) (P : Nat → σ → Prop) (Q : σ → Prop)
    (h0 : P 0 init) (hQ : ∀ s, P l.length s → Q s)
    (step : ∀ i (h : i < l.length) s t, P i s → f l[i] s = .ok t →
      (match t with | .done s' => Q s' | .yield s' => P (i + 1) s'))
    (hr : forIn l init f = .ok r) : Q r := by
  induction l generalizing init P with
  | nil => cases hr; exact hQ _ h0
  | cons a l ih =>
    rw [List.forIn_cons] at hr
    cases ht : f a init with
    | error e => rw [ht] at hr; cases hr
    | ok t =>
      rw [ht] at hr
      have st := step 0 (by simp) init t h0 ht
      cases t with
      | done s' => cases hr; exact st
      | yield s' =>
        refine ih s' (fun i s => P (i + 1) s) st (fun s hs => hQ s (by simpa using hs)) ?_ hr
        intro i hi s t hs hf
        exact step (i + 1) (by simpa using hi) s t hs (by simpa using hf)

theorem array_inv_e (a : Array β) (init r : σ) (f : β → σ → Except ε (ForInStep σ)) (P : Nat → σ → Prop) (Q : σ → Prop)
    (h0 : P 0 init) (hQ : ∀ s, P a.size s → Q s)
    (step : ∀ i (h : i < a.size) s t, P i s → f a[i] s = .ok t →
      (match t with | .done s' => Q s' | .yield s' => P (i + 1) s'))
    (hr : forIn a init f = .ok r) : Q r := by
  rw [← Array.forIn_toList] at hr
  exact list_inv_e a.toList init r f P Q h0 (by simpa using hQ) (by simpa using step) hr

theorem range_inv_e (lo hi : Int) (hle : lo ≤ hi) (init r : σ) (f : Int → σ → Except ε (ForInStep σ)) (P : Int → σ → Prop)
    (Q : σ → Prop) (h0 : P lo init) (hQ : ∀ s, P hi s → Q s)
    (step : ∀ i s t, lo ≤ i → i < hi → P i s → f i s = .ok t →
      (match t with | .done s' => Q s' | .yield s' => P (i + 1) s'))
    (hr : forIn (Rs.rangeI lo hi) init f = .ok r) : Q r := by
  refine array_inv_e _ init r f (fun k s => P (lo + k) s) Q (by simpa using h0) ?_ ?_ hr
  · intro s hs
    rw [rangeI_size, Int.toNat_of_nonneg (by omega)] at hs
    exact hQ s (by simpa using hs)
  · intro i hi' s t hs hf
    rw [rangeI_get] at hf
    have := rangeI_size lo hi
    have := step (lo + i) s t (by omega) (by omega) hs hf
    cases t <;> simpa [add_assoc] using this

/-- A `while` that can fail: what is known when it did not. -/
theorem while_inv_e (n : Nat) (init r : σ) (f : Nat → σ → Except ε (ForInStep σ)) (P Q : σ → Prop) (m : σ → Nat)
    (h0 : P init) (hm : m init < n)
    (step : ∀ i s t, P s → f i s = .ok t → (match t with | .done s' => Q s' | .yield s' => P s' ∧ m s' < m s))
    (hr : forIn [0:n] init f = .ok r) : Q r := by
  have : ∀ (l : List Nat) (s : σ), P s → m s < l.length → forIn l s f = .ok r → Q r := by
    intro l
    induction l with
    | nil => intro s _ hl; simp at hl
    | cons a l ih =>
      intro s hs hl hr
      rw [List.forIn_cons] at hr
      cases ht : f a s with
      | error e => rw [ht] at hr; cases hr
      | ok t =>
        rw [ht] at hr
        have st := step a s t hs ht
        cases t with
        | done s' => cases hr; exact st
        | yield s' => exact ih s' st.1 (by simp at hl; have := st.2; omega) hr
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hr
  exact this _ _ h0 (by simpa using hm) hr

/-- A `while` that does not fail. -/
theorem while_ok (n : Nat) (init : σ) (f : Nat → σ → Except ε (ForInStep σ)) (P Q : σ → Prop) (m : σ → Nat)
    (h0 : P init) (hm : m init < n)
    (step : ∀ i s, P s → (∃ s', f i s = .ok (.done s') ∧ Q s') ∨ (∃ s', f i s = .ok (.yield s') ∧ P s' ∧ m s' < m s)) :
    ∃ r, forIn [0:n] init f = .ok r ∧ Q r := by
  have : ∀ (l : List Nat) (s : σ), P s → m s < l.length → ∃ r, forIn l s f = .ok r ∧ Q r := by
    intro l
    induction l with
    | nil => intro s _ hl; simp at hl
    | cons a l ih =>
      intro s hs hl
      rw [List.forIn_cons]
      rcases step a s hs with ⟨s', h, hq⟩ | ⟨s', h, hp, hlt⟩
      · rw [h]; exact ⟨s', rfl, hq⟩
      · rw [h]; exact ih s' hp (by simp at hl; omega)
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact this _ _ h0 (by simpa using hm)

/-- `for x in a` that does not fail. -/
theorem array_ok (a : Array β) (init : σ) (f : β → σ → Except ε (ForInStep σ)) (P : Nat → σ → Prop) (h0 : P 0 init)
    (step : ∀ i (h : i < a.size) s, P i s → ∃ s', f a[i] s = .ok (.yield s') ∧ P (i + 1) s') :
    ∃ r, forIn a init f = .ok r ∧ P a.size r := by
  have : ∀ (l : List β) (P : Nat → σ → Prop) (s : σ), P 0 s →
      (∀ i (h : i < l.length) s, P i s → ∃ s', f l[i] s = .ok (.yield s') ∧ P (i + 1) s') → ∃ r, forIn l s f = .ok r ∧ P l.length r := by
    intro l
    induction l with
    | nil => intro P s hs _; exact ⟨s, rfl, hs⟩
    | cons a l ih =>
      intro P s hs st
      obtain ⟨s', h, hp⟩ := st 0 (by simp) s hs
      rw [List.getElem_cons_zero] at h
      rw [List.forIn_cons, h]
      obtain ⟨r, h1, h2⟩ := ih (fun i => P (i + 1)) s' hp (fun i hi s hs => by
        have := st (i + 1) (by simpa using hi) s hs
        rw [List.getElem_cons_succ] at this
        exact this)
      exact ⟨r, h1, by simpa using h2⟩
  rw [← Array.forIn_toList]
  simpa using this a.toList P init h0 (by simpa using step)

/-- `for i in lo..hi` that does not fail. -/
theorem range_ok (lo hi : Int) (hle : lo ≤ hi) (init : σ) (f : Int → σ → Except ε (ForInStep σ)) (P : Int → σ → Prop) (h0 : P lo init)
    (step : ∀ i s, lo ≤ i → i < hi → P i s → ∃ s', f i s = .ok (.yield s') ∧ P (i + 1) s') :
    ∃ r, forIn (Rs.rangeI lo hi) init f = .ok r ∧ P hi r := by
  obtain ⟨r, h1, h2⟩ := array_ok (Rs.rangeI lo hi) init f (fun k s => P (lo + k) s) (by simpa using h0) (by
    intro i hi' s hs
    rw [rangeI_get]
    have := rangeI_size lo hi
    simpa [add_assoc] using step (lo + i) s (by omega) (by omega) hs)
  refine ⟨r, h1, ?_⟩
  rw [rangeI_size, Int.toNat_of_nonneg (by omega)] at h2
  simpa using h2

/-- `while_ok`, then the end of the function. -/
theorem while_ok_bind {γ : Type} (n : Nat) (init : σ) (f : Nat → σ → Except ε (ForInStep σ)) (k : σ → Except ε γ) (v : γ)
    (P Q : σ → Prop) (m : σ → Nat) (h0 : P init) (hm : m init < n) (hk : ∀ s, Q s → k s = .ok v)
    (step : ∀ i s, P s → (∃ s', f i s = .ok (.done s') ∧ Q s') ∨ (∃ s', f i s = .ok (.yield s') ∧ P s' ∧ m s' < m s)) :
    (forIn [0:n] init f >>= k) = .ok v := by
  obtain ⟨r, h1, h2⟩ := while_ok n init f P Q m h0 hm step
  rw [h1]; exact hk r h2

/-- `range_ok`, then the end of the function. -/
theorem range_ok_bind {γ : Type} (lo hi : Int) (hle : lo ≤ hi) (init : σ) (f : Int → σ → Except ε (ForInStep σ))
    (k : σ → Except ε γ) (v : γ) (P : Int → σ → Prop) (h0 : P lo init) (hk : ∀ s, P hi s → k s = .ok v)
    (step : ∀ i s, lo ≤ i → i < hi → P i s → ∃ s', f i s = .ok (.yield s') ∧ P (i + 1) s') :
    (forIn (Rs.rangeI lo hi) init f >>= k) = .ok v := by
  obtain ⟨r, h1, h2⟩ := range_ok lo hi hle init f P h0 step
  rw [h1]; exact hk r h2

/-- `range_ok` for a loop inside a loop. -/
theorem range_ok_step {γ : Type} (lo hi : Int) (hle : lo ≤ hi) (init : σ) (f : Int → σ → Except ε (ForInStep σ))
    (k : σ → Except ε (ForInStep γ)) (Q : γ → Prop) (P : Int → σ → Prop) (h0 : P lo init)
    (hk : ∀ s, P hi s → ∃ v, k s = .ok (.yield v) ∧ Q v)
    (step : ∀ i s, lo ≤ i → i < hi → P i s → ∃ s', f i s = .ok (.yield s') ∧ P (i + 1) s') :
    ∃ v, (forIn (Rs.rangeI lo hi) init f >>= k) = .ok (.yield v) ∧ Q v := by
  obtain ⟨r, h1, h2⟩ := range_ok lo hi hle init f P h0 step
  rw [h1]; exact hk r h2

theorem except_bind_ok {β γ : Type} (a : β) (k : β → Except ε γ) : (Except.ok a >>= k) = k a := rfl
theorem except_bind_error {β γ : Type} (e : ε) (k : β → Except ε γ) : (Except.error e >>= k) = .error e := rfl
theorem except_pure {β : Type} (a : β) : (pure a : Except ε β) = .ok a := rfl
theorem except_throw {β : Type} (e : ε) : (throw e : Except ε β) = .error e := rfl

/-- What a `do` that ended well went through. -/
theorem bind_eq_ok {β γ : Type} {x : Except ε β} {k : β → Except ε γ} {r : γ} (h : (x >>= k) = .ok r) :
    ∃ a, x = .ok a ∧ k a = .ok r := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩
end except
end loops

/-! ## Arrays -/

section arrays
variable {β : Type} [Inhabited β]

omit [Inhabited β] in
@[simp] theorem setIdx_size (a : Array β) (i : Int) (v : β) : (Rs.setIdx a i v).size = a.size := by
  simp [Rs.setIdx]

theorem idx_eq (a : Array β) (i : Int) (h : i.toNat < a.size) : Rs.idx a i = a[i.toNat] := by
  simp [Rs.idx, Array.getD, h]

theorem idx_setIdx (a : Array β) (i j : Int) (v : β) (hi : 0 ≤ i) (hj : 0 ≤ j) (h : i.toNat < a.size) :
    Rs.idx (Rs.setIdx a i v) j = if i = j then v else Rs.idx a j := by
  unfold Rs.idx Rs.setIdx
  by_cases e : i = j
  · subst e; simp [Array.getD, h]
  · have : i.toNat ≠ j.toNat := by omega
    simp only [Array.getD, e, if_false, Array.size_setIfInBounds]
    split_ifs with h2
    · exact Array.getElem_setIfInBounds_ne (by simpa using h2) this
    · rfl
end arrays

/-! ## Integers read as reals -/

@[simp] theorem num_toInt (a : ℝ) : Num.toInt a = if 0 ≤ a then ⌊a⌋ else ⌈a⌉ := rfl
@[simp] theorem num_round_int (n : ℤ) : Num.round (n : ℝ) = (n : ℝ) := by
  show Real'.round (n : ℝ) = n
  unfold Real'.round
  split_ifs
  · rw [Int.floor_intCast_add]; norm_num
  · rw [show (n : ℝ) - 1 / 2 = n + (-(1 / 2)) by ring, Int.ceil_intCast_add]; norm_num

theorem satInt_int (lo hi n : ℤ) (h1 : lo ≤ n) (h2 : n ≤ hi) : Rs.satInt lo hi (n : ℝ) = n := by
  simp [Rs.satInt, not_lt.mpr h1, not_lt.mpr h2]

/-- `%` between reals: a whole number of divisors away, with the sign of the dividend. -/
theorem rem_spec (a w : ℝ) (hw : 0 < w) : (∃ k : ℤ, Num.rem a w = a - w * k) ∧ |Num.rem a w| < w ∧ (0 ≤ a → 0 ≤ Num.rem a w) ∧
    (a ≤ 0 → Num.rem a w ≤ 0) := by
  have e : Num.rem a w = a - w * Real'.trunc (a / w) := rfl
  unfold Real'.trunc at e
  split_ifs at e with h
  · have f1 := Int.floor_le (a / w)
    have f2 := Int.lt_floor_add_one (a / w)
    rw [le_div_iff₀ hw] at f1
    rw [div_lt_iff₀ hw] at f2
    have a0 : 0 ≤ a := by have := mul_nonneg h hw.le; rwa [div_mul_cancel₀ _ hw.ne'] at this
    refine ⟨⟨_, e⟩, ?_, fun _ => by rw [e]; linarith, fun h0 => ?_⟩
    · rw [e, abs_lt]; constructor <;> linarith
    · have : a = 0 := le_antisymm h0 a0
      rw [e, this]; simp
  · have f1 := Int.le_ceil (a / w)
    have f2 := Int.ceil_lt_add_one (a / w)
    rw [div_le_iff₀ hw] at f1
    have f2 : (⌈a / w⌉ : ℝ) - 1 < a / w := by linarith
    rw [lt_div_iff₀ hw] at f2
    refine ⟨⟨_, e⟩, ?_, fun h0 => absurd (div_nonneg h0 hw.le) h, fun _ => by rw [e]; linarith⟩
    rw [e, abs_lt]; constructor <;> linarith

/-- The answer of a saturating `as` is always in the type. -/
theorem satInt_range (lo hi : ℤ) (h : lo ≤ hi) (x : ℝ) : lo ≤ Rs.satInt lo hi x ∧ Rs.satInt lo hi x ≤ hi := by
  unfold Rs.satInt; simp only; split_ifs <;> omega

end ProjModel.LotC
