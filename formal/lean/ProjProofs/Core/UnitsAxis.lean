import ProjProofs.LemmasC
import ProjModel.Gen.projections.axisswap.s02

/-! # What `axisswap` builds: a permutation with signs, whatever the parameters -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.projections.axisswap

open LotC

/-- What the permutation theorems assume of an `axisswap`. -/
structure AxisSwap.WellFormed (a : AxisSwap ℝ) : Prop where
  count : 2 ≤ a.count ∧ a.count ≤ 4
  range : ∀ i, 0 ≤ i → i < a.count → 0 ≤ Rs.idx a.axis i ∧ Rs.idx a.axis i < a.count
  inj : ∀ i j, 0 ≤ i → i < a.count → 0 ≤ j → j < a.count → Rs.idx a.axis i = Rs.idx a.axis j → i = j
  sign : ∀ i, 0 ≤ i → i < a.count → Rs.idx a.sign i = 1 ∨ Rs.idx a.sign i = -1
  plain : a.plain_swap = true → a.count = 2 ∧ Rs.idx a.axis 0 = 1 ∧ Rs.idx a.axis 1 = 0 ∧
    Rs.idx a.sign 0 = 1 ∧ Rs.idx a.sign 1 = 1

theorem forIn_keeps {β σ ε : Type} (P : σ → Prop) (l : List β) (f : β → σ → Except ε (ForInStep σ)) (s r : σ) (h0 : P s)
    (step : ∀ x ∈ l, ∀ s t, P s → f x s = .ok t → P t.value) (h : forIn l s f = .ok r) : P r := by
  induction l generalizing s with
  | nil => simp [pure, Except.pure] at h; exact h ▸ h0
  | cons a l ih =>
    rw [List.forIn_cons] at h
    cases ha : f a s with
    | error e => simp [ha, bind, Except.bind] at h
    | ok t =>
      have ht := step a (by simp) s t h0 ha
      cases t with
      | done b => simp [ha, bind, Except.bind, pure, Except.pure] at h; exact h ▸ ht
      | yield b =>
        simp only [ha, bind, Except.bind] at h
        exact ih b ht (fun x hx => step x (by simp [hx])) h

theorem forIn_passes {β ε : Type} (l : List β) (f : β → PUnit → Except ε (ForInStep PUnit))
    (r : PUnit) (h : forIn l PUnit.unit f = .ok r) (hy : ∀ x t, f x ⟨⟩ = .ok t → t = .yield ⟨⟩) :
    ∀ x ∈ l, ∃ t, f x ⟨⟩ = .ok t := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.forIn_cons] at h
    cases ha : f a ⟨⟩ with
    | error e => simp [ha, bind, Except.bind] at h
    | ok t =>
      have := hy a t ha
      subst this
      simp only [ha, bind, Except.bind] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨_, ha⟩
      · exact ih h x hx

/-- The entries of the two arrays the loops write. -/
def Entries (axis : Array ℤ) (sign : Array ℝ) : Prop :=
  axis.size = 4 ∧ sign.size = 4 ∧ ∀ i : ℤ, 0 ≤ i → i < 4 → 0 ≤ Rs.idx axis i ∧ (Rs.idx sign i = 1 ∨ Rs.idx sign i = -1)

theorem entries_init : Entries #[4, 5, 6, 7] #[(1.0 : ℝ), 1.0, 1.0, 1.0] := by
  refine ⟨rfl, rfl, fun i h0 h4 => ?_⟩
  have o : (1.0 : ℝ) = 1 := by norm_num
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  all_goals simp [Rs.idx, o]

theorem entries_set {axis : Array ℤ} {sign : Array ℝ} (h : Entries axis sign) (k v : ℤ) (s : ℝ) (k0 : 0 ≤ k) (k4 : k < 4)
    (v0 : 0 ≤ v) (hs : s = 1 ∨ s = -1) : Entries (Rs.setIdx axis k v) (Rs.setIdx sign k s) := by
  obtain ⟨a4, s4, he⟩ := h
  refine ⟨by simp [Rs.setIdx, a4], by simp [Rs.setIdx, s4], fun i h0 h4 => ?_⟩
  rw [idx_setIdx _ _ _ _ k0 h0 (by omega), idx_setIdx _ _ _ _ k0 h0 (by omega)]
  split_ifs
  · exact ⟨v0, hs⟩
  · exact he i h0 h4

/-- The checks that follow the loops: no axis twice, and an order the count allows. -/
theorem wellFormed_of_checks (axis : Array ℤ) (sign : Array ℝ) (count : ℤ) (plain : Bool) (he : Entries axis sign)
    (dup : ∀ l ∈ (Rs.rangeI 0 4).toList, ∀ r ∈ (Rs.rangeI 0 4).toList, l ≠ r → Rs.idx axis l ≠ Rs.idx axis r)
    (lg : (count = 2 ∧ Rs.idx axis 0 < 2 ∧ Rs.idx axis 1 < 2) ∨
      (count = 3 ∧ ((Rs.slice axis 0 3).all fun index => decide (index < 3)) = true) ∨ count = 4)
    (h4 : count = 4 → ∀ i : ℤ, 0 ≤ i → i < 4 → Rs.idx axis i ≤ 3)
    (hp : plain = true → count = 2 ∧ Rs.idx axis 0 = 1 ∧ Rs.idx axis 1 = 0 ∧ Rs.idx sign 0 = 1 ∧ Rs.idx sign 1 = 1) :
    AxisSwap.WellFormed ⟨axis, sign, count, plain⟩ := by
  have hr : (Rs.rangeI 0 4).toList = [0, 1, 2, 3] := by simp [Rs.rangeI, Array.range_succ]
  have mem : ∀ i : ℤ, 0 ≤ i → i < 4 → i ∈ (Rs.rangeI 0 4).toList := by
    intro i h0 h1; rw [hr]; simp; omega
  have hc : count = 2 ∨ count = 3 ∨ count = 4 := by omega
  have range : ∀ i, 0 ≤ i → i < count → 0 ≤ Rs.idx axis i ∧ Rs.idx axis i < count := by
    intro i h0 h1
    have c4 : count ≤ 4 := by omega
    refine ⟨(he.2.2 i h0 (by omega)).1, ?_⟩
    rcases lg with ⟨h, l0, l1⟩ | ⟨h, l3⟩ | h
    · subst h
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · exact l0
      · exact l1
    · subst h
      obtain ⟨a4, -, -⟩ := he
      simp only [Array.all_eq_true, decide_eq_true_eq] at l3
      have hs : (Rs.slice axis 0 3).size = 3 := by simp [Rs.slice, a4]
      have := l3 i.toNat (by omega)
      rw [idx_eq _ _ (by omega)]
      simpa [Rs.slice] using this
    · have := h4 h i h0 (by omega); omega
  refine ⟨⟨by show 2 ≤ count; omega, by show count ≤ 4; omega⟩, range, ?_, ?_, hp⟩
  · intro i j i0 i1 j0 j1 e
    have c4 : count ≤ 4 := by omega
    by_contra ne
    exact dup i (mem i i0 (lt_of_lt_of_le i1 c4)) j (mem j j0 (lt_of_lt_of_le j1 c4)) ne e
  · intro i i0 i1
    have c4 : count ≤ 4 := by omega
    exact (he.2.2 i i0 (lt_of_lt_of_le i1 c4)).2

/-- Every `axisswap` the parameters can build is a signed permutation of two to four axes, and its shortcut for
`order=2,1` is only taken when it is that swap. -/
theorem build_wellFormed (p : Gen.engine.Params) (f : Gen.engine.Frame ℝ) (st : Gen.engine.Step ℝ)
    (h : build "axisswap" p f = .ok (some st)) : ∃ a : AxisSwap ℝ, st = a.toStep ∧ a.WellFormed := by
  have o : (1.0 : ℝ) = 1 := by norm_num
  have m : (-1.0 : ℝ) = -1 := by norm_num
  unfold build at h
  simp only [ne_eq, not_true, if_false, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  cases ho : Gen.engine.Params.flag (α := ℝ) p "order"
  · simp only [ho, Bool.false_eq_true, if_false] at h
    split_ifs at h
    all_goals try (simp [throw, throwThe, MonadExceptOf.throw] at h; done)
    all_goals
      split at h
      · cases h
      rename_i v hv
      have he : Entries v.1 v.2 := by
        refine forIn_keeps (fun s : Array ℤ × Array ℝ => Entries s.1 s.2) _ _ _ _ entries_init ?_
          (by rw [Array.forIn_toList]; exact hv)
        rintro ⟨k, ch⟩ hx s t hs ht
        have hk : 0 ≤ k ∧ k < 4 := by
          simp only [Array.toList_mapIdx, List.mem_mapIdx, Prod.mk.injEq] at hx
          obtain ⟨i, hi, rfl, -⟩ := hx
          simp only [Array.length_toList] at hi
          have : Int.ofNat (Rs.chars ((Gen.engine.Params.text (α := ℝ) p "axis").getD "")).size = 3 := by
            omega
          simp only [Int.ofNat_eq_natCast] at this
          omega
        simp only at ht
        split at ht
        all_goals try (simp [throw, throwThe, MonadExceptOf.throw] at ht; done)
        all_goals
          cases ht
          refine entries_set hs k _ _ hk.1 hk.2 (by norm_num) ?_
          simp [o, m]
      split at h
      · cases h
      rename_i u hu
      have dup : ∀ l ∈ (Rs.rangeI 0 4).toList, ∀ r ∈ (Rs.rangeI 0 4).toList, l ≠ r → Rs.idx v.1 l ≠ Rs.idx v.1 r := by
        intro l hl r hr ne e
        have outer := forIn_passes (Rs.rangeI 0 4).toList _ u (by rw [Array.forIn_toList]; exact hu) (by
          intro x t ht
          split at ht
          · cases ht
          · cases ht; rfl) l hl
        obtain ⟨t, ht⟩ := outer
        split at ht
        · cases ht
        rename_i w hw
        obtain ⟨t', ht'⟩ := forIn_passes (Rs.rangeI 0 4).toList _ w (by rw [Array.forIn_toList]; exact hw) (by
          intro x t ht
          split_ifs at ht
          cases ht; rfl) r hr
        rw [if_pos ⟨ne, e⟩] at ht'
        simp [throw, throwThe, MonadExceptOf.throw] at ht'
      split_ifs at h with legal
      all_goals try (simp [throw, throwThe, MonadExceptOf.throw] at h; done)
      all_goals
        simp only [Except.ok.injEq, Option.some.injEq] at h
        refine ⟨_, h.symm, wellFormed_of_checks _ _ _ _ he dup
          (.inr (.inl ⟨rfl, by simpa only [not_not] using legal⟩)) (by omega) ?_⟩
        intro hp
        simp at hp
  · simp only [ho, if_true] at h
    split at h
    · simp [throw, throwThe, MonadExceptOf.throw] at h
    split_ifs at h
    all_goals
      split at h
      · cases h
      rename_i v hv
      have he : Entries v.1 v.2.1 ∧ 0 ≤ v.2.2 ∧ v.2.2 ≤ 4 ∧ ∀ i : ℤ, 0 ≤ i → i < v.2.2 → Rs.idx v.1 i ≤ 3 := by
        refine forIn_keeps (fun s : Array ℤ × Array ℝ × ℤ =>
          Entries s.1 s.2.1 ∧ 0 ≤ s.2.2 ∧ s.2.2 ≤ 4 ∧ ∀ i : ℤ, 0 ≤ i → i < s.2.2 → Rs.idx s.1 i ≤ 3) _ _
          (#[4, 5, 6, 7], #[(1.0 : ℝ), 1.0, 1.0, 1.0], (0 : ℤ)) _
          ⟨entries_init, le_refl _, by norm_num, fun i h0 h1 => absurd h1 (not_lt.mpr h0)⟩ ?_
          (by rw [Array.forIn_toList]; exact hv)
        rintro piece - ⟨ax, sg, n⟩ t ⟨hs, n0, n4, h3⟩ ht
        simp only at ht n0 n4 h3 hs
        split_ifs at ht with hn hpos
        · cases ht; exact ⟨hs, n0, n4, h3⟩
        all_goals
          split at ht
          all_goals try (simp [throw, throwThe, MonadExceptOf.throw] at ht; done)
          all_goals
            cases ht
            refine ⟨entries_set hs n _ _ n0 (by omega) (by norm_num)
                (by first | (simp [o, m]; done) | (split <;> simp [o, m])),
              by simp only [ForInStep.value]; omega, by simp only [ForInStep.value]; omega, ?_⟩
            intro i i0 i1
            simp only [ForInStep.value] at i1 ⊢
            rw [idx_setIdx _ _ _ _ n0 i0 (by have := hs.1; omega)]
            split_ifs with e
            · norm_num
            · exact h3 i i0 (by omega)
      split at h
      · cases h
      rename_i u hu
      have dup : ∀ l ∈ (Rs.rangeI 0 4).toList, ∀ r ∈ (Rs.rangeI 0 4).toList, l ≠ r → Rs.idx v.1 l ≠ Rs.idx v.1 r := by
        intro l hl r hr ne e
        have outer := forIn_passes (Rs.rangeI 0 4).toList _ u (by rw [Array.forIn_toList]; exact hu) (by
          intro x t ht
          split at ht
          · cases ht
          · cases ht; rfl) l hl
        obtain ⟨t, ht⟩ := outer
        split at ht
        · cases ht
        rename_i w hw
        obtain ⟨t', ht'⟩ := forIn_passes (Rs.rangeI 0 4).toList _ w (by rw [Array.forIn_toList]; exact hw) (by
          intro x t ht
          split_ifs at ht
          cases ht; rfl) r hr
        rw [if_pos ⟨ne, e⟩] at ht'
        simp [throw, throwThe, MonadExceptOf.throw] at ht'
      split_ifs at h with legal
      all_goals try (simp [throw, throwThe, MonadExceptOf.throw] at h; done)
      all_goals
        simp only [Except.ok.injEq, Option.some.injEq] at h
        have lg : (v.2.2 = 2 ∧ Rs.idx v.1 0 < 2 ∧ Rs.idx v.1 1 < 2) ∨
            (v.2.2 = 3 ∧ ((Rs.slice v.1 0 3).all fun index => decide (index < 3)) = true) ∨ v.2.2 = 4 := by
          split at legal
          · exact .inr (.inr (by assumption))
          · exact .inr (.inl ⟨by assumption, legal⟩)
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at legal
            exact .inl ⟨by assumption, legal⟩
          · cases legal
        refine ⟨_, h.symm, wellFormed_of_checks _ _ _ _ he.1 dup lg
          (fun c4 i i0 i4 => he.2.2.2 i i0 (by omega)) ?_⟩
        intro hp
        simp only [Bool.and_eq_true, decide_eq_true_eq, num_eq, o] at hp
        exact ⟨hp.1.1.1.1, hp.1.1.1.2, hp.1.1.2, hp.1.2, hp.2⟩

/-- `+order` and `+axis` together, or neither, are refused. -/
theorem build_order_xor_axis (p : Gen.engine.Params) (f : Gen.engine.Frame ℝ)
    (h : Gen.engine.Params.flag (α := ℝ) p "order" = Gen.engine.Params.flag (α := ℝ) p "axis") :
    ∃ e, build "axisswap" p f = .error e := by
  unfold build
  simp [h, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- `+axis` takes exactly three letters. -/
theorem build_axis_length (p : Gen.engine.Params) (f : Gen.engine.Frame ℝ)
    (ho : Gen.engine.Params.flag (α := ℝ) p "order" = false) (ha : Gen.engine.Params.flag (α := ℝ) p "axis" = true)
    (h : (Rs.chars ((Gen.engine.Params.text (α := ℝ) p "axis").getD "")).size ≠ 3) :
    ∃ e, build "axisswap" p f = .error e := by
  unfold build
  have h' : Int.ofNat (Rs.chars ((Gen.engine.Params.text (α := ℝ) p "axis").getD "")).size ≠ 3 := by
    simp only [Int.ofNat_eq_natCast, ne_eq]; omega
  simp only [ne_eq, not_true, if_false, ho, ha, Bool.false_eq_true, h', not_false_eq_true, if_true, throw, throwThe,
    MonadExceptOf.throw, bind, Except.bind, pure, Except.pure]
  exact ⟨_, rfl⟩

end ProjModel.Gen.projections.axisswap
