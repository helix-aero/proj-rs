import ProjProofs.Reals
import ProjModel.Gen.dms

/-! # `dmstor`: degrees, minutes, seconds and the hemisphere letter -/

namespace ProjModel.TextE2D

open ProjModel

/-- A byte `dmstor` copies into its work buffer. -/
def Kept (c : Int) : Prop := (Rs.isGraphic c || decide (c = 194) || decide (c = 176)) = true

theorem getO_nat (L : List Int) (k : ℕ) : Rs.getO L.toArray (k : Int) = L[k]? := by simp [Rs.getO]

private theorem copy_loop (L : List Int) (hk : ∀ c ∈ L, Kept c) (hlen : L.length ≤ 63)
    (f : ℕ → Array Int × Int → Id (ForInStep (Array Int × Int)))
    (hf : ∀ k (s : Array Int × Int), f k s =
      if ¬(Int.ofNat s.1.size < Gen.dms.MAX_WORK (α := ℝ) - 1 ∧
          (Option.map (fun c => Rs.isGraphic c || decide (c = 194) || decide (c = 176))
            (Rs.getO L.toArray s.2)).getD false = true)
      then pure (.done (s.1, s.2)) else pure (.yield (s.1.push (Rs.idx L.toArray s.2), s.2 + 1)))
    (suf pre : List Int) (e : L = pre ++ suf) (l : List ℕ) (hl : suf.length < l.length) :
    (forIn l (pre.toArray, (pre.length : Int)) f : Id _) = pure (L.toArray, (L.length : Int)) := by
  induction suf generalizing pre l with
  | nil =>
    cases l with
    | nil => simp at hl
    | cons a r =>
      rw [List.append_nil] at e
      subst e
      rw [List.forIn_cons, hf, if_pos]
      · rfl
      · simp only [getO_nat, List.getElem?_eq_none (le_refl _)]; simp
  | cons c suf ih =>
    cases l with
    | nil => simp at hl
    | cons a r =>
      have hg : L[pre.length]? = some c := by rw [e]; simp
      have hpre : pre.length < 63 := by
        have := congrArg List.length e
        simp at this; omega
      rw [List.forIn_cons, hf, if_neg]
      · simp only [pure_bind]
        have hi : Rs.idx L.toArray (pre.length : Int) = c := by simp [Rs.idx, hg]
        have := ih (pre ++ [c]) (by simp [e]) r (by simpa using hl)
        rw [hi]
        simpa using this
      · rw [not_not]
        refine ⟨?_, ?_⟩
        · simp [Gen.dms.MAX_WORK]; omega
        · rw [getO_nat, hg]; exact hk c (by rw [e]; simp)

/-- The first byte of a number group. -/
def Starts (l : List Int) : Prop := ∃ c t, l = c :: t ∧ (Rs.isDigit c || decide (c = 46)) = true

/-- `DdM'S"H`: the angle is the degrees, minutes and seconds weighted by `VM`, negated for `S` and `W`, and
every byte is read. The three hypotheses on `strtod_before_d` say what number each group reads as. -/
theorem dmstor_dms (ds ms ss : List Int) (h : Int) (neg : Bool) (d m s : ℝ)
    (hh : h ∈ (if neg then [83, 115, 87, 119] else [78, 110, 69, 101] : List Int))
    (h1 : Starts ds) (h2 : Starts ms) (h3 : Starts ss)
    (hk : ∀ c ∈ ds ++ 100 :: (ms ++ 39 :: (ss ++ [34, h])), Kept c)
    (hlen : (ds ++ 100 :: (ms ++ 39 :: (ss ++ [34, h]))).length ≤ 63)
    (hD : Gen.dms.strtod_before_d (α := ℝ) (ds ++ 100 :: (ms ++ 39 :: (ss ++ [34, h]))).toArray = (d, (ds.length : Int)))
    (hM : Gen.dms.strtod_before_d (α := ℝ) (ms ++ 39 :: (ss ++ [34, h])).toArray = (m, (ms.length : Int)))
    (hS : Gen.dms.strtod_before_d (α := ℝ) (ss ++ [34, h]).toArray = (s, (ss.length : Int))) :
    Gen.dms.dmstor_with_end (α := ℝ) (ds ++ 100 :: (ms ++ 39 :: (ss ++ [34, h]))).toArray
      = ((if neg then -1 else 1) * (d * Rs.idx Gen.dms.VM 0 + m * Rs.idx Gen.dms.VM 1 + s * Rs.idx Gen.dms.VM 2),
          (((ds ++ 100 :: (ms ++ 39 :: (ss ++ [34, h]))).length : ℕ) : Int)) := by
  obtain ⟨c0, t0, e0, d0⟩ := h1
  obtain ⟨c1, t1, e1, d1⟩ := h2
  obtain ⟨c2, t2, e2, d2⟩ := h3
  generalize hL : ds ++ 100 :: (ms ++ 39 :: (ss ++ [34, h])) = L at hk hlen hD ⊢
  have dig : ∀ c : Int, (Rs.isDigit c || decide (c = 46)) = true → c = 46 ∨ (48 ≤ c ∧ c ≤ 57) := by
    intro c hc
    simp only [Rs.isDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    omega
  have hc0 := dig c0 d0
  have g0 : L[0]? = some c0 := by rw [← hL, e0]; rfl
  have r0 : L.length < 1000000 := by omega
  have g0' : Rs.getO L.toArray 0 = some c0 := by
    have := getO_nat L 0
    rw [Nat.cast_zero] at this
    rw [this, g0]
  unfold Gen.dms.dmstor_with_end
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  have hfuel : 5 ≤ (Rs.loopFuel - 0 + 1 - 1) / 1 := by unfold Rs.loopFuel; omega
  have hfuel2 : L.length < (Rs.loopFuel - 0 + 1 - 1) / 1 := by unfold Rs.loopFuel; omega
  generalize (Rs.loopFuel - 0 + 1 - 1) / 1 = N at hfuel hfuel2 ⊢
  have hws : (forIn (List.range' 0 N) (0 : Int) (fun _ i =>
      if ¬(Option.map (fun x__ => Rs.isAsciiWs x__) (Rs.getO L.toArray i)).getD false = true then
        pure (ForInStep.done i) else pure (ForInStep.yield (i + 1))) : Id Int) = pure 0 := by
    have hw : Rs.isAsciiWs c0 = false := by
      unfold Rs.isAsciiWs
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; omega
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    rw [List.range'_succ, List.forIn_cons, if_pos (by rw [g0']; simp [hw])]
    rfl
  rw [hws]
  simp only [pure_bind]
  have hcopy := copy_loop L hk hlen (fun _ s =>
      if ¬(Int.ofNat s.1.size < Gen.dms.MAX_WORK (α := ℝ) - 1 ∧
          (Option.map (fun c => Rs.isGraphic c || decide (c = 194) || decide (c = 176))
            (Rs.getO L.toArray s.2)).getD false = true)
      then pure (.done (s.1, s.2)) else pure (.yield (s.1.push (Rs.idx L.toArray s.2), s.2 + 1)))
    (fun _ _ => rfl) L [] rfl (List.range' 0 N) (by simpa using hfuel2)
  rw [show (([] : List Int).toArray) = #[] from rfl] at hcopy
  simp only [List.length_nil, Nat.cast_zero] at hcopy
  rw [hcopy]
  simp only [pure_bind, g0']
  rw [if_neg (by omega)]
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 4 := ⟨N - 4, by omega⟩
  simp only [List.range'_succ, List.forIn_cons]
  have sl : ∀ (pre suf : List Int), L = pre ++ suf →
      Rs.slice L.toArray (pre.length : Int) (Int.ofNat L.toArray.size) = suf.toArray := by
    intro pre suf e
    apply Array.toList_inj.mp
    simp [Rs.slice, e, List.extract_eq_take_drop]
    omega
  have s0 : Rs.slice L.toArray 0 (Int.ofNat L.toArray.size) = L.toArray := by simpa using sl [] L rfl
  have p1 : Rs.getO L.toArray (ds.length : Int) = some 100 := by
    rw [getO_nat, ← hL]; simp
  have c1d := dig c1 d1
  have c2d := dig c2 d2
  have q0 : ((c0 = 68) = False) ∧ True := ⟨by simp; omega, trivial⟩
  have at1 : ds ++ 100 :: (ms ++ 39 :: (ss ++ [34, h])) = (ds ++ [100]) ++ (ms ++ 39 :: (ss ++ [34, h])) := by simp
  have at2 : ds ++ 100 :: (ms ++ 39 :: (ss ++ [34, h])) = (ds ++ [100] ++ ms ++ [39]) ++ (ss ++ [34, h]) := by simp
  have at3 : ds ++ 100 :: (ms ++ 39 :: (ss ++ [34, h])) = (ds ++ [100] ++ ms ++ [39] ++ ss ++ [34]) ++ [h] := by simp
  have l1 : (0 : Int) + (ds.length : Int) + 1 = ((ds ++ [100]).length : Int) := by simp
  have l2 : ((ds ++ [100]).length : Int) + (ms.length : Int) + 1 = ((ds ++ [100] ++ ms ++ [39]).length : Int) := by
    simp only [List.length_append, List.length_cons, List.length_nil]; push_cast; ring
  have l3 : ((ds ++ [100] ++ ms ++ [39]).length : Int) + (ss.length : Int) + 1
      = ((ds ++ [100] ++ ms ++ [39] ++ ss ++ [34]).length : Int) := by
    simp only [List.length_append, List.length_cons, List.length_nil]; push_cast; ring
  have gAt : ∀ (pre suf : List Int), L = pre ++ suf → Rs.getO L.toArray (pre.length : Int) = suf.head? := by
    intro pre suf e
    rw [getO_nat, e, List.getElem?_append_right (le_refl _), Nat.sub_self, List.head?_eq_getElem?]
  have g1 : Rs.getO L.toArray ((ds ++ [100]).length : Int) = some c1 := by
    rw [gAt _ _ (hL.symm.trans at1), e1]; rfl
  have g2 : Rs.getO L.toArray ((ds ++ [100] ++ ms ++ [39]).length : Int) = some c2 := by
    rw [gAt _ _ (hL.symm.trans at2), e2]; rfl
  have g3 : Rs.getO L.toArray ((ds ++ [100] ++ ms ++ [39] ++ ss ++ [34]).length : Int) = some h := by
    rw [gAt _ _ (hL.symm.trans at3)]; rfl
  have p2 : Rs.getO L.toArray (((ds ++ [100]).length : Int) + (ms.length : Int)) = some 39 := by
    have := gAt (ds ++ [100] ++ ms) (39 :: (ss ++ [34, h])) (by rw [← hL]; simp)
    rw [List.length_append, Nat.cast_add] at this
    rw [this]; rfl
  have p3 : Rs.getO L.toArray (((ds ++ [100] ++ ms ++ [39]).length : Int) + (ss.length : Int)) = some 34 := by
    have := gAt (ds ++ [100] ++ ms ++ [39] ++ ss) (34 :: [h]) (by rw [← hL]; simp)
    rw [List.length_append, Nat.cast_add] at this
    rw [this]; rfl
  have sM := sl _ _ (hL.symm.trans at1)
  have sS := sl _ _ (hL.symm.trans at2)
  have isD : ∀ c : Int, (Rs.isDigit c || decide (c = 46)) = true →
      (Option.map (fun c => Rs.isDigit c || decide (c = 46)) (some c)).getD false = true := fun c hc => hc
  -- degrees
  rw [if_neg (show ¬¬(0 : Int) < 3 by omega), if_neg (not_not.mpr (by rw [g0']; exact isD _ d0))]
  rw [s0, hD]
  simp only [zero_add (ds.length : Int), p1]
  rw [if_neg (show ¬(0 : Int) < 0 by omega)]
  simp only [pure_bind]
  rw [show (ds.length : Int) + 1 = ((ds ++ [100]).length : Int) by simp]
  -- minutes
  rw [if_neg (show ¬¬(0 : Int) + 1 < 3 by omega), if_neg (not_not.mpr (by rw [g1]; exact isD _ d1))]
  rw [sM, hM]
  simp only [p2]
  rw [if_neg (show ¬(1 : Int) < 0 + 1 by omega)]
  simp only [pure_bind]
  rw [l2]
  -- seconds
  rw [if_neg (show ¬¬(1 : Int) + 1 < 3 by omega), if_neg (not_not.mpr (by rw [g2]; exact isD _ d2))]
  rw [sS, hS]
  simp only [p3]
  rw [if_neg (show ¬(2 : Int) < 1 + 1 by omega)]
  simp only [pure_bind]
  rw [l3]
  rw [if_pos (show ¬(2 : Int) + 1 < 3 by omega)]
  simp only [pure_bind]
  have hlast : (L.length : Int) = ((ds ++ [100] ++ ms ++ [39] ++ ss ++ [34]).length : Int) + 1 := by
    rw [← hL]; simp only [List.length_append, List.length_cons, List.length_nil]; push_cast; ring
  have z : (0.0 : ℝ) = 0 := by norm_num
  rw [g3, hlast]
  cases neg <;> simp only [Bool.false_eq_true, if_false, if_true, List.mem_cons, List.not_mem_nil, or_false] at hh ⊢ <;>
    rcases hh with rfl | rfl | rfl | rfl
  all_goals
    simp only [Option.bind_some, Gen.dms.SYMBOLS]
    simp [List.findIdx?_toArray, List.findIdx?_cons, z]
    try ring

/-- The weights are exactly one degree, one sixtieth and one 3600th of it: `DdM'S"H` is `±(d + m/60 + s/3600)`
degrees, in radians of `DEG_TO_RAD`. -/
theorem vm_sum (d m s : ℝ) :
    d * Rs.idx Gen.dms.VM 0 + m * Rs.idx Gen.dms.VM 1 + s * Rs.idx Gen.dms.VM 2
      = (Gen.dms.DEG_TO_RAD : ℝ) * (d + m / 60 + s / 3600) := by
  have e0 : (Rs.idx Gen.dms.VM 0 : ℝ) = 0.017453292519943296 := rfl
  have e1 : (Rs.idx Gen.dms.VM 1 : ℝ) = 0.0002908882086657216 := rfl
  have e2 : (Rs.idx Gen.dms.VM 2 : ℝ) = 0.00000484813681109536 := rfl
  have e : (Gen.dms.DEG_TO_RAD : ℝ) = 0.017453292519943296 := rfl
  rw [e0, e1, e2, e]
  norm_num
  ring


/-- Minutes before degrees, `M'Dd`, is refused: the answer is `HUGE_VAL`, at the second number's end. -/
theorem dmstor_out_of_order (ms ds rest : List Int) (m d : ℝ) (h1 : Starts ms) (h2 : Starts ds)
    (hk : ∀ c ∈ ms ++ 39 :: (ds ++ 100 :: rest), Kept c) (hlen : (ms ++ 39 :: (ds ++ 100 :: rest)).length ≤ 63)
    (hM : Gen.dms.strtod_before_d (α := ℝ) (ms ++ 39 :: (ds ++ 100 :: rest)).toArray = (m, (ms.length : Int)))
    (hD : Gen.dms.strtod_before_d (α := ℝ) (ds ++ 100 :: rest).toArray = (d, (ds.length : Int))) :
    Gen.dms.dmstor_with_end (α := ℝ) (ms ++ 39 :: (ds ++ 100 :: rest)).toArray
      = (Num.infinity, (((ms ++ [39] ++ ds).length : ℕ) : Int)) := by
  obtain ⟨c0, t0, e0, d0⟩ := h1
  obtain ⟨c1, t1, e1, d1⟩ := h2
  generalize hL : ms ++ 39 :: (ds ++ 100 :: rest) = L at hk hlen hM ⊢
  have dig : ∀ c : Int, (Rs.isDigit c || decide (c = 46)) = true → c = 46 ∨ (48 ≤ c ∧ c ≤ 57) := by
    intro c hc
    simp only [Rs.isDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    omega
  have hc0 := dig c0 d0
  have gAt : ∀ (pre suf : List Int), L = pre ++ suf → Rs.getO L.toArray (pre.length : Int) = suf.head? := by
    intro pre suf e
    rw [getO_nat, e, List.getElem?_append_right (le_refl _), Nat.sub_self, List.head?_eq_getElem?]
  have g0' : Rs.getO L.toArray 0 = some c0 := by
    have := gAt [] L rfl
    rw [List.length_nil, Nat.cast_zero] at this
    rw [this, ← hL, e0]; rfl
  unfold Gen.dms.dmstor_with_end
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  have hfuel : 5 ≤ (Rs.loopFuel - 0 + 1 - 1) / 1 := by unfold Rs.loopFuel; omega
  have hfuel2 : L.length < (Rs.loopFuel - 0 + 1 - 1) / 1 := by unfold Rs.loopFuel; omega
  generalize (Rs.loopFuel - 0 + 1 - 1) / 1 = N at hfuel hfuel2 ⊢
  have hws : (forIn (List.range' 0 N) (0 : Int) (fun _ i =>
      if ¬(Option.map (fun x__ => Rs.isAsciiWs x__) (Rs.getO L.toArray i)).getD false = true then
        pure (ForInStep.done i) else pure (ForInStep.yield (i + 1))) : Id Int) = pure 0 := by
    have hw : Rs.isAsciiWs c0 = false := by
      unfold Rs.isAsciiWs
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; omega
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    rw [List.range'_succ, List.forIn_cons, if_pos (by rw [g0']; simp [hw])]
    rfl
  rw [hws]
  simp only [pure_bind]
  have hcopy := copy_loop L hk hlen (fun _ s =>
      if ¬(Int.ofNat s.1.size < Gen.dms.MAX_WORK (α := ℝ) - 1 ∧
          (Option.map (fun c => Rs.isGraphic c || decide (c = 194) || decide (c = 176))
            (Rs.getO L.toArray s.2)).getD false = true)
      then pure (.done (s.1, s.2)) else pure (.yield (s.1.push (Rs.idx L.toArray s.2), s.2 + 1)))
    (fun _ _ => rfl) L [] rfl (List.range' 0 N) (by simpa using hfuel2)
  rw [show (([] : List Int).toArray) = #[] from rfl] at hcopy
  simp only [List.length_nil, Nat.cast_zero] at hcopy
  rw [hcopy]
  simp only [pure_bind, g0']
  rw [if_neg (by omega)]
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 4 := ⟨N - 4, by omega⟩
  simp only [List.range'_succ, List.forIn_cons]
  have at1 : ms ++ 39 :: (ds ++ 100 :: rest) = (ms ++ [39]) ++ (ds ++ 100 :: rest) := by simp
  have s0 : Rs.slice L.toArray 0 (Int.ofNat L.toArray.size) = L.toArray := by
    apply Array.toList_inj.mp
    simp [Rs.slice, List.extract_eq_take_drop]
  have s1 : Rs.slice L.toArray ((ms ++ [39]).length : Int) (Int.ofNat L.toArray.size) = (ds ++ 100 :: rest).toArray := by
    apply Array.toList_inj.mp
    simp [Rs.slice, ← hL, List.extract_eq_take_drop]
    omega
  have p1 : Rs.getO L.toArray (ms.length : Int) = some 39 := by
    rw [gAt _ _ hL.symm]; rfl
  have g1 : Rs.getO L.toArray ((ms ++ [39]).length : Int) = some c1 := by
    rw [gAt _ _ (hL.symm.trans at1), e1]; rfl
  have p2 : Rs.getO L.toArray (((ms ++ [39]).length : Int) + (ds.length : Int)) = some 100 := by
    have := gAt (ms ++ [39] ++ ds) (100 :: rest) (by rw [← hL]; simp)
    rw [List.length_append, Nat.cast_add] at this
    rw [this]; rfl
  have isD : ∀ c : Int, (Rs.isDigit c || decide (c = 46)) = true →
      (Option.map (fun c => Rs.isDigit c || decide (c = 46)) (some c)).getD false = true := fun c hc => hc
  rw [if_neg (show ¬¬(0 : Int) < 3 by omega), if_neg (not_not.mpr (by rw [g0']; exact isD _ d0))]
  rw [s0, hM]
  simp only [zero_add (ms.length : Int), p1]
  rw [if_neg (show ¬(1 : Int) < 0 by omega)]
  simp only [pure_bind]
  rw [show (ms.length : Int) + 1 = ((ms ++ [39]).length : Int) by simp]
  rw [if_neg (show ¬¬(1 : Int) + 1 < 3 by omega), if_neg (not_not.mpr (by rw [g1]; exact isD _ d1))]
  rw [s1, hD]
  simp only [p2]
  rw [if_pos (show (0 : Int) < 1 + 1 by omega)]
  simp only [pure_bind]
  simp [List.length_append]
  omega

end ProjModel.TextE2D
