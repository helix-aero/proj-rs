import ProjProofs.Core.PipelineRewrite
import ProjProofs.Core.PipelineSound

/-! # `iso19111::pipeline`: the rewrites around a vertical grid -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.pipeline.rules

open LotC

variable {u e : String → ℝ} {act : Step → Pt → Pt}

/-- What the grids do: a horizontal one moves `x, y` and looks at nothing else, a vertical one moves `z` alone; `+omit_fwd` skips
the step of a chain that runs forward and `+omit_inv` does not; `push` and `pop` of `v_1` and `v_2`. -/
structure Grids (act : Step → Pt → Pt) : Prop where
  h : ∀ i g, ∃ f : ℝ → ℝ → ℝ × ℝ, ∀ q : Pt, act ⟨"hgridshift", i, #[g]⟩ q = (((f q.1.1 q.1.2.1).1, (f q.1.1 q.1.2.1).2, q.1.2.2), q.2)
  v : ∀ i ps, ∃ f : ℝ → ℝ → ℝ → ℝ, ∀ q : Pt, act ⟨"vgridshift", i, ps⟩ q = ((q.1.1, q.1.2.1, f q.1.1 q.1.2.1 q.1.2.2), q.2)
  keep : ∀ i g, act ⟨"hgridshift", i, #[g, ⟨"omit_inv", ""⟩]⟩ = act ⟨"hgridshift", i, #[g]⟩
  skip : ∀ i g q, act ⟨"hgridshift", i, #[g, ⟨"omit_fwd", ""⟩]⟩ q = q
  push : ∀ v w q, act ⟨"push", false, #[⟨"v_1", v⟩, ⟨"v_2", w⟩]⟩ q = pushOne "v_2" (pushOne "v_1" q)
  pop : ∀ v w q, act ⟨"pop", false, #[⟨"v_1", v⟩, ⟨"v_2", w⟩]⟩ q = popOne "v_2" (popOne "v_1" q)

theorem push_two (q : Pt) : pushOne "v_2" (pushOne "v_1" q) =
    (q.1, q.2.1, Function.update (Function.update q.2.2 "v_1" (q.1.1 :: q.2.2 "v_1")) "v_2" (q.1.2.1 :: q.2.2 "v_2")) := by
  simp [pushOne, getAxis]

theorem pop_two (q : Pt) (x y z : ℝ) : popOne "v_2" (popOne "v_1"
    ((x, y, z), q.2.1, Function.update (Function.update q.2.2 "v_1" (q.1.1 :: q.2.2 "v_1")) "v_2" (q.1.2.1 :: q.2.2 "v_2"))) =
    ((q.1.1, q.1.2.1, z), q.2) := by
  simp [popOne, putAxis, Function.update_comm]

theorem slice_lo (pre l : List Step) : Rs.slice (pre ++ l).toArray 0 (pre.length : ℤ) = pre.toArray := by
  apply Array.toList_inj.mp; simp [Rs.slice]
theorem slice_hi (pre l : List Step) (n : ℕ) : Rs.slice (pre ++ l).toArray ((pre.length : ℤ) + n) (Int.ofNat (pre ++ l).toArray.size) = (l.drop n).toArray := by
  have e1 : ((pre.length : ℤ) + n).toNat = pre.length + n := rfl
  apply Array.toList_inj.mp
  have e2 : ((pre.length : ℤ) + (l.length : ℤ)).toNat = pre.length + l.length := rfl
  simp [Rs.slice, e1, List.extract_eq_take_drop, List.drop_append]
  rw [e2, List.drop_eq_nil_of_le (by omega), List.nil_append, List.take_of_length_le (by simp; omega)]
theorem slice_to (pre l : List Step) (n : ℕ) : Rs.slice (pre ++ l).toArray 0 ((pre.length : ℤ) + n) = (pre ++ l.take n).toArray := by
  have e1 : ((pre.length : ℤ) + n).toNat = pre.length + n := rfl
  apply Array.toList_inj.mp
  simp [Rs.slice, e1, List.take_append]
theorem get_at (pre l : List Step) (n : ℕ) : Rs.getO (pre ++ l).toArray ((pre.length : ℤ) + n) = l[n]? := by
  have e1 : ((pre.length : ℤ) + n).toNat = pre.length + n := rfl
  simp [Rs.getO, e1, List.getElem?_append_right]

/-- What the termination counts: a horizontal grid that the first rule may still take is worth four steps. -/
def weight (l : List Step) : ℕ := (l.map fun s => if s.name = "hgridshift" ∧ s.params.size = 1 then 4 else 1).sum

/-- No `axis=swu` first, and no `+inv` on the steps that the first passes write without it. -/
def Clean (l : List Step) : Prop :=
  ∀ s ∈ l, Rs.getO s.params 0 ≠ some ⟨"axis", "swu"⟩ ∧ (s.name = "push" ∨ s.name = "pop" ∨ s.name = "unitconvert" → s.inverted = false)

/-- A rewrite does nothing, or keeps the point, stays clean and has less left to do. -/
def Rewritten (act : Step → Pt → Pt) (l : List Step) (r : Bool × Array Step) : Prop :=
  r = (false, l.toArray) ∨ ∃ l', r = (true, l'.toArray) ∧ (∀ q, l'.foldl (fun p s => act s p) q = l.foldl (fun p s => act s p) q) ∧
    weight l' < weight l ∧ Clean l'

theorem rewritten_mid (pre l l' post : List Step) (hc : Clean (pre ++ (l ++ post))) (hf : ∀ q, l'.foldl (fun p s => act s p) q = l.foldl (fun p s => act s p) q)
    (hw : weight l' < weight l) (hl : Clean l') : Rewritten act (pre ++ (l ++ post)) (true, (pre ++ (l' ++ post)).toArray) := by
  refine Or.inr ⟨_, rfl, fun q => by simp only [List.foldl_append, hf], ?_, ?_⟩
  · simp only [weight, List.map_append, List.sum_append] at hw ⊢; omega
  · intro s hs
    simp only [List.mem_append] at hs
    rcases hs with h | h | h
    · exact hc s (by simp [h])
    · exact hl s h
    · exact hc s (by simp [h])

/-- A vertical grid between a horizontal one and its inverse: the `push` and `pop` that take the place of the second horizontal
step give the same point. -/
theorem grid_push_pop_sound (M : Meaning u e act) (G : Grids act) (pre post : List Step) (a b : Step) (hp : pre.length < 2 ^ 64)
    (hcl : Clean (pre ++ a :: b :: post)) :
    Rewritten act (pre ++ a :: b :: post) (rewrite_grid_push_pop (α := ℝ) (pre ++ a :: b :: post).toArray ((pre.length : ℤ) + 1)) := by
  unfold rewrite_grid_push_pop
  have hc : Rs.checkedI 0 (2 ^ 64 - 1) ((pre.length : ℤ) + 1 - 1) = some (pre.length : ℤ) := by
    unfold Rs.checkedI; rw [add_sub_cancel_right, ite_eq_left (by omega)]
  have hg : Rs.getO (pre ++ a :: b :: post).toArray ((pre.length : ℤ) + 1 + 1) = post[0]? := by
    have := get_at pre (a :: b :: post) 2
    simpa [add_assoc] using this
  cases post with
  | nil => simp only [hc, hg, List.getElem?_nil]; exact Or.inl rfl
  | cons c post =>
    simp only [List.getElem?_cons_zero] at hg
    simp only [hc, hg, at0, at1]
    simp only [id_run, id_pure]
    split_ifs with g
    · exact Or.inl rfl
    push Not at g
    obtain ⟨⟨⟨⟨⟨⟨na, sa⟩, nb⟩, nc⟩, hi⟩, sc⟩, he⟩ := g
    obtain ⟨g, ha⟩ := one _ sa
    obtain ⟨g', hc'⟩ := one _ sc
    rw [ha, hc'] at he
    simp only [idx0] at he
    rw [he] at hc'
    clear he
    have s2 : Rs.setIdx (pre ++ { a with params := a.params.push (flag (α := ℝ) "omit_inv") } :: b :: c :: post).toArray ((pre.length : ℤ) + 1 + 1)
        { c with params := c.params.push (flag (α := ℝ) "omit_fwd") } =
        (pre ++ { a with params := a.params.push (flag (α := ℝ) "omit_inv") } :: b :: { c with params := c.params.push (flag (α := ℝ) "omit_fwd") } :: post).toArray := by
      have e1 : ((pre.length : ℤ) + 1 + 1).toNat = pre.length + 2 := rfl
      unfold Rs.setIdx; apply Array.toList_inj.mp; simp [e1, List.set_append]
    simp only [set0, at2]
    rw [s2]
    generalize ea : ({ a with params := a.params.push (flag (α := ℝ) "omit_inv") } : Step) = a'
    generalize ec : ({ c with params := c.params.push (flag (α := ℝ) "omit_fwd") } : Step) = c'
    have t1 := slice_to pre (a' :: b :: c' :: post) 3
    have t2 := slice_hi pre (a' :: b :: c' :: post) 3
    have p3 : (pre.length : ℤ) + 1 + 1 + 1 = (pre.length : ℤ) + (3 : ℕ) := by push_cast; ring
    rw [p3, t1, t2]
    have k : (pre ++ List.take 3 (a' :: b :: c' :: post)).toArray ++ #[pattern_step (α := ℝ) "pop" #["v_1", "v_2"]] ++ (List.drop 3 (a' :: b :: c' :: post)).toArray =
        (pre ++ a' :: b :: c' :: pattern_step (α := ℝ) "pop" #["v_1", "v_2"] :: post).toArray := by simp
    rw [k, slice_lo]
    have t3 := slice_hi pre (a' :: b :: c' :: pattern_step (α := ℝ) "pop" #["v_1", "v_2"] :: post) 0
    simp only [Nat.cast_zero, add_zero, List.drop_zero] at t3
    rw [t3]
    have k2 : pre.toArray ++ #[pattern_step (α := ℝ) "push" #["v_1", "v_2"]] ++ (a' :: b :: c' :: pattern_step (α := ℝ) "pop" #["v_1", "v_2"] :: post).toArray =
        (pre ++ ([pattern_step (α := ℝ) "push" #["v_1", "v_2"], a', b, c', pattern_step (α := ℝ) "pop" #["v_1", "v_2"]] ++ post)).toArray := by simp
    rw [k2]
    have ca := hcl a (by simp)
    have cb := hcl b (by simp)
    refine rewritten_mid pre [a, b, c] _ post hcl (fun q => ?_) ?_ ?_
    rotate_left
    · simp only [weight, ← ea, ← ec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, na, nb, nc, Array.size_push]
      simp [pattern_step, ha, hc']
    · intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl
      · simp [pattern_step, flag, Rs.getO]
      · rw [← ea]; simp [na, ha, Rs.getO] at ca ⊢; exact ca
      · exact cb
      · rw [← ec]; simp [nc, na, ha, hc', Rs.getO] at ca ⊢; exact ca
      · simp [pattern_step, flag, Rs.getO]
    obtain ⟨an, ai, ap⟩ := a
    obtain ⟨bn, bi, bp⟩ := b
    obtain ⟨cn, ci, cp⟩ := c
    simp only at na nb nc ha hc' hi ea ec
    subst na nb nc ha hc'
    have ea : a' = ⟨"hgridshift", ai, #[g, ⟨"omit_inv", ""⟩]⟩ := ea.symm
    have ec : c' = ⟨"hgridshift", ci, #[g, ⟨"omit_fwd", ""⟩]⟩ := ec.symm
    have epu : pattern_step (α := ℝ) "push" #["v_1", "v_2"] = ⟨"push", false, #[⟨"v_1", ""⟩, ⟨"v_2", ""⟩]⟩ := by simp [pattern_step, flag]
    have epo : pattern_step (α := ℝ) "pop" #["v_1", "v_2"] = ⟨"pop", false, #[⟨"v_1", ""⟩, ⟨"v_2", ""⟩]⟩ := by simp [pattern_step, flag]
    rw [ea, ec, epu, epo]
    simp only [List.foldl_cons, List.foldl_nil, G.push, G.pop, G.keep, G.skip, push_two]
    obtain ⟨f, hf⟩ := G.h ai g
    obtain ⟨f', hf'⟩ := G.h ci g
    obtain ⟨w, hw⟩ := G.v bi bp
    have un := M.undo ⟨"hgridshift", ai, #[g]⟩ ⟨"hgridshift", ci, #[g]⟩ rfl rfl hi (by simp) (by simp) (by simp) q
    simp only [hf, hf', hw] at un ⊢
    rw [pop_two]
    have u1 := congrArg (fun q : Pt => q.1.1) un
    have u2 := congrArg (fun q : Pt => q.1.2.1) un
    simp only at u1 u2
    rw [u1, u2]

theorem opt {f : Step → Bool} {o : Option Step} (h : (Option.map f o).getD false = true) : ∃ s, o = some s ∧ f s = true := by
  cases o with
  | none => simp at h
  | some s => exact ⟨s, rfl, by simpa using h⟩

theorem unit_step (s : Step) (x y : String) (h : ((((decide (s.name = "unitconvert") && !s.inverted) && decide (Int.ofNat s.params.size = 2)) &&
    Param.is (α := ℝ) (Rs.idx s.params 0) "xy_in" x) && Param.is (α := ℝ) (Rs.idx s.params 1) "xy_out" y) = true) :
    s = ⟨"unitconvert", false, #[⟨"xy_in", x⟩, ⟨"xy_out", y⟩]⟩ := by
  obtain ⟨n, i, ps⟩ := s
  simp only [Param.is, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨rfl, rfl⟩, h3⟩, h4, h5⟩, h6, h7⟩ := h
  obtain ⟨⟨k, v⟩, ⟨k', v'⟩, rfl⟩ := two ps h3
  simp only [idx0, idx1] at h4 h5 h6 h7
  subst h4 h5 h6 h7; rfl

theorem swap_step (s : Step) (h : ((decide (s.name = "axisswap") && decide (Int.ofNat s.params.size = 1)) &&
    Param.is (α := ℝ) (Rs.idx s.params 0) "order" "2,1") = true) : s.name = "axisswap" ∧ s.params = #[⟨"order", "2,1"⟩] := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, order_shape s _ h.1.2 h.2⟩

theorem stack_step (s : Step) (n : String) (hi : s.name = n → s.inverted = false) (h : (((decide (s.name = n) && decide (Int.ofNat s.params.size = 2)) &&
    Param.keyed (α := ℝ) (Rs.idx s.params 0) "v_1") && Param.keyed (α := ℝ) (Rs.idx s.params 1) "v_2") = true) :
    ∃ v w, s = ⟨n, false, #[⟨"v_1", v⟩, ⟨"v_2", w⟩]⟩ := by
  obtain ⟨m, i, ps⟩ := s
  simp only [Param.keyed, Bool.and_eq_true, decide_eq_true_eq] at h hi
  obtain ⟨⟨⟨rfl, h3⟩, h4⟩, h5⟩ := h
  obtain ⟨⟨k, v⟩, ⟨k', v'⟩, rfl⟩ := two ps h3
  simp only [idx0, idx1] at h4 h5
  have := hi rfl
  subst h4 h5 this
  exact ⟨v, v', rfl⟩

set_option maxHeartbeats 4000000 in
/-- The two moves of a `push +v_1 +v_2` around the axis and unit steps of a vertical grid keep the point and the stacks. -/
theorem push_axes_units_sound (hu : ∀ n, u n ≠ 0) (M : Meaning u e act) (G : Grids act) (pre l : List Step) (hl : l ≠ []) (hp : pre.length < 2 ^ 64)
    (hcl : Clean (pre ++ l)) : Rewritten act (pre ++ l) (rewrite_push_axes_units (α := ℝ) (pre ++ l).toArray ((pre.length : ℤ) + 1)) := by
  have hn : ∀ s ∈ l, s.name = "push" ∨ s.name = "pop" ∨ s.name = "unitconvert" → s.inverted = false :=
    fun s hs => (hcl s (List.mem_append_right _ hs)).2
  have hc : Rs.checkedI 0 (2 ^ 64 - 1) ((pre.length : ℤ) + 1 - 1) = some (pre.length : ℤ) := by
    unfold Rs.checkedI; rw [add_sub_cancel_right, ite_eq_left (by omega)]
  have x0 : (pre.length : ℤ) = (pre.length : ℤ) + (0 : ℕ) := by simp
  have x1 : (pre.length : ℤ) + 1 = (pre.length : ℤ) + (1 : ℕ) := rfl
  have x2 : (pre.length : ℤ) + 1 + 1 = (pre.length : ℤ) + (2 : ℕ) := by push_cast; ring
  have x3 : (pre.length : ℤ) + 1 + 2 = (pre.length : ℤ) + (3 : ℕ) := by push_cast; ring
  have x4 : (pre.length : ℤ) + 1 + 3 = (pre.length : ℤ) + (4 : ℕ) := by push_cast; ring
  have x5 : (pre.length : ℤ) + 1 + 4 = (pre.length : ℤ) + (5 : ℕ) := by push_cast; ring
  have x6 : (pre.length : ℤ) + 1 + 5 = (pre.length : ℤ) + (6 : ℕ) := by push_cast; ring
  have x7 : (pre.length : ℤ) + 1 + 6 = (pre.length : ℤ) + (7 : ℕ) := by push_cast; ring
  have x8 : (pre.length : ℤ) + 1 + 7 = (pre.length : ℤ) + (8 : ℕ) := by push_cast; ring
  have hr := hu "rad"
  have hd := hu "deg"
  have uq (i o : String) (q : Pt) : act ⟨"unitconvert", false, #[⟨"xy_in", i⟩, ⟨"xy_out", o⟩]⟩ q =
      ((q.1.1 * u i / u o, q.1.2.1 * u i / u o, q.1.2.2), q.2) := by
    rw [M.units _ rfl rfl (plain_xy i o), convert_xy]
  have sw (s : Step) (h : s.name = "axisswap" ∧ s.params = #[⟨"order", "2,1"⟩]) (q : Pt) : act s q = ((q.1.2.1, q.1.1, q.1.2.2), q.2) := by
    rw [M.swap s h.1 h.2, axis21]
  unfold rewrite_push_axes_units
  simp only [hc]
  simp only [id_run, id_pure]
  split_ifs with g g
  · obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨g0, g0'⟩, g0a⟩, g0b⟩, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩, g8⟩ := g
    rw [x1, get_at] at g1
    rw [x2, get_at] at g2
    rw [x3, get_at] at g3
    rw [x4, get_at] at g4
    rw [x5, get_at] at g5
    rw [x6, get_at] at g6
    rw [x7, get_at] at g7
    rw [x8, get_at] at g8
    have len : 9 ≤ l.length := by obtain ⟨s, h, -⟩ := opt g8; have := (List.getElem?_eq_some_iff.mp h).1; omega
    match l, len with
    | s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: s8 :: post, _ =>
      have er : (pre ++ s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: s8 :: post).toArray.eraseIdxIfInBounds ((pre.length : ℤ) + 1 + 7).toNat =
          (pre ++ s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: post).toArray := by
        have e1 : ((pre.length : ℤ) + 1 + 7).toNat = pre.length + 8 := rfl
        apply Array.toList_inj.mp; simp [e1, List.eraseIdx_append]
      rw [at0] at g0 g0' g0a g0b
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some] at g1 g2 g3 g4 g5 g6 g7 g8
      have mem : ∀ s ∈ [s0, s1, s2, s3, s4, s5, s6, s7, s8], s.name = "push" ∨ s.name = "pop" ∨ s.name = "unitconvert" → s.inverted = false :=
        fun s hs => hn s (List.mem_append_left post hs)
      have e0 := unit_step s0 "rad" "deg" (by
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
        exact ⟨⟨⟨⟨g0, mem s0 (by simp) (by simp [g0])⟩, g0'⟩, g0a⟩, g0b⟩)
      have e1 := swap_step s1 g1
      obtain ⟨v, w, e2⟩ := stack_step s2 "push" (fun h => mem s2 (by simp) (Or.inl h)) g2
      have e3 := swap_step s3 g3
      have e4 := unit_step s4 _ _ g4
      have e5 := of_decide_eq_true g5
      have e6 := unit_step s6 _ _ g6
      have e7 := swap_step s7 g7
      obtain ⟨v', w', e8⟩ := stack_step s8 "pop" (fun h => mem s8 (by simp) (Or.inr (Or.inl h))) g8
      simp only [er, x5, slice_lo, slice_hi]
      have k : pre.toArray ++ (List.drop 5 (s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: post)).toArray = (pre ++ ([s5, s6, s7] ++ post)).toArray := by simp
      rw [k]
      refine rewritten_mid pre [s0, s1, s2, s3, s4, s5, s6, s7, s8] _ post hcl (fun q => ?_) ?_ (fun s hs => hcl s (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl <;> simp))
      swap
      · simp only [weight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        have w (s : Step) : 1 ≤ (if s.name = "hgridshift" ∧ s.params.size = 1 then 4 else 1) := by split_ifs <;> omega
        have w0 := w s0
        omega
      obtain ⟨n5, i5, p5⟩ := s5
      simp only at e5
      subst e5
      obtain ⟨f, hf⟩ := G.v i5 p5
      simp only [List.foldl_cons, List.foldl_nil]
      rw [e0, e2, e4, e6, e8]
      simp only [uq, sw s1 e1, sw s3 e3, sw s7 e7, G.push, G.pop, push_two, hf]
      rw [pop_two ((q.1.2.1 * u "rad" / u "deg", q.1.1 * u "rad" / u "deg", q.1.2.2), q.2)]
      have b1 : q.1.1 * u "rad" / u "deg" * u "deg" / u "rad" = q.1.1 := by field_simp
      have b2 : q.1.2.1 * u "rad" / u "deg" * u "deg" / u "rad" = q.1.2.1 := by field_simp
      rw [b1, b2]
  · obtain ⟨⟨⟨⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩ := g
    rw [x0, get_at] at g0
    rw [x1, get_at] at g1
    rw [x2, get_at] at g2
    rw [x3, get_at] at g3
    rw [x4, get_at] at g4
    rw [x5, get_at] at g5
    rw [x6, get_at] at g6
    rw [x7, get_at] at g7
    have len : 8 ≤ l.length := by obtain ⟨s, h, -⟩ := opt g7; have := (List.getElem?_eq_some_iff.mp h).1; omega
    match l, len with
    | s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: post, _ =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some] at g0 g1 g2 g3 g4 g5 g6 g7
      have e0 := swap_step s0 g0
      have e1 := unit_step s1 _ _ g1
      have e2 := of_decide_eq_true g2
      have e3 := unit_step s3 _ _ g3
      have e4 := swap_step s4 g4
      obtain ⟨v, w, e5⟩ := stack_step s5 "push" (fun h => hn s5 (by simp) (Or.inl h)) g5
      have e6 := swap_step s6 g6
      have e7 := unit_step s7 _ _ g7
      have y3 : (pre.length : ℤ) + 3 = (pre.length : ℤ) + (3 : ℕ) := rfl
      simp only [x5, slice_lo, slice_hi, at2]
      have k : pre.toArray ++ (List.drop 5 (s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: post)).toArray = (pre ++ (s5 :: s6 :: s7 :: post)).toArray := by simp
      rw [k, y3, slice_to, slice_hi]
      have k2 : (pre ++ List.take 3 (s5 :: s6 :: s7 :: post)).toArray ++ #[s2] ++ (List.drop 3 (s5 :: s6 :: s7 :: post)).toArray =
          (pre ++ ([s5, s6, s7, s2] ++ post)).toArray := by simp
      rw [k2]
      refine rewritten_mid pre [s0, s1, s2, s3, s4, s5, s6, s7] _ post hcl (fun q => ?_) ?_ (fun s hs => hcl s (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl <;> simp))
      swap
      · simp only [weight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        have w (s : Step) : 1 ≤ (if s.name = "hgridshift" ∧ s.params.size = 1 then 4 else 1) := by split_ifs <;> omega
        have w0 := w s0
        omega
      obtain ⟨n2, i2, p2⟩ := s2
      simp only at e2
      subst e2
      obtain ⟨f, hf⟩ := G.v i2 p2
      simp only [List.foldl_cons, List.foldl_nil]
      rw [e1, e3, e5, e7]
      simp only [uq, sw s0 e0, sw s4 e4, sw s6 e6, G.push, push_two, hf]
      have b1 (x : ℝ) : x * u "deg" / u "rad" * u "rad" / u "deg" = x := by field_simp
      simp only [b1]
  · exact Or.inl rfl

/-- The first parameter is not `axis=swu`: the Krovak rule does nothing. -/
theorem krovak_swu_idle (steps : Array Step) (cur : ℤ) (h : ∀ i, Rs.getO (Rs.idx steps i).params 0 ≠ some ⟨"axis", "swu"⟩) :
    rewrite_krovak_swu (α := ℝ) steps cur = (false, steps) := by
  have lead (i : ℤ) : ¬ ((Option.map (fun param => Param.is (α := ℝ) param "axis" "swu") (Rs.getO (Rs.idx steps i).params 0)).getD false) = true := by
    intro g
    cases h0 : Rs.getO (Rs.idx steps i).params 0 with
    | none => rw [h0] at g; simp at g
    | some p =>
      rw [h0] at g
      obtain ⟨k, v⟩ := p
      simp only [Option.map_some, Option.getD_some, Param.is, Bool.and_eq_true, decide_eq_true_eq] at g
      exact h i (by rw [h0, g.1, g.2])
  unfold rewrite_krovak_swu
  simp only [id_run, id_pure]
  split_ifs <;> first | rfl | (rename_i g; exact absurd (Or.inl (lead _)) g)

/-- One pass of the pattern rewrites, on a clean chain. -/
theorem rewrite_once_rule (hu : ∀ n, u n ≠ 0) (M : Meaning u e act) (G : Grids act) (steps : Array Step) (hs : steps.size < 2 ^ 64)
    (hcl : Clean steps.toList) : Rewritten act steps.toList (rewrite_once (α := ℝ) steps) := by
  have hk : ∀ i, Rs.getO (Rs.idx steps i).params 0 ≠ some ⟨"axis", "swu"⟩ := by
    intro i
    by_cases h : i.toNat < steps.size
    · rw [idx_eq _ _ h]; exact (hcl _ (by simp)).1
    · simp only [Rs.idx, Array.getD, h, dite_false]; simp [Rs.getO, default, instInhabitedStep.default]
      exact fun h => by cases h
  unfold rewrite_once
  simp only [id_run, id_pure, id_bind]
  have key := range_inv 1 (max 1 (Int.ofNat steps.size)) (le_max_left _ _) ((none, steps) : Option (Bool × Array Step) × Array Step)
    (fun cur s => (if (rewrite_krovak_swu (α := ℝ) s.2 cur).1 = true then
        ForInStep.done (some (true, (rewrite_krovak_swu (α := ℝ) s.2 cur).2), (rewrite_krovak_swu (α := ℝ) s.2 cur).2)
      else if (rewrite_grid_push_pop (α := ℝ) (rewrite_krovak_swu (α := ℝ) s.2 cur).2 cur).1 = true then
        ForInStep.done (some (true, (rewrite_grid_push_pop (α := ℝ) (rewrite_krovak_swu (α := ℝ) s.2 cur).2 cur).2),
          (rewrite_grid_push_pop (α := ℝ) (rewrite_krovak_swu (α := ℝ) s.2 cur).2 cur).2)
      else if (rewrite_push_axes_units (α := ℝ) (rewrite_grid_push_pop (α := ℝ) (rewrite_krovak_swu (α := ℝ) s.2 cur).2 cur).2 cur).1 = true then
        ForInStep.done (some (true, (rewrite_push_axes_units (α := ℝ) (rewrite_grid_push_pop (α := ℝ) (rewrite_krovak_swu (α := ℝ) s.2 cur).2 cur).2 cur).2),
          (rewrite_push_axes_units (α := ℝ) (rewrite_grid_push_pop (α := ℝ) (rewrite_krovak_swu (α := ℝ) s.2 cur).2 cur).2 cur).2)
      else ForInStep.yield (none, (rewrite_push_axes_units (α := ℝ) (rewrite_grid_push_pop (α := ℝ) (rewrite_krovak_swu (α := ℝ) s.2 cur).2 cur).2 cur).2) :
        Id (ForInStep (Option (Bool × Array Step) × Array Step))))
    (fun _ s => s = (none, steps))
    (fun s => match s.1 with
      | some r => Rewritten act steps.toList r
      | none => Rewritten act steps.toList (false, s.2))
    rfl (fun s h => by rw [h]; exact Or.inl rfl) ?_
  · have hr : Rs.rangeI 1 (max 1 (Int.ofNat steps.size)) = Rs.rangeI 1 (Int.ofNat steps.size) := by
      rcases le_total 1 (Int.ofNat steps.size) with h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h, rangeI_nil 1 1 le_rfl, rangeI_nil 1 _ h]
    rw [hr] at key
    simp only [id_run] at key
    generalize (forIn (Rs.rangeI 1 (Int.ofNat steps.size)) ((none, steps) : Option (Bool × Array Step) × Array Step) _ : Id _) = R at key ⊢
    obtain ⟨r, s⟩ := R
    cases r with
    | none => exact key
    | some r => exact key
  · rintro cur _ h1 h2 rfl
    have h2 : cur < (steps.size : ℤ) := by
      rcases lt_max_iff.mp h2 with h | h
      · omega
      · exact h
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, cur = (n : ℤ) + 1 := ⟨(cur - 1).toNat, by omega⟩
    obtain ⟨a, b, pre, post, ef, hl⟩ : ∃ a b pre post, steps = (pre ++ a :: b :: post).toArray ∧ pre.length = n := by
      obtain ⟨pre, post, x, y⟩ := cut steps n (by omega)
      exact ⟨_, _, pre, post, x, y⟩
    subst hl
    have et : steps.toList = pre ++ a :: b :: post := by rw [ef]
    have hp : pre.length < 2 ^ 64 := by omega
    have k0 := krovak_swu_idle steps ((pre.length : ℤ) + 1) hk
    rw [et] at hcl
    have g1 := grid_push_pop_sound M G pre post a b hp hcl
    have g2 := push_axes_units_sound hu M G pre (a :: b :: post) (by simp) hp hcl
    rw [← ef, ← et] at g1 g2
    simp only [k0, Bool.false_eq_true, if_false]
    have take {r : Bool × Array Step} (h : Rewritten act steps.toList r) (c : r.1 = true) : Rewritten act steps.toList (true, r.2) := by
      obtain ⟨x, y⟩ := r; simp only at c; subst c; exact h
    have idle {r : Bool × Array Step} (h : Rewritten act steps.toList r) (c : ¬ r.1 = true) : r.2 = steps := by
      rcases h with h | ⟨l', h, -⟩
      · rw [h]
      · rw [h] at c; exact absurd rfl c
    by_cases c1 : (rewrite_grid_push_pop (α := ℝ) steps ((pre.length : ℤ) + 1)).1 = true
    · exact Or.inl ⟨_, ite_eq_left c1, take g1 c1⟩
    rw [ite_eq_right c1, idle g1 c1]
    by_cases c2 : (rewrite_push_axes_units (α := ℝ) steps ((pre.length : ℤ) + 1)).1 = true
    · exact Or.inl ⟨_, ite_eq_left c2, take g2 c2⟩
    rw [ite_eq_right c2, idle g2 c2]
    exact Or.inr ⟨_, rfl, rfl⟩

theorem size_le_weight (l : List Step) : l.length ≤ weight l ∧ weight l ≤ 4 * l.length := by
  induction l with
  | nil => simp [weight]
  | cons s l ih => simp only [weight, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; split_ifs <;> omega

/-- The whole second pass keeps what a clean chain does to every point, and it ends by itself: no rewrite undoes another. -/
theorem rewrite_patterns_sound (hu : ∀ n, u n ≠ 0) (M : Meaning u e act) (G : Grids act) (self : PipelineFormatter)
    (hs : self.steps.size < 200000) (hcl : Clean self.steps.toList) (q : Pt) :
    run act (PipelineFormatter.rewrite_patterns (α := ℝ) self).steps q = run act self.steps q ∧
      (rewrite_once (α := ℝ) (PipelineFormatter.rewrite_patterns (α := ℝ) self).steps).1 = false := by
  unfold PipelineFormatter.rewrite_patterns
  simp only [id_run, id_pure, id_bind]
  have w0 := (size_le_weight self.steps.toList).2
  simp only [Array.length_toList] at w0
  refine while_inv Rs.loopFuel self _
    (fun s => Clean s.steps.toList ∧ weight s.steps.toList ≤ 800000 ∧ run act s.steps q = run act self.steps q)
    (fun s => run act s.steps q = run act self.steps q ∧ (rewrite_once (α := ℝ) s.steps).1 = false) (fun s => weight s.steps.toList)
    ⟨hcl, by omega, rfl⟩ (by simp only [Rs.loopFuel]; omega) ?_
  rintro - f ⟨hc, hw, hr⟩
  have hz := (size_le_weight f.steps.toList).1
  simp only [Array.length_toList] at hz
  rcases rewrite_once_rule hu M G f.steps (by omega) hc with h | ⟨l', h, h1, h2, h3⟩
  · refine Or.inl ⟨_, by rw [h]; rfl, ?_, ?_⟩
    · exact hr
    · simp only [Array.toArray_toList]; rw [h]
  · refine Or.inr ⟨_, by rw [h]; rfl, ⟨h3, by simp only; omega, ?_⟩, h2⟩
    rw [← hr]; exact h1 q

end ProjModel.Gen.iso19111.pipeline.rules
