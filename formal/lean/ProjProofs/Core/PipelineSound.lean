import ProjProofs.Core.PipelineRules

/-! # `iso19111::pipeline`: `adjacent_rule` and the loop `merge_adjacent` -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.pipeline.rules

open LotC

variable {u e : String → ℝ} {act : Step → Pt → Pt}

/-- The pair goes, and does nothing. -/
theorem fine_delete (pre post : List Step) (a b : Step) (hp : pre.length < 2 ^ 64) (h : ∀ q, act b (act a q) = q) :
    Fine act pre (a :: b :: post) (some (back_up (α := ℝ) (pre.length : ℤ)), (pre ++ post).toArray) := by
  obtain ⟨h1, h2⟩ := back_up_bounds hp
  refine Or.inr ⟨_, post, rfl, fun q => by simp [h], Sub.of_subset (by simp), Or.inl h1, ?_⟩
  simp only [List.length_cons]; push_cast; omega

theorem on_ite {β : Type} (Q : β → Prop) {c : Prop} [Decidable c] {s t : β} (h1 : c → Q s) (h2 : ¬ c → Q t) :
    Q (if c then s else t) := by
  by_cases h : c
  · rw [ite_eq_left h]; exact h1 h
  · rw [ite_eq_right h]; exact h2 h

/-- The pair becomes one step, written in the place of the first. -/
theorem fine_fold (pre post : List Step) (a b s : Step) (ha : a.name = "axisswap") (hn : s.name = a.name) (hi : s.inverted = false)
    (h : ∀ q, act s q = act b (act a q)) :
    Fine act pre (a :: b :: post) (some ((pre.length : ℤ) + 1), (pre ++ s :: post).toArray) := by
  refine Or.inr ⟨_, s :: post, rfl, fun q => by simp [h], ?_, Or.inl (by omega), ?_⟩
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨a, by simp, hn, fun h => absurd (hi.symm.trans h) (by decide), fun h => by rw [hn, ha] at h; exact absurd h (by decide)⟩
    · exact ⟨r, by simp [hr], rfl, id, fun _ => rfl⟩
  · simp only [List.length_cons]; push_cast; omega

theorem axis21 (p : ℝ × ℝ × ℝ) : axis "2,1" p = (p.2.1, p.1, p.2.2) := by simp [axis]
theorem axis2m1 (p : ℝ × ℝ × ℝ) : axis "2,-1" p = (p.2.1, -p.1, p.2.2) := by simp [axis]
theorem axism21 (p : ℝ × ℝ × ℝ) : axis "-2,1" p = (-p.2.1, p.1, p.2.2) := by simp [axis]
theorem axis1m2 (p : ℝ × ℝ × ℝ) : axis "1,-2" p = (p.1, -p.2.1, p.2.2) := by simp [axis]
theorem setp (o o' : String) : Rs.setIdx (#[⟨"order", o⟩] : Array Param) 0 ⟨"order", o'⟩ = #[⟨"order", o'⟩] := rfl
theorem swap_swap (p : ℝ × ℝ × ℝ) : axis "2,1" (axis "2,1" p) = p := by simp [axis21]

theorem Meaning.swap (M : Meaning u e act) (s : Step) (hn : s.name = "axisswap") (hp : s.params = #[⟨"order", "2,1"⟩]) (q : Pt) :
    act s q = (axis "2,1" q.1, q.2) := by
  rw [M.axes s _ hn hp (Or.inl rfl)]
  have : axisBack "2,1" = axis "2,1" := by funext p; simp [axisBack]
  rw [this, ite_self]

theorem Meaning.order (M : Meaning u e act) (s : Step) (o : String) (hn : s.name = "axisswap") (hi : s.inverted = false)
    (hp : s.params = #[⟨"order", o⟩]) (h : knownOrder o) (q : Pt) : act s q = (axis o q.1, q.2) := by
  rw [M.axes s _ hn hp h, hi]; rfl

theorem same_params_eq (a b : Step) (h : same_params (α := ℝ) a b = true) : a.params = b.params := by
  simp only [same_params, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have h1 : a.params.size = b.params.size := Int.ofNat.inj h1
  apply Array.ext h1
  intro i hi hj
  have := Array.all_eq_true.mp h2 i (by simp [hi, hj])
  simpa using this

set_option maxHeartbeats 2000000 in
/-- One round of the rules, on any two adjacent steps but the three pairs of `Exact`: same effect on every point, no new kind
of step, and the loop has less to do. -/
theorem adjacent_rule_sound (hu : ∀ n, u n ≠ 0) (M : Meaning u e act) (pre post : List Step) (a b : Step)
    (hp : pre.length < 2 ^ 64) (x : Exact a b) :
    Fine act pre (a :: b :: post) (adjacent_rule (α := ℝ) (pre ++ a :: b :: post).toArray ((pre.length : ℤ) + 1)) := by
  obtain ⟨bu1, bu2⟩ := back_up_bounds hp
  unfold adjacent_rule
  simp only [add_sub_cancel_right, at0, at1]
  simp only [id_run, id_pure]
  refine on_ite (Fine act pre (a :: b :: post)) (fun h => ?_) (fun _ => ?_)
  · obtain ⟨⟨⟨-, h1⟩, h2⟩, h3⟩ := h
    obtain ⟨⟨k, v⟩, hb⟩ := one _ h2
    simp only [Param.keyed, decide_eq_true_eq] at h3
    rw [hb] at h3
    simp only [idx0] at h3
    subst h3
    rw [er1]
    refine Or.inr ⟨_, a :: post, rfl, fun q => by simp [M.longlat b v h1 hb], Sub.of_subset (by simp), Or.inl (by omega), ?_⟩
    simp only [List.length_cons]; push_cast; omega
  clear * - hu M hp x bu1 bu2
  have shape := unitconvert_rewrite_shape pre post a b
  generalize unitconvert_rewrite (α := ℝ) (pre ++ a :: b :: post).toArray ((pre.length : ℤ) + 1) = r at shape ⊢
  rcases shape with h | ⟨⟨⟨na, nb⟩, ia, ib⟩, pa, pb, ⟨h, hc⟩ | ⟨m, h, pm, hc⟩⟩
  rotate_left
  · rw [h]
    refine fine_delete pre post a b hp fun q => ?_
    rw [M.units a na ia pa, M.units b nb ib pb, hc u hu]
  · rw [h]
    refine Or.inr ⟨_, { b with params := m } :: post, rfl, fun q => ?_, ?_, Or.inl bu1, ?_⟩
    · simp only [List.foldl_cons]
      rw [M.units a na ia pa, M.units b nb ib pb, M.units { b with params := m } nb ib pm, hc u hu]
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact ⟨b, by simp, rfl, id, fun h => absurd (nb.symm.trans h) (by decide)⟩
      · exact ⟨s, by simp [hs], rfl, id, fun _ => rfl⟩
    · simp only [List.length_cons]; push_cast; omega
  subst h
  simp only [at0, at1, delete_pair_all]
  refine on_ite (Fine act pre (a :: b :: post)) (fun h => ?_) (fun _ => ?_)
  · simp only [one_param_same_key, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    obtain ⟨⟨⟨nb, na⟩, ia, ib⟩, ⟨s1, s2⟩, k⟩ := h
    obtain ⟨⟨k1, v1⟩, ha⟩ := one _ s1
    obtain ⟨⟨k2, v2⟩, hb⟩ := one _ s2
    rw [ha, hb] at k
    simp only [idx0] at k
    subst k
    exact fine_delete pre post a b hp fun q => by rw [M.push a _ _ na ia ha, M.pop b _ _ nb ib hb, pop_push_one]
  refine on_ite (Fine act pre (a :: b :: post)) (fun h => absurd ⟨h.1.1.2, h.1.1.1⟩ x.stack) (fun _ => ?_)
  refine on_ite (Fine act pre (a :: b :: post)) (fun h => ?_) (fun _ => ?_)
  · obtain ⟨⟨⟨⟨-, na⟩, nb⟩, o⟩, -⟩ := h
    simp only [is_order, Bool.and_eq_true, decide_eq_true_eq] at o
    have hb := order_shape b _ o.1.2 o.2
    rw [set0, set1]
    refine Or.inr ⟨_, b :: a :: post, rfl, fun q => ?_, ?_, Or.inl (by omega), ?_⟩
    · simp only [List.foldl_cons]
      rw [M.swap b nb hb, M.swap b nb hb, M.units_xy a na]
    · exact Sub.of_subset (by intro s hs; simp only [List.mem_cons] at hs ⊢; tauto)
    · simp only [List.length_cons]; push_cast; omega
  refine on_ite (Fine act pre (a :: b :: post)) (fun h => ?_) (fun _ => ?_)
  on_goal 1 =>
    obtain ⟨⟨⟨nb, na⟩, sb⟩, sa⟩ := h
    refine on_ite (Fine act pre (a :: b :: post)) (fun h => ?_) (fun _ => ?_)
    · have ha := order_shape a _ sa h.1
      have hb := order_shape b _ sb h.2
      exact fine_delete pre post a b hp fun q => by rw [M.swap a na ha, M.swap b nb hb, swap_swap]
    refine on_ite (Fine act pre (a :: b :: post)) (fun h => ?_) (fun _ => ?_)
    · obtain ⟨⟨⟨ia, ib⟩, oa⟩, ob⟩ := h
      have ha := order_shape a _ sa oa
      have hb := order_shape b _ sb ob
      refine fine_delete pre post a b hp fun q => ?_
      rw [M.order a _ na (by simpa using ia) ha (by simp [knownOrder]), M.order b _ nb (by simpa using ib) hb (by simp [knownOrder])]
      simp only [axis2m1, axism21, neg_neg]
    refine on_ite (Fine act pre (a :: b :: post)) (fun h => ?_) (fun _ => ?_)
    · obtain ⟨⟨⟨ia, ib⟩, oa⟩, ob⟩ := h
      have ha := order_shape a _ sa oa
      have hb := order_shape b _ sb ob
      simp only [set0, at0, er1, ha, idx0, setp]
      refine fine_fold pre post a b _ na rfl rfl fun q => ?_
      rw [M.order a _ na (by simpa using ia) ha (by simp [knownOrder]), M.order b _ nb (by simpa using ib) hb (by simp [knownOrder]),
        M.order ⟨a.name, false, #[⟨"order", "2,1"⟩]⟩ "2,1" na rfl rfl (by simp [knownOrder])]
      simp only [axis2m1, axis21, axis1m2, neg_neg]
    refine on_ite (Fine act pre (a :: b :: post)) (fun h => ?_) (fun _ => ?_)
    · simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
      rcases h with ⟨⟨oa, ib⟩, ob⟩ | ⟨⟨oa, ia⟩, ob⟩
      · have ha := order_shape a _ sa oa
        have hb := order_shape b _ sb ob
        simp only [set0, at0, er1, ha, idx0, setp]
        refine fine_fold pre post a b _ na rfl rfl fun q => ?_
        rw [M.swap a na ha, M.order b _ nb ib hb (by simp [knownOrder]), M.order ⟨a.name, false, #[⟨"order", "1,-2"⟩]⟩ "1,-2" na rfl rfl (by simp [knownOrder])]
        simp only [axis2m1, axis21, axis1m2]
      · have ha := order_shape a _ sa oa
        have hb := order_shape b _ sb ob
        simp only [set0, at0, er1, ha, idx0, setp]
        refine fine_fold pre post a b _ na rfl rfl fun q => ?_
        rw [M.swap b nb hb, M.order a _ na ia ha (by simp [knownOrder]), M.order ⟨a.name, false, #[⟨"order", "1,-2"⟩]⟩ "1,-2" na rfl rfl (by simp [knownOrder])]
        simp only [axism21, axis21, axis1m2]
  all_goals (
    refine on_ite (Fine act pre (a :: b :: post)) (fun h => ?_) (fun _ => ?_)
    · obtain ⟨⟨⟨⟨⟨⟨⟨l, na⟩, sa⟩, oa⟩, nb⟩, nc⟩, sc⟩, oc⟩ := h
      obtain ⟨c, t, rfl⟩ := not_last pre post a b l
      rw [at2] at nc sc oc
      have ha := order_shape a _ sa oa
      have hc := order_shape c _ sc oc
      rw [er2, er0]
      refine Or.inr ⟨_, b :: t, rfl, fun q => ?_, Sub.of_subset (List.cons_subset.mpr ⟨by simp, fun s h => by simp [h]⟩), Or.inl bu1, ?_⟩
      · simp only [List.foldl_cons]
        rw [M.swap a na ha, M.units_xy b nb, M.swap c nc hc, swap_swap]
      · simp only [List.length_cons]; push_cast; omega
    refine on_ite (Fine act pre (a :: b :: post)) (fun h => ?_) (fun _ => ?_)
    · simp only [epoch_then_omit_fwd, Param.keyed, Param.is, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨ia, ib⟩, na⟩, nb⟩, ⟨⟨⟨⟨s1, s2⟩, k1⟩, k2⟩, k3, k4⟩, -⟩ := h
      obtain ⟨⟨k, v⟩, ha⟩ := one _ s1
      obtain ⟨⟨k', v'⟩, ⟨k'', v''⟩, hb⟩ := two _ s2
      rw [hb] at k2 k3 k4
      simp only [idx0, idx1] at k2 k3 k4
      subst k2 k3 k4
      rw [er1]
      refine Or.inr ⟨_, a :: post, rfl, fun q => by simp only [List.foldl_cons]; rw [M.no_epoch b _ nb ib hb],
        Sub.of_subset (by simp), Or.inl (by omega), ?_⟩
      simp only [List.length_cons]; push_cast; omega
    refine on_ite (Fine act pre (a :: b :: post)) (fun h => ?_) (fun _ => ?_)
    · simp only [omit_inv_then_epoch, Param.keyed, Param.is, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨ia, ib⟩, na⟩, nb⟩, ⟨⟨⟨⟨s1, s2⟩, k1⟩, k2⟩, k3, k4⟩, -⟩ := h
      obtain ⟨⟨k, v⟩, ⟨k'', v''⟩, ha⟩ := two _ s1
      obtain ⟨⟨k', v'⟩, hb⟩ := one _ s2
      rw [ha] at k1 k3 k4
      rw [hb] at k2
      simp only [idx0, idx1] at k1 k2 k3 k4
      subst k1 k2 k3 k4
      rw [er0]
      refine Or.inr ⟨_, b :: post, rfl, fun q => by
        simp only [List.foldl_cons]; rw [M.epoch a _ na ia (Or.inr ha), M.epoch b _ nb ib (Or.inl hb), M.epoch b _ nb ib (Or.inl hb)],
        Sub.of_subset (by simp), Or.inr ⟨rfl, a, by simp, na, Int.ofNat.inj s1⟩, ?_⟩
      simp only [List.length_cons]; push_cast; omega
    refine on_ite (Fine act pre (a :: b :: post)) (fun h => ?_) (fun _ => ?_)
    · obtain ⟨⟨⟨⟨⟨na, nb⟩, -⟩, -⟩, -⟩, h⟩ := h
      refine absurd ⟨na, nb, fun e => ?_⟩ x.cart
      simp only [Param.is, Bool.and_eq_true, decide_eq_true_eq, e] at h
      rcases h with ⟨⟨-, h1⟩, -, h2⟩ | ⟨⟨-, h1⟩, -, h2⟩ <;> · rw [h1] at h2; exact absurd h2 (by decide)
    refine on_ite (Fine act pre (a :: b :: post)) (fun h => absurd h.1.1 x.helmert) (fun _ => ?_)
    refine on_ite (Fine act pre (a :: b :: post)) (fun h => absurd h.1.1.1 x.helmert) (fun _ => ?_)
    refine on_ite (Fine act pre (a :: b :: post)) (fun h => absurd h.1.1.1 x.helmert) (fun _ => ?_)
    refine on_ite (Fine act pre (a :: b :: post)) (fun h => ?_) (fun _ => Or.inl rfl)
    · obtain ⟨⟨n, i⟩, s⟩ := h
      have both (hh : a.name = "push" ∨ a.name = "pop" ∨ a.name = "set") : False :=
        i ((x.right (n ▸ hh)).trans (x.left hh).symm)
      exact fine_delete pre post a b hp (M.undo a b n (same_params_eq a b s) i (fun h => both (Or.inl h))
        (fun h => both (Or.inr (Or.inl h))) (fun h => both (Or.inr (Or.inr h))))
  )

/-- The chains for which every rule keeps the numbers: no `pop`, `cart` nor `helmert`, no inverted `push` nor `set`, and no
`set` with a second parameter. -/
def Plain (l : List Step) : Prop :=
  ∀ s ∈ l, s.name ≠ "pop" ∧ s.name ≠ "cart" ∧ s.name ≠ "helmert" ∧ (s.name = "push" ∨ s.name = "set" → s.inverted = false) ∧
    (s.name = "set" → s.params.size ≠ 2)

theorem Plain.sub {l l' : List Step} (h : Plain l') (hs : Sub l l') : Plain l := by
  intro s m
  obtain ⟨s', m', e1, e2, e3⟩ := hs s m
  obtain ⟨h1, h2, h3, h4, h5⟩ := h s' m'
  rw [← e1] at h1 h2 h3 h4 h5
  refine ⟨h1, h2, h3, fun hn => ?_, fun hn => by rw [e3 hn]; exact h5 hn⟩
  have := h4 hn
  cases hi : s.inverted
  · rfl
  · rw [e2 hi] at this; cases this

theorem Plain.exact {l : List Step} (h : Plain l) {a b : Step} (ha : a ∈ l) (hb : b ∈ l) : Exact a b := by
  obtain ⟨a1, a2, a3, a4, -⟩ := h a ha
  obtain ⟨b1, b2, b3, b4, -⟩ := h b hb
  exact ⟨fun x => a1 x.1, fun x => a2 x.1, fun x => a3 x.1, fun x => a4 (by tauto), fun x => b4 (by tauto)⟩

/-- The whole pass over the adjacent steps keeps what a plain chain does to every point; the loop ends by itself. -/
theorem merge_adjacent_sound (hu : ∀ n, u n ≠ 0) (M : Meaning u e act) (self : PipelineFormatter)
    (hs : self.steps.size < 300000) (h : Plain self.steps.toList) (q : Pt) :
    run act (PipelineFormatter.merge_adjacent (α := ℝ) self).steps q = run act self.steps q := by
  unfold PipelineFormatter.merge_adjacent
  simp only [id_run, id_pure, id_bind]
  refine while_inv Rs.loopFuel (self, (1 : ℤ)) _
    (fun s => Plain s.1.steps.toList ∧ 3 * (s.1.steps.size : ℤ) - s.2 ≤ 3 * self.steps.size - 1 ∧
      run act s.1.steps q = run act self.steps q ∧ 1 ≤ s.2)
    (fun s => run act s.1.steps q = run act self.steps q) (fun s => (3 * (s.1.steps.size : ℤ) - s.2).toNat)
    ⟨h, le_rfl, rfl, le_rfl⟩ (by simp only [Rs.loopFuel]; omega) ?_
  rintro - ⟨f, cur⟩ ⟨hp, hm, hr, h1⟩
  simp only at hp hm hr h1 ⊢
  by_cases hc : cur < Int.ofNat f.steps.size
  swap
  · exact Or.inl ⟨(f, cur), ite_eq_left hc, hr⟩
  rw [ite_eq_right (not_not.mpr hc)]
  have hc' : cur < (f.steps.size : ℤ) := hc
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, cur = (n : ℤ) + 1 := ⟨(cur - 1).toNat, by omega⟩
  obtain ⟨a, b, pre, post, ef, hl⟩ : ∃ a b pre post, f.steps = (pre ++ a :: b :: post).toArray ∧ pre.length = n := by
    obtain ⟨pre, post, x, y⟩ := cut f.steps n (by omega)
    exact ⟨_, _, pre, post, x, y⟩
  subst hl
  have et : f.steps.toList = pre ++ a :: b :: post := by rw [ef]
  have es : f.steps.size = pre.length + (post.length + 2) := by rw [ef]; simp
  rw [et] at hp
  have hrest : Plain (a :: b :: post) := fun s hs => hp s (List.mem_append_right _ hs)
  have F := adjacent_rule_sound hu M pre post a b (by omega) (hrest.exact (by simp) (by simp))
  rw [← ef] at F
  rcases F with e1 | ⟨k, mid, e1, hr1, hs1, hn1, hm1⟩
  · rw [e1]
    refine Or.inr ⟨_, rfl, ⟨hp, ?_, ?_, ?_⟩, ?_⟩
    · simp only [List.size_toArray, List.length_append, List.length_cons]; push_cast; omega
    · rw [← hr, ef]
    · simp only; omega
    · simp only [List.size_toArray, List.length_append, List.length_cons]; push_cast; omega
  · rw [e1]
    have hk : 1 ≤ k := by
      rcases hn1 with h | ⟨-, s, hs, l1, l2⟩
      · exact h
      · exact absurd l2 ((hrest s hs).2.2.2.2 l1)
    simp only [List.length_cons] at hm1
    push_cast at hm1
    refine Or.inr ⟨_, rfl, ⟨fun s hs => ?_, ?_, ?_, hk⟩, ?_⟩
    · rcases List.mem_append.mp hs with h | h
      · exact hp s (List.mem_append_left _ h)
      · exact hrest.sub hs1 s h
    · simp only [List.size_toArray, List.length_append]; push_cast; omega
    · rw [← hr, ef]; simp only [run, List.foldl_append, hr1]
    · simp only [List.size_toArray, List.length_append]; push_cast; omega

end ProjModel.Gen.iso19111.pipeline.rules
