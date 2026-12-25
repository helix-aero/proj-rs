import ProjProofs.Core.PipelineModel

/-! # `iso19111::pipeline`: `normalize_inverses` and `drop_noops` keep what a chain does -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.pipeline.rules

open LotC Classical

variable {u e : String → ℝ} {act : Step → Pt → Pt}

/-- The other steps that these two passes look at. -/
structure Plainly (act : Step → Pt → Pt) : Prop where
  epoch : ∀ i j ps, act ⟨"set", i, ps⟩ = act ⟨"set", j, ps⟩
  flip : ∀ i j, act ⟨"axisswap", i, #[⟨"order", "1,2,-3"⟩]⟩ = act ⟨"axisswap", j, #[⟨"order", "1,2,-3"⟩]⟩
  push : ∀ ps, act ⟨"push", true, ps⟩ = act ⟨"pop", false, ps⟩
  pop : ∀ ps, act ⟨"pop", true, ps⟩ = act ⟨"push", false, ps⟩
  noop : ∀ i q, act ⟨"noop", i, #[]⟩ q = q
  zero : ∀ i ps q, zero_helmert (α := ℝ) ps = true → act ⟨"helmert", i, ps⟩ q = q

/-- An inverted unit step is the direct step that converts back. -/
theorem units_back (M : Meaning u e act) (ps ps' : Array Param) (h1 : plainUnits ps) (h2 : plainUnits ps')
    (h : ∀ p, convert u ps (convert u ps' p) = p) (q : Pt) : act ⟨"unitconvert", true, ps⟩ q = act ⟨"unitconvert", false, ps'⟩ q := by
  have a : act ⟨"unitconvert", false, ps⟩ (act ⟨"unitconvert", false, ps'⟩ q) = q := by
    rw [M.units ⟨_, _, ps'⟩ rfl rfl h2, M.units ⟨_, _, ps⟩ rfl rfl h1]
    simp only [h]
  have b := M.undo ⟨"unitconvert", false, ps⟩ ⟨"unitconvert", true, ps⟩ rfl rfl (by simp) (by simp) (by simp) (by simp)
    (act ⟨"unitconvert", false, ps'⟩ q)
  rw [a] at b
  exact b

theorem swap2 (k k' i o : String) :
    Rs.blit (Rs.blit #[(⟨k, i⟩ : Param), ⟨k', o⟩] 0 (Rs.setIdx (Rs.slice #[(⟨k, i⟩ : Param), ⟨k', o⟩] 0 1) 0
      { Rs.idx (Rs.slice #[(⟨k, i⟩ : Param), ⟨k', o⟩] 0 1) 0 with
        value := (Rs.idx (Rs.slice #[(⟨k, i⟩ : Param), ⟨k', o⟩] 1 (Int.ofNat (#[(⟨k, i⟩ : Param), ⟨k', o⟩] : Array Param).size)) 0).value })) 1
      (Rs.setIdx (Rs.slice (Rs.blit #[(⟨k, i⟩ : Param), ⟨k', o⟩] 0 (Rs.setIdx (Rs.slice #[(⟨k, i⟩ : Param), ⟨k', o⟩] 0 1) 0
      { Rs.idx (Rs.slice #[(⟨k, i⟩ : Param), ⟨k', o⟩] 0 1) 0 with
        value := (Rs.idx (Rs.slice #[(⟨k, i⟩ : Param), ⟨k', o⟩] 1 (Int.ofNat (#[(⟨k, i⟩ : Param), ⟨k', o⟩] : Array Param).size)) 0).value })) 1
        (Int.ofNat (Rs.blit #[(⟨k, i⟩ : Param), ⟨k', o⟩] 0 (Rs.setIdx (Rs.slice #[(⟨k, i⟩ : Param), ⟨k', o⟩] 0 1) 0
      { Rs.idx (Rs.slice #[(⟨k, i⟩ : Param), ⟨k', o⟩] 0 1) 0 with
        value := (Rs.idx (Rs.slice #[(⟨k, i⟩ : Param), ⟨k', o⟩] 1 (Int.ofNat (#[(⟨k, i⟩ : Param), ⟨k', o⟩] : Array Param).size)) 0).value })).size)) 0
        { Rs.idx (Rs.slice (Rs.blit #[(⟨k, i⟩ : Param), ⟨k', o⟩] 0 (Rs.setIdx (Rs.slice #[(⟨k, i⟩ : Param), ⟨k', o⟩] 0 1) 0
      { Rs.idx (Rs.slice #[(⟨k, i⟩ : Param), ⟨k', o⟩] 0 1) 0 with
        value := (Rs.idx (Rs.slice #[(⟨k, i⟩ : Param), ⟨k', o⟩] 1 (Int.ofNat (#[(⟨k, i⟩ : Param), ⟨k', o⟩] : Array Param).size)) 0).value })) 1
        (Int.ofNat (Rs.blit #[(⟨k, i⟩ : Param), ⟨k', o⟩] 0 (Rs.setIdx (Rs.slice #[(⟨k, i⟩ : Param), ⟨k', o⟩] 0 1) 0
      { Rs.idx (Rs.slice #[(⟨k, i⟩ : Param), ⟨k', o⟩] 0 1) 0 with
        value := (Rs.idx (Rs.slice #[(⟨k, i⟩ : Param), ⟨k', o⟩] 1 (Int.ofNat (#[(⟨k, i⟩ : Param), ⟨k', o⟩] : Array Param).size)) 0).value })).size)) 0 with
          value := (Rs.idx (Rs.slice #[(⟨k, i⟩ : Param), ⟨k', o⟩] 0 1) 0).value }) = #[⟨k, o⟩, ⟨k', i⟩] := by
  simp [Rs.blit, Rs.slice, Rs.setIdx, Rs.idx]

set_option maxHeartbeats 600000 in
theorem normalize_inverse_sound (hu : ∀ n, u n ≠ 0) (M : Meaning u e act) (P : Plainly act) (s : Step) (hi : s.inverted = true) (q : Pt) :
    act (normalize_inverse (α := ℝ) s) q = act s q := by
  obtain ⟨n, i, ps⟩ := s
  simp only at hi
  subst hi
  unfold normalize_inverse
  simp only [id_run, id_pure, id_bind]
  by_cases c1 : n = "axisswap"
  · subst c1
    simp only
    split_ifs with c2 c3 c4 c5 c6 c7
    · obtain ⟨⟨k, v⟩, rfl⟩ := one ps c2
      simp only [Param.is, Bool.and_eq_true, decide_eq_true_eq] at c3
      simp only [idx0] at c3
      rcases c3 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
      · rw [M.axes _ "2,1" rfl rfl (by simp [knownOrder]), M.axes _ "2,1" rfl rfl (by simp [knownOrder])]; simp [axisBack]
      · rw [M.axes _ "1,-2" rfl rfl (by simp [knownOrder]), M.axes _ "1,-2" rfl rfl (by simp [knownOrder])]; simp [axisBack]
      · rw [P.flip]
    · obtain ⟨⟨k, v⟩, rfl⟩ := one ps c2
      simp only [Param.is, Bool.and_eq_true, decide_eq_true_eq] at c4
      simp only [idx0] at c4
      obtain ⟨rfl, rfl⟩ := c4
      simp only [idx0, setp]
      rw [M.axes _ "-2,1" rfl rfl (by simp [knownOrder]), M.axes _ "2,-1" rfl rfl (by simp [knownOrder])]; simp [axisBack]
    all_goals rfl
  by_cases c2 : n = "unitconvert"
  · subst c2
    simp only
    split_ifs with d1 d2 d3
    · obtain ⟨⟨k, i⟩, ⟨k', o⟩, rfl⟩ := two ps d1
      simp only [Param.keyed, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at d2
      simp only [idx0, idx1] at d2
      have x1 := hu i
      have x2 := hu o
      rcases d2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [swap2 "xy_in" "xy_out" i o]
        refine (units_back M _ _ (plain_xy i o) (plain_xy o i) (fun p => ?_) q).symm
        simp only [convert_xy]; ext <;> simp only <;> field_simp
      · rw [swap2 "z_in" "z_out" i o]
        refine (units_back M _ _ (plain_z i o) (plain_z o i) (fun p => ?_) q).symm
        simp only [convert_z]; ext <;> simp only <;> field_simp
    · rfl
    · obtain ⟨i, zi, o, zo, rfl⟩ := xyz_shape ps (by rw [d3.2, decide_eq_true d3.1]; rfl)
      have x1 := hu i
      have x2 := hu o
      have x3 := hu zi
      have x4 := hu zo
      simp only [Rs.setIdx, Rs.idx, List.map_toArray, List.map_cons, List.map_nil, Int.toNat_zero, Int.toNat_one, List.setIfInBounds_toArray, List.set_cons_zero]
      simp
      refine (units_back M _ _ (plain_xyz i zi o zo) (plain_xyz o zo i zi) (fun p => ?_) q).symm
      simp only [convert_xyz]; ext <;> simp only <;> field_simp
    · rfl
  by_cases c3 : n = "set"
  · subst c3
    simp only
    rw [P.epoch]
  · iterate 6
      all_goals try split
      all_goals try first | rfl | exact absurd rfl c1 | exact absurd rfl c2 | exact absurd rfl c3

/-- The rules of `Plainly` hold for the steps of `model`, that meet all the others. -/
theorem model_plainly (u e : String → ℝ) : Plainly (model u e) where
  epoch i j ps := by funext q; simp [model]
  flip i j := by
    funext q
    have h : ¬ ∃ o, (#[⟨"order", "1,2,-3"⟩] : Array Param) = #[⟨"order", o⟩] ∧ knownOrder o := by
      rintro ⟨o, h1, h2⟩
      have : "1,2,-3" = o := by simpa using h1
      subst this
      simp [knownOrder] at h2
    simp only [model, h, dite_false, ite_true, ite_false, show ("axisswap" : String) ≠ "unitconvert" by decide]
  push ps := by funext q; simp [model]
  pop ps := by funext q; simp [model]
  noop i q := by simp [model]
  zero i ps q _ := by simp [model]

theorem cut1 (steps : Array Step) (n : ℕ) (h : n < steps.size) :
    ∃ s pre post, steps = (pre ++ s :: post).toArray ∧ pre.length = n := by
  refine ⟨steps[n], steps.toList.take n, steps.toList.drop (n + 1), ?_, by simp; omega⟩
  apply Array.toList_inj.mp
  have := List.take_append_drop n steps.toList
  rw [List.drop_eq_getElem_cons (by simpa using h)] at this
  simpa using this.symm

/-- `normalize_inverses` keeps the effect of the chain on every point. -/
theorem normalize_inverses_sound (hu : ∀ n, u n ≠ 0) (M : Meaning u e act) (P : Plainly act) (self : PipelineFormatter) (q : Pt) :
    run act (PipelineFormatter.normalize_inverses (α := ℝ) self).steps q = run act self.steps q := by
  unfold PipelineFormatter.normalize_inverses
  simp only [id_run, id_pure, id_bind]
  refine range_inv 0 (Int.ofNat self.steps.size) (by simp) self _
    (fun _ s => s.steps.size = self.steps.size ∧ run act s.steps q = run act self.steps q)
    (fun s => run act s.steps q = run act self.steps q) ⟨rfl, rfl⟩ (fun s h => h.2) ?_
  rintro i s h1 h2 ⟨hz, hr⟩
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h1
  have hn : n < s.steps.size := by rw [hz]; exact Int.ofNat_lt.mp h2
  obtain ⟨a, pre, post, ef, hl⟩ := cut1 s.steps n hn
  subst hl
  have ha : Rs.idx s.steps (pre.length : ℤ) = a := by rw [ef, at0]
  simp only [ha]
  by_cases c : a.inverted = true
  · refine Or.inr ⟨_, ite_eq_right (not_not.mpr c), by simp [Rs.setIdx, hz], ?_⟩
    rw [← hr]
    simp only [ef, set0]
    exact run_mid act pre [a] [normalize_inverse (α := ℝ) a] post (fun q => normalize_inverse_sound hu M P a c q) q
  · exact Or.inr ⟨_, ite_eq_left c, hz, hr⟩

theorem drop_noops_sound (hu : ∀ n, u n ≠ 0) (M : Meaning u e act) (P : Plainly act) (self : PipelineFormatter)
    (hs : self.steps.size < 1000000) (hn : ∀ s ∈ self.steps.toList, s.name = "noop" → s.params = #[]) (q : Pt) :
    run act (PipelineFormatter.drop_noops (α := ℝ) self).steps q = run act self.steps q := by
  unfold PipelineFormatter.drop_noops
  simp only [id_run, id_pure, id_bind]
  refine while_inv Rs.loopFuel (self, (0 : ℤ)) _
    (fun s => 0 ≤ s.2 ∧ s.2 ≤ s.1.steps.size ∧ s.1.steps.size ≤ self.steps.size ∧ run act s.1.steps q = run act self.steps q ∧
      ∀ x ∈ s.1.steps.toList, x.name = "noop" → x.params = #[])
    (fun s => run act s.1.steps q = run act self.steps q) (fun s => ((s.1.steps.size : ℤ) - s.2).toNat)
    ⟨le_rfl, by simp, le_rfl, rfl, hn⟩ (by simp only [Rs.loopFuel]; omega) ?_
  rintro - ⟨f, k⟩ ⟨h0, h1, h2, hr, hn⟩
  simp only at h0 h1 h2 hr hn ⊢
  by_cases c : k < Int.ofNat f.steps.size
  swap
  · exact Or.inl ⟨_, ite_eq_left c, hr⟩
  rw [ite_eq_right (not_not.mpr c)]
  have c' : k < (f.steps.size : ℤ) := c
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  obtain ⟨a, pre, post, ef, hl⟩ := cut1 f.steps n (by omega)
  subst hl
  have hz : f.steps.size = pre.length + (post.length + 1) := by rw [ef]; simp
  have ha : Rs.idx f.steps (pre.length : ℤ) = a := by rw [ef, at0]
  have hs1 (v : Step) : Rs.setIdx f.steps (pre.length : ℤ) v = (pre ++ v :: post).toArray := by rw [ef, set0]
  have he : f.steps.eraseIdxIfInBounds (pre.length : ℤ).toNat = (pre ++ post).toArray := by rw [ef, er0]
  have hf : f.steps.toList = pre ++ a :: post := by rw [ef]
  rw [hf] at hn
  simp only [ha, hs1, at0, set0, he]
  by_cases r : ((decide (a.name = "helmert") && zero_helmert (α := ℝ) a.params || f.optimize_units && identity_unitconvert (α := ℝ) a) ||
      decide (a.name = "noop") && decide (Int.ofNat f.steps.size > 1)) = true
  · refine Or.inr ⟨_, ite_eq_left r, ⟨h0, by simp, by simp; omega, ?_, ?_⟩, by simp; omega⟩
    · rw [← hr, ef]
      refine run_mid act pre [a] [] post (fun q => ?_) q
      simp only [List.foldl_cons, List.foldl_nil]
      obtain ⟨m, i, ps⟩ := a
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at r
      rcases r with (⟨rfl, r⟩ | ⟨-, r⟩) | ⟨rfl, -⟩
      · exact (P.zero i ps q r).symm
      · simp only [identity_unitconvert, Param.keyed, Bool.and_eq_true, decide_eq_true_eq] at r
        obtain ⟨⟨⟨⟨rfl, r1⟩, r2⟩, r3⟩, r4⟩ := r
        obtain ⟨⟨k, x⟩, ⟨k', y⟩, rfl⟩ := two ps r1
        simp only [idx0, idx1] at r2 r3 r4
        subst r2 r3 r4
        have hx := hu x
        have one (p : ℝ × ℝ × ℝ) : convert u #[⟨"xy_in", x⟩, ⟨"xy_out", x⟩] p = p := by
          simp only [convert_xy]; ext <;> simp only <;> field_simp
        cases i
        · rw [M.units _ rfl rfl (plain_xy x x)]; simp only [one]
        · rw [units_back M _ _ (plain_xy x x) (plain_xy x x) (fun p => by rw [one, one]), M.units _ rfl rfl (plain_xy x x)]; simp only [one]
      · have : ps = #[] := hn ⟨"noop", i, ps⟩ (by simp) rfl
        subst this
        exact (P.noop i q).symm
    · intro x hx
      simp only [List.mem_append] at hx
      exact hn x (by simp only [List.mem_append, List.mem_cons]; tauto)
  rw [ite_eq_right r]
  by_cases c1 : a.inverted = true ∧ a.name = "push"
  · refine Or.inr ⟨_, ite_eq_left c1, ⟨by simp only; omega, by simp, by simp; omega, ?_, ?_⟩, by simp; omega⟩
    · rw [← hr, ef]
      refine run_mid act pre [a] [⟨"pop", false, a.params⟩] post (fun q => ?_) q
      obtain ⟨m, i, ps⟩ := a
      simp only at c1
      obtain ⟨rfl, rfl⟩ := c1
      simp only [List.foldl_cons, List.foldl_nil, P.push]
    · intro x hx
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | hx
      · exact hn x (by simp [hx])
      · simp
      · exact hn x (by simp [hx])
  rw [ite_eq_right c1]
  by_cases c2 : a.inverted = true ∧ a.name = "pop"
  · refine Or.inr ⟨_, ite_eq_left c2, ⟨by simp only; omega, by simp, by simp; omega, ?_, ?_⟩, by simp; omega⟩
    · rw [← hr, ef]
      refine run_mid act pre [a] [⟨"push", false, a.params⟩] post (fun q => ?_) q
      obtain ⟨m, i, ps⟩ := a
      simp only at c2
      obtain ⟨rfl, rfl⟩ := c2
      simp only [List.foldl_cons, List.foldl_nil, P.pop]
    · intro x hx
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | hx
      · exact hn x (by simp [hx])
      · simp
      · exact hn x (by simp [hx])
  · refine Or.inr ⟨_, ite_eq_right c2, ⟨by simp only; omega, by simp only; omega, h2, hr, by rw [hf]; exact hn⟩, by simp only; omega⟩

end ProjModel.Gen.iso19111.pipeline.rules
