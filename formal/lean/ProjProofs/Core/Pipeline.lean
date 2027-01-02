import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.pipeline.s00

/-! # `iso19111::pipeline`: the simplifications keep the meaning -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.pipeline

open LotC

/-- The steps, one after the other, each with the meaning that `act` gives it. -/
def run {P : Type} (act : Step → P → P) (steps : Array Step) (p : P) : P := steps.toList.foldl (fun p s => act s p) p

/-- The number of the unit `key` in the parameters of a step; 1 when there is no such key. -/
noncomputable def unit (u : String → ℝ) (params : Array Param) (key : String) : ℝ :=
  ((params.toList.find? (fun q => q.key = key)).map (fun q => u q.value)).getD 1

/-- What `unitconvert` does to a point: `xy` and `z` in the units `in`, given in the units `out`. -/
noncomputable def convert (u : String → ℝ) (params : Array Param) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 * unit u params "xy_in" / unit u params "xy_out", p.2.1 * unit u params "xy_in" / unit u params "xy_out",
    p.2.2 * unit u params "z_in" / unit u params "z_out")

theorem two {β : Type} (x : Array β) (h : Int.ofNat x.size = 2) : ∃ a b, x = #[a, b] := by
  obtain ⟨l⟩ := x
  have h : l.length = 2 := Int.ofNat.inj h
  match l, h with
  | [a, b], _ => exact ⟨a, b, rfl⟩

theorem four {β : Type} (x : Array β) (h : Int.ofNat x.size = 4) : ∃ a b c d, x = #[a, b, c, d] := by
  obtain ⟨l⟩ := x
  have h : l.length = 4 := Int.ofNat.inj h
  match l, h with
  | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩

/-- A list cut at the pair that a rule looks at. -/
theorem cut (steps : Array Step) (prev : ℕ) (h : prev + 1 < steps.size) :
    ∃ pre post, steps = (pre ++ Rs.idx steps (prev : ℤ) :: Rs.idx steps ((prev : ℤ) + 1) :: post).toArray ∧ pre.length = prev := by
  refine ⟨steps.toList.take prev, steps.toList.drop (prev + 2), ?_, by simp; omega⟩
  apply Array.toList_inj.mp
  rw [idx_eq _ _ (by simp; omega), idx_eq _ _ (by omega)]
  have e1 : ((prev : ℤ)).toNat = prev := rfl
  have e2 : ((prev : ℤ) + 1).toNat = prev + 1 := rfl
  simp only [e1, e2]
  conv_lhs => rw [← List.take_append_drop prev steps.toList, List.drop_eq_getElem_cons (by simpa using by omega),
    List.drop_eq_getElem_cons (by simpa using h)]
  rfl

theorem run_cut {P : Type} (act : Step → P → P) (pre mid post : List Step) (p : P) :
    run act (pre ++ mid ++ post).toArray p = run act post.toArray (run act mid.toArray (run act pre.toArray p)) := by
  simp [run]

theorem delete_pair_eq (pre post : List Step) (a b : Step) :
    (delete_pair (α := ℝ) (pre ++ a :: b :: post).toArray (pre.length : ℤ)).2 = (pre ++ post).toArray := by
  unfold delete_pair
  simp only [id_run, id_pure, Rs.slice]
  have e2 : ((pre.length : ℤ) + 1 + 1).toNat = pre.length + 2 := rfl
  apply Array.toList_inj.mp
  simp [e2, List.extract_eq_take_drop, List.drop_append]
  rw [List.drop_eq_nil_of_le (by omega), List.nil_append, List.take_of_length_le (by omega)]

theorem merge_into_cur_eq (pre post : List Step) (a b : Step) (m : Array Param) :
    (merge_into_cur (α := ℝ) (pre ++ a :: b :: post).toArray (pre.length : ℤ) m).2 = (pre ++ { b with params := m } :: post).toArray := by
  unfold merge_into_cur
  have e1 : ((pre.length : ℤ) + 1).toNat = pre.length + 1 := rfl
  have i1 : Rs.idx (pre ++ a :: b :: post).toArray ((pre.length : ℤ) + 1) = b := by
    rw [idx_eq _ _ (by simp [e1])]; simp [e1, List.getElem_append]
  simp only [id_run, id_pure, i1, Rs.setIdx, e1]
  apply Array.toList_inj.mp
  simp [List.set_append, List.eraseIdx_append]

theorem keep_z_only_eq (pre post : List Step) (a b : Step) (i o : String) :
    (keep_z_only (α := ℝ) (pre ++ a :: b :: post).toArray (pre.length : ℤ) i o).2 =
      if i = o then (pre ++ post).toArray else (pre ++ { b with params := #[⟨"z_in", i⟩, ⟨"z_out", o⟩] } :: post).toArray := by
  unfold keep_z_only
  simp only [id_run, id_pure]
  split_ifs with h
  · exact delete_pair_eq pre post a b
  · exact merge_into_cur_eq pre post a b _

theorem pair_shape (ps : Array Param) (k1 k2 : String) (h : ((decide (Int.ofNat ps.size = 2) && Param.keyed (α := ℝ) (Rs.idx ps 0) k1) &&
    Param.keyed (α := ℝ) (Rs.idx ps 1) k2) = true) : ∃ i o, ps = #[⟨k1, i⟩, ⟨k2, o⟩] := by
  simp only [Param.keyed, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨q1, w1⟩, ⟨q2, w2⟩, rfl⟩ := two ps h.1.1
  simp only [idx0, idx1] at h
  obtain ⟨⟨-, rfl⟩, rfl⟩ := h
  exact ⟨w1, w2, rfl⟩

theorem xyz_shape (ps : Array Param) (h : (decide (Int.ofNat ps.size = 4) && unitconvert_xyz_keys (α := ℝ) ps) = true) :
    ∃ i zi o zo, ps = #[⟨"xy_in", i⟩, ⟨"z_in", zi⟩, ⟨"xy_out", o⟩, ⟨"z_out", zo⟩] := by
  simp only [unitconvert_xyz_keys, Param.keyed, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨q1, w1⟩, ⟨q2, w2⟩, ⟨q3, w3⟩, ⟨q4, w4⟩, rfl⟩ := four ps h.1
  simp only [idx0, idx1, idx2, idx3] at h
  obtain ⟨-, ⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
  exact ⟨w1, w2, w3, w4, rfl⟩

theorem convert_xy (u : String → ℝ) (i o : String) (p : ℝ × ℝ × ℝ) :
    convert u #[⟨"xy_in", i⟩, ⟨"xy_out", o⟩] p = (p.1 * u i / u o, p.2.1 * u i / u o, p.2.2) := by simp [convert, unit]
theorem convert_z (u : String → ℝ) (i o : String) (p : ℝ × ℝ × ℝ) :
    convert u #[⟨"z_in", i⟩, ⟨"z_out", o⟩] p = (p.1, p.2.1, p.2.2 * u i / u o) := by simp [convert, unit]
theorem convert_xyz (u : String → ℝ) (i zi o zo : String) (p : ℝ × ℝ × ℝ) :
    convert u #[⟨"xy_in", i⟩, ⟨"z_in", zi⟩, ⟨"xy_out", o⟩, ⟨"z_out", zo⟩] p = (p.1 * u i / u o, p.2.1 * u i / u o, p.2.2 * u zi / u zo) := by
  simp [convert, unit]

/-- The rules on two `unitconvert` steps side by side (a pair that cancels, or one step for two) give a pipeline that does the same
to every point, whatever the units and whatever the other steps do. -/
theorem unitconvert_rewrite_sound (act : Step → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (u : String → ℝ) (hu : ∀ name, u name ≠ 0)
    (hact : ∀ s : Step, s.name = "unitconvert" → s.inverted = false → act s = convert u s.params)
    (steps : Array Step) (prev : ℕ) (h : prev + 1 < steps.size) (p : ℝ × ℝ × ℝ) :
    run act (unitconvert_rewrite (α := ℝ) steps ((prev : ℤ) + 1)).2 p = run act steps p := by
  obtain ⟨pre, post, e, hl⟩ := cut steps prev h
  obtain ⟨a, ha⟩ : ∃ a, a = Rs.idx steps (prev : ℤ) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = Rs.idx steps ((prev : ℤ) + 1) := ⟨_, rfl⟩
  rw [← ha, ← hb] at e
  unfold unitconvert_rewrite
  simp only [add_sub_cancel_right, ← ha, ← hb]
  subst hl
  clear ha hb
  subst e
  have gone (f : ∀ q, act b (act a q) = q) : run act (pre ++ post).toArray p = run act (pre ++ a :: b :: post).toArray p := by
    simp [run, f]
  have one (m : Array Param) (f : ∀ q, act { b with params := m } q = act b (act a q)) :
      run act (pre ++ { b with params := m } :: post).toArray p = run act (pre ++ a :: b :: post).toArray p := by
    simp [run, f]
  by_cases c0 : ((a.name ≠ "unitconvert" ∨ b.name ≠ "unitconvert") ∨ a.inverted = true) ∨ b.inverted = true
  · rw [if_pos c0]; rfl
  rw [if_neg c0]
  push Not at c0
  obtain ⟨⟨⟨na, nb⟩, ia⟩, ib⟩ := c0
  have aa := hact a na (by simpa using ia)
  have ab := hact b nb (by simpa using ib)
  have am (m : Array Param) := hact { b with params := m } nb (by simpa using ib)
  simp only at am
  simp only [aa, ab] at gone one
  simp only [am] at one
  have i0 : Rs.idx (pre ++ a :: b :: post).toArray (pre.length : ℤ) = a := by
    rw [idx_eq _ _ (by simp)]; simp [List.getElem_append]
  have i1 : Rs.idx (pre ++ a :: b :: post).toArray ((pre.length : ℤ) + 1) = b := by
    have e1 : ((pre.length : ℤ) + 1).toNat = pre.length + 1 := rfl
    rw [idx_eq _ _ (by simp [e1])]; simp [e1, List.getElem_append]
  obtain ⟨an, ai, ap⟩ := a
  obtain ⟨bn, bi, bp⟩ := b
  simp only at gone one na nb ia ib ⊢
  by_cases c1 : xy_pair_cancels (α := ℝ) ⟨an, ai, ap⟩ ⟨bn, bi, bp⟩ "xy_in" "xy_out" = true ∨
      xy_pair_cancels (α := ℝ) ⟨an, ai, ap⟩ ⟨bn, bi, bp⟩ "z_in" "z_out" = true
  · rw [if_pos c1]
    simp only [id_run, id_pure, delete_pair_eq]
    refine gone ?_
    simp only [xy_pair_cancels, Param.keyed, Bool.and_eq_true, decide_eq_true_eq] at c1
    rcases c1 with ⟨⟨⟨⟨⟨⟨⟨s1, s2⟩, k1⟩, k2⟩, k3⟩, k4⟩, v1⟩, v2⟩ | ⟨⟨⟨⟨⟨⟨⟨s1, s2⟩, k1⟩, k2⟩, k3⟩, k4⟩, v1⟩, v2⟩ <;>
    · obtain ⟨⟨q1, w1⟩, ⟨q2, w2⟩, rfl⟩ := two ap s1
      obtain ⟨⟨q3, w3⟩, ⟨q4, w4⟩, rfl⟩ := two bp s2
      simp only [idx0, idx1] at k1 k2 k3 k4 v1 v2
      subst k1 k2 k3 k4 v1 v2
      intro q
      have h3 := hu w3
      have h4 := hu w4
      simp only [convert_xy, convert_z]
      ext <;> simp only <;> field_simp
  rw [if_neg c1]
  by_cases c2 : (Int.ofNat ap.size = 4 ∧ Int.ofNat bp.size = 4) ∧ xyz_pair_cancels (α := ℝ) ⟨an, ai, ap⟩ ⟨bn, bi, bp⟩ = true
  · rw [if_pos c2]
    simp only [id_run, id_pure, delete_pair_eq]
    refine gone ?_
    simp only [xyz_pair_cancels, Param.keyed, Bool.and_eq_true, decide_eq_true_eq] at c2
    obtain ⟨⟨s1, s2⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, v1⟩, v2⟩, v3⟩, v4⟩⟩ := c2
    obtain ⟨⟨q1, w1⟩, ⟨q2, w2⟩, ⟨q3, w3⟩, ⟨q4, w4⟩, rfl⟩ := four ap s1
    obtain ⟨⟨r1, x1⟩, ⟨r2, x2⟩, ⟨r3, x3⟩, ⟨r4, x4⟩, rfl⟩ := four bp s2
    simp only [idx0, idx1, idx2, idx3] at k1 k2 k3 k4 k5 k6 k7 k8 v1 v2 v3 v4
    subst k1 k2 k3 k4 k5 k6 k7 k8 v1 v2 v3 v4
    intro ⟨x, y, z⟩
    have h1 := hu x1
    have h2 := hu x2
    have h3 := hu x3
    have h4 := hu x4
    simp [convert, unit]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp
  rw [if_neg c2]
  clear c1 c2
  unfold unitconvert_merge
  simp only [add_sub_cancel_right, i0, i1]
  split_ifs with c1 c2 c3 c4 c5 c6 c7 c8 c9
  · obtain ⟨i, o, rfl⟩ := pair_shape _ _ _ c1.1
    obtain ⟨i', o', rfl⟩ := pair_shape _ _ _ c1.2
    simp only [id_run, id_pure, merge_into_cur_eq, idx0, idx1]
    exact one _ fun q => by simp only [convert_xy, convert_z, convert_xyz]
  · obtain ⟨i, o, rfl⟩ := pair_shape _ _ _ c2.1
    obtain ⟨i', o', rfl⟩ := pair_shape _ _ _ c2.2
    simp only [id_run, id_pure, merge_into_cur_eq, idx0, idx1]
    exact one _ fun q => by simp only [convert_xy, convert_z, convert_xyz]
  · obtain ⟨i, zi, o, zo, rfl⟩ := xyz_shape _ c3.1.1.1
    obtain ⟨i', o', rfl⟩ := pair_shape _ _ _ c3.1.1.2
    have v1 := c3.1.2
    have v2 := c3.2
    simp only [idx0, idx1, idx2, idx3] at v1 v2
    subst v1 v2
    have h1 := hu i
    have h2 := hu o
    simp only [id_run, id_pure, keep_z_only_eq, idx0, idx1, idx2, idx3]
    split_ifs with z
    · subst z
      have h3 := hu zi
      exact gone fun q => by simp only [convert_xy, convert_z, convert_xyz]; ext <;> simp only <;> field_simp
    · exact one _ fun q => by simp only [convert_xy, convert_z, convert_xyz]; ext <;> simp only <;> field_simp
  · obtain ⟨i, zi, o, zo, rfl⟩ := xyz_shape _ c4.1.1.1
    obtain ⟨i', o', rfl⟩ := pair_shape _ _ _ c4.1.1.2
    have v1 := c4.1.2
    have v2 := c4.2
    simp only [idx0, idx1, idx2, idx3] at v1 v2
    subst v1 v2
    have h1 := hu i
    have h2 := hu o
    simp only [id_run, id_pure, keep_z_only_eq, idx0, idx1, idx2, idx3]
    split_ifs with z
    · subst z
      have h3 := hu zi
      exact gone fun q => by simp only [convert_xy, convert_z, convert_xyz]; ext <;> simp only <;> field_simp
    · exact one _ fun q => by simp only [convert_xy, convert_z, convert_xyz]; ext <;> simp only <;> field_simp
  · obtain ⟨i, zi, o, zo, rfl⟩ := xyz_shape _ c5.1.1
    obtain ⟨i', o', rfl⟩ := pair_shape _ _ _ c5.1.2
    have v1 := c5.2
    simp only [idx0, idx1, idx2, idx3] at v1
    subst v1
    have h1 := hu zo
    simp only [id_run, id_pure, merge_into_cur_eq, idx0, idx1, idx2, idx3]
    exact one _ fun q => by simp only [convert_xy, convert_z, convert_xyz]; ext <;> simp only <;> field_simp
  · obtain ⟨i', o', rfl⟩ := pair_shape _ _ _ c6.1.1
    obtain ⟨i, zi, o, zo, rfl⟩ := xyz_shape _ c6.1.2
    have v1 := c6.2
    simp only [idx0, idx1, idx2, idx3] at v1
    subst v1
    have h1 := hu o'
    simp only [id_run, id_pure, merge_into_cur_eq, idx0, idx1, idx2, idx3]
    exact one _ fun q => by simp only [convert_xy, convert_z, convert_xyz]; ext <;> simp only <;> field_simp
  · obtain ⟨i, zi, o, zo, rfl⟩ := xyz_shape _ c7.1.1
    obtain ⟨i', o', rfl⟩ := pair_shape _ _ _ c7.1.2
    have v1 := c7.2
    simp only [idx0, idx1, idx2, idx3] at v1
    subst v1
    have h1 := hu o
    simp only [id_run, id_pure, merge_into_cur_eq, idx0, idx1, idx2, idx3]
    exact one _ fun q => by simp only [convert_xy, convert_z, convert_xyz]; ext <;> simp only <;> field_simp
  · obtain ⟨i, zi, o, zo, rfl⟩ := xyz_shape _ c8.1.1.1
    obtain ⟨i', zi', o', zo', rfl⟩ := xyz_shape _ c8.1.1.2
    have v1 := c8.1.2
    have v2 := c8.2
    simp only [idx0, idx1, idx2, idx3] at v1 v2
    subst v1 v2
    have h1 := hu o
    have h2 := hu zi'
    simp only [id_run, id_pure, merge_into_cur_eq, idx0, idx1, idx2, idx3]
    exact one _ fun q => by simp only [convert_xy, convert_z, convert_xyz]; ext <;> simp only <;> field_simp
  · obtain ⟨i, zi, o, zo, rfl⟩ := xyz_shape _ c9.1.1.1
    obtain ⟨i', zi', o', zo', rfl⟩ := xyz_shape _ c9.1.1.2
    have v1 := c9.1.2
    have v2 := c9.2
    simp only [idx0, idx1, idx2, idx3] at v1 v2
    subst v1 v2
    have h1 := hu i'
    have h2 := hu zi
    simp only [id_run, id_pure, merge_into_cur_eq, idx0, idx1, idx2, idx3]
    exact one _ fun q => by simp only [convert_xy, convert_z, convert_xyz]; ext <;> simp only <;> field_simp
  · rfl

/-- What `swap_omitted_directions` does to one parameter. -/
noncomputable def swapParam (p : Param) : Param :=
  if Param.is (α := ℝ) p "omit_fwd" "" = true then { p with key := "omit_inv" }
  else if Param.is (α := ℝ) p "omit_inv" "" = true then { p with key := "omit_fwd" } else p

theorem swapParam_swapParam (p : Param) : swapParam (swapParam p) = p := by
  obtain ⟨k, v⟩ := p
  unfold swapParam Param.is
  by_cases h1 : k = "omit_fwd" ∧ v = ""
  · obtain ⟨rfl, rfl⟩ := h1; decide
  · by_cases h2 : k = "omit_inv" ∧ v = ""
    · obtain ⟨rfl, rfl⟩ := h2; decide
    · simp [h1, h2]

/-- The loop over the parameters changes each of them, and nothing else. -/
theorem swap_omitted_directions_eq (s : Step) :
    swap_omitted_directions (α := ℝ) s = { s with params := s.params.map swapParam } := by
  unfold swap_omitted_directions
  simp only [id_bind, id_pure]
  refine range_inv 0 (Int.ofNat s.params.size) (by simp) s _
    (fun i r => r.name = s.name ∧ r.inverted = s.inverted ∧ r.params.size = s.params.size ∧
      ∀ (k : ℕ) (h : k < s.params.size) (h' : k < r.params.size),
        r.params[k] = if (k : ℤ) < i then swapParam s.params[k] else s.params[k])
    (fun r => r = { s with params := s.params.map swapParam }) ⟨rfl, rfl, rfl, fun k h h' => by simp⟩ ?_ ?_
  · rintro ⟨n, i, ps⟩ ⟨h1, h2, h3, h4⟩
    simp only at h1 h2 h3 h4
    subst h1 h2
    congr 1
    apply Array.ext
    · simpa using h3
    · intro k k1 k2
      have k3 : k < s.params.size := h3 ▸ k1
      rw [h4 k k3 k1, if_pos (by simpa using k3), Array.getElem_map]
  · rintro i ⟨n, b, ps⟩ i0 i1 ⟨h1, h2, h3, h4⟩
    simp only at h1 h2 h3 h4
    right
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le i0
    have js : j < s.params.size := by simpa using i1
    have jp : j < ps.size := h3 ▸ js
    have cur : Rs.idx ps (j : ℤ) = s.params[j] := by
      have := h4 j js jp
      simp only [lt_irrefl, if_false] at this
      simp [Rs.idx, Array.getD, jp, this]
    refine ⟨⟨n, b, Rs.setIdx ps (j : ℤ) (swapParam s.params[j])⟩, ?_, h1, h2, by simpa [Rs.setIdx] using h3, ?_⟩
    · rw [cur]
      unfold swapParam
      split_ifs <;> try rfl
      have : Rs.setIdx ps (j : ℤ) s.params[j] = ps := by
        rw [← cur]
        apply Array.ext
        · simp [Rs.setIdx]
        · intro k k1 k2
          show (ps.setIfInBounds j (ps.getD j default))[k]'(by simpa using k2) = ps[k]
          rw [Array.getElem_setIfInBounds (by simpa using k2)]
          split_ifs with e
          · subst e; simp [Array.getD, k2]
          · rfl
      rw [this]
    · intro k k1 k2
      have kp : k < ps.size := h3 ▸ k1
      show (ps.setIfInBounds j (swapParam s.params[j]))[k]'(by simpa using kp) = _
      rw [Array.getElem_setIfInBounds (by simpa using kp)]
      by_cases e : j = k
      · subst e; rw [if_pos rfl, if_pos (by omega)]
      · rw [if_neg e, h4 k k1 kp]
        by_cases l : (k : ℤ) < j
        · rw [if_pos l, if_pos (by omega)]
        · rw [if_neg l, if_neg (by omega)]

/-- What `Pipeline::inverse` does to one step. -/
noncomputable def invertStep (s : Step) : Step :=
  if s.inverted = false ∧ (s.name = "push" ∨ s.name = "pop") then
    ⟨if s.name = "push" then "pop" else "push", false, s.params.map swapParam⟩
  else ⟨s.name, !s.inverted, s.params.map swapParam⟩

theorem Pipeline.inverse_eq (a : Pipeline) : Pipeline.inverse (α := ℝ) a = ⟨a.steps.reverse.map invertStep⟩ := by
  obtain ⟨steps⟩ := a
  unfold Pipeline.inverse
  simp only [Pipeline.mk.injEq]
  congr 1
  funext ⟨n, i, ps⟩
  simp only [swap_omitted_directions_eq, id_run, id_pure, id_bind, invertStep]
  by_cases c1 : n = "push"
  · subst c1; cases i <;> simp
  · by_cases c2 : n = "pop"
    · subst c2; cases i <;> simp
    · have m : (match n with | "push" | "pop" => true | _ => false) = false := by split <;> simp_all
      simp [m, c1, c2]

/-- The inverse of the inverse of a pipeline is the pipeline, but for a step written `+inv +proj=push`, which becomes the
`+proj=pop` that it is. -/
theorem Pipeline.inverse_inverse (a : Pipeline) (h : ∀ s ∈ a.steps, s.name = "push" ∨ s.name = "pop" → s.inverted = false) :
    Pipeline.inverse (α := ℝ) (Pipeline.inverse (α := ℝ) a) = a := by
  have ss (ps : Array Param) : (ps.map swapParam).map swapParam = ps := by
    rw [Array.map_map]
    have : swapParam ∘ swapParam = id := funext swapParam_swapParam
    rw [this, Array.map_id]
  have gg : ∀ s : Step, (s.name = "push" ∨ s.name = "pop" → s.inverted = false) → invertStep (invertStep s) = s := by
    rintro ⟨n, i, ps⟩ hs
    simp only at hs
    by_cases c1 : n = "push"
    · subst c1; have := hs (Or.inl rfl); subst this; simp [invertStep, ss]
    · by_cases c2 : n = "pop"
      · subst c2; have := hs (Or.inr rfl); subst this; simp [invertStep, ss]
      · simp [invertStep, c1, c2, ss]
  rw [Pipeline.inverse_eq, Pipeline.inverse_eq]
  obtain ⟨steps⟩ := a
  simp only [Pipeline.mk.injEq]
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [Array.getElem_map, Array.getElem_reverse, Array.size_reverse, Array.size_map]
    have : steps.size - 1 - (steps.size - 1 - i) = i := by omega
    simp only [this]
    exact gg _ (h _ (Array.getElem_mem h2))

end ProjModel.Gen.iso19111.pipeline
