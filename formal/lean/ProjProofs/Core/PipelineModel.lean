import ProjProofs.Core.PipelineGrids

/-! # `iso19111::pipeline`: the rules asked of the steps can all be met -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.pipeline.rules

open LotC Classical

noncomputable def convertBack (u : String → ℝ) (ps : Array Param) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 * unit u ps "xy_out" / unit u ps "xy_in", p.2.1 * unit u ps "xy_out" / unit u ps "xy_in",
    p.2.2 * unit u ps "z_out" / unit u ps "z_in")

/-- Real unit, axis, stack and epoch steps; every other step leaves the point, but for a leading `axis=swu`. -/
noncomputable def model (u e : String → ℝ) (s : Step) (q : Pt) : Pt :=
  if s.name = "unitconvert" then (if s.inverted = true then convertBack u s.params q.1 else convert u s.params q.1, q.2)
  else if s.name = "axisswap" then
    if h : ∃ o, s.params = #[⟨"order", o⟩] ∧ knownOrder o then (if s.inverted = true then axisBack h.choose q.1 else axis h.choose q.1, q.2) else q
  else if s.name = "push" ∧ s.inverted = false ∨ s.name = "pop" ∧ s.inverted = true then s.params.toList.foldl (fun q p => pushOne p.key q) q
  else if s.name = "pop" ∨ s.name = "push" then s.params.toList.foldl (fun q p => popOne p.key q) q
  else if s.name = "set" then
    if ∃ v, s.params = #[⟨"v_4", v⟩] ∨ s.params = #[⟨"v_4", v⟩, ⟨"omit_inv", ""⟩] then (q.1, e (Rs.idx s.params 0).value, q.2.2) else q
  else if s.name = "tmerc" then
    (if (s.params.toList.takeWhile fun p => decide (p = ⟨"axis", "swu"⟩)).length % 2 = 1 then axis "-2,-1" q.1 else q.1, q.2)
  else q

theorem unit_ne (u : String → ℝ) (hu : ∀ n, u n ≠ 0) (ps : Array Param) (k : String) : unit u ps k ≠ 0 := by
  unfold unit
  cases ps.toList.find? _ with
  | none => simp
  | some p => simpa using hu p.value

theorem model_meaning (u e : String → ℝ) (hu : ∀ n, u n ≠ 0) : Meaning u e (model u e) where
  units s h1 h2 _ q := by simp [model, h1, h2]
  units_xy s h q := by
    simp only [model, false_and, or_self, h, ite_true, axis21, convert, convertBack]
    split_ifs <;> rfl
  axes s o h1 h2 h3 q := by
    have h : ∃ o, s.params = #[⟨"order", o⟩] ∧ knownOrder o := ⟨o, h2, h3⟩
    have he : h.choose = o := by
      have := h2.symm.trans h.choose_spec.1
      simpa using this.symm
    simp only [model, false_and, or_self, h1, show ("axisswap" : String) ≠ "unitconvert" by decide, ite_false, ite_true, h, dite_true, he]
    split_ifs <;> rfl
  push s k v h1 h2 h3 q := by simp [model, h1, h2, h3]
  pop s k v h1 h2 h3 q := by simp [model, h1, h2, h3]
  longlat s v h1 _ q := by simp [model, h1]
  epoch s v h1 _ h3 q := by
    have h : ∃ v, s.params = #[⟨"v_4", v⟩] ∨ s.params = #[⟨"v_4", v⟩, ⟨"omit_inv", ""⟩] := ⟨v, h3⟩
    have hv : (Rs.idx s.params 0).value = v := by rcases h3 with h | h <;> rw [h] <;> rfl
    simp only [model, false_and, or_self, h1, show ("set" : String) ≠ "unitconvert" by decide, show ("set" : String) ≠ "axisswap" by decide,
      show ("set" : String) ≠ "push" by decide, show ("set" : String) ≠ "pop" by decide, ite_false, ite_true, h, hv]
  no_epoch s v h1 _ h3 q := by simp [model, h1, h3]
  undo a b hn hp hi h1 h2 h3 q := by
    obtain ⟨n, i, ps⟩ := a
    obtain ⟨m, j, ps'⟩ := b
    simp only at hn hp hi h1 h2 h3
    subst hn hp
    by_cases c1 : n = "unitconvert"
    · subst c1
      have x1 := unit_ne u hu ps "xy_in"
      have x2 := unit_ne u hu ps "xy_out"
      have x3 := unit_ne u hu ps "z_in"
      have x4 := unit_ne u hu ps "z_out"
      cases i <;> cases j <;> simp only [model, false_and, or_self, ite_true, ite_false, Bool.false_eq_true, convert, convertBack] at hi ⊢ <;>
        first
        | exact absurd rfl hi
        | (ext <;> simp only <;> field_simp)
    by_cases c2 : n = "axisswap"
    · subst c2
      simp only [model, false_and, or_self, c1, ite_false, ite_true]
      split_ifs with h x y z <;> first
        | rfl
        | (simp_all; done)
        | (cases i <;> cases j <;> simp_all [axisBack_axis]; done)
        | skip
      all_goals
        rcases h.choose_spec.2 with k | k | k | k | k <;> rw [k] <;> simp [axis, axisBack]
    by_cases c3 : n = "tmerc"
    · subst c3
      simp only [model, false_and, or_self, c1, c2, h1, h2, h3, ite_false, ite_true]
      split_ifs
      · rw [south_west_twice]
      · rfl
    · simp only [model, false_and, or_self, c1, c2, c3, h1, h2, h3, ite_false]

theorem model_grids (u e : String → ℝ) : Grids (model u e) where
  h i g := ⟨fun x y => (x, y), fun q => by simp [model]⟩
  v i ps := ⟨fun _ _ z => z, fun q => by simp [model]⟩
  keep i g := by funext q; simp [model]
  skip i g q := by simp [model]
  push v w q := by simp [model]
  pop v w q := by simp [model]

theorem model_south_west (u e : String → ℝ) : SouthWest (model u e) "tmerc" := by
  intro ps q
  have t : (#[⟨"axis", "swu"⟩] ++ ps : Array Param).toList = ⟨"axis", "swu"⟩ :: ps.toList := by simp
  simp only [model, false_and, or_self, t, List.takeWhile_cons, decide_true, ite_true, List.length_cons,
    show ("tmerc" : String) ≠ "unitconvert" by decide, show ("tmerc" : String) ≠ "axisswap" by decide, show ("tmerc" : String) ≠ "push" by decide,
    show ("tmerc" : String) ≠ "pop" by decide, show ("tmerc" : String) ≠ "set" by decide, ite_false]
  rcases Nat.mod_two_eq_zero_or_one (List.takeWhile (fun p => decide (p = (⟨"axis", "swu"⟩ : Param))) ps.toList).length with h | h
  · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), south_west_twice]

end ProjModel.Gen.iso19111.pipeline.rules
