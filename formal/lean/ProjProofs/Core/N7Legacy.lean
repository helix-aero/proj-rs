import ProjProofs.LemmasC
import ProjModel.Gen.crs.s15

/-! # `legacy::wrap` and `framed::wrap`: what is put around a step -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace ProjModel.Gen.engine

open LotC

theorem n7_peel_e {β ε : Type} {c : Prop} [Decidable c] {x y : Except ε β} {r : β} {e : ε} (h : (if c then x else y) = .ok r) (hx : x = .error e) : ¬ c ∧ y = .ok r := by
  split_ifs at h with k
  · rw [hx] at h; cases h
  · exact ⟨k, h⟩

/-- The datum shift of a `+towgs84`: there is none exactly when every number is zero and the ellipsoid is that of WGS 84; when there is
one, it has a Helmert exactly when a number is not zero. A text that is not a list of numbers is refused. For any depth of calls. -/
theorem n7_datum_cart (rec' : Unit → Gen.crs.ignf_definition.Cycle ℝ) (params : Params) (frame : Frame ℝ) (o : Option (legacy.DatumCart ℝ))
    (h : legacy.datum_cart.once rec' params frame = .ok o) :
    ∃ v, datum_ops.towgs84_values (α := ℝ) ((Params.text (α := ℝ) params "towgs84").getD "") = .ok v ∧
      (o = none ↔ (∀ x ∈ v, x = 0) ∧ legacy.wgs84_earth frame.earth = true) ∧
      ∀ d, o = some d → (d.helmert = none ↔ ∀ x ∈ v, x = 0) := by
  unfold legacy.datum_cart.once at h
  obtain ⟨v, h1, h⟩ := bind_eq_ok h
  have z : (v.all fun x => decide (Num.eq x (0.0 : ℝ))) = true ↔ ∀ x ∈ v, x = 0 := by
    rw [Array.all_eq_true']; simp only [num_eq, decide_eq_true_eq]; norm_num
  refine ⟨v, h1, ?_⟩
  simp only [except_pure] at h
  by_cases c : (v.all fun x => decide (Num.eq x (0.0 : ℝ))) = true
  · have c' := z.mp c
    by_cases w : legacy.wgs84_earth frame.earth = true
    · rw [if_pos ⟨c, w⟩] at h; cases h
      exact ⟨by simp only [w, and_true, true_iff]; exact c', fun d e => by cases e⟩
    · rw [if_neg (fun k => w k.2), if_pos c] at h
      obtain ⟨a, -, h⟩ := bind_eq_ok h
      obtain ⟨b, -, h⟩ := bind_eq_ok h
      cases h
      exact ⟨by simp [w], fun d e => by cases e; simp only [true_iff]; exact c'⟩
  · have c' : ¬ ∀ x ∈ v, x = 0 := fun k => c (z.mpr k)
    rw [if_neg (fun k => c k.1), if_neg c] at h
    obtain ⟨m, -, h⟩ := bind_eq_ok h
    obtain ⟨a, -, h⟩ := bind_eq_ok h
    obtain ⟨b, -, h⟩ := bind_eq_ok h
    cases h
    exact ⟨by simp only [reduceCtorEq, false_iff]; exact fun k => c' k.1, fun d e => by cases e; simp only [reduceCtorEq, false_iff]; exact c'⟩

/-- What is put around a step that has old words. `axisswap` is left alone. Any other step gets a horizontal grid exactly when
`nadgrids` is there, a geoid grid exactly when `geoidgrids` is there, an axis swap exactly when `axis` is not `enu`; a grid wins over
`towgs84`, which is never used on `geocent`; and the origin and the prime meridian are taken out of the frame of the old words. For any
depth of calls. -/
theorem n7_legacy_wrap (rec' : Unit → Gen.crs.ignf_definition.Cycle ℝ) (name : String) (inner step : Step ℝ) (params : Params) (frame : Frame ℝ)
    (h : legacy.wrap.once rec' name inner params frame = .ok step) :
    (name = "axisswap" ∧ step = inner) ∨ name ≠ "axisswap" ∧ ∃ l : legacy.Legacy ℝ, step = legacy.Legacy.toStep l ∧ l.inner = inner ∧
      (l.horizontal.isSome = true ↔ Params.flag (α := ℝ) params "nadgrids" = true) ∧
      (l.datum.isSome = true → Params.flag (α := ℝ) params "nadgrids" = false ∧ Params.flag (α := ℝ) params "towgs84" = true ∧ name ≠ "geocent") ∧
      (l.vertical.isSome = true ↔ Params.flag (α := ℝ) params "geoidgrids" = true) ∧
      (l.axis.isSome = true ↔ ∃ t, Params.text (α := ℝ) params "axis" = some t ∧ t ≠ "enu") ∧
      l.entry.lam0 = 0 ∧ l.entry.from_greenwich = 0 ∧ l.in_kind = inner.input_kind ∧ l.out_kind = inner.output_kind := by
  unfold legacy.wrap.once at h
  rcases ite_eq_iff.mp h with ⟨n1, h1⟩ | ⟨n1, h1⟩
  on_goal 1 =>
    clear h
    obtain ⟨-, h⟩ := n7_peel_e h1 rfl
    clear h1
    obtain ⟨hz, -, h1⟩ := bind_eq_ok h
  all_goals
    clear h
    rcases ite_eq_iff.mp h1 with ⟨n2, h⟩ | ⟨n2, h⟩
    on_goal 1 => replace h := bind_eq_ok h; obtain ⟨dt, -, h⟩ := h
    all_goals
      clear h1
      rcases ite_eq_iff.mp h with ⟨n3, h1⟩ | ⟨n3, h1⟩
      on_goal 1 =>
        clear h
        obtain ⟨-, h⟩ := n7_peel_e h1 rfl
        clear h1
        obtain ⟨vt, -, h1⟩ := bind_eq_ok h
      all_goals
        clear h
        cases ax : Params.text (α := ℝ) params "axis" with
        | none =>
          rw [ax] at h1
          rcases ite_eq_iff.mp h1 with ⟨n5, h⟩ | ⟨n5, h⟩
          · clear h1; cases h; exact Or.inl ⟨n5, rfl⟩
          · clear h1; cases h
            exact Or.inr ⟨n5, _, rfl, rfl, by simp [n1], by simp_all, by simp [n3], by simp, by norm_num, by norm_num, rfl, rfl⟩
        | some t =>
          rw [ax] at h1
          rcases ite_eq_iff.mp h1 with ⟨n4, h⟩ | ⟨n4, h⟩
          on_goal 2 => replace h := bind_eq_ok h; obtain ⟨sw, -, h⟩ := h
          all_goals
            clear h1
            rcases ite_eq_iff.mp h with ⟨n5, h1⟩ | ⟨n5, h1⟩
            · clear h; cases h1; exact Or.inl ⟨n5, rfl⟩
            · clear h; cases h1
              exact Or.inr ⟨n5, _, rfl, rfl, by simp [n1], by simp_all, by simp [n3], by simp [n4], by norm_num, by norm_num, rfl, rfl⟩

end ProjModel.Gen.engine
