import ProjProofs.LemmasC
import ProjModel.Gen.projections.conversions.s02

/-! # The time units of `unitconvert` and the resolution of unit names -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.projections.conversions

open LotC

/-- The units that are linear in the MJD, without calendar walking. -/
def TimeUnit.Linear (u : Option TimeUnit) : Prop := u = none ∨ u = some .Mjd ∨ u = some .GpsWeek

theorem gps_week_to_mjd (w : ℝ) :
    TimeUnit.to_mjd .GpsWeek w = some (44244 + 7 * w) ∧ TimeUnit.leave_mjd .GpsWeek (44244 + 7 * w) = some w ∧
      ∀ m : ℝ, ∃ v, TimeUnit.leave_mjd .GpsWeek m = some v ∧ TimeUnit.to_mjd .GpsWeek v = some m := by
  have e1 : (44244.0 : ℝ) = 44244 := by norm_num
  have e2 : (7.0 : ℝ) = 7 := by norm_num
  simp only [TimeUnit.to_mjd, TimeUnit.leave_mjd, num_add, num_mul, num_div, num_sub, num_ofScientific, e1, e2]
  refine ⟨by congr 1; ring, by congr 1; ring, fun m => ⟨_, rfl, by congr 1; ring⟩⟩

theorem convert_time_inverse_swaps (α : Type) [Num α] (t : α) (a b : Option TimeUnit) :
    convert_time_inverse t a b = convert_time t b a := rfl

/-- A time that is not finite is kept as it is, both ways. -/
theorem convert_time_kept (α : Type) [Num α] (t : α) (a b : Option TimeUnit) (h : Num.isFinite t = false) :
    convert_time t a b = .ok t ∧ convert_time_inverse t a b = .ok t := by
  unfold convert_time_inverse convert_time
  rw [ite_eq_left (by rw [h]; decide), ite_eq_left (by rw [h]; decide)]
  exact ⟨rfl, rfl⟩

private theorem okOr_some {β ε : Type} (v : β) (e : ε) : Rs.okOr (some v) e = .ok v := rfl

private theorem okOr_none {β ε : Type} (e : ε) : Rs.okOr (none : Option β) e = .error e := rfl

/-- Through the modified Julian date; a date without its hour first rounds to the day of the unit it comes from. -/
theorem convert_time_eq (α : Type) [Num α] (t : α) (a b : Option TimeUnit) (h : Num.isFinite t = true) :
    convert_time t a b =
      Rs.okOr ((a.elim (some t) (fun u => TimeUnit.to_mjd u t)).bind fun m => b.elim (some m) fun u => TimeUnit.leave_mjd u
        (if u = .Yyyymmdd then m + (a.map TimeUnit.day_rounding).getD 0.0 else m)) .OutsideDomain := by
  unfold convert_time
  rw [ite_eq_right (not_not.2 h)]
  rcases a with _ | v
  · rcases b with _ | u
    · rfl
    · cases u <;> simp only [Option.elim_none, Option.elim_some, Option.bind_some, Option.map_none, Option.getD_none, reduceCtorEq,
        if_true, if_false, bind, Except.bind, pure, Except.pure] <;> generalize Rs.okOr _ _ = r <;> cases r <;> rfl
  · cases hv : TimeUnit.to_mjd v t with
    | none => simp only [hv, Option.elim_some, Option.bind_none, okOr_some, okOr_none, bind, Except.bind]
    | some m =>
      rcases b with _ | u
      · simp only [hv, Option.elim_some, Option.elim_none, Option.bind_some, okOr_some, okOr_none, bind, Except.bind, pure, Except.pure]
      · cases u <;> simp only [hv, Option.elim_some, Option.bind_some, Option.map_some, Option.getD_some, reduceCtorEq, if_true,
          if_false, okOr_some, okOr_none, bind, Except.bind, pure, Except.pure] <;> generalize Rs.okOr _ _ = r <;> cases r <;> rfl

theorem convert_time_round_trip (t : ℝ) (a b : Option TimeUnit) (ha : TimeUnit.Linear a) (hb : TimeUnit.Linear b) :
    ∃ m, convert_time t a b = .ok m ∧ convert_time_inverse m a b = .ok t := by
  have m1 (x : ℝ) : TimeUnit.to_mjd .Mjd x = some x := rfl
  have m2 (x : ℝ) : TimeUnit.leave_mjd .Mjd x = some x := rfl
  have g1 (x : ℝ) := (gps_week_to_mjd x).1
  have g2 (x : ℝ) : TimeUnit.leave_mjd .GpsWeek x = some ((x - 44244) / 7) := by
    have := (gps_week_to_mjd ((x - 44244) / 7)).2.1
    rwa [show 44244 + 7 * ((x - 44244) / 7) = x by ring] at this
  simp only [convert_time_inverse_swaps]
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    (rw [convert_time_eq _ _ _ _ rfl]
     simp only [Option.elim_none, Option.elim_some, reduceCtorEq, ite_false, m1, m2, g1, g2, Option.bind_some, Rs.okOr]
     refine ⟨_, rfl, ?_⟩
     rw [convert_time_eq _ _ _ _ rfl]
     simp only [Option.elim_none, Option.elim_some, reduceCtorEq, ite_false, m1, m2, g1, g2, Option.bind_some, Rs.okOr, Except.ok.injEq]
     try ring)

/-- Four spellings, nothing else. -/
theorem parse_iff (α : Type) [Num α] (s : String) (u : TimeUnit) :
    TimeUnit.parse (α := α) s = some u ↔
      s = (match u with | .Mjd => "mjd" | .DecimalYear => "decimalyear" | .GpsWeek => "gps_week" | .Yyyymmdd => "yyyymmdd") := by
  unfold TimeUnit.parse
  constructor
  · split <;> intro h <;> cases h <;> rfl
  · rintro rfl; cases u <;> rfl

theorem parse_time_ok_iff (α : Type) [Num α] (p : Gen.engine.Params) (key : String) (r : Option TimeUnit) :
    parse_time (α := α) p key = .ok r ↔
      (r = none ∧ Gen.engine.Params.text (α := α) p key = none ∧ Gen.engine.Params.flag (α := α) p key = false) ∨
      (∃ s u, r = some u ∧ Gen.engine.Params.text (α := α) p key = some s ∧ TimeUnit.parse (α := α) s = some u) := by
  unfold parse_time
  cases ht : Gen.engine.Params.text (α := α) p key with
  | none =>
    cases hf : Gen.engine.Params.flag (α := α) p key <;>
      simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure, eq_comm]
  | some s =>
    cases hp : TimeUnit.parse (α := α) s with
    | none => simp [Rs.okOr, hp]
    | some u =>
      simp only [hp, Option.map_some, Rs.okOr, Except.ok.injEq, reduceCtorEq, false_and, false_or, and_false, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨s, u, rfl, rfl, hp⟩
      · rintro ⟨s', u', rfl, rfl, h'⟩; rw [hp] at h'; cases h'; rfl

theorem same_family_ok_iff (α : Type) [Num α] (l r : Option Bool) (key : String) :
    same_family (α := α) l r key = .ok () ↔ ∀ a b, l = some a → r = some b → a = b := by
  unfold same_family
  rcases l with _ | a <;> rcases r with _ | b <;> simp [pure, Except.pure, bind, Except.bind]

/-- A name outside the table is a number, and only zero or a non-number is refused. -/
theorem resolve_unit_ok_iff (text key : String) :
    (∃ r : Resolved ℝ, resolve_unit text key = .ok r) ↔
      (∃ u ∈ named_units (α := ℝ), u.id' = text) ∨ ∃ f : ℝ, Gen.engine.proj_number text = some f ∧ f ≠ 0 := by
  unfold resolve_unit
  cases h : (named_units (α := ℝ)).find? (fun u => decide (u.id' = text)) with
  | some u =>
    have hm := Array.mem_of_find?_eq_some h
    have hp := Array.find?_some h
    simp only [decide_eq_true_eq] at hp
    simp only [pure, Except.pure]
    exact ⟨fun _ => .inl ⟨u, hm, hp⟩, fun _ => ⟨_, rfl⟩⟩
  | none =>
    have hn : ¬ ∃ u ∈ named_units (α := ℝ), u.id' = text := by
      rintro ⟨u, hm, e⟩
      have := Array.find?_eq_none.mp h u hm
      simp [e] at this
    simp only [hn, false_or]
    cases hf : Gen.engine.proj_number (α := ℝ) text with
    | none => simp [hf, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure]
    | some f =>
      have z : (0.0 : ℝ) = 0 := by norm_num
      have o : (1.0 : ℝ) = 1 := by norm_num
      by_cases h0 : f = 0 <;>
        simp [hf, h0, z, o, num_eq, num_div, num_ofScientific, throw, throwThe, MonadExceptOf.throw, bind, Except.bind,
          pure, Except.pure]

theorem take_scale_ne_zero (p : Gen.engine.Params) (key : String) (r : Resolved ℝ)
    (h : take_scale p key = .ok (some r)) : r.factor ≠ 0 := by
  unfold take_scale at h
  cases hf : Gen.engine.Params.flag (α := ℝ) p key
  · simp [hf, pure, Except.pure] at h
  · simp only [hf, not_true, if_false, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i v hv
      simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
      subst h
      unfold resolve_unit at hv
      split at hv
      · rename_i u hu
        simp only [pure, Except.pure, Except.ok.injEq] at hv
        have hm := Array.mem_of_find?_eq_some hu
        subst hv
        have : ∀ u ∈ named_units (α := ℝ), u.factor ≠ 0 := by
          intro u hu
          simp [named_units, DEG_TO_RAD, GRAD_TO_RAD] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
        exact this u hm
      · have z : (0.0 : ℝ) = 0 := by norm_num
        cases hf : Gen.engine.proj_number (α := ℝ) ((Gen.engine.Params.text (α := ℝ) p key).getD "") with
        | none => simp [hf, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure] at hv
        | some x =>
          simp only [hf, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hv
          split_ifs at hv with h0
          cases hv
          simp only [not_or, num_eq, z] at h0
          exact h0.1

end ProjModel.Gen.projections.conversions
