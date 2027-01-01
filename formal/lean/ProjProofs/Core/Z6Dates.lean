import ProjProofs.LemmasC
import ProjProofs.Core.UnitsTime
import ProjProofs.Core.UnitsFactors

/-! # `unitconvert` refuses a date out of its calendar, and nothing else -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.projections.conversions

open LotC

/-- The times of a unit that have a day. -/
def TimeUnit.Dated (u : TimeUnit) (t : ℝ) : Prop :=
  match u with
  | .Mjd | .GpsWeek => True
  | .DecimalYear => |t| ≤ 10000
  | .Yyyymmdd => -10000 ≤ ⌊t / 10000⌋ ∧ ⌊t / 10000⌋ ≤ 1000000

/-- The days that have a time in a unit. -/
def TimeUnit.Written (u : TimeUnit) (m : ℝ) : Prop :=
  match u with
  | .Mjd | .GpsWeek => True
  | .DecimalYear | .Yyyymmdd => |m| ≤ 100000000

theorem TimeUnit.to_mjd_none_iff (u : TimeUnit) (t : ℝ) : TimeUnit.to_mjd u t = none ↔ ¬ u.Dated t := by
  cases u
  · simp [TimeUnit.to_mjd, TimeUnit.Dated]
  · simp only [TimeUnit.to_mjd, TimeUnit.Dated, (decimalyear_guards t).1, not_le]
  · simp [TimeUnit.to_mjd, TimeUnit.Dated]
  · simp only [TimeUnit.to_mjd, TimeUnit.Dated, yyyymmdd_to_mjd_far t, not_and_or, not_le]

theorem TimeUnit.leave_mjd_none_iff (u : TimeUnit) (m : ℝ) : TimeUnit.leave_mjd u m = none ↔ ¬ u.Written m := by
  cases u
  · simp [TimeUnit.leave_mjd, TimeUnit.Written]
  · simp only [TimeUnit.leave_mjd, TimeUnit.Written, (decimalyear_guards m).2, not_le]
  · simp [TimeUnit.leave_mjd, TimeUnit.Written]
  · simp only [TimeUnit.leave_mjd, TimeUnit.Written, mjd_to_yyyymmdd_far m, not_le]

/-- A time is converted exactly when the unit it comes from gives it a day, and the unit it goes to can write that day, rounded to the day first
for a date. Nothing else is refused, and no date out of the calendar gets a number. -/
theorem convert_time_ok_iff (t : ℝ) (a b : Option TimeUnit) :
    (∃ r, convert_time t a b = .ok r) ↔
      ∃ m, a.elim (some t) (fun u => TimeUnit.to_mjd u t) = some m ∧ (∀ u, a = some u → u.Dated t) ∧
        ∀ u, b = some u → u.Written (if u = .Yyyymmdd then m + (a.map TimeUnit.day_rounding).getD 0.0 else m) := by
  rw [convert_time_eq _ _ _ _ rfl]
  have dated : ∀ m, a.elim (some t) (fun u => TimeUnit.to_mjd u t) = some m → ∀ u, a = some u → u.Dated t := by
    rintro m h u rfl
    by_contra n
    rw [Option.elim_some, (TimeUnit.to_mjd_none_iff u t).mpr n] at h
    cases h
  generalize a.elim (some t) (fun u => TimeUnit.to_mjd u t) = o at *
  cases o with
  | none => simp [Rs.okOr]
  | some m =>
    have d := dated m rfl
    rcases b with _ | u
    · simpa [Rs.okOr] using d
    · simp only [Option.bind_some, Option.elim_some, Option.some.injEq, exists_eq_left', forall_eq']
      have w := TimeUnit.leave_mjd_none_iff u (if u = .Yyyymmdd then m + (a.map TimeUnit.day_rounding).getD 0.0 else m)
      generalize TimeUnit.leave_mjd u (if u = .Yyyymmdd then m + (a.map TimeUnit.day_rounding).getD 0.0 else m) = r at w ⊢
      cases r with
      | none => simpa [Rs.okOr] using fun _ => w.mp rfl
      | some r => simpa [Rs.okOr] using ⟨d, not_not.mp (fun n => by cases w.mpr n)⟩

/-- `unitconvert` refuses a point exactly when its time is refused, both ways. -/
theorem UnitConvert.refused_iff (self : UnitConvert ℝ) (c : Gen.engine.Coord ℝ) :
    ((∃ q, self.forward c = .ok q) ↔ ∃ r, convert_time c.t self.t_in self.t_out = .ok r) ∧
      ((∃ q, self.inverse c = .ok q) ↔ ∃ r, convert_time c.t self.t_out self.t_in = .ok r) := by
  constructor
  · unfold forward convert
    cases h : convert_time c.t self.t_in self.t_out with
    | error e => simp [h, bind, Except.bind]
    | ok r =>
      simp only [h, bind, Except.bind, pure, Except.pure]
      split_ifs <;> exact ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩
  · unfold inverse convert convert_time_inverse
    cases h : convert_time c.t self.t_out self.t_in with
    | error e => simp [h, bind, Except.bind]
    | ok r =>
      simp only [h, bind, Except.bind, pure, Except.pure]
      split_ifs <;> exact ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩

end ProjModel.Gen.projections.conversions
