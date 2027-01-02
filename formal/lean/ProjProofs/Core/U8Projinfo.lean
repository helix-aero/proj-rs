import ProjProofs.LemmasC
import ProjModel.Gen.projinfo

/-! # `projinfo`: the doors of the program, and what needs no database -/

namespace ProjModel.U8Projinfo

open ProjModel LotC Gen.projinfo

variable {α : Type} [Num α]

private theorem u8_run_on (args : Array String) (c : Option Gen.context.Context) : run_on (α := α) c args = command (α := α) args c := by
  unfold run_on; simp

/-- Every report of the program, by its two doors, without a context and with one. It succeeds exactly when it writes no error, and exactly when the
command answers; when it fails it has one error or two, and gives no output; and a run with a callback, whatever this callback, has this status. -/
theorem u8_run (args : Array String) (c : Option Gen.context.Context) (callback : Option (LogLevel → String → Unit)) :
    let r := match c with | none => run (α := α) args | some context => run_with_context (α := α) context args
    (r.status = .Success ↔ r.errors = #[]) ∧ (r.status = .Success ↔ ∃ o, execute (α := α) args default c = .ok o ∧ o.1 = r.output) ∧
      (r.status = .Failure → r.output = "" ∧ (r.errors.size = 1 ∨ r.errors.size = 2)) ∧
      run_with_callback (α := α) c args callback = r.status := by
  intro r
  have e : r = run_on (α := α) c args := by cases c <;> rfl
  have s : run_with_callback (α := α) c args callback = (run_on (α := α) c args).status := by
    unfold run_with_callback
    cases callback with
    | none => rfl
    | some f =>
      simp only [Id.run]
      split <;> rfl
  rw [s, e, u8_run_on]
  unfold command
  simp only [Id.run, pure]
  cases execute (α := α) args default c with
  | ok o => simp [Except.map, Except.mapError]
  | error e => obtain ⟨f, w⟩ := e; cases f <;> simp [Except.map, Except.mapError]

/-- What the program says before it opens any database, so with any context and without one: options that cannot be read give this refusal and the
usage; the help gives the usage; and the version gives the name of the program and the version. The command that completes a shell is apart. -/
theorem u8_run_first (args : Array String) (c : Option Gen.context.Context) (h : ¬ (2 ≤ args.size ∧ Rs.idx args 0 = "completion")) :
    (∀ m, Options.parse (α := α) args = .error m → run_on (α := α) c args = ⟨"", #[], #[], #[m, usage (α := α)], .Failure⟩) ∧
    (∀ o, Options.parse (α := α) args = .ok o → o.help = true → run_on (α := α) c args = ⟨usage (α := α), #[], #[], #[], .Success⟩) ∧
    (∀ o, Options.parse (α := α) args = .ok o → o.help = false → o.version = true →
      run_on (α := α) c args = ⟨"projinfo: " ++ RELEASE (α := α), #[], #[], #[], .Success⟩) := by
  have h' : ¬ ((Int.ofNat args.size) ≥ (2 : ℤ) ∧ Rs.idx args (0 : ℤ) = "completion") := by
    rintro ⟨a, b⟩; exact h ⟨by simp at a; omega, b⟩
  refine ⟨fun m e => ?_, fun o e k => ?_, fun o e k k' => ?_⟩
  · have x : execute (α := α) args default c = .error (.Usage m, default) := by
      unfold execute
      dsimp only
      rw [ite_eq_right h', e]; rfl
    rw [u8_run_on]; unfold command; dsimp only; rw [x]
    simp only [Except.map, Except.mapError, Id.run, pure, show (default : Warnings).f0 = #[] from rfl, Array.map_empty]
  · have x : execute (α := α) args default c = .ok (usage (α := α), default) := by
      unfold execute
      dsimp only
      rw [ite_eq_right h', e]
      dsimp only [Except.mapError, bind, Except.bind]
      rw [ite_eq_left k]; rfl
    rw [u8_run_on]; unfold command; dsimp only; rw [x]
    simp only [Except.map, Except.mapError, Id.run, pure, show (default : Warnings).f0 = #[] from rfl, Array.map_empty]
  · have x : execute (α := α) args default c = .ok ("projinfo: " ++ RELEASE (α := α), default) := by
      unfold execute
      dsimp only
      rw [ite_eq_right h', e]
      dsimp only [Except.mapError, bind, Except.bind]
      rw [ite_eq_right (by rw [k]; decide), ite_eq_left k']; rfl
    rw [u8_run_on]; unfold command; dsimp only; rw [x]
    simp only [Except.map, Except.mapError, Id.run, pure, show (default : Warnings).f0 = #[] from rfl, Array.map_empty]

end ProjModel.U8Projinfo
