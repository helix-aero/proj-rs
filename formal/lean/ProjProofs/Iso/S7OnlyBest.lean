import ProjProofs.Core.M6NetContext
import ProjModel.Gen.iso19111.select.s05

/-! # Whether only the best operation may be used, by the environment and `proj.ini` -/

namespace ProjModel.S7OnlyBest

open Gen.network Gen.iso19111.select M6NetContext

variable {α : Type} [Num α]

theorem s7_loaded_from_env (v : String) (h : Gen.outside.var_os (α := α) "PROJ_ONLY_BEST_DEFAULT" = some v) :
    (GridContext.load (α := α)).only_best_default = only_best_from_env (α := α) (some v) := by
  obtain ⟨c, k, -, e⟩ := load_shape (α := α) #[] none
  unfold GridContext.load
  rw [e]
  have := k.only_best (by unfold env_skip; rw [h]; rfl)
  dsimp only
  rw [this]
  unfold start
  rw [h]

/-- `PROJ_ONLY_BEST_DEFAULT` alone decides when it is set: on for on, yes and true in any case, discard for any other word, unset when it is empty, whatever `proj.ini` says. When it is
not set `proj.ini` decides: on or discard come from it only, and with none to read the rule is unset. -/
theorem s7_only_best_default :
    (∀ v, Gen.outside.var_os (α := α) "PROJ_ONLY_BEST_DEFAULT" = some v →
      only_best_default (α := α) = if v.isEmpty then .Unset else if truthy (α := α) v then .On else .Discard) ∧
    (Gen.outside.var_os (α := α) "PROJ_ONLY_BEST_DEFAULT" = none →
      (only_best_default (α := α) ≠ .Unset →
        ∃ text, read_proj_ini (α := α) (start #[] none) = some text ∧
          only_best_default (α := α) = match (apply_ini (α := α) text (start #[] none) (env_skip α)).only_best_default with
            | some true => .On | some false => .Discard | none => .Unset) ∧
      (read_proj_ini (α := α) (start #[] none) = none → only_best_default (α := α) = .Unset)) := by
  constructor
  · intro v h
    unfold only_best_default
    rw [s7_loaded_from_env v h]
    unfold only_best_from_env
    cases e : v.isEmpty
    · cases t : truthy (α := α) v <;> simp [Option.filter, e, t]
    · simp [Option.filter, e]
  · intro h
    have shape : (GridContext.load (α := α)).only_best_default = match read_proj_ini (α := α) (start #[] none) with
        | some text => (apply_ini (α := α) text (start #[] none) (env_skip α)).only_best_default
        | none => none := by
      unfold GridContext.load GridContext.load_with
      simp only [LotC.id_run, LotC.id_pure]
      rw [show ({ GridContext.defaults (α := α) #[] none with
        only_best_default := only_best_from_env (α := α) (Gen.outside.var_os (α := α) "PROJ_ONLY_BEST_DEFAULT") } : GridContext α)
          = start #[] none from rfl]
      cases read_proj_ini (α := α) (start #[] none) with
      | none =>
        dsimp only
        cases nonempty_env (α := α) "PROJ_NETWORK" <;> cases nonempty_env (α := α) "PROJ_NETWORK_ENDPOINT" <;>
          dsimp only <;> split <;> first | (rw [h]; rfl) | (unfold start; rw [h]; rfl)
      | some text =>
        dsimp only
        rw [show (IniSkip.mk (nonempty_env (α := α) "PROJ_NETWORK").isSome (nonempty_env (α := α) "PROJ_NETWORK_ENDPOINT").isSome
          (Gen.outside.var_os (α := α) "PROJ_ONLY_BEST_DEFAULT").isSome) = env_skip α from rfl]
        generalize apply_ini (α := α) text (start #[] none) (env_skip α) = c
        cases nonempty_env (α := α) "PROJ_NETWORK" <;> cases nonempty_env (α := α) "PROJ_NETWORK_ENDPOINT" <;>
          dsimp only <;> split <;> rfl
    unfold only_best_default
    rw [shape]
    constructor
    · intro hn
      cases r : read_proj_ini (α := α) (start #[] none) with
      | none => rw [r] at hn; exact absurd rfl hn
      | some text => exact ⟨text, rfl, rfl⟩
    · intro r
      rw [r]

end ProjModel.S7OnlyBest
