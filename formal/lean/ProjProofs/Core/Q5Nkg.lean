import ProjProofs.Reals
import ProjModel.Gen.crs.s15

/-! # The Nordic operations: which definitions are theirs, what they refuse, the grids and units they need -/

namespace ProjModel.Gen.engine.nkg.Q5

open ProjModel ProjModel.Gen.engine.nkg

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

variable {α : Type} [Num α]

theorem q5_bind {ε β γ : Type} {x : Except ε β} {k : β → Except ε γ} {c : γ} (h : (x >>= k) = .ok c) :
    ∃ b, x = .ok b ∧ k b = .ok c := by
  cases x with
  | error e => cases h
  | ok b => exact ⟨b, rfl, h⟩

theorem q5_map_some {ε β : Type} {x : Except ε β} : Except.map some x ≠ .ok none := by
  cases x <;> intro h <;> cases h

/-! ## Which definitions are theirs -/

/-- What the text of a definition must hold for its file to be asked for: a `+proj=nkg`, or a URN. Any other definition is left to the
other readers, and nothing is read from the base for it. -/
theorem q5_from_definition (definition : String) : from_definition (α := α) definition = .ok none ↔
    urn_code (α := α) definition = none ∧ (is_proj_nkg (α := α) definition = false ∨
      ∃ params, engine.Params.parse (α := α) definition = .ok params ∧ engine.Params.text (α := α) params "proj" ≠ some "nkg") := by
  have deep : ∀ params, (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel ()).part0.engine_nkg_build "nkg" params (unused_frame (α := α)) ≠ .ok none := by
    intro params
    show build.once (Gen.crs.ignf_definition.deep (α := α) 999999) "nkg" params (unused_frame (α := α)) ≠ .ok none
    unfold build.once
    intro h
    dsimp only at h
    rw [if_neg (by simp)] at h
    obtain ⟨_, _, h⟩ := q5_bind h
    cases ht : engine.Params.text (α := α) params "code" with
    | none => rw [ht] at h; cases h
    | some code =>
      rw [ht] at h
      dsimp only at h
      split at h
      · exact q5_map_some h
      · cases h
  unfold from_definition from_definition.once
  dsimp only
  cases urn_code (α := α) definition with
  | some code => exact ⟨fun h => absurd h q5_map_some, fun h => by cases h.1⟩
  | none =>
    dsimp only
    cases is_proj_nkg (α := α) definition with
    | false => simp [pure, Except.pure]
    | true =>
      simp only [not_true, if_false, true_and, Bool.true_eq_false, false_or]
      cases hp : engine.Params.parse (α := α) definition with
      | error e => exact ⟨fun h => (by cases h), fun ⟨_, h, _⟩ => by cases h⟩
      | ok params =>
        simp only [bind, Except.bind]
        by_cases c : engine.Params.text (α := α) params "proj" = some "nkg"
        · rw [if_neg (by simpa using c)]
          exact ⟨fun h => absurd h (deep params), fun ⟨q, h, n⟩ => by cases h; exact absurd c n⟩
        · rw [if_pos c]
          exact ⟨fun _ => ⟨params, rfl, c⟩, fun _ => rfl⟩

/-- **A `+proj=nkg` step is built only from a code**, which is not empty, and with no parameter but `proj` and `code`; for any other `+proj=`
the answer is "not mine", and for `nkg` it never is. -/
theorem q5_build (name : String) (params : engine.Params) (frame : engine.Frame α) :
    (build name params frame = .ok none ↔ name ≠ "nkg") ∧
      ∀ s, build name params frame = .ok (some s) →
        (∃ code, engine.Params.text (α := α) params "code" = some code ∧ code ≠ "") ∧
          ∀ entry ∈ engine.Params.entries (α := α) params, entry.1 = "proj" ∨ entry.1 = "code" := by
  by_cases n : name = "nkg"
  swap
  · have e : build name params frame = .ok none := by unfold build build.once; rw [if_pos n]; rfl
    rw [e]
    exact ⟨⟨fun _ => n, fun _ => rfl⟩, fun s h => by cases h⟩
  subst n
  unfold build build.once
  dsimp only
  rw [if_neg (by simp)]
  have keys : ∀ (l : List (String × Option String)) (f : String × Option String → PUnit → Except engine.CreateError (ForInStep PUnit)) u,
      (∀ x u r, f x u = .ok r → r = .yield PUnit.unit ∧ (x.1 = "proj" ∨ x.1 = "code")) → forIn l PUnit.unit f = .ok u →
      ∀ x ∈ l, x.1 = "proj" ∨ x.1 = "code" := by
    intro l f u hf
    induction l with
    | nil => intro _ x m; cases m
    | cons a l ih =>
      intro h x m
      rw [List.forIn_cons] at h
      obtain ⟨r, hr, h⟩ := q5_bind h
      obtain ⟨rfl, k⟩ := hf a _ r hr
      rcases List.mem_cons.mp m with rfl | m
      · exact k
      · exact ih h x m
  constructor
  · refine ⟨fun h => ?_, fun h => absurd rfl h⟩
    obtain ⟨_, _, h⟩ := q5_bind h
    cases ht : engine.Params.text (α := α) params "code" with
    | none => rw [ht] at h; cases h
    | some code =>
      rw [ht] at h
      dsimp only at h
      split at h
      · exact absurd h q5_map_some
      · cases h
  · intro s h
    obtain ⟨u, hu, h⟩ := q5_bind h
    constructor
    · cases ht : engine.Params.text (α := α) params "code" with
      | none => rw [ht] at h; cases h
      | some code =>
        rw [ht] at h
        dsimp only at h
        split at h
        · rename_i c; exact ⟨code, rfl, by simpa using c⟩
        · cases h
    · rw [← Array.forIn_toList] at hu
      have := keys _ _ u ?_ hu
      · intro x m; exact this x (Array.mem_toList_iff.mpr m)
      · intro x _ r e
        split at e
        · cases e
        · rename_i c
          cases e
          refine ⟨rfl, ?_⟩
          simp [extra_keys] at c
          tauto

end ProjModel.Gen.engine.nkg.Q5
