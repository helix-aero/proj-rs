import ProjProofs.LemmasC
import ProjProofs.Core.TextDms
import ProjModel.Gen.context.s16
import ProjModel.Gen.crs.s15

/-! # How a step is finished, which database a context reads, angles written in degrees -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ProjModel.R5Create

open LotC

section
variable {α : Type} [Num α]

/-- Every step that is finished: it is built from its name in its frame, without `+geoc` when the old datum shifts are at work, its keys being checked when unknown ones are
refused; the frame is put around it, and the old datum shifts around the whole exactly when they apply. Nothing else is accepted. -/
theorem r5_finish_step (name : String) (p : Gen.engine.Params) (f : Gen.engine.Frame α) (unknown : Gen.engine.UnknownKeys) (s : Gen.engine.Step α) :
    let made := (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel ()).part0
    let old := Gen.engine.legacy.applies (α := α) p f
    let inside := if (old && f.geoc) = true then { f with geoc := false } else f
    Gen.engine.finish_step (α := α) name p f unknown = .ok s ↔
      ∃ inner, made.engine_build_step name p inside = .ok inner ∧ (unknown = .Refuse → Gen.engine.check_keys (α := α) name p = .ok ()) ∧
        (old = false → s = Gen.engine.framed.wrap (α := α) name inner inside) ∧
        (old = true → made.engine_legacy_wrap name (Gen.engine.framed.wrap (α := α) name inner inside) p f = .ok s) := by
  intro made old inside
  unfold Gen.engine.finish_step Gen.engine.finish_step.once
  have fr : (if (Gen.engine.legacy.applies (α := α) p f && f.geoc) = true then some ({ f with geoc := false } : Gen.engine.Frame α) else none).getD f = inside := by
    simp only [inside, old]
    split <;> rfl
  dsimp only
  rw [fr]
  change (made.engine_build_step name p inside >>= _) = _ ↔ _
  have old' : Gen.engine.legacy.applies (α := α) p f = old := rfl
  rw [old']
  clear_value old inside
  cases hb : made.engine_build_step name p inside with
  | error e => exact ⟨fun h => (by cases h), fun ⟨_, h, _⟩ => (by cases h)⟩
  | ok inner =>
    rw [except_bind_ok]
    have tail : (if old = true then made.engine_legacy_wrap name (Gen.engine.framed.wrap (α := α) name inner inside) p f else pure (Gen.engine.framed.wrap (α := α) name inner inside)) = .ok s ↔
        (old = false → s = Gen.engine.framed.wrap (α := α) name inner inside) ∧
          (old = true → made.engine_legacy_wrap name (Gen.engine.framed.wrap (α := α) name inner inside) p f = .ok s) := by
      cases old with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ite_false, forall_const, false_implies, and_true, reduceCtorEq]
        exact ⟨fun h => (Except.ok.inj h).symm, fun h => by rw [h]; rfl⟩
    by_cases u : unknown = .Refuse
    · rw [ite_eq_left u]
      cases hk : Gen.engine.check_keys (α := α) name p with
      | error e => exact ⟨fun h => (by cases h), fun ⟨_, _, h, _⟩ => (by cases h u)⟩
      | ok _ =>
        exact ⟨fun h => ⟨inner, rfl, fun _ => rfl, tail.1 h⟩, fun ⟨i, h1, _, h2⟩ => by cases h1; exact tail.2 h2⟩
    · rw [ite_eq_right u]
      exact ⟨fun h => ⟨inner, rfl, fun k => absurd k u, tail.1 h⟩, fun ⟨i, h1, _, h2⟩ => by cases h1; exact tail.2 h2⟩

attribute [local irreducible] Gen.iso19111.json.create_from_user_input_with_init_rules

/-- A context reads every text in its own database, with its own rules for `+init`, and in nothing else: a CRS is given exactly when the database opens and the text is read in it.
With auxiliary databases behind a SQLite VFS, every text is refused. -/
theorem r5_context_user_input (c : Gen.context.Context) (text : String) (crs : Gen.iso19111.model.Crs α) :
    (c.create_from_user_input (α := α) text = .ok crs ↔ ∃ db, c.database (α := α) = .ok db ∧
        Gen.iso19111.json.create_from_user_input_with_init_rules (α := α) text db (c.init_rules (α := α)) = .ok crs) ∧
      ((c.sqlite_vfs_name (α := α)).isSome = true → c.auxiliary_database_paths (α := α) ≠ #[] →
        c.create_from_user_input (α := α) text = .error (.Invalid "auxiliary databases with a SQLite VFS are not supported yet")) := by
  constructor
  · unfold Gen.context.Context.create_from_user_input
    cases c.database (α := α) with
    | error e => exact ⟨fun h => (by cases h), fun ⟨_, h, _⟩ => (by cases h)⟩
    | ok db =>
      rw [except_bind_ok]
      exact ⟨fun h => ⟨db, rfl, h⟩, fun ⟨_, h, k⟩ => by rw [Except.ok.inj h]; exact k⟩
  · intro h1 h2
    have e : c.database (α := α) = .error (.Invalid "auxiliary databases with a SQLite VFS are not supported yet") := by
      obtain ⟨⟨d, a, v, r⟩⟩ := c
      cases v with
      | none => cases h1
      | some v =>
        unfold Gen.context.Context.database Gen.context.Context.sqlite_vfs_name
        dsimp only
        have : a.isEmpty = false := by
          rw [Bool.eq_false_iff]
          intro k
          exact h2 (Array.isEmpty_iff.1 k)
        rw [this]
        rfl
    unfold Gen.context.Context.create_from_user_input
    rw [e]
    rfl

end

/-- `DdM'S"H` reads as the angle `±(D + M/60 + S/3600)` degrees in radians, negative for the south and the west. Same hypotheses as `dmstor_dms` on the three groups, at most 63 bytes. -/
theorem r5_dmstor (ds ms ss : List Int) (h : Int) (neg : Bool) (d m s : ℝ)
    (hh : h ∈ (if neg then [83, 115, 87, 119] else [78, 110, 69, 101] : List Int))
    (h1 : TextE2D.Starts ds) (h2 : TextE2D.Starts ms) (h3 : TextE2D.Starts ss)
    (hk : ∀ c ∈ ds ++ 100 :: (ms ++ 39 :: (ss ++ [34, h])), TextE2D.Kept c)
    (hlen : (ds ++ 100 :: (ms ++ 39 :: (ss ++ [34, h]))).length ≤ 63)
    (hD : Gen.dms.strtod_before_d (α := ℝ) (ds ++ 100 :: (ms ++ 39 :: (ss ++ [34, h]))).toArray = (d, (ds.length : Int)))
    (hM : Gen.dms.strtod_before_d (α := ℝ) (ms ++ 39 :: (ss ++ [34, h])).toArray = (m, (ms.length : Int)))
    (hS : Gen.dms.strtod_before_d (α := ℝ) (ss ++ [34, h]).toArray = (s, (ss.length : Int))) :
    Gen.dms.dmstor (α := ℝ) (ds ++ 100 :: (ms ++ 39 :: (ss ++ [34, h]))).toArray =
      (if neg then -1 else 1) * ((Gen.dms.DEG_TO_RAD : ℝ) * (d + m / 60 + s / 3600)) := by
  unfold Gen.dms.dmstor
  rw [TextE2D.dmstor_dms ds ms ss h neg d m s hh h1 h2 h3 hk hlen hD hM hS, ← TextE2D.vm_sum]

end ProjModel.R5Create
