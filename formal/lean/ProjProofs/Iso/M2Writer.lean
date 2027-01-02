import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.insert

/-! # `iso19111::insert`: the writer only adds statements

When it answers, a function of `Writer` proved here gives back the writer it was called on with statements added at the end: the
database, the authorities allowed and the way to name the parts stay, and no statement written before is lost or moved. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.Gen.iso19111.insert.M2

open Gen.iso19111 Gen.iso19111.insert

variable {α : Type} [Num α]

/-- `b` is `a` with statements added at the end. -/
def Adds (a b : Writer α) : Prop :=
  b.db = a.db ∧ b.allowed = a.allowed ∧ b.components = a.components ∧ a.statements.toList <+: b.statements.toList

theorem Adds.refl (a : Writer α) : Adds a a := ⟨rfl, rfl, rfl, List.prefix_rfl⟩

theorem Adds.trans {a b c : Writer α} (h : Adds a b) (k : Adds b c) : Adds a c :=
  ⟨k.1.trans h.1, k.2.1.trans h.2.1, k.2.2.1.trans h.2.2.1, h.2.2.2.trans k.2.2.2⟩

/-- When `x` answers, its answer is a `P`. -/
def Ens {ε β : Type} (x : Except ε β) (P : β → Prop) : Prop := ∀ r, x = .ok r → P r

section ens
variable {ε β γ : Type}

theorem Ens.bind {x : Except ε β} {k : β → Except ε γ} {P : β → Prop} {Q : γ → Prop} (h : Ens x P)
    (hk : ∀ a, P a → Ens (k a) Q) : Ens (x >>= k) Q := by
  intro r e
  obtain ⟨a, ha, e⟩ := LotC.bind_eq_ok e
  exact hk a (h a ha) r e

theorem Ens.any {x : Except ε β} {k : β → Except ε γ} {Q : γ → Prop} (hk : ∀ a, Ens (k a) Q) : Ens (x >>= k) Q :=
  Ens.bind (P := fun _ => True) (fun _ _ => trivial) fun a _ => hk a

theorem Ens.pure {a : β} {Q : β → Prop} (h : Q a) : Ens (Pure.pure a : Except ε β) Q := by
  intro r e; cases e; exact h

theorem Ens.ok {a : β} {Q : β → Prop} (h : Q a) : Ens (Except.ok a : Except ε β) Q := by
  intro r e; cases e; exact h

theorem Ens.throw {e : ε} {Q : β → Prop} : Ens (throw e : Except ε β) Q := by
  intro r e; cases e

theorem Ens.mono {x : Except ε β} {P Q : β → Prop} (h : Ens x P) (k : ∀ a, P a → Q a) : Ens x Q := fun r e => k r (h r e)

theorem Ens.list {ι σ : Type} (l : List ι) (f : ι → σ → Except ε (ForInStep σ)) (I : σ → Prop) (s : σ) (h0 : I s)
    (step : ∀ i s, I s → Ens (f i s) fun r => I r.value) : Ens (forIn l s f) I := by
  induction l generalizing s with
  | nil => exact Ens.pure h0
  | cons i l ih =>
    rw [List.forIn_cons]
    refine Ens.bind (step i s h0) ?_
    rintro (b | b) hb
    · exact Ens.pure hb
    · exact ih b hb

theorem Ens.array {ι σ : Type} (l : Array ι) (f : ι → σ → Except ε (ForInStep σ)) (I : σ → Prop) (s : σ) (h0 : I s)
    (step : ∀ i s, I s → Ens (f i s) fun r => I r.value) : Ens (forIn l s f) I := by
  rw [← Array.forIn_toList]
  exact Ens.list l.toList f I s h0 step

end ens

variable {w s : Writer α}

/-- `push` adds the statement given, as it is, after the others, and only once the database has run it. -/
theorem push_ok (sql : String) (r : Writer α) (h : s.push sql = .ok r) :
    s.db.execute_batch sql = .ok () ∧ r = { s with statements := s.statements.push sql } := by
  unfold Writer.push at h
  obtain ⟨a, ha, e⟩ := LotC.bind_eq_ok h
  cases e
  exact ⟨ha, rfl⟩

theorem push_adds (h : Adds w s) (sql : String) : Ens (s.push sql) (Adds w) := by
  intro r e
  obtain ⟨_, rfl⟩ := push_ok sql r e
  exact h.trans ⟨rfl, rfl, rfl, by simp⟩

/-- What a loop keeps: every writer in its state adds to `w`. -/
class Keeps (α : Type) (σ : Type) where
  inv : Writer α → σ → Prop
instance (priority := low) {α σ : Type} : Keeps α σ := ⟨fun _ _ => True⟩
instance {α : Type} : Keeps α (Writer α) := ⟨Adds⟩
instance {α σ τ : Type} [Keeps α σ] [Keeps α τ] : Keeps α (σ × τ) := ⟨fun w s => Keeps.inv w s.1 ∧ Keeps.inv w s.2⟩
instance {α σ : Type} [Keeps α σ] : Keeps α (Option σ) := ⟨fun w s => ∀ r, s = some r → Keeps.inv w r⟩

section keeps
omit [Num α]
theorem keeps_writer (a b : Writer α) : Keeps.inv a b = Adds a b := rfl
theorem keeps_prod {σ τ : Type} [Keeps α σ] [Keeps α τ] (w : Writer α) (s : σ × τ) :
    Keeps.inv w s = (Keeps.inv w s.1 ∧ Keeps.inv w s.2) := rfl
theorem keeps_option {σ : Type} [Keeps α σ] (w : Writer α) (s : Option σ) :
    Keeps.inv w s = ∀ r, s = some r → Keeps.inv w r := rfl
theorem keeps_string (w : Writer α) (s : String) : Keeps.inv w s = True := rfl
theorem keeps_unit (w : Writer α) (s : Unit) : Keeps.inv w s = True := rfl
theorem keeps_array {σ : Type} (w : Writer α) (s : Array σ) : Keeps.inv w s = True := rfl
theorem value_yield {σ : Type} (s : σ) : (ForInStep.yield s).value = s := rfl
theorem value_done {σ : Type} (s : σ) : (ForInStep.done s).value = s := rfl
end keeps

section
variable {σ : Type}
theorem of_self (h : Keeps.inv w s) : Adds w s := h
theorem of_fst {p : Writer α × σ} [Keeps α σ] (h : Keeps.inv w p) : Adds w p.1 := h.1
theorem of_snd {p : σ × Writer α} [Keeps α σ] (h : Keeps.inv w p) : Adds w p.2 := h.2
theorem to_self (h : Adds w s) : Keeps.inv w s := h
theorem to_fst (h : Adds w s) (b : String) : Keeps.inv w (s, b) := ⟨h, trivial⟩
theorem to_snd {τ : Type} (h : Adds w s) (b : Array τ) : Keeps.inv w (b, s) := ⟨trivial, h⟩
theorem to_yield [Keeps α σ] {p : σ} (h : Keeps.inv w p) : Keeps.inv w (ForInStep.yield p).value := h
end

/-- Closes `Adds w s` from what is known of `s`. -/
syntax "known" : tactic
macro_rules | `(tactic| known) => `(tactic| with_reducible first
  | assumption
  | exact of_self (by assumption)
  | exact of_fst (by assumption)
  | exact of_snd (by assumption))

/-- Closes `Adds w s`, or what a loop keeps. -/
syntax "adds" : tactic
macro_rules | `(tactic| adds) => `(tactic| first
  | known
  | (with_reducible refine to_yield (to_self ?_); known)
  | (with_reducible refine to_yield (to_fst ?_ _); known)
  | (with_reducible refine to_yield (to_snd ?_ _); known)
  | (with_reducible refine to_self ?_; known)
  | (with_reducible refine to_fst ?_ _; known)
  | (with_reducible refine to_snd ?_ _; known)
  | (simp only [keeps_writer, keeps_prod, keeps_option, keeps_string, keeps_unit, keeps_array, value_yield, value_done,
      and_true, true_and, reduceCtorEq, false_implies, implies_true, Option.some.injEq, forall_eq', *]; done)
  | (simp_all only [keeps_writer, keeps_prod, keeps_option, keeps_string, keeps_unit, keeps_array, value_yield, value_done,
      and_true, true_and, reduceCtorEq, false_implies, implies_true, Option.some.injEq, forall_eq']; done))

/-- One call of a function of the writer, at the end or before the next step. -/
syntax "call" : tactic
macro_rules | `(tactic| call) => `(tactic| (with_reducible refine push_adds ?_ _; known))
macro_rules | `(tactic| call) => `(tactic| (with_reducible refine Ens.bind (P := Adds w) (push_adds ?_ _) ?_; known; intro _ _))

/-- Runs through the steps of a writer function. -/
macro "steps" : tactic => `(tactic|
  repeat' first
    | (with_reducible exact Ens.throw)
    | (with_reducible refine Ens.pure ?_; adds)
    | call
    | (with_reducible refine Ens.bind (Ens.array _ _ (Keeps.inv w) _ (by adds) ?_) ?_ <;> intro _ _)
    | (with_reducible intro _)
    | (dsimp only)
    | split
    | (with_reducible refine Ens.any ?_; intro _))

theorem celestial_body_adds (h : Adds w s) (a : α) (n b c : String) :
    Ens (s.celestial_body a n b c) fun r => Adds w r.2 := by
  unfold Writer.celestial_body
  steps

theorem unit_adds (h : Adds w s) (u : model.UnitOfMeasure α) (owner : String) :
    Ens (s.unit u owner) fun r => Adds w r.2 := by
  unfold Writer.unit
  steps

theorem usages_adds (h : Adds w s) (d : Array (model.ObjectDomain α)) (a b c : String) :
    Ens (s.usages d a b c) (Adds w) := by
  unfold Writer.usages
  steps

macro_rules | `(tactic| call) => `(tactic| (with_reducible refine Ens.bind (P := Adds w) (usages_adds ?_ _ _ _ _) ?_; known; intro _ _))
macro_rules | `(tactic| call) => `(tactic| (with_reducible refine Ens.bind (P := fun r => Adds w r.2) (unit_adds ?_ _ _) ?_; known; intro _ _))
macro_rules | `(tactic| call) => `(tactic| (with_reducible refine Ens.bind (P := fun r => Adds w r.2) (celestial_body_adds ?_ _ _ _ _) ?_; known; intro _ _))


theorem ellipsoid_adds (h : Adds w s) (d : model.Ellipsoid α) (a b : String) :
    Ens (s.ellipsoid d a b) (Adds w) := by
  unfold Writer.ellipsoid
  steps

theorem prime_meridian_adds (h : Adds w s) (d : model.PrimeMeridian α) (a b : String) :
    Ens (s.prime_meridian d a b) (Adds w) := by
  unfold Writer.prime_meridian
  steps

end ProjModel.Gen.iso19111.insert.M2
