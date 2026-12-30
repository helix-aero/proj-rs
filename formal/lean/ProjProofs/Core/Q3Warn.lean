import ProjModel.Gen.projinfo
import Mathlib.Tactic

/-! # `projinfo`: no warning is lost -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ProjModel.Q3Warn

open ProjModel Gen.iso19111 Gen.projinfo

variable {α : Type} [Num α]

local notation "Db" => factory.DatabaseContext α
local notation "Obj" => factory.AuthorityObject α
local notation "User" => Gen.iso19111.json.UserObject α

private def Q3Ens {ε β : Type} (x : Except ε β) (P : β → Prop) : Prop := ∀ r, x = .ok r → P r

section ens
variable {ε β γ : Type}

private theorem q3e_bind {x : Except ε β} {k : β → Except ε γ} {P : β → Prop} {Q : γ → Prop} (h : Q3Ens x P)
    (hk : ∀ a, P a → Q3Ens (k a) Q) : Q3Ens (x >>= k) Q := by
  intro r e
  cases x with
  | error _ => cases e
  | ok a => exact hk a (h a rfl) r e

private theorem q3e_any {x : Except ε β} {k : β → Except ε γ} {Q : γ → Prop} (hk : ∀ a, Q3Ens (k a) Q) :
    Q3Ens (x >>= k) Q := q3e_bind (P := fun _ => True) (fun _ _ => trivial) fun a _ => hk a

private theorem q3e_pure {a : β} {Q : β → Prop} (h : Q a) : Q3Ens (Pure.pure a : Except ε β) Q := by
  intro r e; cases e; exact h

private theorem q3e_throw {e : ε} {Q : β → Prop} : Q3Ens (throw e : Except ε β) Q := by
  intro r e; cases e

private theorem q3e_yield {I : β → Prop} {a : β} (h : I a) :
    Q3Ens (Pure.pure (ForInStep.yield a) : Except ε (ForInStep β)) fun r => I r.value := by
  intro r e; cases e; exact h

private theorem q3e_done {I : β → Prop} {a : β} (h : I a) :
    Q3Ens (Pure.pure (ForInStep.done a) : Except ε (ForInStep β)) fun r => I r.value := by
  intro r e; cases e; exact h

private theorem q3e_throw_bind {e : ε} {k : β → Except ε γ} {Q : γ → Prop} : Q3Ens ((throw e : Except ε β) >>= k) Q := by
  intro r e; cases e

private theorem q3e_ite {c : Prop} [Decidable c] {a b : Except ε β} {Q : β → Prop} (ha : c → Q3Ens a Q) (hb : ¬c → Q3Ens b Q) :
    Q3Ens (if c then a else b) Q := by
  split
  · exact ha (by assumption)
  · exact hb (by assumption)

private theorem q3e_list {ι σ : Type} (l : List ι) (f : ι → σ → Except ε (ForInStep σ)) (I : σ → Prop) (s : σ) (h0 : I s)
    (step : ∀ i s, I s → Q3Ens (f i s) fun r => I r.value) : Q3Ens (forIn l s f) I := by
  induction l generalizing s with
  | nil => exact q3e_pure h0
  | cons i l ih =>
    rw [List.forIn_cons]
    refine q3e_bind (step i s h0) ?_
    rintro (b | b) hb
    · exact q3e_pure hb
    · exact ih b hb

private theorem q3e_array {ι σ : Type} (l : Array ι) (f : ι → σ → Except ε (ForInStep σ)) (I : σ → Prop) (s : σ) (h0 : I s)
    (step : ∀ i s, I s → Q3Ens (f i s) fun r => I r.value) : Q3Ens (forIn l s f) I := by
  rw [← Array.forIn_toList]
  exact q3e_list l.toList f I s h0 step

private theorem q3e_range {σ : Type} (l : Std.Legacy.Range) (f : Nat → σ → Except ε (ForInStep σ)) (I : σ → Prop) (s : σ) (h0 : I s)
    (step : ∀ i s, I s → Q3Ens (f i s) fun r => I r.value) : Q3Ens (forIn l s f) I := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact q3e_list _ f I s h0 step

private theorem q3e_mem {ι σ : Type} (l : List ι) (f : ι → σ → Except ε (ForInStep σ)) (I : σ → Prop) (s : σ) (h0 : I s)
    (step : ∀ i ∈ l, ∀ s, I s → Q3Ens (f i s) fun r => I r.value) : Q3Ens (forIn l s f) I := by
  induction l generalizing s with
  | nil => exact q3e_pure h0
  | cons i l ih =>
    rw [List.forIn_cons]
    refine q3e_bind (step i List.mem_cons_self s h0) ?_
    rintro (b | b) hb
    · exact q3e_pure hb
    · exact ih b hb fun i hi => step i (List.mem_cons_of_mem _ hi)

/-- A loop that may leave early with an answer. -/
private theorem q3e_loop {ι ρ : Type} (l : Array ι) (f : ι → Option ρ × Unit → Except ε (ForInStep (Option ρ × Unit))) (P : ρ → Prop)
    (keep : ∀ i ∈ l, ∀ s : Option ρ × Unit, Q3Ens (f i s) fun r => ∀ x, r.value.1 = some x → P x) :
    Q3Ens (forIn l (none, ()) f) fun s => ∀ x, s.1 = some x → P x := by
  rw [← Array.forIn_toList]
  exact q3e_mem _ _ _ _ (by simp) fun i hi s _ => keep i (Array.mem_toList_iff.1 hi) s

private theorem q3e_true {x : Except ε β} {Q : β → Prop} (h : ∀ r, Q r) : Q3Ens x Q := fun r _ => h r

private theorem q3e_self {x : Except ε β} : Q3Ens x fun r => x = .ok r := fun _ h => h

end ens

/-- `b` has the warnings of `a`, in their order, and maybe more after them. -/
def q3More (a b : Warnings) : Prop := a.f0.toList <+: b.f0.toList

private theorem q3_refl (a : Warnings) : q3More a a := List.prefix_rfl

private theorem q3_push {a b : Warnings} (h : q3More a b) (l : String) : q3More a (Warnings.push (α := α) b l) := by
  refine List.IsPrefix.trans h ?_
  simp [Warnings.push, Id.run, pure]

private theorem q3_push_bytes {a b : Warnings} (h : q3More a b) (l : Array Int) : q3More a (Warnings.push_bytes (α := α) b l) := by
  refine List.IsPrefix.trans h ?_
  simp [Warnings.push_bytes, Id.run, pure]

private theorem q3_trans {a b c : Warnings} (h : q3More a b) (k : q3More b c) : q3More a c := List.IsPrefix.trans h k

private theorem q3_id_loop {ι σ : Type} (l : Array ι) (f : ι → σ → Id (ForInStep σ)) (I : σ → Prop) (s : σ) (h0 : I s)
    (step : ∀ i s, I s → I (ForInStep.value (f i s))) : I (forIn (m := Id) l s f) := by
  rw [← Array.forIn_toList]
  generalize l.toList = l
  induction l generalizing s with
  | nil => exact h0
  | cons i l ih =>
    rw [List.forIn_cons]
    have k := step i s h0
    change I (match (f i s : ForInStep σ) with | .done b => b | .yield b => (forIn (m := Id) l b f : σ))
    generalize f i s = r at k
    cases r with
    | done b => exact k
    | yield b => exact ih b k

/-- What the export of one dialect adds to the warnings comes after them; without an error it adds nothing. -/
theorem q3_output_block (d : Dialect) (t : String) (e : Except String (Option String)) (o : Options α) (w : Warnings) :
    q3More w (output_block d t e o w).2 ∧ (∀ x, e = .ok x → (output_block d t e o w).2 = w) := by
  unfold output_block
  simp only [Id.run]
  cases e with
  | ok b => cases b <;> exact ⟨q3_refl _, fun _ _ => rfl⟩
  | error e =>
    refine ⟨?_, by simp⟩
    dsimp only
    split <;> exact q3_push (α := α) (q3_refl _) _

/-- The search for the missing grids keeps the warnings; when it answers it adds none. -/
theorem q3_missing_grids (p : model.CoordinateOperation α) (db : Db) (w : Warnings) :
    q3More w (missing_grids p db w).2 ∧ ((missing_grids p db w).1.isSome = true → (missing_grids p db w).2 = w) := by
  unfold missing_grids
  simp only [Id.run]
  split
  · exact ⟨q3_refl _, fun _ => rfl⟩
  · exact ⟨q3_push (α := α) (q3_refl _) _, fun h => by cases h⟩

/-- Reading a WKT keeps the warnings, adds none with `-q`, and gives nothing exactly when the text is not WKT. -/
theorem q3_read_wkt (db : Db) (t : String) (o : Options α) (w : Warnings) :
    q3More w (read_wkt db t o w).2 ∧ (o.quiet = true → (read_wkt db t o w).2 = w) ∧
      ((read_wkt db t o w).1 = none ↔ wkt_import.WktParser.guess_dialect (α := α) t = .NotWkt) := by
  unfold read_wkt
  simp only [Id.run]
  split
  · next h => exact ⟨q3_refl _, fun _ => rfl, by simp [h, pure]⟩
  next h =>
  generalize ((wkt_import.WktParser.new.set_strictness wkt.WktStrictness.Lenient).2.attach_database db).2.create_from_wkt t = e
  cases e with
  | ok a =>
    · simp only [Except.map]
      split
      · next q =>
        refine ⟨?_, fun k => absurd k q, by simp [h, pure, bind]⟩
        refine q3_id_loop _ _ (q3More w) _ ?_ ?_
        · refine q3_id_loop _ _ (q3More w) _ (q3_refl _) ?_
          intro i s hs
          exact q3_push (α := α) hs _
        · intro i s hs
          exact q3_push_bytes (α := α) hs _
      · exact ⟨q3_refl _, fun _ => rfl, by simp [h, pure]⟩
  | error a => exact ⟨q3_refl _, fun _ => rfl, by simp [h, pure, Except.map]⟩

/-- What an object writes keeps the warnings. -/
theorem q3_render (x : Obj) (db : Db) (o : Options α) (w : Warnings) (t : String) (v : Warnings) (h : render x db o w = .ok (t, v)) :
    q3More w v := by
  revert h
  suffices Q3Ens (render x db o w) fun r => q3More w r.2 from fun h => this _ h
  unfold render
  dsimp only
  have rest : ∀ (b : Array String) (f : Dialect → Warnings × Array String → Except String (ForInStep (Warnings × Array String)))
      (k : Warnings × Array String → Except String (String × Warnings)),
      (∀ i s, q3More w s.1 → Q3Ens (f i s) fun r => q3More w r.value.1) → (∀ s, q3More w s.1 → Q3Ens (k s) fun r => q3More w r.2) →
      Q3Ens (forIn o.dialects (w, b) f >>= k) fun r => q3More w r.2 := by
    intro b f k h1 h2
    exact q3e_bind (q3e_array _ _ (fun s : Warnings × Array String => q3More w s.1) _ (q3_refl _) h1) h2
  have step : ∀ (s : Warnings) (d : Dialect) (t : String) (e : Except String (Option String)), q3More w s →
      q3More w (output_block d t e o s).2 := fun s d t e h => q3_trans h (q3_output_block d t e o s).1
  have grids : ∀ (s : Warnings) (p : model.CoordinateOperation α), q3More w s → q3More w (missing_grids p db s).2 :=
    fun s p h => q3_trans h (q3_missing_grids p db s).1
  split <;> refine rest _ _ _ (fun i s hs => q3e_pure (step _ _ _ _ hs)) (fun s hs => ?_) <;> split <;>
    first
    | exact q3e_pure hs
    | exact q3e_ite (fun _ => q3e_pure (grids _ _ hs)) (fun _ => q3e_pure hs)

/-- What a dated CRS writes keeps the warnings. -/
theorem q3_render_metadata (m : coordinate_metadata.CoordinateMetadata α) (db : Db) (o : Options α) (w : Warnings) :
    q3More w (render_metadata m db o w).2 := by
  unfold render_metadata
  simp only [Id.run]
  refine q3_id_loop _ _ (fun s : Warnings × Array String => q3More w s.1) _ (q3_refl _) ?_
  intro d s hs
  have step : ∀ (t : String) (e : Except String (Option String)), q3More w (output_block d t e o s.1).2 :=
    fun t e => q3_trans hs (q3_output_block d t e o s.1).1
  cases d
  case Proj | Sql => exact hs
  case ProjJson => exact step _ _
  all_goals
    dsimp only
    generalize coordinate_metadata.CoordinateMetadata.export_to_wkt m _ = e
    rcases e with e | ⟨a, b⟩ <;> exact step _ _

/-- Reading a side keeps the warnings. -/
theorem q3_load_side (db : Db) (d : Side) (o : Options α) (w : Warnings) :
    Q3Ens (load_side db d o w) fun r => q3More w r.2 := by
  have hr := fun t => (q3_read_wkt db t o w).1
  unfold load_side
  dsimp only
  repeat' first
    | with_reducible exact q3e_throw_bind
    | (with_reducible refine q3e_pure ?_; exact hr _)
    | with_reducible refine q3e_ite (fun _ => ?_) (fun _ => ?_)
    | with_reducible refine q3e_any (fun _ => ?_)
    | split

/-- What is described keeps the warnings. -/
theorem q3_describe (o : Options α) (t : String) (w : Warnings) (c : Option Gen.context.Context) :
    Q3Ens (describe o t w c) fun r => q3More w r.2 := by
  have hr := fun db t => (q3_read_wkt (α := α) db t o w).1
  have render_ok : ∀ (x : Obj) (db : Db) (s : Warnings), q3More w s → ∀ t v, render x db o s = .ok (t, v) → q3More w v :=
    fun x db s h t v e => q3_trans h (q3_render x db o s t v e)
  have meta_ok : ∀ (m) (db : Db) (s : Warnings), q3More w s → q3More w (render_metadata m db o s).2 :=
    fun m db s h => q3_trans h (q3_render_metadata m db o s)
  unfold describe
  dsimp only
  repeat' first
    | with_reducible exact q3e_throw_bind
    | (with_reducible refine q3e_pure ?_
       with_reducible first
       | exact hr _ _
       | exact meta_ok _ _ _ (hr _ _)
       | exact render_ok _ _ _ (hr _ _) _ _ (by assumption)
       | exact q3_refl _
       | exact render_ok _ _ _ (q3_refl _) _ _ (by assumption))
    | with_reducible refine q3e_ite (fun _ => ?_) (fun _ => ?_)
    | with_reducible refine q3e_any (fun _ => ?_)
    | split

/-- The candidate operations keep the warnings. -/
theorem q3_candidates (o : Options α) (w : Warnings) (c : Option Gen.context.Context) :
    Q3Ens (candidates o w c) fun r => q3More w r.2 := by
  have side_ok : ∀ (db : Db) (d : Side) (s : Warnings), q3More w s → Q3Ens (load_side db d o s) fun r => q3More w r.2 :=
    fun db d s h r e => q3_trans h (q3_load_side db d o s r e)
  have render_ok : ∀ (x : Obj) (db : Db) (s : Warnings), q3More w s → Q3Ens (render x db o s) fun r => q3More w r.2 :=
    fun x db s h r e => q3_trans h (q3_render x db o s r.1 r.2 e)
  have render_ok' : ∀ (x : Obj) (db : Db) (s : Warnings), q3More w s → ∀ t v, render x db o s = .ok (t, v) → q3More w v :=
    fun x db s h t v e => render_ok x db s h _ e
  have h0 := q3_refl w
  unfold candidates
  generalize hQ : (fun r : String × Warnings => q3More w r.2) = Q
  refine q3e_any fun db => ?_
  refine q3e_bind (side_ok _ _ _ h0) ?_
  intro a ha
  refine q3e_bind (side_ok _ _ _ ha) ?_
  intro b hb
  dsimp only
  subst hQ
  refine q3e_any fun area => ?_
  refine q3e_any fun ops => ?_
  repeat' first
    | with_reducible exact q3e_throw_bind
    | (with_reducible refine q3e_pure ?_
       with_reducible first
       | exact hb
       | assumption
       | (dsimp only [ForInStep.value]; assumption)
       | exact render_ok' _ _ _ hb _ _ (by assumption))
    | with_reducible refine q3e_ite (fun _ => ?_) (fun _ => ?_)
    | with_reducible refine q3e_bind (render_ok _ _ _ (by assumption)) ?_
    | (refine q3e_bind (P := fun s : Warnings × String => q3More w s.1) (q3e_array _ _ _ _ hb ?_) ?_)
    | with_reducible refine q3e_any (fun _ => ?_)
    | with_reducible intro _
    | split

/-- A run that answers gives its warnings after those it was given, whatever it did: none is lost and none changes place. -/
theorem q3_execute (a : Array String) (w : Warnings) (c : Option Gen.context.Context) (t : String) (v : Warnings)
    (h : execute (α := α) a w c = .ok (t, v)) : q3More w v := by
  revert h
  suffices Q3Ens (execute (α := α) a w c) fun r => q3More w r.2 from fun h => this _ h
  have h0 := q3_refl w
  have cand : ∀ (o : Options α) (s : Warnings), q3More w s → ∀ t v, candidates o s c = .ok (t, v) → q3More w v :=
    fun o s h t v e => q3_trans h (q3_candidates o s c _ e)
  have desc : ∀ (o : Options α) (x : String) (s : Warnings), q3More w s → ∀ t v, describe o x s c = .ok (t, v) → q3More w v :=
    fun o x s h t v e => q3_trans h (q3_describe o x s c _ e)
  have h1 : ∀ l, q3More w (Warnings.push (α := α) w l) := fun l => q3_push (α := α) h0 l
  unfold execute
  repeat' first
    | with_reducible exact q3e_throw_bind
    | with_reducible exact q3e_throw
    | (with_reducible refine q3e_pure ?_
       with_reducible first
       | assumption
       | exact h1 _
       | exact cand _ _ h0 _ _ (by assumption)
       | exact desc _ _ _ h0 _ _ (by assumption)
       | exact cand _ _ (h1 _) _ _ (by assumption)
       | exact desc _ _ _ (h1 _) _ _ (by assumption))
    | with_reducible refine q3e_ite (fun _ => ?_) (fun _ => ?_)
    | with_reducible refine q3e_any (fun _ => ?_)
    | dsimp only
    | split

end ProjModel.Q3Warn
