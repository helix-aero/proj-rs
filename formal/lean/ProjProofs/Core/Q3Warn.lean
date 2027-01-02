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

/-- The warnings that come back after those of `w`, with an answer as with an error. -/
def Q3Keep {ε β : Type} (w : Warnings) (x : Except (ε × Warnings) (β × Warnings)) : Prop :=
  (∀ r, x = .ok r → q3More w r.2) ∧ ∀ e, x = .error e → q3More w e.2

section keep
variable {ε β γ : Type} {w : Warnings}

private theorem q3k_pure {r : β × Warnings} (h : q3More w r.2) : Q3Keep w (Pure.pure r : Except (ε × Warnings) (β × Warnings)) :=
  ⟨fun _ e => by cases e; exact h, fun _ e => by cases e⟩

private theorem q3k_throw {r : ε × Warnings} (h : q3More w r.2) : Q3Keep w (throw r : Except (ε × Warnings) (β × Warnings)) :=
  ⟨fun _ e => by (cases e), fun _ e => by cases e; exact h⟩

private theorem q3k_throw_bind {r : ε × Warnings} (h : q3More w r.2) {k : γ → Except (ε × Warnings) (β × Warnings)} :
    Q3Keep w ((throw r : Except (ε × Warnings) γ) >>= k) :=
  ⟨fun _ e => by (cases e), fun _ e => by cases e; exact h⟩

private theorem q3k_lift {x : Except ε γ} {v : Warnings} {k : γ → Except (ε × Warnings) (β × Warnings)} (h : q3More w v)
    (hk : ∀ a, Q3Keep w (k a)) : Q3Keep w (Except.mapError (fun e => (e, v)) x >>= k) := by
  cases x with
  | ok a => exact hk a
  | error e => exact ⟨fun _ e => by (cases e), fun _ e => by cases e; exact h⟩

private theorem q3k_same {x : Except (ε × Warnings) (γ × Warnings)} {k : γ × Warnings → Except (ε × Warnings) (β × Warnings)}
    (h : Q3Keep w x) (hk : ∀ a, q3More w a.2 → Q3Keep w (k a)) : Q3Keep w (Except.mapError (fun (e, v) => (e, v)) x >>= k) := by
  cases x with
  | ok a => exact hk a (h.1 a rfl)
  | error e => exact ⟨fun _ e => by (cases e), fun _ k => by cases k; exact h.2 e rfl⟩

private theorem q3k_ite {c : Prop} [Decidable c] {a b : Except (ε × Warnings) (β × Warnings)} (ha : Q3Keep w a) (hb : Q3Keep w b) :
    Q3Keep w (if c then a else b) := by
  split
  · exact ha
  · exact hb

private theorem q3k_loop {ι σ : Type} (l : Array ι) (f : ι → σ → Except (ε × Warnings) (ForInStep σ)) (I : σ → Prop) (s : σ)
    {k : σ → Except (ε × Warnings) (β × Warnings)} (h0 : I s)
    (step : ∀ i s, I s → (∀ r, f i s = .ok r → I r.value) ∧ ∀ e, f i s = .error e → q3More w e.2) (hk : ∀ s, I s → Q3Keep w (k s)) :
    Q3Keep w (forIn l s f >>= k) := by
  rw [← Array.forIn_toList]
  generalize l.toList = l
  induction l generalizing s with
  | nil => exact hk s h0
  | cons i l ih =>
    rw [List.forIn_cons]
    have st := step i s h0
    generalize f i s = x at st
    cases x with
    | error e => exact ⟨fun _ k => by (cases k), fun _ k => by cases k; exact st.2 e rfl⟩
    | ok r =>
      have := st.1 r rfl
      cases r with
      | done b => exact hk b this
      | yield b => exact ih b this

end keep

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
theorem q3_render (x : Obj) (db : Db) (o : Options α) (w : Warnings) : Q3Keep w (render x db o w) := by
  unfold render
  extract_lets w0 b0 j0 k
  have hk : ∀ b, Q3Keep w (k () b) := by
    intro b
    refine q3k_loop _ _ (fun s : Warnings × Array String => q3More w s.1) _ (q3_refl _) ?_ ?_
    · intro d s hs
      refine ⟨fun r e => ?_, fun e h => by cases h⟩
      cases e
      exact q3_trans hs (q3_output_block d _ _ o s.1).1
    · intro s hs
      dsimp only
      split
      · refine q3k_ite (q3k_pure ?_) (q3k_pure hs)
        exact q3_trans hs (q3_missing_grids _ db s.1).1
      · exact q3k_pure hs
  clear_value k
  exact q3k_ite (hk _) (hk _)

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
theorem q3_load_side (db : Db) (d : Side) (o : Options α) (w : Warnings) : Q3Keep w (load_side db d o w) := by
  have hr := fun t => (q3_read_wkt db t o w).1
  unfold load_side
  dsimp only
  repeat' first
    | (with_reducible refine q3k_throw_bind ?_; exact hr _)
    | (with_reducible refine q3k_pure ?_; exact hr _)
    | with_reducible refine q3k_ite ?_ ?_
    | (with_reducible refine q3k_lift (hr _) (fun _ => ?_))
    | split

/-- What is described keeps the warnings. -/
theorem q3_describe (o : Options α) (t : String) (w : Warnings) (c : Option Gen.context.Context) : Q3Keep w (describe o t w c) := by
  have hr := fun db t => (q3_read_wkt (α := α) db t o w).1
  have meta_ok : ∀ (m) (db : Db) (s : Warnings), q3More w s → q3More w (render_metadata m db o s).2 :=
    fun m db s h => q3_trans h (q3_render_metadata m db o s)
  have ok : ∀ {x : Obj} {db : Db} {s : Warnings} {t v}, render x db o s = .ok (t, v) → q3More w s → q3More w v :=
    fun e h => q3_trans h ((q3_render _ _ _ _).1 _ e)
  have er : ∀ {x : Obj} {db : Db} {s : Warnings} {t v}, render x db o s = .error (t, v) → q3More w s → q3More w v :=
    fun e h => q3_trans h ((q3_render _ _ _ _).2 _ e)
  unfold describe
  dsimp only
  repeat' first
    | (with_reducible refine q3k_pure ?_
       with_reducible first
       | exact meta_ok _ _ _ (hr _ _)
       | exact ok (by assumption) (hr _ _)
       | exact er (by assumption) (hr _ _)
       | exact ok (by assumption) (q3_refl _)
       | exact er (by assumption) (q3_refl _))
    | with_reducible refine q3k_ite ?_ ?_
    | with_reducible refine q3k_lift (hr _ _) (fun _ => ?_)
    | with_reducible refine q3k_lift (q3_refl _) (fun _ => ?_)
    | with_reducible refine q3k_lift (ok (by assumption) (hr _ _)) (fun _ => ?_)
    | with_reducible refine q3k_lift (er (by assumption) (hr _ _)) (fun _ => ?_)
    | with_reducible refine q3k_lift (ok (by assumption) (q3_refl _)) (fun _ => ?_)
    | with_reducible refine q3k_lift (er (by assumption) (q3_refl _)) (fun _ => ?_)
    | split

/-- The candidate operations keep the warnings. -/
theorem q3_candidates (o : Options α) (w : Warnings) (c : Option Gen.context.Context) : Q3Keep w (candidates o w c) := by
  have side_ok : ∀ (db : Db) (d : Side) (s : Warnings), q3More w s → Q3Keep w (load_side db d o s) :=
    fun db d s h => ⟨fun r e => q3_trans h ((q3_load_side db d o s).1 r e), fun r e => q3_trans h ((q3_load_side db d o s).2 r e)⟩
  have render_ok : ∀ (x : Obj) (db : Db) (s : Warnings), q3More w s → Q3Keep w (render x db o s) :=
    fun x db s h => ⟨fun r e => q3_trans h ((q3_render x db o s).1 r e), fun r e => q3_trans h ((q3_render x db o s).2 r e)⟩
  unfold candidates
  extract_lets w0 st tt tst n0 gc n1
  refine q3k_lift (q3_refl _) fun db => ?_
  extract_lets db'
  refine q3k_same (side_ok _ _ _ (q3_refl _)) ?_
  rintro ⟨⟨s1, e1⟩, wa⟩ ha
  dsimp -zeta only
  extract_lets w1
  refine q3k_same (side_ok _ _ _ ha) ?_
  rintro ⟨⟨t1, e2⟩, wb⟩ hb
  replace hb : q3More w wb := hb
  dsimp -zeta only
  extract_lets w2 ep we
  generalize (if (o.promote_3d = true) ∨ (we = true) then (s1, t1) else promote_by_name (α := α) db' st tt s1 t1) = q
  obtain ⟨q1, q2⟩ := q
  refine q3k_lift hb fun area => ?_
  extract_lets ar
  refine q3k_lift hb fun ops => ?_
  extract_lets ops' first r jr jp
  have hj : ∀ n, Q3Keep w (jp () n) := by
    intro n
    unfold jp
    have k : Q3Keep w r := render_ok first db' w2 hb
    have hr : ∀ v, q3More w v → Q3Keep w (jr () v) := fun v hv => q3k_lift hv fun _ => q3k_pure hv
    clear_value jr r
    refine q3k_ite ?_ ?_
    · split
      · exact hr _ (k.1 _ rfl)
      · exact hr _ (k.2 _ rfl)
    · refine q3k_loop _ _ (fun s : Warnings × String => q3More w s.1) _ hb ?_ (fun s hs => q3k_pure hs)
      rintro ⟨i, op⟩ s hs
      have one : ∀ (x : Obj) (g : String → String), (∀ r, (Except.mapError (fun x => (x.1, x.2)) (render x db' o s.1) >>= fun x =>
          (Pure.pure (ForInStep.yield (x.2, g x.1)) : Except (String × Warnings) (ForInStep (Warnings × String)))) = .ok r → q3More w r.value.1) ∧
          ∀ e, (Except.mapError (fun x => (x.1, x.2)) (render x db' o s.1) >>= fun x =>
          (Pure.pure (ForInStep.yield (x.2, g x.1)) : Except (String × Warnings) (ForInStep (Warnings × String)))) = .error e → q3More w e.2 := by
        intro x g
        have k := render_ok x db' s.1 hs
        generalize render x db' o s.1 = y at k
        cases y with
        | ok r => exact ⟨fun r' e => by (cases e; exact k.1 _ rfl), fun _ e => by (cases e)⟩
        | error r => exact ⟨fun _ e => by (cases e), fun r' e => by (cases e; exact k.2 _ rfl)⟩
      dsimp only
      split
      · exact ⟨fun _ e => by (cases e; exact hs), fun _ e => by (cases e)⟩
      · split
        · exact one _ fun t => _ ++ (_ ++ t ++ _)
        · exact one _ fun t => _ ++ (_ ++ t ++ _)
  clear_value jp
  dsimp only
  repeat' first
    | with_reducible exact hj _
    | with_reducible refine q3k_ite ?_ ?_
    | split

/-- A run gives its warnings after those it was given, whether it answers or ends on an error: none is lost and none changes place. -/
theorem q3_execute (a : Array String) (w : Warnings) (c : Option Gen.context.Context) : Q3Keep w (execute (α := α) a w c) := by
  have h0 := q3_refl w
  have cand : ∀ (o : Options α) (s : Warnings), q3More w s → Q3Keep w (candidates o s c) :=
    fun o s h => ⟨fun r e => q3_trans h ((q3_candidates o s c).1 r e), fun r e => q3_trans h ((q3_candidates o s c).2 r e)⟩
  have desc : ∀ (o : Options α) (x : String) (s : Warnings), q3More w s → Q3Keep w (describe o x s c) :=
    fun o x s h => ⟨fun r e => q3_trans h ((q3_describe o x s c).1 r e), fun r e => q3_trans h ((q3_describe o x s c).2 r e)⟩
  unfold execute
  extract_lets w0 l0 jl jo pw w1 js
  have hl : ∀ v l, q3More w v → Q3Keep w (jl () v l) := fun v l hv => q3k_pure hv
  clear_value jl
  have ho : ∀ v o, q3More w v → Q3Keep w (jo () v o) := by
    intro v o hv
    unfold jo
    extract_lets r14 j1 j2
    have h1 : ∀ l, Q3Keep w (j1 () l) := by
      intro l
      unfold j1
      refine q3k_ite ?_ ?_
      · extract_lets jr
        have k : Q3Keep w r14 := cand _ _ hv
        have hr : ∀ v, q3More w v → Q3Keep w (jr () v) := fun v hv => q3k_lift hv fun _ => hl _ _ hv
        clear_value jr r14
        split
        · exact hr _ (k.1 _ rfl)
        · exact hr _ (k.2 _ rfl)
      · split
        · next code _ =>
          refine q3k_ite (q3k_throw_bind hv) ?_
          extract_lets r jr
          have k : Q3Keep w r := desc _ code _ hv
          have hr : ∀ v, q3More w v → Q3Keep w (jr () v) := fun v hv => q3k_lift hv fun _ => hl _ _ hv
          clear_value jr r
          split
          · exact hr _ (k.1 _ rfl)
          · exact hr _ (k.2 _ rfl)
        · exact q3k_ite (q3k_throw_bind hv) (hl _ _ hv)
    clear_value j1
    have h2 : ∀ l, Q3Keep w (j2 () l) := by
      intro l
      unfold j2
      split
      · exact q3k_lift hv fun _ => q3k_lift hv fun _ => h1 _
      · exact h1 _
    clear_value j2
    exact q3k_ite (q3k_lift hv fun _ => q3k_lift hv fun _ => h2 _) (h2 _)
  clear_value jo
  have hs : ∀ o, Q3Keep w (js () o) := fun o =>
    q3k_ite (q3k_ite (q3k_throw_bind h0) (ho _ _ (q3_push (α := α) h0 _))) (ho _ _ h0)
  clear_value js
  exact q3k_ite (q3k_lift h0 fun _ => q3k_pure h0) (q3k_lift h0 fun _ => q3k_ite (q3k_pure h0) (q3k_ite (q3k_pure h0)
    (q3k_ite (q3k_pure h0) (q3k_ite (q3k_lift h0 fun _ => q3k_pure h0) (q3k_ite (q3k_throw_bind h0) (q3k_ite (hs _) (hs _)))))))

end ProjModel.Q3Warn
