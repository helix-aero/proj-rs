import ProjProofs.Reals
import ProjModel.Gen.iso19111.wkt_import.s04
import ProjModel.Gen.iso19111.wkt_import.s05
import ProjModel.Gen.crs.s15

/-! # The reader of WKT: what an accepted text leaves in the reader

`Reads p q`: from the reader `p` to the reader `q`, no warning and no fault of grammar is lost, and a strict reader has no
fault of grammar and no warning more, but the one that says that an identifier was taken off a geographic CRS. -/

namespace ProjModel.N4R

open ProjModel Gen.iso19111 Gen.iso19111.wkt_import

variable {α : Type} [Num α]
set_option linter.unusedSectionVars false

/-- The only warning of a strict reader. -/
def unset : String := "Coordinate system of GeographicCRS in the WKT definition is different from the one of the authority. Unsetting the identifier to avoid confusion"

structure Reads (p q : WktParser α) : Prop where
  strict : q.strict = p.strict
  database : q.db = p.db
  warned : ∃ w : Array String, q.warnings = p.warnings ++ w ∧ (p.strict = true → ∀ m ∈ w, m = unset)
  grammar : ∃ w : Array String, q.grammar_errors = p.grammar_errors ++ w ∧ (p.strict = true → w = #[])

theorem Reads.refl (p : WktParser α) : Reads p p :=
  ⟨rfl, rfl, ⟨#[], by rw [Array.append_empty], fun _ m h => by simp at h⟩, ⟨#[], by rw [Array.append_empty], fun _ => rfl⟩⟩

theorem Reads.trans {p q r : WktParser α} (h : Reads p q) (k : Reads q r) : Reads p r := by
  obtain ⟨s1, d1, ⟨w1, e1, f1⟩, ⟨g1, i1, j1⟩⟩ := h
  obtain ⟨s2, d2, ⟨w2, e2, f2⟩, ⟨g2, i2, j2⟩⟩ := k
  refine ⟨s2.trans s1, d2.trans d1, ⟨w1 ++ w2, by rw [e2, e1, Array.append_assoc], fun s m hm => ?_⟩,
    ⟨g1 ++ g2, by rw [i2, i1, Array.append_assoc], fun s => by rw [j1 s, j2 (s1.trans s)]; rfl⟩⟩
  rcases Array.mem_append.mp hm with hm | hm
  · exact f1 s m hm
  · exact f2 (s1.trans s) m hm

/-- What `Reads` looks at. -/
def seen (p : WktParser α) := (p.strict, p.db, p.warnings, p.grammar_errors)

theorem Reads.set {p q r : WktParser α} (h : Reads p q) (e : seen (α := α) r = seen (α := α) q) : Reads p r := by
  simp only [seen, Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3, e4⟩ := e
  exact ⟨e1 ▸ h.strict, e2 ▸ h.database, e3 ▸ h.warned, e4 ▸ h.grammar⟩

/-- The predicate `P` holds of the result, if there is one. -/
def Ok {ε β : Type} (P : β → Prop) (x : Except ε β) : Prop := ∀ g, x = .ok g → P g

variable {ε β γ δ : Type} {P : β → Prop}

theorem Ok.pure {x : β} (h : P x) : Ok (ε := ε) P (Pure.pure x) := by rintro _ ⟨⟩; exact h
theorem Ok.throw {e : ε} : Ok P (MonadExcept.throw e : Except ε β) := by rintro _ ⟨⟩
theorem Ok.bind (Q : γ → Prop) {x : Except ε γ} {k : γ → Except ε β} (hx : Ok Q x) (hk : ∀ r, Q r → Ok P (k r)) :
    Ok P (x >>= k) := by
  intro g e
  cases x with
  | error e' => cases e
  | ok r => exact hk r (hx r rfl) g e
theorem Ok.throwBind {e : ε} {k : γ → Except ε β} : Ok P ((MonadExcept.throw e : Except ε γ) >>= k) := by rintro _ ⟨⟩
theorem Ok.bindAny {x : Except ε γ} {k : γ → Except ε β} (hk : ∀ r, Ok P (k r)) : Ok P (x >>= k) :=
  Ok.bind (fun _ => True) (fun _ _ => trivial) fun r _ => hk r
theorem Ok.ite {p : Prop} [Decidable p] {x y : Except ε β} (hx : p → Ok P x) (hy : ¬p → Ok P y) :
    Ok P (if p then x else y) := by split <;> rename_i h <;> [exact hx h; exact hy h]
theorem Ok.step (Q : γ → Prop) {v : γ} {k : γ → Except ε β} (hv : Q v) (hk : ∀ t, Q t → Ok P (k t)) :
    Ok P (have t := v; k t) := hk v hv
theorem Ok.stepAny {v : γ} {k : γ → Except ε β} (hk : ∀ t, Ok P (k t)) : Ok P (have t := v; k t) := hk v
theorem Ok.after {p q : WktParser α} {w : β → WktParser α} {x : Except ε β} (h : Reads p q)
    (hx : Ok (fun r => Reads q (w r)) x) : Ok (fun r => Reads p (w r)) x := fun r e => h.trans (hx r e)

/-- The state in a step of a loop. -/
def out {β : Type} : ForInStep β → β
  | .yield b => b
  | .done b => b

/-- A loop: an invariant kept by every turn that is accepted holds at the end. -/
theorem Ok.loop (I : β → Prop) (l : Array γ) (body : γ → β → Except ε (ForInStep β)) {x : β} (hx : I x)
    (hb : ∀ y s, I s → Ok (fun r => I (out r)) (body y s)) : Ok I (forIn l x body) := by
  rw [← Array.forIn_toList]
  generalize l.toList = l
  induction l generalizing x with
  | nil => exact Ok.pure hx
  | cons y l ih =>
    rw [List.forIn_cons]
    refine Ok.bind _ (hb y x hx) fun r hr => ?_
    cases r with
    | done s => exact Ok.pure hr
    | yield s => exact ih hr

open Lean Elab Tactic Meta in
/-- Where the reader is in a value of this type. -/
partial def pathTo (t : Expr) (e : Expr) : MetaM (Option Expr) := do
  let t := t.consumeMData
  if t.isAppOf ``WktParser then return some e
  if t.isAppOfArity ``Prod 2 || t.isAppOfArity ``MProd 2 then
    let a := t.appFn!.appArg!; let b := t.appArg!
    let s := if t.isAppOf ``Prod then ``Prod else ``MProd
    if let some r ← pathTo b (← mkAppM (s ++ `snd) #[e]) then return some r
    return ← pathTo a (← mkAppM (s ++ `fst) #[e])
  return none

open Lean Elab Tactic Meta in
/-- `fun s => Reads p (the reader in s)`. -/
def invariant (p : Expr) (t : Expr) : MetaM (Option Expr) :=
  withLocalDeclD `s t fun s => do
    let some r ← pathTo t s | return none
    return some (← mkLambdaFVars #[s] (← mkAppM ``Reads #[p, r]))

open Lean Elab Tactic Meta in
/-- The function a known fact is about. -/
partial def subject (t : Expr) : Option Name :=
  let t := t.consumeMData
  if t.isAppOf ``ProjModel.N4R.Ok || t.isAppOf ``ProjModel.N4R.Reads then t.appArg!.getAppFn.constName?
  else match t with
    | .forallE _ _ b _ => subject b
    | _ => none

open Lean Elab Tactic Meta in
/-- The fact, among those given, about the function called by `x`. -/
def factFor (ls : Array (TSyntax `term)) (x : Expr) : TacticM (TSyntax `term) := withMainContext do
  let some c := x.consumeMData.getAppFn.constName? | throwError "no function called"
  for l in ls do
    let t ← withoutModifyingState (do instantiateMVars (← inferType (← Term.elabTerm l none)))
    if subject t == some c then return l
  throwError "nothing is known of {c}"

open Lean Elab Tactic Meta in
/-- One step of a reader, chosen by the shape of the program: `p` is the reader of the start, the terms given are what is
known of the functions called. -/
elab "read1" p:ident "[" ls:term,* "]" : tactic => withMainContext do
  let ls := ls.getElems
  let p ← elabTerm p none
  let t := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
  unless t.isAppOfArity ``ProjModel.N4R.Ok 4 do throwError "not a result"
  let goalP := t.appFn!.appArg!
  let e := t.appArg!.consumeMData
  let okOf (t : Expr) : MetaM (Option Expr) := do
    let t := t.consumeMData
    if t.isAppOfArity ``Except 2 then invariant p t.appArg! else return none
  let call (x : Expr) : TacticM (TSyntax `tactic) := do
    let l ← factFor ls x
    `(tactic| exact Ok.after (by with_reducible assumption) $l)
  match e with
  | .letE x ty v b _ =>
    let w ← Term.exprToSyntax v
    let k ← Term.exprToSyntax (.lam x ty b .default)
    if let some q ← invariant p ty then
      let q ← Term.exprToSyntax q
      let f ← try (do let l ← factFor ls v; `(tactic| exact Reads.trans (by with_reducible assumption) $l)) catch _ =>
        `(tactic| exact Reads.set (by with_reducible assumption) (by rfl))
      evalTactic (← `(tactic|
        (refine Ok.step $q (v := $w) (k := $k) (by first | with_reducible assumption | $f:tactic) ?_; intro _ _)))
    else if let some q ← okOf ty then
      let q ← Term.exprToSyntax q
      evalTactic (← `(tactic| (refine Ok.step (Ok $q) (v := $w) (k := $k) (by $(← call v):tactic) ?_; intro _ _)))
    else if ty.isForall && ty.getForallBody.consumeMData.isAppOf ``Except then
      let q ← withLocalDeclD `j ty fun j => forallTelescope ty fun xs _ => do
        let mut g ← mkAppM ``ProjModel.N4R.Ok #[goalP, mkAppN j xs]
        for y in xs.reverse do
          if let some i ← invariant p (← inferType y) then
            g ← mkArrow (i.beta #[y]) g
        mkLambdaFVars #[j] (← mkForallFVars xs g)
      let q ← Term.exprToSyntax q
      evalTactic (← `(tactic| (refine Ok.step $q (v := $w) (k := $k) ?_ ?_ <;> [(beta_reduce; intros); intro _ _])))
    else evalTactic (← `(tactic| (refine Ok.stepAny (v := $w) (k := $k) ?_; intro _)))
  | _ =>
    let h := e.getAppFn
    if h.isFVar then
      for d in (← getLCtx) do
        let u := (← instantiateMVars d.type).consumeMData.headBeta
        let b := u.getForallBody.headBeta
        if u.isForall && b.isAppOf ``ProjModel.N4R.Ok && b.appArg!.getAppFn == h then
          let j ← Term.exprToSyntax d.toExpr
          evalTactic (← `(tactic| (apply $j <;> with_reducible assumption)))
          return
      throwError "no join point"
    else if e.isAppOf ``Pure.pure then
      evalTactic (← `(tactic| refine Ok.pure ?_))
      evalTactic (← `(tactic| first | with_reducible assumption | (dsimp only [out]; with_reducible assumption)))
    else if e.isAppOf ``MonadExcept.throw then evalTactic (← `(tactic| exact Ok.throw))
    else if e.isAppOf ``ite then evalTactic (← `(tactic| (refine Ok.ite ?_ ?_ <;> intro _)))
    else if e.isAppOf ``Bind.bind then
      let x := e.appFn!.appArg!
      if x.isAppOf ``MonadExcept.throw then evalTactic (← `(tactic| exact Ok.throwBind))
      else if let some q ← okOf (← whnfR (← inferType x)) then
        let q ← Term.exprToSyntax q
        if x.isAppOf ``ForIn.forIn then
          evalTactic (← `(tactic| (refine Ok.bind $q (Ok.loop _ _ _ (by with_reducible assumption) ?_) ?_ <;> [intro _ _ _; intro _ _])))
        else evalTactic (← `(tactic| (refine Ok.bind $q (by $(← call x):tactic) ?_; intro _ _)))
      else evalTactic (← `(tactic| (refine Ok.bindAny ?_; intro _)))
    else
      if let some m ← matchMatcherApp? e then
        if m.discrs.size == 1 && !m.discrs[0]!.isFVar then
          let d := m.discrs[0]!
          let ty ← whnfR (← inferType d)
          if let some q ← invariant p ty then
            let q ← Term.exprToSyntax (q.beta #[d])
            let l ← factFor ls d
            let d ← Term.exprToSyntax d
            evalTactic (← `(tactic| have h : $q := Reads.trans (by with_reducible assumption) $l))
            evalTactic (← `(tactic| (rename_i h; revert h; generalize $d = v; cases v; intro _; dsimp -zeta only at *)))
            return
          if ty.isAppOf ``Prod then
            let d ← Term.exprToSyntax d
            evalTactic (← `(tactic| (generalize $d = v; cases v; dsimp -zeta only)))
            return
        if m.discrs.size == 1 && m.discrs[0]!.isFVar then
          let ty ← whnfR (← inferType m.discrs[0]!)
          if ty.isAppOf ``Prod then
            let f := m.discrs[0]!.fvarId!
            liftMetaTactic fun g => do return (← g.cases f).toList.map (·.mvarId)
            evalTactic (← `(tactic| dsimp -zeta only at *))
            return
      evalTactic (← `(tactic| (split <;> try (rename_i h; replace h := (h : Ok _ (Except.ok _)) _ rfl))))

macro "read" p:ident "[" ls:term,* "]" : tactic => `(tactic| (have start := Reads.refl $p; repeat' (read1 $p [$ls,*])))

variable (p : WktParser α)

theorem n4_recover (m : String) : Ok (Reads p) (WktParser.recover (α := α) p m) := by
  unfold WktParser.recover
  dsimp only
  split
  · exact Ok.throw
  · rename_i h
    refine Ok.pure ⟨rfl, rfl, ⟨#[m], by simp, fun s => absurd s h⟩, ⟨#[], by simp, fun _ => rfl⟩⟩

theorem n4_grammar_bytes (m : Array Int) : Ok (Reads p) (WktParser.grammar_bytes (α := α) p m) := by
  unfold WktParser.grammar_bytes
  dsimp only
  split
  · exact Ok.throw
  · rename_i h
    exact Ok.pure ⟨rfl, rfl, ⟨#[], by simp, fun _ m h => by simp at h⟩, ⟨#[_], Array.push_eq_append, fun s => absurd s h⟩⟩

theorem n4_grammar (m : String) : Ok (Reads p) (WktParser.grammar (α := α) p m) := by
  unfold WktParser.grammar
  read p [n4_grammar_bytes _ _]

theorem n4_anchor_of (n : WktNode) : Ok (fun r => Reads p r.2) (WktParser.anchor_of (α := α) p n) := by
  unfold WktParser.anchor_of
  read p [n4_recover _ _]

theorem n4_build_unit (n : WktNode) (k : model.UnitKind) :
    Ok (fun r => Reads p r.2) (WktParser.build_unit (α := α) p n k) := by
  unfold WktParser.build_unit
  read p [n4_recover _ _]

theorem n4_build_vertical_extent (n : WktNode) :
    Ok (fun r => Reads p r.2) (WktParser.build_vertical_extent (α := α) p n) := by
  unfold WktParser.build_vertical_extent
  read p [n4_recover _ _, n4_build_unit _ _ _]

theorem n4_build_domain (n : WktNode) :
    Ok (fun r => Reads p r.2) (WktParser.build_domain (α := α) p n) := by
  unfold WktParser.build_domain
  read p [n4_recover _ _, n4_build_vertical_extent _ _]

theorem n4_build_id (n q : WktNode) : Ok (fun r => Reads p r.2) (WktParser.build_id (α := α) p n q) := by
  unfold WktParser.build_id
  read p [n4_recover _ _]

/-- The name, the identifiers, the remark and the uses of a node: every fault repaired is told, and a strict reader
repairs none. -/
theorem n4_properties (n : WktNode) (k : NameInNode) : Ok (fun r => Reads p r.2) (WktParser.properties (α := α) p n k) := by
  unfold WktParser.properties
  read p [n4_recover _ _, n4_build_id _ _ _, n4_build_domain _ _]

theorem n4_properties_named (n : WktNode) : Ok (fun r => Reads p r.2) (WktParser.build_properties (α := α) p n) := by
  unfold WktParser.build_properties
  read p [n4_properties _ _ _]

theorem n4_properties_unnamed (n : WktNode) :
    Ok (fun r => Reads p r.2) (WktParser.build_properties_without_name (α := α) p n) := by
  unfold WktParser.build_properties_without_name
  read p [n4_properties _ _ _]

theorem n4_unit_in (n : WktNode) (k : model.UnitKind) : Ok (fun r => Reads p r.2) (WktParser.unit_in (α := α) p n k) := by
  unfold WktParser.unit_in
  refine Ok.bind (fun s => Reads p s.2 ∧ ∀ v, s.1 = some v → Reads p v.2)
    (Ok.loop _ _ _ ⟨Reads.refl p, fun v h => by cases h⟩ ?_) ?_
  · intro y s hs
    dsimp only
    split
    · refine Ok.bind (fun r => Reads p r.2) (Ok.after (w := Prod.snd) hs.1 (n4_build_unit _ _ _)) fun r hr => Ok.pure ⟨hr, ?_⟩
      intro v h; cases h; exact hr
    · exact Ok.pure ⟨hs.1, fun v h => by cases h⟩
  · intro s hs
    dsimp only
    split
    · rename_i v h; exact Ok.pure (hs.2 v h)
    · exact Ok.pure hs.1

theorem n4_parameters_of (n : WktNode) (l a : model.UnitOfMeasure α) (k : ParameterSyntax) :
    Ok (fun r => Reads p r.2) (WktParser.parameters_of (α := α) p n l a k) := by
  unfold WktParser.parameters_of
  read p [n4_properties_named _ _, n4_unit_in _ _ _]

theorem n4_missing_unit (s : String) (u : model.UnitOfMeasure α) :
    Ok (Reads p) (WktParser.missing_unit (α := α) p s u) := by
  unfold WktParser.missing_unit
  read p [n4_recover _ _]

theorem n4_angular_or_warn (n : WktNode) (u : model.UnitOfMeasure α) :
    Ok (fun r => Reads p r.2) (WktParser.angular_or_warn (α := α) p n u) := by
  unfold WktParser.angular_or_warn
  read p [n4_unit_in _ _ _, n4_missing_unit _ _ _]

theorem n4_linear_or_warn (n : WktNode) (u : model.UnitOfMeasure α) :
    Ok (fun r => Reads p r.2) (WktParser.linear_or_warn (α := α) p n u) := by
  unfold WktParser.linear_or_warn
  read p [n4_unit_in _ _ _, n4_missing_unit _ _ _]

theorem n4_build_axis (n : WktNode) (u : Option (model.UnitOfMeasure α)) (k : model.UnitKind) (f : AxisFrame) (o : Int) :
    Ok (fun r => Reads p r.2) (WktParser.build_axis (α := α) p n u k f o) := by
  unfold WktParser.build_axis
  read p [n4_unit_in _ _ _, n4_build_unit _ _ _, n4_missing_unit _ _ _, n4_recover _ _]

theorem n4_build_cs (c : Option WktNode) (n : WktNode) (u : model.UnitOfMeasure α) :
    Ok (fun r => Reads p r.2) (WktParser.build_cs (α := α) p c n u) := by
  unfold WktParser.build_cs
  read p [n4_unit_in _ _ _, n4_build_unit _ _ _, n4_missing_unit _ _ _, n4_recover _ _, n4_build_axis _ _ _ _ _ _,
    n4_angular_or_warn _ _ _, n4_linear_or_warn _ _ _, n4_properties_unnamed _ _, n4_properties_named _ _]

theorem n4_bind_towgs84 (t : model.Crs α) : Ok (fun r => Reads p r.2) (WktParser.bind_towgs84 (α := α) p t) := by
  unfold WktParser.bind_towgs84
  read p [n4_recover _ _]

theorem n4_anchor_epoch_of (n : WktNode) : Ok (fun r => Reads p r.2) (WktParser.anchor_epoch_of (α := α) p n) := by
  unfold WktParser.anchor_epoch_of
  read p [n4_recover _ _]

theorem n4_parse_dynamic (n : WktNode) : Ok (fun r => Reads p r.2) (WktParser.parse_dynamic (α := α) p n) := by
  unfold WktParser.parse_dynamic
  read p [n4_recover _ _]

theorem n4_read_towgs84 (n : WktNode) : Ok (Reads p) (WktParser.read_towgs84 (α := α) p n) := by
  unfold WktParser.read_towgs84
  read p [n4_recover _ _]

theorem n4_build_prime_meridian (n : WktNode) (u : model.UnitOfMeasure α) :
    Ok (fun r => Reads p r.2) (WktParser.build_prime_meridian (α := α) p n u) := by
  unfold WktParser.build_prime_meridian
  read p [n4_properties_named _ _, n4_unit_in _ _ _, n4_recover _ _]

theorem n4_derived (n : WktNode) (b : model.Crs α) (c : model.Conversion α) (s : model.CoordinateSystem α) :
    Ok (fun r => Reads p r.2) (WktParser.derived (α := α) p n b c s) := by
  unfold WktParser.derived
  read p [n4_properties_named _ _]

theorem n4_conversion_from_esri (n : WktNode) (e c : String) (u : model.UnitOfMeasure α × model.UnitOfMeasure α)
    (s : esri_parammap.ReferenceSurface) (k : esri_parammap.EsriRowChoice) :
    Ok (fun r => Reads p r.2) (WktParser.conversion_from_esri (α := α) p n e c u s k) := by
  unfold WktParser.conversion_from_esri
  read p [n4_parameters_of _ _ _ _ _]

theorem n4_pseudo_mercator (n : WktNode) (q : Props α) :
    Ok (fun r => Reads p r.2) (WktParser.pseudo_mercator_projected (α := α) p n q) := by
  unfold WktParser.pseudo_mercator_projected
  read p [n4_build_cs _ _ _ _, n4_bind_towgs84 _ _]

theorem n4_build_vertical_datum (n : WktNode) (d : Option WktNode) :
    Ok (fun r => Reads p r.2) (WktParser.build_vertical_datum (α := α) p n d) := by
  unfold WktParser.build_vertical_datum
  read p [n4_properties_named _ _, n4_anchor_of _ _, n4_anchor_epoch_of _ _, n4_parse_dynamic _ _, n4_recover _ _]

theorem n4_build_engineering_datum (n : WktNode) :
    Ok (fun r => Reads p r.2) (WktParser.build_engineering_datum (α := α) p n) := by
  unfold WktParser.build_engineering_datum
  read p [n4_properties_named _ _, n4_anchor_of _ _]

theorem n4_build_engineering (n : WktNode) :
    Ok (fun r => Reads p r.2) (WktParser.build_engineering (α := α) p n) := by
  unfold WktParser.build_engineering
  read p [n4_properties_named _ _, n4_build_engineering_datum _ _, n4_build_cs _ _ _ _, n4_recover _ _]

theorem n4_build_parametric_datum (n : WktNode) :
    Ok (fun r => Reads p r.2) (WktParser.build_parametric_datum (α := α) p n) := by
  unfold WktParser.build_parametric_datum
  read p [n4_properties_named _ _, n4_anchor_of _ _]

theorem n4_build_parametric_cs (n : WktNode) :
    Ok (fun r => Reads p r.2) (WktParser.build_parametric_cs (α := α) p n) := by
  unfold WktParser.build_parametric_cs
  read p [n4_build_cs _ _ _ _]

theorem n4_build_parametric_crs (n : WktNode) :
    Ok (fun r => Reads p r.2) (WktParser.build_parametric_crs (α := α) p n) := by
  unfold WktParser.build_parametric_crs
  read p [n4_properties_named _ _, n4_build_parametric_datum _ _, n4_build_parametric_cs _ _]

theorem n4_build_temporal_datum (n : WktNode) :
    Ok (fun r => Reads p r.2) (WktParser.build_temporal_datum (α := α) p n) := by
  unfold WktParser.build_temporal_datum
  read p [n4_properties_named _ _, n4_anchor_of _ _]

theorem n4_build_temporal_cs (n : WktNode) :
    Ok (fun r => Reads p r.2) (WktParser.build_temporal_cs (α := α) p n) := by
  unfold WktParser.build_temporal_cs
  read p [n4_build_cs _ _ _ _]

theorem n4_build_temporal_crs (n : WktNode) :
    Ok (fun r => Reads p r.2) (WktParser.build_temporal_crs (α := α) p n) := by
  unfold WktParser.build_temporal_crs
  read p [n4_properties_named _ _, n4_build_temporal_datum _ _, n4_build_temporal_cs _ _]

theorem n4_build_standalone_id (n : WktNode) :
    Ok (fun r => Reads p r.2) (WktParser.build_standalone_id (α := α) p n) := by
  unfold WktParser.build_standalone_id
  read p [n4_build_id _ _ _]

theorem n4_build_ellipsoid (n : WktNode) : Ok (fun r => Reads p r.2) (WktParser.build_ellipsoid (α := α) p n) := by
  unfold WktParser.build_ellipsoid
  read p [n4_properties_named _ _, n4_unit_in _ _ _, n4_recover _ _, n4_grammar _ _]

theorem n4_build_ensemble (n : WktNode) (m : Option (model.PrimeMeridian α)) (b : EnsembleBody) :
    Ok (fun r => Reads p r.2) (WktParser.build_ensemble (α := α) p n m b) := by
  unfold WktParser.build_ensemble
  read p [n4_properties_named _ _, n4_properties_unnamed _ _, n4_build_ellipsoid _ _, n4_recover _ _,
    n4_grammar _ _]

theorem n4_build_geodetic_datum (n : WktNode) (m : model.PrimeMeridian α) (d : Option WktNode) :
    Ok (fun r => Reads p r.2) (WktParser.build_geodetic_datum (α := α) p n m d) := by
  unfold WktParser.build_geodetic_datum
  read p [n4_properties_named _ _, n4_build_ellipsoid _ _, n4_build_ensemble _ _ _ _, n4_anchor_of _ _,
    n4_anchor_epoch_of _ _, n4_parse_dynamic _ _, n4_read_towgs84 _ _, n4_recover _ _]

theorem n4_build_vertical (n : WktNode) : Ok (fun r => Reads p r.2) (WktParser.build_vertical (α := α) p n) := by
  unfold WktParser.build_vertical
  read p [n4_properties_named _ _, n4_build_vertical_datum _ _ _, n4_build_ensemble _ _ _ _, n4_build_cs _ _ _ _,
    n4_build_geodetic_datum _ _ _ _, n4_recover _ _]

theorem n4_warn_unset (t : model.GeographicCRS α) :
    (WktParser.warn_unset_geographic_id (α := α) p t).1.warnings = p.warnings.push unset ∧
      (WktParser.warn_unset_geographic_id (α := α) p t).2 = { t with identified := { t.identified with identifiers := #[] } } ∧
      Reads p (WktParser.warn_unset_geographic_id (α := α) p t).1 :=
  ⟨rfl, rfl, rfl, rfl, ⟨#[unset], Array.push_eq_append, fun _ m h => by simpa using h⟩, ⟨#[], by rw [Array.append_empty]; rfl, fun _ => rfl⟩⟩

end ProjModel.N4R
