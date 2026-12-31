import ProjModel.Gen.proj_iso.s18
import Mathlib.Tactic
import Lean.Elab.Tactic

/-! # `proj_iso`: what a pair of CRSs becomes -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace ProjModel.R2Pair

open ProjModel Gen.proj_iso Gen.iso19111 Gen.iso19111.alternatives

variable {α : Type} [Num α]

private def R2Some {β : Type} (x : Option β) (P : β → Prop) : Prop := ∀ r, x = some r → P r

section some
variable {β γ : Type}

private theorem r2o_bind {x : Option β} {k : β → Option γ} {P : β → Prop} {Q : γ → Prop} (h : R2Some x P)
    (hk : ∀ a, P a → R2Some (k a) Q) : R2Some (x >>= k) Q := by
  intro r e
  cases x with
  | none => cases e
  | some a => exact hk a (h a rfl) r e

private theorem r2o_pure {a : β} {Q : β → Prop} (h : Q a) : R2Some (Pure.pure a : Option β) Q := by
  intro r e; cases e; exact h

private theorem r2o_some {a : β} {Q : β → Prop} (h : Q a) : R2Some (some a) Q := by
  intro r e; cases e; exact h

private theorem r2o_none {Q : β → Prop} : R2Some (none : Option β) Q := by
  intro r e; cases e

private theorem r2o_none_bind {k : β → Option γ} {Q : γ → Prop} : R2Some ((none : Option β) >>= k) Q := by
  intro r e; cases e

private theorem r2o_self {x : Option β} : R2Some x fun r => x = some r := fun _ h => h

private theorem r2o_array {ι σ : Type} (l : Array ι) (f : ι → σ → Option (ForInStep σ)) (I : σ → Prop) (s : σ)
    (h0 : I s) (step : ∀ i s, I s → R2Some (f i s) fun r => ∃ t, r = .yield t ∧ I t) :
    R2Some (forIn l s f) I := by
  rw [← Array.forIn_toList]
  induction l.toList generalizing s with
  | nil => exact r2o_pure h0
  | cons i l ih =>
    rw [List.forIn_cons]
    refine r2o_bind (step i s h0) ?_
    rintro _ ⟨t, rfl, ht⟩
    exact ih t ht

end some

private def r2_split (e : Lean.Expr) : Option (Lean.Expr × Lean.Expr × Lean.Expr) :=
  match e.consumeMData with
  | .app (.app f x) q => some (f, x.consumeMData, q)
  | _ => none

open Lean Meta Elab Tactic in
local elab "r2_let" x:ident h:ident : tactic => withMainContext do
  let g ← getMainGoal
  let some (f, y, q) := r2_split (← instantiateMVars (← g.getType)) | throwError "not a call"
  let .letE _ t v b _ := y | throwError "not a let"
  let rest ← withLocalDeclD x.getId t fun j => do
    withLocalDeclD h.getId (← mkEq j v) fun k => do mkForallFVars #[j, k] (mkApp2 f (b.instantiate1 j) q)
  let next ← mkFreshExprSyntheticOpaqueMVar rest
  g.assign (mkApp2 next v (← mkEqRefl v))
  let (_, m) ← next.mvarId!.introNP 2
  replaceMainGoal [m]

open Lean Meta Elab Tactic in
local elab "r2_beta" : tactic => withMainContext do
  let g ← getMainGoal
  let some (f, x, q) := r2_split (← instantiateMVars (← g.getType)) | throwError "not a call"
  replaceMainGoal [← g.change (mkApp2 f x.headBeta q) (checkDefEq := false)]

open Lean Meta Elab Tactic in
local elab "r2_jp" p:(ppSpace colGt term:max)? : tactic => withMainContext do
  let g ← getMainGoal
  let some (f, x, q) := r2_split (← instantiateMVars (← g.getType)) | throwError "not a call"
  let .letE n t v b _ := x | throwError "not a let"
  let given ← p.mapM fun s => do elabTermEnsuringType s (← mkArrow t (mkSort .zero))
  let all (j : Expr) : MetaM Expr := match given with
    | some p => return (mkApp p j).headBeta
    | none => forallTelescope t fun xs _ => do
      if xs.isEmpty then throwError "not a function"
      mkForallFVars xs (mkApp2 f (mkAppN j xs).headBeta q)
  let first ← mkFreshExprSyntheticOpaqueMVar (← all v)
  let rest ← withLocalDeclD n t fun j => do
    withLocalDeclD `keep (← all j) fun k => do mkForallFVars #[j, k] (mkApp2 f (b.instantiate1 j) q)
  let second ← mkFreshExprSyntheticOpaqueMVar rest
  g.assign (mkApp2 second v first)
  replaceMainGoal [first.mvarId!, second.mvarId!]

/-- A candidate without the operation built from its text. -/
def r2_unbuilt (i : Item α) : Item α := { i with operation := none }

/-- What the candidates `c` found for a pair give: the sides, the report, the epochs and the first operation are those of the
candidates; one candidate gives its own operation and it can be built, several are all kept, in order. -/
def R2From (c : select.FacadeCandidates α) (force : Gen.proj.ForceOver) (request : select.FacadeRequest α) (p : IsoPipeline α) : Prop :=
  sides c.source c.target = some (p.source, p.target) ∧ p.chosen = c.first ∧ p.reported = reported_candidate c.items ∧
  p.times = Times.new request.epochs p.source p.target ∧
  ∃ items : Array (Item α), items.map r2_unbuilt = c.items.map r2_unbuilt ∧ (force ≠ .Yes → items = c.items) ∧
    ((∃ i o, items = #[i] ∧ i.instantiable = true ∧ i.pipeline none = some o ∧ p.route = .Single o) ∨
     (2 ≤ items.size ∧ p.route = .Alternatives (Alternatives.new items none request.policy c.source_axes c.target_axes c.first_axis)))

/-- What a pair of CRSs may become: the null operation, for twice the same text or when no operation is registered, else what the
candidates give. -/
def R2Answer (a b : String) (force : Gen.proj.ForceOver) (request : select.FacadeRequest α) (p : IsoPipeline α) : Prop :=
  (null_offset_pipeline a b request.epochs = some p ∧
    ((Rs.trim a = Rs.trim b ∧ request.filter.accuracy = none ∧ Gen.proj_meta.changes_epoch a b request.epochs = false) ∨
     ∃ m, select.facade_candidates a b request = .error (.Format m) ∧ Rs.startsWith m (Rs.pStr "no operation from ") = true)) ∨
  ∃ c, select.facade_candidates a b request = .ok c ∧ R2From c force request p

private theorem r2_set (a : Array (Item α)) (i : Int) (v : Item α) (h : r2_unbuilt v = r2_unbuilt (Rs.idx a i)) :
    (Rs.setIdx a i v).map r2_unbuilt = a.map r2_unbuilt := by
  unfold Rs.setIdx
  apply Array.ext
  · simp
  · intro k h1 h2
    simp only [Array.size_map, Array.size_setIfInBounds] at h1 h2
    simp only [Array.getElem_map, Array.getElem_setIfInBounds h2]
    split
    · rename_i e
      rw [h]
      subst e
      simp [Rs.idx, Array.getD, h2]
    · rfl

private theorem r2_pair (a b : String) (force : Gen.proj.ForceOver) (request : select.FacadeRequest α) :
    R2Some (upward_pipeline_at a b force request) (R2Answer a b force request) := by
  delta upward_pipeline_at
  r2_let u hu
  r2_let moves hmoves
  r2_jp
  · intro x
    r2_let d hd
    r2_let found hfound
    r2_jp (fun j => ∀ x c, found = .ok c → R2Some (j x c) (R2Answer a b force request))
    · intro x c hc
      suffices hh : R2Some _ (R2From c force request) from fun r e => .inr ⟨c, hfound ▸ hc, hh r e⟩
      r2_beta
      r2_let c' hc'
      subst hc'
      obtain ⟨items, first, sa, ta, fa, source, target⟩ := c'
      dsimp only
      clear hc hfound
      refine r2o_bind r2o_self ?_
      rintro ⟨s1, s2⟩ hs
      dsimp only
      refine r2o_bind (P := fun _ => True) (fun _ _ => trivial) ?_
      intro _ _
      have last : ∀ its : Array (Item α), its.map r2_unbuilt = items.map r2_unbuilt → (force ≠ .Yes → its = items) →
          R2Some (match Int.ofNat its.size with
            | 0 => none
            | 1 => do
              let t'15 ← its.back?
              if ¬t'15.instantiable = true then none
                else do
                  let t'16 ← t'15.pipeline none
                  some { route := Route.Single t'16, source := s1, target := s2, chosen := first, reported := reported_candidate items, times := Times.new request.epochs s1 s2 }
            | x => some { route := Route.Alternatives (Alternatives.new its none request.policy sa ta fa), source := s1, target := s2, chosen := first, reported := reported_candidate items, times := Times.new request.epochs s1 s2 })
          (R2From ⟨items, first, sa, ta, fa, source, target⟩ force request) := by
        intro its h1 h2
        split
        · exact r2o_none
        · rename_i hz
          have hz : its.size = 1 := by simpa using hz
          obtain ⟨i, rfl⟩ := Array.size_eq_one_iff.1 hz
          refine r2o_bind r2o_self ?_
          intro i' hi
          have hi : i' = i := by simpa using hi.symm
          subst hi
          split
          · exact r2o_none
          · rename_i hb
            refine r2o_bind r2o_self ?_
            intro o ho
            exact r2o_some ⟨hs, rfl, rfl, rfl, _, h1, h2, .inl ⟨i', o, rfl, by simpa using hb, ho, rfl⟩⟩
        · rename_i hz ho
          refine r2o_some ⟨hs, rfl, rfl, rfl, _, h1, h2, .inr ⟨?_, rfl⟩⟩
          have hz' : its.size ≠ 0 := fun e => hz (by simp [e])
          have ho' : its.size ≠ 1 := fun e => ho (by simp [e])
          omega
      split
      · rename_i hy
        refine r2o_bind (r2o_array _ _ (fun its => its.map r2_unbuilt = items.map r2_unbuilt) _ rfl ?_) ?_
        · intro i its hi
          split
          · exact r2o_pure ⟨_, rfl, by rw [r2_set _ _ _ (by rfl)]; exact hi⟩
          · exact r2o_pure ⟨_, rfl, hi⟩
        · intro its hi
          exact last its hi fun h => absurd hy h
      · exact last items rfl fun _ => rfl
    · intro j hj
      cases found with
      | ok c => exact hj _ _ rfl
      | error e =>
        cases e with
        | Format m =>
          dsimp only
          split
          · rename_i hm
            exact fun r e => .inl ⟨e, .inr ⟨m, hfound.symm, hm⟩⟩
          · exact r2o_none
        | _ => exact r2o_none
  · intro j hj
    split
    · rename_i h
      split
      · rename_i q hq
        intro r e; cases e
        exact .inl ⟨hq, .inl ⟨h.1.1, by simpa using h.1.2, by rw [hmoves] at h; simpa using h.2⟩⟩
      · exact hj _
    · exact hj _

/-- Every answer for a pair whose third axes point up: the null operation, for twice the same text (no accuracy asked, no change of epoch) or when no operation
is registered, or the candidates found: their two sides, all of them in order, a lone one only when it can be built. -/
theorem r2_upward_pipeline_at (a b : String) (force : Gen.proj.ForceOver) (request : select.FacadeRequest α) (p : IsoPipeline α)
    (h : upward_pipeline_at a b force request = some p) : R2Answer a b force request p := r2_pair a b force request p h

/-- Every answer for a pair: the answer for the two texts with their third axes up, and on each side the way its axis pointed. -/
theorem r2_iso_pipeline_at (a b : String) (force : Gen.proj.ForceOver) (request : select.FacadeRequest α) (p : IsoPipeline α)
    (h : iso_pipeline_at a b force request = some p) :
    let up := fun text => Gen.height_axis.HeightAxis.split (α := α) text
    ∃ q, R2Answer (up a).2 (up b).2 force request q ∧
      p = { q with source := { q.source with height := (up a).1 }, target := { q.target with height := (up b).1 } } := by
  intro up
  unfold iso_pipeline_at at h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  exact ⟨q, r2_upward_pipeline_at _ _ force request q hq, rfl⟩

end ProjModel.R2Pair
