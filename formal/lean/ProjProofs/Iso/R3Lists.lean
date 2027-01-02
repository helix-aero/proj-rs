import ProjProofs.Reals
import ProjModel.Gen.iso19111.wkt_import.s05

/-! # Lists read from a WKT node: the parameters of a method, the members of an ensemble -/

set_option maxRecDepth 100000

namespace ProjModel.R3Lists

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.wkt_import

/-- `P` holds of the result, if there is one. -/
def Yes {ε β : Type} (P : β → Prop) (x : Except ε β) : Prop := ∀ g, x = .ok g → P g

section
variable {ε β γ : Type} {P : β → Prop}

private theorem r3_pure {x : β} (h : P x) : Yes (ε := ε) P (Pure.pure x) := by rintro _ ⟨⟩; exact h
private theorem r3_throw {e : ε} : Yes P (MonadExcept.throw e : Except ε β) := by rintro _ ⟨⟩
private theorem r3_throwBind {e : ε} {k : γ → Except ε β} : Yes P ((MonadExcept.throw e : Except ε γ) >>= k) := by rintro _ ⟨⟩
private theorem r3_bind {x : Except ε γ} {k : γ → Except ε β} (hk : ∀ r, x = .ok r → Yes P (k r)) : Yes P (x >>= k) := by
  intro g e
  cases x with
  | error e' => cases e
  | ok r => exact hk r rfl g e
private theorem r3_ite {p : Prop} [Decidable p] {x y : Except ε β} (hx : p → Yes P x) (hy : ¬p → Yes P y) :
    Yes P (if p then x else y) := by split <;> rename_i h <;> [exact hx h; exact hy h]
end

local macro "r3_go" : tactic => `(tactic| repeat' (first
  | with_reducible exact r3_throw
  | with_reducible exact r3_throwBind
  | (with_reducible apply r3_ite <;> intro _)
  | with_reducible apply r3_pure
  | (with_reducible apply r3_bind; intro _ _)
  | split))

private theorem r3_loop {ε β γ : Type} (I : List γ → β → Prop) (l : List γ) (f : γ → β → Except ε (ForInStep β)) (x : β) (hx : I [] x)
    (hb : ∀ a y s, I a s → Yes (fun r => ∃ s', r = .yield s' ∧ I (a ++ [y]) s') (f y s)) : Yes (I l) (forIn l x f) := by
  suffices g : ∀ a b x, I a x → Yes (I (a ++ b)) (forIn b x f) from g [] l x hx
  intro a b
  induction b generalizing a with
  | nil => intro x hx; rw [List.append_nil]; exact r3_pure hx
  | cons y b ih =>
    intro x hx
    rw [List.forIn_cons]
    apply r3_bind
    intro r hr
    obtain ⟨s', rfl, h⟩ := hb a y x hx r hr
    have := ih (a ++ [y]) s' h
    rw [List.append_assoc] at this
    exact this

/-- A child that gives a parameter. -/
noncomputable def r3_given (c : WktNode) : Bool := ci_eq (α := ℝ) c.value "PARAMETER" || ci_eq (α := ℝ) c.value "PARAMETERFILE"

/-- A node accepted loses no parameter: there is one for each child PARAMETER and PARAMETERFILE, and no other. -/
theorem r3_parameters_of (p q : WktParser ℝ) (n : WktNode) (u a : UnitOfMeasure ℝ) (s : ParameterSyntax) (l : Array (Parameter ℝ))
    (h : p.parameters_of n u a s = .ok (l, q)) : l.size = (n.children.toList.filter r3_given).length := by
  revert h
  suffices g : Yes (fun r : Array (Parameter ℝ) × WktParser ℝ => r.1.size = (n.children.toList.filter r3_given).length)
    (p.parameters_of n u a s) from g _
  have yes : ∀ {c : WktNode} {b : List WktNode} {k : ℕ}, (ci_eq (α := ℝ) c.value "PARAMETER" = true ∨ ci_eq (α := ℝ) c.value "PARAMETERFILE" = true) →
      k = (b.filter r3_given).length → k + 1 = (List.filter r3_given (b ++ [c])).length := by
    intro c b k h e
    have : r3_given c = true := by unfold r3_given; rw [Bool.or_eq_true]; exact h
    simp [List.filter_append, this, e]
  have no : ∀ {c : WktNode} {b : List WktNode} {k : ℕ}, ¬ ci_eq (α := ℝ) c.value "PARAMETER" = true → ¬ ci_eq (α := ℝ) c.value "PARAMETERFILE" = true →
      k = (b.filter r3_given).length → k = (List.filter r3_given (b ++ [c])).length := by
    intro c b k h1 h2 e; simp [List.filter_append, r3_given, h1, h2, e]
  unfold WktParser.parameters_of
  dsimp only
  apply r3_bind
  intro r hr
  rw [← Array.forIn_toList] at hr
  have key := r3_loop (fun b (s : WktParser ℝ × Array (Parameter ℝ)) => s.2.size = (b.filter r3_given).length) _ _ _ rfl ?_ _ hr
  · exact r3_pure key
  · intro b c st hs
    r3_go
    all_goals (
      refine ⟨_, rfl, ?_⟩
      dsimp only at hs ⊢
      first
        | exact no (by with_reducible assumption) (by with_reducible assumption) hs
        | (rw [Array.size_push]
           first
             | exact yes (Or.inl (by with_reducible assumption)) hs
             | exact yes (Or.inr (by with_reducible assumption)) hs))

private theorem r3_created {s : String} {l : Array (Datum ℝ)} {a : ℝ} {e : DatumEnsemble ℝ} (h : DatumEnsemble.create s l a = .ok e) :
    e.members = l := by
  revert h
  suffices g : Yes (fun e : DatumEnsemble ℝ => e.members = l) (DatumEnsemble.create s l a) from g _
  unfold DatumEnsemble.create
  dsimp only
  r3_go
  all_goals rfl

private def r3_inv (b : EnsembleBody) (m : Option (PrimeMeridian ℝ)) (E : Option (Ellipsoid ℝ)) (a : List WktNode) (l : Array (Datum ℝ)) : Prop :=
  l.size = a.length
    ∧ (b = .Ellipsoid → ∀ d ∈ l, ∃ f, d = .Geodetic f ∧ some f.ellipsoid = E ∧ f.prime_meridian = m.getD PrimeMeridian.greenwich)
    ∧ (b ≠ .Ellipsoid → ∀ d ∈ l, ∃ f, d = .Vertical f)

private theorem r3_inv_geodetic {b : EnsembleBody} {m : Option (PrimeMeridian ℝ)} {E : Option (Ellipsoid ℝ)} {a : List WktNode} {l : Array (Datum ℝ)}
    {c : WktNode} {f : GeodeticReferenceFrame ℝ} (h : r3_inv b m E a l) (hb : b = .Ellipsoid) (h1 : some f.ellipsoid = E)
    (h2 : f.prime_meridian = m.getD PrimeMeridian.greenwich) : r3_inv b m E (a ++ [c]) (l.push (.Geodetic f)) := by
  obtain ⟨g1, g2, -⟩ := h
  refine ⟨by simp [g1], fun _ d hd => ?_, fun h => absurd hb h⟩
  rcases Array.mem_push.1 hd with hd | rfl
  · exact g2 hb d hd
  · exact ⟨f, rfl, h1, h2⟩

private theorem r3_inv_vertical {b : EnsembleBody} {m : Option (PrimeMeridian ℝ)} {E : Option (Ellipsoid ℝ)} {a : List WktNode} {l : Array (Datum ℝ)}
    {c : WktNode} {f : VerticalReferenceFrame ℝ} (h : r3_inv b m E a l) (hb : ¬ b = .Ellipsoid) : r3_inv b m E (a ++ [c]) (l.push (.Vertical f)) := by
  obtain ⟨g1, -, g3⟩ := h
  refine ⟨by simp [g1], fun h => absurd h hb, fun _ d hd => ?_⟩
  rcases Array.mem_push.1 hd with hd | rfl
  · exact g3 hb d hd
  · exact ⟨f, rfl⟩

private theorem r3_okOr {x : Option (Ellipsoid ℝ)} {e : FactoryError} {v : Ellipsoid ℝ} (h : Rs.okOr x e = .ok v) : some v = x := by
  cases x with
  | none => cases h
  | some y => cases h; rfl

/-- An ensemble whose node has MEMBER children has these members, in their number. For a geodetic one they all have the one ellipsoid of the
node and the same meridian. -/
theorem r3_ensemble (p q : WktParser ℝ) (n : WktNode) (m : Option (PrimeMeridian ℝ)) (b : EnsembleBody) (e : DatumEnsemble ℝ)
    (h : p.build_ensemble n m b = .ok (e, q)) (ne : n.children_named (α := ℝ) "MEMBER" ≠ #[]) :
    e.members.size = (n.children_named (α := ℝ) "MEMBER").size
      ∧ (b = .Ellipsoid → ∃ x, ∀ d ∈ e.members, ∃ f, d = .Geodetic f ∧ f.ellipsoid = x ∧ f.prime_meridian = m.getD PrimeMeridian.greenwich)
      ∧ (b ≠ .Ellipsoid → ∀ d ∈ e.members, ∃ f, d = .Vertical f) := by
  revert h
  suffices g : Yes (fun r : DatumEnsemble ℝ × WktParser ℝ => r.1.members.size = (n.children_named (α := ℝ) "MEMBER").size
      ∧ (b = .Ellipsoid → ∃ x, ∀ d ∈ r.1.members, ∃ f, d = .Geodetic f ∧ f.ellipsoid = x ∧ f.prime_meridian = m.getD PrimeMeridian.greenwich)
      ∧ (b ≠ .Ellipsoid → ∀ d ∈ r.1.members, ∃ f, d = .Vertical f)) (p.build_ensemble n m b) from g _
  have empty : ∀ {E} {l : Array (Datum ℝ)}, r3_inv b m E (n.children_named (α := ℝ) "MEMBER").toList l → l.isEmpty = true → False := by
    intro E l h1 h2
    rw [Array.isEmpty_iff] at h2
    have h1 := h1.1
    rw [h2] at h1
    exact ne (Array.size_eq_zero_iff.1 (by simpa using h1.symm))
  have wrap : ∀ {E : Option (Ellipsoid ℝ)} {l r : Array (Datum ℝ)}, r = l → (b = .Ellipsoid ∧ E.isNone = true → False) →
      r3_inv b m E (n.children_named (α := ℝ) "MEMBER").toList l →
      r.size = (n.children_named (α := ℝ) "MEMBER").size
      ∧ (b = .Ellipsoid → ∃ x, ∀ d ∈ r, ∃ f, d = .Geodetic f ∧ f.ellipsoid = x ∧ f.prime_meridian = m.getD PrimeMeridian.greenwich)
      ∧ (b ≠ .Ellipsoid → ∀ d ∈ r, ∃ f, d = .Vertical f) := by
    rintro E l r rfl hE ⟨h1, h2, h3⟩
    refine ⟨by simpa using h1, fun hb => ?_, h3⟩
    cases E with
    | none => exact (hE ⟨hb, rfl⟩).elim
    | some x =>
      refine ⟨x, fun d hd => ?_⟩
      obtain ⟨f, e1, e2, e3⟩ := h2 hb d hd
      exact ⟨f, e1, Option.some.inj e2, e3⟩
  have absent : ∀ {x : Option WktNode}, (∀ a, x = some a → False) → ¬ (b = .Ellipsoid ∧ x.isNone = true) →
      b = .Ellipsoid ∧ (none : Option (Ellipsoid ℝ)).isNone = true → False := by
    intro x h1 h2 h3
    cases x with
    | none => exact h2 ⟨h3.1, rfl⟩
    | some a => exact h1 a rfl
  unfold WktParser.build_ensemble
  dsimp only
  with_reducible apply r3_ite <;> intro hb
  · with_reducible exact r3_throwBind
  with_reducible apply r3_bind; intro pr _
  split
  · with_reducible apply r3_bind
    intro el _
    with_reducible apply r3_bind
    intro st hl
    rw [← Array.forIn_toList] at hl
    have key := r3_loop (fun l (s : WktParser ℝ × Array (Datum ℝ)) => r3_inv b m (some el.1) l s.2) _ _ _ ⟨rfl, by simp, by simp⟩ ?_ _ hl
    · with_reducible apply r3_ite <;> intro he
      · exact (empty key he).elim
      · r3_go
        dsimp only
        exact wrap (r3_created (by with_reducible assumption)) (by simp) key
    · intro a y s hs
      r3_go
      all_goals refine ⟨_, rfl, ?_⟩
      all_goals first
        | exact r3_inv_geodetic hs (by with_reducible assumption) (r3_okOr (by with_reducible assumption)) rfl
        | exact r3_inv_vertical hs (by with_reducible assumption)
  · rename_i ha
    with_reducible apply r3_bind
    intro st hl
    rw [← Array.forIn_toList] at hl
    have key := r3_loop (fun l (s : WktParser ℝ × Array (Datum ℝ)) => r3_inv b m none l s.2) _ _ _ ⟨rfl, by simp, by simp⟩ ?_ _ hl
    · with_reducible apply r3_ite <;> intro he
      · exact (empty key he).elim
      · r3_go
        dsimp only
        exact wrap (r3_created (by with_reducible assumption)) (absent ha hb) key
    · intro a y s hs
      r3_go
      all_goals refine ⟨_, rfl, ?_⟩
      all_goals first
        | exact r3_inv_geodetic hs (by with_reducible assumption) (r3_okOr (by with_reducible assumption)) rfl
        | exact r3_inv_vertical hs (by with_reducible assumption)

end ProjModel.R3Lists
