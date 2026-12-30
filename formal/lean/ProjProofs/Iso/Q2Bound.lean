import ProjProofs.LemmasA
import ProjModel.Gen.crs.s15

/-! # The reader of WKT: bound CRSs, and what a database may change in what is read -/

namespace ProjModel.Q2Bound

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.wkt_import LotA

variable {α : Type} [Num α]

private theorem q2_bind_ok {ε β γ : Type} {x : Except ε β} {f : β → Except ε γ} {c : γ} (h : (x >>= f) = .ok c) :
    ∃ b, x = .ok b ∧ f b = .ok c := by
  cases x with
  | error e => cases h
  | ok b => exact ⟨b, rfl, h⟩

private theorem q2_okOr {ε β : Type} {x : Option β} {e : ε} {b : β} (h : Rs.okOr x e = .ok b) : x = some b := by
  cases x with
  | none => cases h
  | some a => cases h; rfl

private theorem q2_map_ok {ε β γ : Type} {x : Except ε β} {f : β → γ} {c : γ} (h : Except.map f x = .ok c) : ∃ b, x = .ok b ∧ f b = c := by
  cases x with
  | error e => cases h
  | ok b => cases h; exact ⟨b, rfl, rfl⟩

private theorem q2_ite {β : Type} {P c : Prop} [Decidable c] {a b x : β} (h : (if c then a else b) = x)
    (h1 : c → a = x → P) (h2 : ¬ c → b = x → P) : P := by
  by_cases k : c
  · exact h1 k ((ite_eq_left k).symm.trans h)
  · exact h2 k ((ite_eq_right k).symm.trans h)


private theorem q2_bind {β γ : Type} {G : Prop} (P : β → Prop) {x : Id β} {f : β → Id γ} {r : γ} (h : (x >>= f) = r) (hx : P x)
    (k : ∀ s, P s → f s = r → G) : G := k x hx h

/-- A bound CRS is read only with its operation, and the object is a bound CRS. -/
theorem q2_build_bound (p q : WktParser α) (n : WktNode) (o : WktObject α) (h : WktParser.build_bound (α := α) p n = .ok (o, q)) :
    (∃ b, o = .Crs (.Bound b)) ∧ (WktNode.child (α := α) n #["ABRIDGEDTRANSFORMATION", "COORDINATEOPERATION"]).isSome = true := by
  unfold WktParser.build_bound at h
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = d at h
  unfold WktParser.build_bound.once at h
  obtain ⟨⟨s, p1⟩, -, h⟩ := q2_bind_ok h
  obtain ⟨⟨t, p2⟩, -, h⟩ := q2_bind_ok h
  obtain ⟨a, ha, h⟩ := q2_bind_ok h
  obtain ⟨⟨u, p3⟩, -, h⟩ := q2_bind_ok h
  refine ⟨?_, by rw [q2_okOr ha]; rfl⟩
  dsimp (config := { zeta := false, zetaDelta := false }) only at h
  extract_lets x1 u1 t10 jA jB jC at h
  clear_value t10 x1
  have hA : ∀ v, jA () v = .ok (o, q) → ∃ b, o = .Crs (.Bound b) := by
    intro v h
    dsimp only [jA] at h
    repeat' split at h
    all_goals cases h; exact ⟨_, rfl⟩
  clear_value jA
  have hB : ∀ v, jB () v = .ok (o, q) → ∃ b, o = .Crs (.Bound b) := by
    intro v h
    unfold jB at h
    refine q2_ite h (fun _ h => ?_) (fun _ h => hA _ h)
    split at h <;> exact hA _ h
  clear_value jB
  have hC : ∀ v, jC () v = .ok (o, q) → ∃ b, o = .Crs (.Bound b) := by
    intro v h
    unfold jC at h
    exact q2_ite h (fun _ h => hB _ h) (fun _ h => hB _ h)
  clear_value jC
  exact q2_ite h (fun _ h => hC _ h) (fun _ h => hC _ h)

/-- A WKT 1 projected CRS on a bound base: the bound CRS keeps where it leads and its operation; it binds now the projected CRS, on
the geographic CRS it bound before. -/
theorem q2_projected_bound (p q : WktParser α) (n : WktNode) (x : Props α) (b : BoundCRS α) (o : WktObject α)
    (h : WktParser.projected_bound (α := α) p n x b = .ok (o, q)) :
    ∃ b' g j, o = .Crs (.Bound b') ∧ b'.source = .Projected j ∧ b.source = .Geographic g ∧ j.base = .Geographic g ∧
      b'.target = b.target ∧ b'.transformation = b.transformation := by
  unfold WktParser.projected_bound at h
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = d at h
  unfold WktParser.projected_bound.once at h
  dsimp only at h
  split at h
  swap
  · cases h
  next g hg =>
  obtain ⟨⟨s, p1⟩, -, h⟩ := q2_bind_ok h
  dsimp only at h
  split at h
  swap
  · cases h
  next cs =>
  split at h
  swap
  · cases h
  obtain ⟨⟨c, p2⟩, -, h⟩ := q2_bind_ok h
  cases h
  exact ⟨_, g, _, rfl, rfl, hg, rfl, rfl, rfl⟩

/-- What the database may change in a geographic CRS whose identifier it knows: its coordinate system and, with a warning, its
identifiers. The datum, the ensemble and the name are those of the text. -/
theorem q2_reconcile_geographic_id (p q : WktParser α) (g k : GeographicCRS α) (n : WktNode)
    (h : WktParser.reconcile_geographic_id (α := α) p g n = (q, k)) :
    k.datum = g.datum ∧ k.ensemble = g.ensemble ∧ k.identified.name = g.identified.name ∧
      (k.identified = g.identified ∨ (k.identified.identifiers = #[] ∧ q.warnings.size = p.warnings.size + 1)) ∧
      (p.db = none → k = g ∧ q = p) := by
  unfold WktParser.reconcile_geographic_id at h
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = d at h
  unfold WktParser.reconcile_geographic_id.once at h
  dsimp only [Id.run, bind, pure, WktParser.warn_unset_geographic_id] at h
  split at h
  swap
  · cases h; exact ⟨rfl, rfl, rfl, .inl rfl, fun _ => ⟨rfl, rfl⟩⟩
  next db hdb =>
  have nn : ∀ {P : Prop}, p.db = none → P := fun k => by rw [hdb] at k; cases k
  repeat' split at h
  all_goals cases h
  all_goals first
    | exact ⟨rfl, rfl, rfl, .inl rfl, fun k => nn k⟩
    | exact ⟨rfl, rfl, rfl, .inr ⟨rfl, by simp⟩, fun k => nn k⟩

/-- The coordinate system taken for a projected base is always a Cartesian one, and only a `BASEPROJCRS` that holds its conversion
and no coordinate system of its own is given one. -/
theorem q2_base_projected_cs (p q : WktParser α) (n : WktNode) (c : CoordinateSystem α)
    (h : WktParser.base_projected_cs (α := α) p n = .ok (some c, q)) :
    (∃ x, c = .Cartesian x) ∧ ci_eq (α := α) n.value "BASEPROJCRS" = true ∧ (WktNode.child (α := α) n #["CS"]).isSome = false ∧
      (WktNode.child (α := α) n #["CONVERSION"]).isSome = true := by
  unfold WktParser.base_projected_cs at h
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = d at h
  unfold WktParser.base_projected_cs.once at h
  split at h
  swap
  · cases h
  next v hv =>
  refine q2_ite h (fun _ h => by cases h) (fun k h => ?_)
  push Not at k
  refine ⟨?_, k.1, by simpa using k.2, by rw [hv]; rfl⟩
  dsimp (config := { zeta := false, zetaDelta := false }) only at h
  extract_lets lin0 j0 nm at h
  have h0 : ∀ r, j0 () r = .ok (some c, q) → ∃ x, c = .Cartesian x := by
    intro r h
    unfold j0 at h
    obtain ⟨⟨cv, p2⟩, -, h⟩ := q2_bind_ok h
    dsimp only at h
    obtain ⟨⟨ret, lin⟩, h1, h⟩ := q2_bind_ok h
    have inv := array_inv _ _ (fun s : Option (Option (CoordinateSystem α) × WktParser α) × Option (UnitOfMeasure α) => s.1 = none)
      (fun s : Option (Option (CoordinateSystem α) × WktParser α) × Option (UnitOfMeasure α) => s.1 = some (none, p2)) ?_ ?_ _ _ rfl h1
    · rcases inv with inv | inv <;> dsimp only at inv <;> subst inv
      · cases lin with
        | none => cases h
        | some u => cases h; exact ⟨_, rfl⟩
      · cases h
    · intro a s s' _ e
      repeat' split at e
      all_goals first | (cases e; done) | (cases e; rfl)
    · intro a s s' _ e
      repeat' split at e
      all_goals first | (cases e; done) | (cases e; rfl)
  clear_value j0
  split at h
  swap
  · exact h0 _ h
  extract_lets j1 at h
  have h1 : ∀ r, j1 () r = .ok (some c, q) → ∃ x, c = .Cartesian x := by
    intro r h
    unfold j1 at h
    obtain ⟨f, -, h⟩ := q2_bind_ok h
    exact q2_ite h (fun _ h => by cases h; exact ⟨_, rfl⟩) (fun _ h => h0 _ h)
  clear_value j1
  split at h
  swap
  · exact h1 _ h
  extract_lets t4 j2 at h
  have h2 : ∀ r, j2 () r = .ok (some c, q) → ∃ x, c = .Cartesian x := by
    intro r h
    unfold j2 at h
    split at h
    · dsimp only at h
      split at h
      · cases h; exact ⟨_, rfl⟩
      · exact h1 _ h
    · exact h1 _ h
  clear_value j2
  clear_value t4
  split at h
  · exact h2 _ h
  · exact h2 _ h

end ProjModel.Q2Bound
