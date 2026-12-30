import ProjProofs.LemmasA
import ProjModel.Gen.crs.s15

/-! # The reader of WKT: compound CRSs, bound CRSs and the reader itself -/

namespace ProjModel.Q2Objects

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

/-- **A reader keeps nothing of one text for the next**: what `create_from_wkt` answers depends on the text and on the settings
(strictness, database, what to do with an identifier that does not agree), not on what was read before. -/
theorem q2_create_from_wkt (p q : WktParser α) (t : String) (h1 : p.strict = q.strict) (h2 : p.db = q.db) (h3 : p.id_conflict = q.id_conflict) :
    WktParser.create_from_wkt (α := α) p t = WktParser.create_from_wkt (α := α) q t := by
  obtain ⟨⟩ := p
  obtain ⟨⟩ := q
  dsimp only at h1 h2 h3
  subst h1 h2 h3
  rfl

/-- A compound CRS of WKT 1 is made one CRS (three axes) only when it has two components and the second is a height above the
ellipsoid: a vertical CRS of the datum type 2002, or a geographic CRS under a horizontal one. -/
theorem q2_lax_compd_cs (name : String) (l : Array (Crs α)) (db : Option (factory.DatabaseContext α)) (c : Crs α)
    (h : lax_compd_cs (α := α) name l db = .ok (some c)) :
    ∃ a b, l = #[a, b] ∧ ((∃ g k, b = .Geographic g ∧ horizontal_geographic (α := α) a = some k) ∨
      ∃ v d, b = .Vertical v ∧ v.datum = some d ∧ d.wkt1_type = "2002") := by
  unfold lax_compd_cs at h
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = d at h
  unfold lax_compd_cs.once at h
  refine q2_ite h (fun _ h => by cases h) (fun k h => ?_)
  have k : l.size = 2 := by simp only [Int.ofNat_eq_natCast, not_not] at k; omega
  obtain ⟨a, b, rfl⟩ : ∃ a b, l = #[a, b] := by
    obtain ⟨l⟩ := l
    match l, k with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  refine ⟨a, b, rfl, ?_⟩
  clear k
  simp only [show (#[a, b] : Array (Crs α)).back? = some b from rfl, show (#[a, b] : Array (Crs α)).pop.back? = some a from rfl] at h
  cases b with
  | Geographic g =>
    dsimp only at h
    cases hk : horizontal_geographic (α := α) a with
    | some k => exact .inl ⟨g, k, rfl, rfl⟩
    | none => rw [hk] at h; cases h
  | Vertical v =>
    refine .inr ?_
    refine q2_ite h (fun k _ => ?_) (fun _ h => by cases h)
    cases hd : v.datum with
    | none => rw [hd] at k; cases k
    | some e =>
      rw [hd] at k
      exact ⟨v, e, rfl, hd, of_decide_eq_true k⟩
  | _ => cases h

/-- The hub under a grid of heights is WGS 84 with a height, EPSG:4979, when no geographic CRS came before it. -/
theorem q2_vertical_grid_hub (p : WktParser α) (h : p.compound_geographic = none) :
    WktParser.vertical_grid_hub (α := α) p = GeographicCRS.epsg_4979 (α := α) := by
  unfold WktParser.vertical_grid_hub
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = d
  unfold WktParser.vertical_grid_hub.once
  simp only [h]; rfl

/-- The grids of heights are used once: the reader has none after `finish_vertical`. The CRS given is the vertical CRS, alone
when there is no grid, else as the source of a bound CRS. -/
theorem q2_finish_vertical (p q : WktParser α) (v : VerticalCRS α) (c : Crs α) (h : WktParser.finish_vertical (α := α) p v = (c, q)) :
    q = { p with vertical_grids := "" } ∧ (p.vertical_grids = "" → c = .Vertical v) ∧
      (c = .Vertical v ∨ ∃ b, c = .Bound b ∧ b.source = .Vertical v) := by
  unfold WktParser.finish_vertical at h
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = d at h
  unfold WktParser.finish_vertical.once at h
  refine q2_ite h (fun _ h => ?_) (fun k h => ?_)
  · cases h
    exact ⟨rfl, fun _ => rfl, .inl rfl⟩
  · cases h
    refine ⟨rfl, fun e => absurd (.inl ?_) k, .inr ⟨_, rfl, rfl⟩⟩
    show p.vertical_grids.isEmpty = true
    rw [e]; rfl

/-- The CRS of an interpolation is taken out of the parameters: one is less when it is found, and none has changed when it is
not. -/
theorem q2_take_interpolation_crs (p : WktParser α) (l m : Array (Parameter α)) (c : Option (Crs α))
    (h : WktParser.take_interpolation_crs (α := α) p l = (c, m)) :
    (c = none ∧ m = l) ∨ ∃ (g : GeographicCRS α) (i : Nat), c = some (.Geographic g) ∧ i < l.size ∧ m = l.eraseIdxIfInBounds i := by
  unfold WktParser.take_interpolation_crs at h
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = d at h
  unfold WktParser.take_interpolation_crs.once at h
  have at_ : ∀ j, (l.findIdx? (is_interpolation_parameter (α := α))).map Int.ofNat = some j → ∃ i : Nat, i < l.size ∧ j = Int.ofNat i := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp hj
    exact ⟨i, (Array.findIdx?_eq_some_iff_getElem.mp hi).1, rfl⟩
  simp only [Id.run, pure] at h
  repeat' split at h
  all_goals first
    | (cases h; exact .inl ⟨rfl, rfl⟩)
    | (obtain ⟨i, hi, rfl⟩ := at_ _ ‹_›; cases h; exact .inr ⟨_, i, rfl, hi, rfl⟩)

/-- What a node takes from the CRS its identifier names is a Cartesian or a spherical coordinate system, and nothing without a
database. -/
theorem q2_geocentric_cs_of_base_id (p q : WktParser α) (n : WktNode) (c : Option (CoordinateSystem α))
    (h : WktParser.geocentric_cs_of_base_id (α := α) p n = (c, q)) :
    (p.db = none → c = none ∧ q = p) ∧ ∀ s, c = some s → (∃ x, s = .Cartesian x) ∨ ∃ x, s = .Spherical x := by
  unfold WktParser.geocentric_cs_of_base_id at h
  generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = d at h
  unfold WktParser.geocentric_cs_of_base_id.once at h
  cases hd : p.db with
  | none =>
    simp only [hd] at h
    cases h
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun s h => by cases h⟩
  | some db =>
    refine ⟨fun k => (by cases k), ?_⟩
    simp only [hd] at h
    let Ends (s : Option (Option (CoordinateSystem α) × WktParser α) × WktParser α) : Prop :=
      ∃ r x, s.1 = some (some r, x) ∧ ((∃ x, r = .Cartesian x) ∨ ∃ x, r = .Spherical x)
    refine q2_bind (fun s : Option (Option (CoordinateSystem α) × WktParser α) × WktParser α => s.1 = none ∨ Ends s) h
      (array_inv_id _ _ (fun s : Option (Option (CoordinateSystem α) × WktParser α) × WktParser α => s.1 = none) Ends ?_ ?_ (none, p) rfl) ?_
    · intro a s s' _ e
      repeat' split at e
      all_goals first | (cases e; done) | (cases e; rfl)
    · intro a s s' _ e
      repeat' split at e
      all_goals first
        | (cases e; done)
        | (cases e; exact ⟨_, _, rfl, .inl ⟨_, rfl⟩⟩)
        | (cases e; exact ⟨_, _, rfl, .inr ⟨_, rfl⟩⟩)
    · rintro ⟨r, s⟩ k e x hx
      rcases k with k | ⟨r', y, k, k2⟩ <;> dsimp only at k <;> subst k <;> cases e
      · cases hx
      · cases hx; exact k2

end ProjModel.Q2Objects
