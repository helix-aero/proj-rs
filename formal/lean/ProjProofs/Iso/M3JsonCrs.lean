import ProjProofs.Reals
import ProjProofs.Iso.M4Parser
import ProjModel.Gen.crs.s15

/-! # The CRSs the two PROJJSON readers build: kind of coordinate system, datum or ensemble, base, identity -/

namespace ProjModel.M3JsonCrs

open ProjModel Gen.iso19111.json_read Gen.iso19111.model

local notation "Obj" => Gen.crs_text.Object

variable {α : Type} [Num α]

local notation "Db" => Gen.iso19111.factory.DatabaseContext α

theorem bind_ok {ε β γ : Type} {x : Except ε β} {f : β → Except ε γ} {c : γ} (h : (x >>= f) = .ok c) :
    ∃ b, x = .ok b ∧ f b = .ok c := by
  cases x with
  | error e => cases h
  | ok b => exact ⟨b, rfl, h⟩

/-- A loop that leaves early only on an error ends without an early value. -/
theorem loop_none {β τ ρ ε : Type} (l : Array β) (a b : Option ρ × τ)
    (f : β → Option ρ × τ → Except ε (ForInStep (Option ρ × τ)))
    (h : forIn l a f = .ok b) (ha : a.1 = none)
    (hf : ∀ x s r, f x s = .ok r → ∃ t, r = ForInStep.yield (none, t)) : b.1 = none := by
  rw [← Array.forIn_toList] at h
  generalize l.toList = l at h
  induction l generalizing a with
  | nil => rw [List.forIn_nil] at h; cases h; exact ha
  | cons c l ih =>
    rw [List.forIn_cons] at h
    obtain ⟨r, h1, h2⟩ := bind_ok h
    obtain ⟨t, rfl⟩ := hf c a r h1
    exact ih (none, t) rfl h2

/-- A projected CRS has the Cartesian system, the conversion and the properties written in its object. -/
theorem m3_build_projected_crs (r q : Reader α) (o : Obj α) (p : ProjectedCRS α)
    (h : r.build_projected_crs o = .ok (p, q)) :
    (∃ x c, get_object o "coordinate_system" = .ok x ∧ q.build_cs x = .ok (.Cartesian c) ∧ p.coordinate_system = c) ∧
    q.properties o false = .ok p.identified := by
  unfold Reader.build_projected_crs Reader.build_projected_crs.once at h
  obtain ⟨b, -, h⟩ := bind_ok h
  obtain ⟨x, -, h⟩ := bind_ok h
  obtain ⟨s, -, h⟩ := bind_ok h
  dsimp only at h
  split at h
  all_goals
    obtain ⟨g, -, h⟩ := bind_ok h
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨c, hc, h⟩ := bind_ok h
    split at h
    · obtain ⟨y, -, h⟩ := bind_ok h
      obtain ⟨v, -, h⟩ := bind_ok h
      obtain ⟨i, hi, h⟩ := bind_ok h
      cases h
      exact ⟨⟨x, _, hx, hc, rfl⟩, hi⟩
    · cases h

/-- A geographic CRS has an ellipsoidal coordinate system. -/
theorem m3_build_geographic_crs (r q : Reader α) (o : Obj α) (p : GeographicCRS α)
    (h : r.build_geographic_crs o = .ok (p, q)) :
    (∃ x, get_object o "coordinate_system" = .ok x ∧ ∃ c, q.build_cs x = .ok (.Ellipsoidal c)) ∧
    q.properties o false = .ok p.identified := by
  unfold Reader.build_geographic_crs Reader.build_geographic_crs.once at h
  obtain ⟨b, -, h⟩ := bind_ok h
  obtain ⟨x, hx, h⟩ := bind_ok h
  obtain ⟨c, hc, h⟩ := bind_ok h
  split at h
  · obtain ⟨i, hi, h⟩ := bind_ok h
    obtain ⟨g, -, h⟩ := bind_ok h
    cases h
    exact ⟨⟨x, hx, _, hc⟩, hi⟩
  · cases h

/-- A geodetic CRS has a spherical system, or a Cartesian one of exactly three axes. -/
theorem m3_build_geodetic_crs (r q : Reader α) (o : Obj α) (p : GeodeticCRS α)
    (h : r.build_geodetic_crs o = .ok (p, q)) :
    ∃ x, get_object o "coordinate_system" = .ok x ∧
      ((∃ c, q.build_cs x = .ok (.Cartesian c) ∧ c.axes.size = 3) ∨ ∃ s, q.build_cs x = .ok (.Spherical s)) := by
  unfold Reader.build_geodetic_crs Reader.build_geodetic_crs.once at h
  obtain ⟨b, -, h⟩ := bind_ok h
  obtain ⟨x, hx, h⟩ := bind_ok h
  obtain ⟨c, hc, h⟩ := bind_ok h
  obtain ⟨i, -, h⟩ := bind_ok h
  refine ⟨x, hx, ?_⟩
  dsimp only at h
  split at h
  · split at h
    · cases h
    next k =>
    obtain ⟨g, -, h⟩ := bind_ok h
    cases h
    refine .inl ⟨_, hc, ?_⟩
    simp only [ne_eq, not_not, Int.ofNat_eq_natCast] at k
    exact_mod_cast k
  · obtain ⟨g, -, h⟩ := bind_ok h
    cases h
    exact .inr ⟨_, hc⟩
  · cases h

/-- The base of a derived projected CRS is written as a `ProjectedCRS`. -/
theorem m3_build_derived_projected_crs (r q : Reader α) (o : Obj α) (p : DerivedProjectedCRS α)
    (h : r.build_derived_projected_crs o = .ok (p, q)) :
    (∃ b, get_object o "base_crs" = .ok b ∧ get_string b "type" = .ok "ProjectedCRS") ∧
    (∃ x, get_object o "coordinate_system" = .ok x ∧ q.build_cs x = .ok p.coordinate_system) ∧
    q.properties o false = .ok p.identified := by
  unfold Reader.build_derived_projected_crs Reader.build_derived_projected_crs.once at h
  obtain ⟨b, hb, h⟩ := bind_ok h
  obtain ⟨t, ht, h⟩ := bind_ok h
  dsimp only at h
  split at h
  · cases h
  next k =>
  obtain ⟨g, -, h⟩ := bind_ok h
  obtain ⟨x, hx, h⟩ := bind_ok h
  obtain ⟨c, hc, h⟩ := bind_ok h
  obtain ⟨y, -, h⟩ := bind_ok h
  obtain ⟨v, -, h⟩ := bind_ok h
  obtain ⟨i, hi, h⟩ := bind_ok h
  cases h
  exact ⟨⟨b, hb, by rw [ht]; simpa using k⟩, ⟨x, hx, hc⟩, hi⟩

/-- A geoid model takes its name and identifiers from the file, and an interpolation CRS only when one is written. -/
theorem m3_build_geoid_model (r q : Reader α) (o : Obj α) (g : GeoidModel α)
    (h : r.build_geoid_model o = .ok (g, q)) :
    (∃ i, r.properties o false = .ok i ∧ g.name = i.name ∧ g.identifiers = i.identifiers) ∧
    (g.interpolation_crs.isSome = contains o "interpolation_crs") := by
  unfold Reader.build_geoid_model Reader.build_geoid_model.once at h
  obtain ⟨i, hi, h⟩ := bind_ok h
  dsimp only at h
  split at h
  · next k =>
    obtain ⟨x, -, h⟩ := bind_ok h
    obtain ⟨c, -, h⟩ := bind_ok h
    cases h
    exact ⟨⟨i, hi, rfl, rfl⟩, by simp [k]⟩
  · next k =>
    cases h
    exact ⟨⟨i, hi, rfl, rfl⟩, by simp [k]⟩

/-- A vertical CRS has one vertical axis system, and a datum or an ensemble but not both. -/
theorem m3_build_vertical_crs (r q : Reader α) (o : Obj α) (p : VerticalCRS α)
    (h : r.build_vertical_crs o = .ok (p, q)) : p.datum.isSome = !p.ensemble.isSome := by
  unfold Reader.build_vertical_crs Reader.build_vertical_crs.once at h
  simp only [bind, Except.bind, pure, Except.pure, invalid] at h
  repeat' split at h
  all_goals try cases h
  all_goals try rfl
  all_goals
    exfalso
    have k := loop_none _ _ _ _ (by assumption) rfl (by
      intro x s r hr
      split at hr
      · split at hr <;> cases hr
        exact ⟨_, rfl⟩
      · cases hr)
    simp_all

/-- The accuracy text of an ensemble is the one of the file. -/
theorem m3_build_ensemble (r : Reader α) (o : Obj α) (e : DatumEnsemble α) (h : r.build_ensemble o = .ok e) :
    ∃ a, get_string o "accuracy" = .ok a ∧ e.accuracy_text = some a ∧ r.properties o false = .ok e.identified := by
  unfold Reader.build_ensemble Reader.build_ensemble.once at h
  simp only [bind, Except.bind, pure, Except.pure, invalid] at h
  repeat' split at h
  all_goals try cases h
  all_goals try exact ⟨_, by assumption, rfl, by assumption⟩
  all_goals
    exfalso
    have k := loop_none _ _ _ _ (by assumption) rfl (by
      intro x s r hr
      split at hr
      · split at hr <;> cases hr
        exact ⟨_, rfl⟩
      · cases hr)
    simp_all

/-- Text that is not JSON gives no object. -/
theorem m3_create_object_from_json (t : String) (db : Option Db) (x : JsonObject α)
    (h : create_object_from_json t db = .ok x) : ∃ v, Gen.crs_text.parse_json (α := α) t = .ok v := by
  unfold create_object_from_json create_object_from_json.once at h
  obtain ⟨v, hv, -⟩ := bind_ok h
  cases e : Gen.crs_text.parse_json (α := α) t with
  | error x => rw [e] at hv; cases hv
  | ok w => exact ⟨w, rfl⟩

/-! ### The reader of `json.rs` -/

open Gen.iso19111.json in
/-- The other reader too: a projected CRS has the Cartesian system written in its object. -/
theorem m3_read_projected_crs (o : Obj α) (db : Db) (p : ProjectedCRS α) (h : read_projected_crs o db = .ok p) :
    read_cs_object o = .ok (.Cartesian p.coordinate_system) ∧ read_name_id o db = .ok p.identified := by
  unfold read_projected_crs read_projected_crs.once at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals try cases h
  all_goals exact ⟨by assumption, by assumption⟩

open Gen.iso19111.json in
theorem m3_read_derived (o : Obj α) (db : Db) (p : Gen.iso19111.niche.DerivedCRS α) (h : read_derived o db = .ok p) :
    read_cs_object o = .ok p.coordinate_system ∧ read_name_id o db = .ok p.identified := by
  unfold read_derived read_derived.once at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals try cases h
  all_goals exact ⟨by assumption, by assumption⟩

open Gen.iso19111.json in
theorem m3_read_derived_projected (o : Obj α) (db : Db) (p : DerivedProjectedCRS α)
    (h : read_derived_projected o db = .ok p) :
    read_cs_object o = .ok p.coordinate_system ∧ read_name_id o db = .ok p.identified := by
  unfold read_derived_projected read_derived_projected.once at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals try cases h
  all_goals exact ⟨by assumption, by assumption⟩

/-- The types of PROJJSON under which a CRS of each kind is read by `json.rs`. -/
def kinds : Crs α → List String
  | .Geographic _ => ["GeographicCRS"]
  | .Projected _ => ["ProjectedCRS"]
  | .Vertical _ => ["VerticalCRS"]
  | .Engineering _ => ["EngineeringCRS"]
  | .Parametric _ => ["ParametricCRS"]
  | .Temporal _ => ["TemporalCRS"]
  | .DerivedProjected _ => ["DerivedProjectedCRS"]
  | .Derived _ => ["DerivedGeodeticCRS", "DerivedGeographicCRS", "DerivedVerticalCRS", "DerivedEngineeringCRS",
      "DerivedParametricCRS", "DerivedTemporalCRS"]
  | _ => []

open Gen.iso19111.json in
/-- The type written decides the kind of the CRS. -/
theorem m3_read_crs_of_type (t : String) (o : Obj α) (db : Db) (c : Crs α) (h : read_crs_of_type t o db = .ok (some c)) :
    t ∈ kinds c := by
  unfold read_crs_of_type read_crs_of_type.once at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals try cases h
  all_goals simp [kinds]

/-! ### Operations, compounds, and the type of the object -/

private theorem of_text_create {n : String} {l : Array (Crs α)} {c : CompoundCRS α} (h : CompoundCRS.of_text n l = .ok c) :
    CompoundCRS.create n l = .ok c := by
  unfold CompoundCRS.of_text at h
  dsimp only at h
  split at h
  · split at h
    · cases h
    · exact h
  · exact h

/-- A compound CRS has at least two components, and its properties are those of the file. -/
theorem m3_build_compound_crs (r q : Reader α) (o : Obj α) (p : CompoundCRS α)
    (h : r.build_compound_crs o = .ok (p, q)) : 2 ≤ p.components.size ∧ q.properties o false = .ok p.identified := by
  unfold Reader.build_compound_crs Reader.build_compound_crs.once at h
  obtain ⟨a, -, h⟩ := bind_ok h
  obtain ⟨s, hs, h⟩ := bind_ok h
  have k := loop_none _ _ _ _ hs rfl (by
    intro x s r hr
    split at hr
    · obtain ⟨c, -, hr⟩ := bind_ok hr
      cases hr
      exact ⟨_, rfl⟩
    · cases hr)
  dsimp only at h
  rw [k] at h
  obtain ⟨i, hi, h⟩ := bind_ok h
  obtain ⟨c, hc, h⟩ := bind_ok h
  cases h
  refine ⟨?_, hi⟩
  replace hc := of_text_create hc
  unfold CompoundCRS.create at hc
  split at hc
  · cases hc
  next n =>
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hc
  repeat' split at hc
  all_goals cases hc
  all_goals
    simp only [Int.ofNat_eq_natCast] at n
    dsimp only
    omega

/-- A concatenated operation has at least two steps, a source and a target. -/
theorem m3_build_concatenated (r q : Reader α) (o : Obj α) (p : ConcatenatedOperation α)
    (h : r.build_concatenated o = .ok (p, q)) :
    2 ≤ p.steps.size ∧ p.source.isSome = true ∧ p.target.isSome = true ∧ q.properties o false = .ok p.identified := by
  unfold Reader.build_concatenated Reader.build_concatenated.once at h
  obtain ⟨a, -, h⟩ := bind_ok h
  obtain ⟨b, -, h⟩ := bind_ok h
  obtain ⟨c, -, h⟩ := bind_ok h
  obtain ⟨d, -, h⟩ := bind_ok h
  obtain ⟨e, -, h⟩ := bind_ok h
  obtain ⟨s, hs, h⟩ := bind_ok h
  have k := loop_none _ _ _ _ hs rfl (by
    intro x s r hr
    split at hr
    · obtain ⟨c, -, hr⟩ := bind_ok hr
      dsimp only at hr
      split at hr <;> cases hr <;> exact ⟨_, rfl⟩
    · cases hr)
  dsimp only at h
  rw [k] at h
  dsimp only at h
  split at h
  · cases h
  next n =>
  obtain ⟨i, hi, h⟩ := bind_ok h
  obtain ⟨j, -, h⟩ := bind_ok h
  cases h
  refine ⟨?_, rfl, rfl, hi⟩
  simp only [Int.ofNat_eq_natCast] at n
  have z := ProjModel.M4Parser.m4_fix_steps b.1 d.1 s.2.2
  dsimp only
  omega

/-- A point motion has a source and no target; any other transformation has both. -/
theorem m3_build_transformation (r q : Reader α) (o : Obj α) (m : Motion) (p : Transformation α)
    (h : r.build_transformation o m = .ok (p, q)) :
    p.source.isSome = true ∧ (p.target.isSome = true ↔ m ≠ Motion.Point) ∧
    (m = Motion.Point → p.interpolation = none) := by
  unfold Reader.build_transformation Reader.build_transformation.once at h
  simp only [bind, Except.bind, pure, Except.pure, invalid] at h
  repeat' split at h
  all_goals try cases h
  all_goals try (refine ⟨rfl, ?_, ?_⟩ <;> simp_all)
  all_goals
    exfalso
    have k := loop_none _ _ _ _ (by assumption) rfl (by
      intro x s r hr
      split at hr
      · split at hr <;> cases hr
        exact ⟨_, rfl⟩
      · cases hr)
    simp_all

/-- Only a JSON object with a `type` is read. -/
theorem m3_create (r q : Reader α) (v : Gen.crs_text.Value α) (x : JsonObject α) (h : r.create v = .ok (x, q)) :
    ∃ o t, v = .Object o ∧ get_string o "type" = .ok t := by
  unfold Reader.create Reader.create.once at h
  split at h
  · obtain ⟨t, ht, -⟩ := bind_ok h
    exact ⟨_, t, rfl, ht⟩
  · cases h

end ProjModel.M3JsonCrs
