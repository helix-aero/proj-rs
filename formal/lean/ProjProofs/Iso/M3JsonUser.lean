import ProjProofs.Reals
import ProjModel.Gen.iso19111.json.s16

/-! # Objects a user names by a URN, a URL, `AUTO:` or PROJJSON: which texts are read and what they give -/

namespace ProjModel.M3JsonUser

open ProjModel Gen.iso19111.json Gen.iso19111.model Gen.iso19111.json_read

local notation "Obj" => Gen.crs_text.Object
local notation "Val" => Gen.crs_text.Value

variable {α : Type} [Num α]

local notation "Db" => Gen.iso19111.factory.DatabaseContext α
/-- The functions of the same recursive group, one level down. -/
local notation "sub" => Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel ()

theorem bind_ok {ε β γ : Type} {x : Except ε β} {f : β → Except ε γ} {c : γ} (h : (x >>= f) = .ok c) :
    ∃ b, x = .ok b ∧ f b = .ok c := by
  cases x with
  | error e => cases h
  | ok b => exact ⟨b, rfl, h⟩

theorem okOr_ok {ε β : Type} {x : Option β} {e : ε} {b : β} (h : Rs.okOr x e = .ok b) : x = some b := by
  cases x with
  | none => cases h
  | some y => cases h; rfl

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

/-! ### The strict reader -/

/-- What is read as a CRS is an object of a CRS type. -/
theorem m3_build_crs (r q : Reader α) (v : Val α) (c : Crs α) (h : r.build_crs v = .ok (c, q)) :
    (sub).part2.iso19111_json_read_Reader_create r v = .ok (.Crs c, q) := by
  unfold Reader.build_crs Reader.build_crs.once at h
  obtain ⟨⟨x, s⟩, hx, h1⟩ := bind_ok h
  dsimp only at h1
  split at h1
  · cases h1; exact hx
  · cases h1

theorem either {β : Type} {c : Prop} [Decidable c] {a b x : β} (h : (if c then a else b) = x) :
    (c ∧ a = x) ∨ (¬ c ∧ b = x) := by
  by_cases k : c
  · exact .inl ⟨k, by rwa [ite_eq_left k] at h⟩
  · exact .inr ⟨k, by rwa [ite_eq_right k] at h⟩

/-- The base a derived CRS of this type may have. -/
def base_fits (kind : String) (b : Crs α) : Prop :=
  if kind = "DerivedVerticalCRS" then ∃ c, b = .Vertical c
  else if kind = "DerivedEngineeringCRS" then ∃ c, b = .Engineering c
  else if kind = "DerivedParametricCRS" then ∃ c, b = .Parametric c
  else if kind = "DerivedTemporalCRS" then ∃ c, b = .Temporal c
  else (∃ c, b = .Geographic c) ∨ ∃ c, b = .Geodetic c

/-- The coordinate system a derived CRS of this type may have. -/
def system_fits (kind : String) (s : CoordinateSystem α) : Prop :=
  if kind = "DerivedVerticalCRS" then ∃ c, s = .Vertical c
  else if kind = "DerivedEngineeringCRS" then True
  else if kind = "DerivedParametricCRS" then ∃ c, s = .Parametric c
  else if kind = "DerivedTemporalCRS" then ∃ c, s = .Temporal c
  else if kind = "DerivedGeodeticCRS" then (∃ c, s = .Cartesian c) ∨ ∃ c, s = .Spherical c
  else ∃ c, s = .Ellipsoidal c

theorem base_of {kind : String} {b : Crs α}
    (h : (match kind with | "DerivedVerticalCRS" => (match b with | Gen.iso19111.model.Crs.Vertical _ => true | _ => false) | "DerivedEngineeringCRS" => (match b with | Gen.iso19111.model.Crs.Engineering _ => true | _ => false) | "DerivedParametricCRS" => (match b with | Gen.iso19111.model.Crs.Parametric _ => true | _ => false) | "DerivedTemporalCRS" => (match b with | Gen.iso19111.model.Crs.Temporal _ => true | _ => false) | _ => (match b with | Gen.iso19111.model.Crs.Geographic _ | Gen.iso19111.model.Crs.Geodetic _ => true | _ => false)) = true) :
    base_fits kind b := by
  unfold base_fits
  split at h
  all_goals try split at h
  all_goals simp_all

theorem system_of {kind : String} {s : CoordinateSystem α}
    (h : (match kind with | "DerivedVerticalCRS" => (match s with | Gen.iso19111.model.CoordinateSystem.Vertical _ => true | _ => false) | "DerivedEngineeringCRS" => true | "DerivedParametricCRS" => (match s with | Gen.iso19111.model.CoordinateSystem.Parametric _ => true | _ => false) | "DerivedTemporalCRS" => (match s with | Gen.iso19111.model.CoordinateSystem.Temporal _ => true | _ => false) | "DerivedGeodeticCRS" => (match s with | Gen.iso19111.model.CoordinateSystem.Cartesian _ | Gen.iso19111.model.CoordinateSystem.Spherical _ => true | _ => false) | _ => (match s with | Gen.iso19111.model.CoordinateSystem.Ellipsoidal _ => true | _ => false)) = true) :
    system_fits kind s := by
  unfold system_fits
  split at h
  all_goals try split at h
  all_goals simp_all

/-- A derived CRS has a base and a coordinate system of the kind of its type, and the conversion and the properties of its object. -/
theorem m3_build_derived_crs (r q : Reader α) (kind : String) (o : Obj α) (c : Gen.iso19111.niche.DerivedCRS α)
    (h : r.build_derived_crs kind o = .ok (c, q)) :
    (∃ b p, get_object o "base_crs" = .ok b ∧ (sub).part2.iso19111_json_read_Reader_build_crs r (.Object b) = .ok (p, q) ∧
      base_fits kind p) ∧
    (∃ x s, get_object o "coordinate_system" = .ok x ∧ q.build_cs x = .ok s ∧ system_fits kind s) ∧
    (∃ y v, get_object o "conversion" = .ok y ∧ (sub).part2.iso19111_json_read_Reader_build_conversion q y = .ok v) ∧
    q.properties o = .ok c.identified := by
  unfold Reader.build_derived_crs Reader.build_derived_crs.once at h
  obtain ⟨b, hb, h⟩ := bind_ok h
  obtain ⟨⟨p, q'⟩, hp, h⟩ := bind_ok h
  obtain ⟨x, hx, h⟩ := bind_ok h
  obtain ⟨s, hs, h⟩ := bind_ok h
  dsimp only at h
  rcases either h with ⟨-, h⟩ | ⟨k1, h⟩
  · cases h
  rcases either h with ⟨-, h⟩ | ⟨k2, h⟩
  · cases h
  obtain ⟨y, hy, h⟩ := bind_ok h
  obtain ⟨v, hv, h⟩ := bind_ok h
  obtain ⟨i, hi, h⟩ := bind_ok h
  obtain ⟨c', -, h⟩ := bind_ok h
  cases h
  refine ⟨⟨b, p, hb, hp, ?_⟩, ⟨x, s, hx, hs, ?_⟩, ⟨y, v, hy, hv⟩, hi⟩
  · exact base_of (Classical.not_not.1 k1)
  · exact system_of (Classical.not_not.1 k2)

/-- A datum exactly when the key is there, an ensemble exactly when it is not. -/
theorem m3_build_geodetic_datum_or_ensemble (r q : Reader α) (o : Obj α)
    (x : Option (GeodeticReferenceFrame α) × Option (DatumEnsemble α))
    (h : r.build_geodetic_datum_or_ensemble o = .ok (x, q)) :
    x.1.isSome = contains o "datum" ∧ x.2.isSome = !contains o "datum" := by
  unfold Reader.build_geodetic_datum_or_ensemble Reader.build_geodetic_datum_or_ensemble.once at h
  simp only [bind, Except.bind, pure, Except.pure, Gen.iso19111.json_read.invalid] at h
  repeat' split at h
  all_goals try cases h
  all_goals simp_all

/-- A conversion has a method object, and the properties of its own object unless both names begin by `Inverse of `: then it
is the inverse of the conversion written without the prefix. -/
theorem m3_build_conversion (r : Reader α) (o : Obj α) (c : Conversion α) (h : r.build_conversion o = .ok c) :
    ∃ m i j, get_object o "method" = .ok m ∧ r.properties o = .ok i ∧ r.properties m = .ok j ∧
      ((Rs.startsWith i.name (Rs.pStr "Inverse of ") && Rs.startsWith j.name (Rs.pStr "Inverse of ")) = false →
        c.identified = i) ∧
      ((Rs.startsWith i.name (Rs.pStr "Inverse of ") && Rs.startsWith j.name (Rs.pStr "Inverse of ")) = true →
        ∃ d : Conversion α, d.identified = remove_inverse_of (α := α) i ∧ c = d.inverse) := by
  unfold Reader.build_conversion at h
  obtain ⟨m, hm, h⟩ := bind_ok h
  obtain ⟨i, hi, h⟩ := bind_ok h
  obtain ⟨j, hj, h⟩ := bind_ok h
  refine ⟨m, i, j, hm, hi, hj, ?_⟩
  cases k : (Rs.startsWith i.name (Rs.pStr "Inverse of ") && Rs.startsWith j.name (Rs.pStr "Inverse of "))
  all_goals
    simp only [k, Bool.false_eq_true, if_false, if_true, bind, Except.bind, pure, Except.pure, Gen.iso19111.json_read.invalid] at h
    refine ⟨fun e => ?_, fun e => ?_⟩
    all_goals first | cases e | skip
    all_goals
      repeat' split at h
      all_goals try cases h
      all_goals try first | rfl | exact ⟨_, rfl, rfl⟩
      all_goals
        exfalso
        have k := loop_none _ _ _ _ (by assumption) rfl (by
          intro x s r hr
          repeat' split at hr
          all_goals first | (cases hr; exact ⟨_, rfl⟩) | cases hr)
        simp_all

/-- An identifier needs an authority. -/
theorem m3_build_id (r : Reader α) (p o : Obj α) (i : Identifier) (h : r.build_id p o = .ok i) :
    ∃ a, get_string o "authority" = .ok a := by
  unfold Reader.build_id at h
  obtain ⟨a, ha, -⟩ := bind_ok h
  exact ⟨a, ha⟩

/-! ### The reader of `json.rs` -/

/-- Without an interpolation CRS taken out, the parameters are left as they were. -/
theorem m3_take_json_interpolation_none (p q : Array (Parameter α)) (db : Db)
    (h : take_json_interpolation p db = (none, q)) : q = p := by
  unfold take_json_interpolation take_json_interpolation.once at h
  simp only [Id.run, pure] at h
  repeat' split at h
  all_goals (cases h; try rfl)

/-- The interpolation CRS taken out of the parameters is geographic. -/
theorem m3_take_json_interpolation_some (p q : Array (Parameter α)) (db : Db) (c : Crs α)
    (h : take_json_interpolation p db = (some c, q)) : ∃ g, c = .Geographic g := by
  unfold take_json_interpolation take_json_interpolation.once at h
  simp only [Id.run, pure] at h
  repeat' split at h
  all_goals cases h
  exact ⟨_, rfl⟩

/-! ### `AUTO:`, URNs, URLs and names -/

/-- `AUTO:` gives a projected CRS on WGS 84. -/
theorem m3_import_wms_auto (t : String) (c : Crs α) (h : import_wms_auto t = .ok c) :
    ∃ p, c = .Projected p ∧ p.base = .Geographic (GeographicCRS.epsg_4326 (α := α)) := by
  unfold import_wms_auto at h
  obtain ⟨_, -, h1⟩ := bind_ok h
  obtain ⟨_, -, h2⟩ := bind_ok h1
  obtain ⟨_, -, h3⟩ := bind_ok h2
  obtain ⟨_, -, h4⟩ := bind_ok h3
  obtain ⟨_, -, h5⟩ := bind_ok h4
  obtain ⟨_, -, h6⟩ := bind_ok h5
  cases h6
  exact ⟨_, rfl, rfl⟩

/-- What is read as an OGC `AUTO` CRS is projected, on WGS 84. -/
theorem m3_crs_from_ogc_auto (t : String) (c : Crs α) (h : crs_from_ogc_auto t = .ok (some c)) :
    ∃ p, c = .Projected p ∧ p.base = .Geographic (GeographicCRS.epsg_4326 (α := α)) := by
  have key : ∀ s, Except.map some (import_wms_auto (α := α) s) = .ok (some c) → import_wms_auto s = .ok c := by
    intro s k
    cases e : import_wms_auto (α := α) s with
    | error x => rw [e] at k; cases k
    | ok y => rw [e] at k; cases k; rfl
  unfold crs_from_ogc_auto at h
  split at h
  · obtain ⟨x, hx, h1⟩ := bind_ok h
    cases h1
    exact m3_import_wms_auto t c hx
  · split at h
    · next s _ => exact m3_import_wms_auto s c (key s h)
    · cases h

/-- A URL without one of the OGC prefixes is refused. -/
theorem m3_import_ogc_crs_url (t : String) (db : Db) (levels : ℤ) (h : is_ogc_crs_url (α := α) t = false) :
    ∃ e, import_ogc_crs_url t db levels = .error e := by
  unfold is_ogc_crs_url at h
  unfold import_ogc_crs_url import_ogc_crs_url.once
  have k : (OGC_CRS_URL_PREFIXES (α := α) : Array String).find? (fun p => Rs.startsWith t (Rs.pStr p)) = none := by
    rw [Array.find?_eq_none]
    intro x hx
    have := Array.any_eq_false'.mp h x hx
    simpa using this
  rw [k]
  exact ⟨_, rfl⟩

/-- A URN of another kind than `crs` is no CRS. -/
theorem m3_crs_from_urn_part (db : Db) (k a v c : String) (h : k ≠ "crs") :
    crs_from_urn_part db k a v c = .error (.Format ("unhandled object type: " ++ k)) := by
  unfold crs_from_urn_part crs_from_urn_part.once
  rw [ite_eq_left h]
  rfl

/-- A text with a space is no URN of a CRS. -/
theorem m3_crs_from_urn_space (t : String) (db : Db) (h : Rs.startsWith t (Rs.pStr "urn:ogc:def:crs,") = false)
    (k : Rs.contains t (Rs.pChar ' ') = true) : crs_from_urn t db = .ok none := by
  unfold crs_from_urn crs_from_urn.once
  rw [h, k]
  rfl

/-- A text with a space is no URN of an object. -/
theorem m3_object_from_urn_space (t : String) (db : Db)
    (h : Rs.startsWith t (Rs.pStr "urn:ogc:def:coordinateOperation,") = false)
    (k : Rs.contains t (Rs.pChar ' ') = true) : object_from_urn t db = .ok none := by
  unfold object_from_urn object_from_urn.once
  rw [h, k]
  rfl

/-- A text with a space or a tab is no `AUTHORITY:CODE`. -/
theorem m3_crs_from_authority_code_space (t : String) (db : Db) (k : Rs.contains t (Rs.pAny #[' ', '\t']) = true) :
    crs_from_authority_code t db = .ok none := by
  unfold crs_from_authority_code crs_from_authority_code.once
  rw [k]
  rfl

/-- Two names joined by ` + ` give a compound CRS. -/
theorem m3_compound_of_names (t : String) (db : Db) (c : Crs α) (h : compound_of_names t db = some c) :
    (Rs.split t (Rs.pStr " + ")).size = 2 ∧ ∃ p, c = .Compound p := by
  unfold compound_of_names compound_of_names.once at h
  dsimp only at h
  split at h
  · cases h
  next k =>
  refine ⟨not_not.mp k, ?_⟩
  obtain ⟨a, -, h1⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b, -, h2⟩ := Option.bind_eq_some_iff.mp h1
  obtain ⟨p, -, h3⟩ := Option.map_eq_some_iff.mp h2
  exact ⟨p, h3.symm⟩

/-- An ellipsoid of the database is read as an ellipsoid. -/
theorem m3_typed_object_ellipsoid (f : Gen.iso19111.factory.AuthorityFactory α) (c : String) (u : UserObject α)
    (h : typed_object f "ellipsoid" c = .ok u) : ∃ e, f.create_ellipsoid c = .ok e ∧ u = .Ellipsoid e := by
  unfold typed_object typed_object.once at h
  dsimp only at h
  obtain ⟨e, he, h1⟩ := bind_ok h
  cases h1
  exact ⟨e, he, rfl⟩

/-- The short identity of a text is an `EPSG:` code. -/
theorem m3_epsg_identity (t s : String) (db : Db) (h : epsg_identity t db = .ok (some s)) :
    ∃ c, s = "EPSG:" ++ c := by
  unfold epsg_identity at h
  obtain ⟨c, -, h1⟩ := bind_ok h
  clear h
  simp only [pure, Except.pure] at h1
  repeat' split at h1
  all_goals cases h1
  · exact ⟨_, rfl⟩
  all_goals exact ⟨_, by rw [String.append_assoc, String.append_assoc]⟩

end ProjModel.M3JsonUser
