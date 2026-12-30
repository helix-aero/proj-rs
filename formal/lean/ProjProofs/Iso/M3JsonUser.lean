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

/-- A derived CRS has the coordinate system, the conversion and the properties of its object. -/
theorem m3_build_derived_crs (r q : Reader α) (o : Obj α) (c : Gen.iso19111.niche.DerivedCRS α)
    (h : r.build_derived_crs o = .ok (c, q)) :
    (∃ b, get_object o "base_crs" = .ok b) ∧ (∃ x s, get_object o "coordinate_system" = .ok x ∧ q.build_cs x = .ok s) ∧
    (∃ y v, get_object o "conversion" = .ok y ∧ q.build_conversion y = .ok v) ∧
    q.properties o false = .ok c.identified := by
  unfold Reader.build_derived_crs Reader.build_derived_crs.once at h
  obtain ⟨b, hb, h1⟩ := bind_ok h
  obtain ⟨x, -, h2⟩ := bind_ok h1
  obtain ⟨s, hs, h3⟩ := bind_ok h2
  obtain ⟨t, ht, h4⟩ := bind_ok h3
  obtain ⟨y, hy, h5⟩ := bind_ok h4
  obtain ⟨v, hv, h6⟩ := bind_ok h5
  obtain ⟨i, hi, h7⟩ := bind_ok h6
  obtain ⟨c', -, h8⟩ := bind_ok h7
  cases h8
  exact ⟨⟨b, hb⟩, ⟨s, t, hs, ht⟩, ⟨y, v, hy, hv⟩, hi⟩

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
    ∃ m i j, get_object o "method" = .ok m ∧ r.properties o false = .ok i ∧ r.properties m false = .ok j ∧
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
          split at hr
          · split at hr <;> cases hr
            exact ⟨_, rfl⟩
          · cases hr)
        simp_all

/-- An identifier needs an authority. -/
theorem m3_build_id (r : Reader α) (p o : Obj α) (i : Identifier) (h : r.build_id p o = .ok i) :
    ∃ a, get_string o "authority" = .ok a := by
  unfold Reader.build_id at h
  obtain ⟨a, ha, -⟩ := bind_ok h
  exact ⟨a, ha⟩

/-! ### The reader of `json.rs` -/

/-- An object is a CRS when its type is one of a CRS. -/
theorem m3_read_crs_object (o : Obj α) (db : Db) (c : Crs α) (h : read_crs_object o db = .ok c) :
    ∃ t, required_str o "type" = .ok t ∧ (sub).part1.iso19111_json_read_crs_of_type t o db = .ok (some c) := by
  unfold read_crs_object read_crs_object.once at h
  obtain ⟨t, ht, h1⟩ := bind_ok h
  obtain ⟨x, hx, h2⟩ := bind_ok h1
  refine ⟨t, ht, ?_⟩
  rw [hx, okOr_ok h2]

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

/-- A conversion has the name of its object, and its method the name of the method object. -/
theorem m3_read_user_conversion (o : Obj α) (db : Db) (c : Conversion α) (h : read_user_conversion o db = .ok c) :
    read_name_id o db = .ok c.identified ∧ ∃ m n, child_object o "method" = .ok m ∧ required_str m "name" = .ok n := by
  unfold read_user_conversion read_user_conversion.once at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals try cases h
  all_goals exact ⟨by assumption, _, _, by assumption, by assumption⟩

/-- Only a JSON object with a `type` is read. -/
theorem m3_import_user_object (t : String) (db : Db) (u : UserObject α) (h : import_user_object t db = .ok u) :
    ∃ o s, Gen.crs_text.parse_json (α := α) t = .ok (.Object o) ∧ required_str o "type" = .ok s := by
  unfold import_user_object import_user_object.once at h
  obtain ⟨v, hv, h1⟩ := bind_ok h
  clear h
  dsimp only at h1
  split at h1
  · next o e =>
    obtain ⟨s, hs, -⟩ := bind_ok h1
    refine ⟨o, s, ?_, hs⟩
    unfold Gen.crs_text.Value.as_object at e
    split at e <;> cases e
    cases k : Gen.crs_text.parse_json (α := α) t with
    | error x => rw [k] at hv; cases hv
    | ok w => rw [k] at hv; cases hv; rfl
  · cases h1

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
theorem m3_import_ogc_crs_url (t : String) (db : Db) (h : is_ogc_crs_url (α := α) t = false) :
    ∃ e, import_ogc_crs_url t db = .error e := by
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
