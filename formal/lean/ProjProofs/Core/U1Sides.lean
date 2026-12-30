import ProjProofs.LemmasC
import ProjModel.Gen.bin.cs2cs

/-! # `cs2cs`: the two sides of a pair -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.U1Sides

open Gen.bin.cs2cs LotC

variable {α : Type} [Num α]

/-- The text of a refusal of the ISO code. -/
def u1_text (e : Gen.iso19111.model.FactoryError) : String := (e.fmt (α := α) "").toOption.getD ""

/-- `text@epoch`: a text cut at its first `@`, that is no PROJ string, and that the database reads as a CRS with an epoch. The answer is what comes before the `@`, without the spaces around it, and this epoch. -/
theorem u1_dated_text (definition text : String) (epoch : α) : dated_text definition = some (text, epoch) ↔
    ∃ before after db metadata, Rs.splitOnce definition (Rs.pChar '@') = some (before, after) ∧ projish (α := α) definition = false ∧
      Gen.iso19111.factory.DatabaseContext.create (α := α) = .ok db ∧
      Gen.iso19111.json.create_object_from_user_input_with_init_rules definition db .Proj4 = .ok (.CoordinateMetadata metadata) ∧
      metadata.coordinate_epoch = some epoch ∧ text = Rs.trim before := by
  unfold dated_text
  dsimp only [bind, Option.bind]
  cases Rs.splitOnce definition (Rs.pChar '@') with
  | none => exact ⟨fun h => absurd h.symm (Option.some_ne_none _), fun ⟨_, _, _, _, h, _⟩ => absurd h.symm (Option.some_ne_none _)⟩
  | some p =>
    obtain ⟨before, after⟩ := p
    dsimp only
    cases hp : projish (α := α) definition with
    | true => exact ⟨fun h => absurd h.symm (Option.some_ne_none _), fun ⟨_, _, _, _, _, h, _⟩ => absurd h (by simp)⟩
    | false =>
      rw [ite_eq_right (by simp)]
      cases Gen.iso19111.factory.DatabaseContext.create (α := α) with
      | error e => exact ⟨fun h => absurd h.symm (Option.some_ne_none _), fun ⟨_, _, _, _, _, _, h, _⟩ => by cases h⟩
      | ok db =>
        dsimp only [Except.toOption]
        cases ho : Gen.iso19111.json.create_object_from_user_input_with_init_rules definition db .Proj4 with
        | error e => exact ⟨fun h => absurd h.symm (Option.some_ne_none _), fun ⟨_, _, db', _, _, _, h, h', _⟩ => by cases h; rw [ho] at h'; cases h'⟩
        | ok object =>
          cases object with
          | CoordinateMetadata metadata =>
            dsimp only
            cases he : metadata.coordinate_epoch with
            | none => exact ⟨fun h => absurd h.symm (Option.some_ne_none _), fun ⟨_, _, _, _, _, _, h, h', h2, _⟩ => by cases h; rw [ho] at h'; cases h'; rw [he] at h2; cases h2⟩
            | some x =>
              constructor
              · intro h
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
                exact ⟨before, after, db, metadata, rfl, rfl, rfl, ho, he, rfl⟩
              · rintro ⟨_, _, _, _, h, _, h1, h2, h3, rfl⟩
                cases h; cases h1; rw [ho] at h2; cases h2; rw [he] at h3; cases h3; rfl
          | _ => exact ⟨fun h => absurd h.symm (Option.some_ne_none _), fun ⟨_, _, _, _, _, _, h, h', _⟩ => by cases h; rw [ho] at h'; cases h'⟩

/-- What the command line gave for a side. An empty text is missing. Without a database it is taken as a CRS. Else the text is read, with `+type=crs` where it needs it: a CRS or a CRS with an epoch is a CRS, any other object is none, and a text that cannot be read is missing, with one line on the error output, the only one. -/
theorem u1_created (text : String) (err : Gen.outside.Sink) : created (α := α) text err = (if text = "" then (.Missing, err) else
    match Gen.iso19111.factory.DatabaseContext.create (α := α) with
    | .error _ => (.Crs, err)
    | .ok db => match Gen.iso19111.json.create_object_from_user_input_with_init_rules (Gen.iso19111.factory.add_type_crs_if_needed (α := α) text) db .Proj4 with
      | .ok (.Crs _) => (.Crs, err)
      | .ok (.CoordinateMetadata _) => (.Crs, err)
      | .ok _ => (.NotACrs, err)
      | .error e => (.Missing, err.print (α := α) ("proj_create: " ++ Gen.iso19111.model.proj_wording (α := α) (u1_text (α := α) e) ++ "\n"))) := by
  unfold created
  by_cases h : text = ""
  · subst h; rfl
  rw [ite_eq_right (by simpa using h), ite_eq_right h]
  cases Gen.iso19111.factory.DatabaseContext.create (α := α) with
  | error e => rfl
  | ok db =>
    dsimp only
    cases Gen.iso19111.json.create_object_from_user_input_with_init_rules (Gen.iso19111.factory.add_type_crs_if_needed (α := α) text) db .Proj4 with
    | error e => rfl
    | ok object => cases object <;> rfl

/-- A side for the old path: a code of EPSG, a PROJ string, and any text that the database cannot make out come back as they are; else the code of the same CRS in EPSG, and when there is none the PROJ string of the CRS, or the text again when it has none. -/
theorem u1_canonical_side (text : String) : canonical_side (α := α) text =
    (if epsg_token (α := α) text = true ∨ projish (α := α) text = true then text else
      match Gen.iso19111.factory.DatabaseContext.create (α := α) with
      | .error _ => text
      | .ok db => match Gen.iso19111.json.epsg_identity (α := α) text db with
        | .error _ => text
        | .ok (some identity) => identity
        | .ok none => match Gen.iso19111.json.create_from_user_input (α := α) text db with
          | .error _ => text
          | .ok crs => crs.export_to_proj_string.toOption.getD text) := by
  unfold canonical_side
  split_ifs with h
  · rfl
  cases Gen.iso19111.factory.DatabaseContext.create (α := α) with
  | error e => rfl
  | ok db =>
    dsimp only
    cases Gen.iso19111.json.epsg_identity (α := α) text db with
    | error e => rfl
    | ok o => cases o with
      | some i => rfl
      | none =>
        dsimp only
        cases Gen.iso19111.json.create_from_user_input (α := α) text db with
        | error e => rfl
        | ok crs => rfl

/-- The word is `geoidgrids=…`, signs `+` aside. -/
def u1_geoid (word : String) : Bool := Rs.startsWith (Rs.trimStartMatches word (Rs.pChar '+')) (Rs.pStr "geoidgrids=")

/-- The CRS that `init=` names in the definition is in the database, with three axes. -/
def u1_init_3d (definition : String) : Bool :=
  match init_authority (α := α) definition, Gen.iso19111.factory.DatabaseContext.create (α := α) with
  | some (auth, code), .ok db => (match Gen.iso19111.json.create_from_user_input (α := α) (auth ++ ":" ++ code) db with
    | .ok crs => is_3d_crs crs
    | .error _ => false)
  | _, _ => false

/-- The geoid model of the target is kept when the source has a height, by a word of its own or by the CRS its `init=` names, and dropped otherwise: then the answer is the words of the target without `geoidgrids`, in their order, one space between two. A target without a geoid model is never touched. -/
theorem u1_geoid_without_height (source target : String) : geoid_without_height (α := α) source target =
    (if (Rs.words target).any u1_geoid = false ∨ has_height (α := α) source = true ∨ u1_init_3d (α := α) source = true then target
      else " ".intercalate ((Rs.words target).toList.filter fun word => !u1_geoid word)) := by
  unfold geoid_without_height
  dsimp only
  change (if (¬ ((Rs.words target).any u1_geoid = true)) ∨ has_height (α := α) source = true then _ else _) = _
  by_cases h1 : (Rs.words target).any u1_geoid = true
  · by_cases h2 : has_height (α := α) source = true
    · rw [ite_eq_left (.inr h2), ite_eq_left (.inr (.inl h2))]; rfl
    · rw [ite_eq_right (by simp [h1, h2])]
      have e : (((Option.map (fun ((auth, code) : (String × String)) => auth ++ ":" ++ code) (init_authority (α := α) source)).bind (fun (text : String) => (do
          let t'1 ← (Gen.iso19111.factory.DatabaseContext.create (α := α)).toOption
          let db := t'1
          Option.map (fun (crs : (Gen.iso19111.model.Crs α)) => is_3d_crs crs) ((Gen.iso19111.json.create_from_user_input (α := α)) text db).toOption))).getD false) = u1_init_3d (α := α) source := by
        unfold u1_init_3d
        cases init_authority (α := α) source with
        | none => rfl
        | some p => cases Gen.iso19111.factory.DatabaseContext.create (α := α) with
          | error e => rfl
          | ok db =>
            dsimp only [Option.map, Option.bind, bind, Except.toOption]
            cases Gen.iso19111.json.create_from_user_input (α := α) (p.1 ++ ":" ++ p.2) db <;> rfl
      rw [e]
      by_cases h3 : u1_init_3d (α := α) source = true
      · rw [ite_eq_left h3, ite_eq_left (.inr (.inr h3))]; rfl
      · rw [ite_eq_right h3, ite_eq_right (by simp [h1, h2, h3])]
        show " ".intercalate (Array.filter (fun word => !u1_geoid word) (Rs.words target)).toList = _
        rw [Array.toList_filter]
  · rw [ite_eq_left (.inl h1), ite_eq_left (.inl (by simpa using h1))]; rfl

/-- The epoch of a side comes from its text or from the option, never from both: both are refused, and so is an option on a CRS that takes no epoch. A refusal has code 3, names the side, and writes one line on the error output. Without an epoch the definition comes back as it was. -/
theorem u1_dated_side (side definition : String) (option : Option α) (err : Gen.outside.Sink) : dated_side side definition option err =
    (match dated_text (α := α) definition, option with
    | some _, some _ => .error (⟨3, "cannot instantiate " ++ side ++ " coordinate system", false⟩, err.print (α := α) "proj_coordinate_metadata_create: Object is not a CRS\n")
    | some (text, epoch), none => .ok ((text, some epoch), err)
    | none, some epoch => (match epoch_on_side (α := α) definition epoch with
      | .error cause => .error (⟨3, "cannot instantiate " ++ side ++ " coordinate system", false⟩, err.print (α := α) ("proj_coordinate_metadata_create: " ++ cause ++ "\n"))
      | .ok _ => .ok ((definition, some epoch), err))
    | none, none => .ok ((definition, none), err)) := by
  unfold dated_side
  dsimp only
  cases dated_text (α := α) definition with
  | some p => cases option <;> rfl
  | none => cases option with
    | none => rfl
    | some epoch =>
      dsimp only
      cases epoch_on_side (α := α) definition epoch <;> rfl

/-- The definition a side is opened with: when it is the only one of the two that names a datum, its datum and its shifts are taken out. -/
def u1_own (side other : String) : String := if names_datum (α := α) side = true ∧ names_datum (α := α) other = false then strip_datum (α := α) side else side

/-- A pair of PROJ strings opens exactly when its two sides do, the source first: the first refusal is the answer. Each side keeps its operation, its unit of angle and its geocentric step; it has a height when a word of its definition says so or when its operation computes one. -/
theorem u1_pair_open (source target : String) : SidePair.open' (α := α) source target =
    (match open_side (α := α) (u1_own (α := α) source target), open_side (α := α) (u1_own (α := α) target source) with
    | .error e, _ => .error e
    | .ok _, .error e => .error e
    | .ok (s, s_scale, s_geoc), .ok (t, t_scale, t_geoc) => .ok ⟨s, t, s_scale, t_scale, s_geoc, t_geoc,
        has_height (α := α) (u1_own (α := α) source target) || s.computes_height, has_height (α := α) (u1_own (α := α) target source) || t.computes_height⟩) := by
  unfold SidePair.open'
  dsimp only [bind, Except.bind]
  have e : ∀ a b, (if (names_datum (α := α) a = true) ∧ (¬ (names_datum (α := α) b = true)) then strip_datum (α := α) a else a) = u1_own (α := α) a b := by
    intro a b; unfold u1_own; simp
  rw [e, e]
  cases open_side (α := α) (u1_own (α := α) source target) with
  | error e => rfl
  | ok s =>
    dsimp only
    cases open_side (α := α) (u1_own (α := α) target source) <;> rfl

/-- The geographic CRS under a definition. A text of a CRS: the base of a projected CRS, written in WKT2:2019; no other CRS has one. A PROJ string: a `+proj=longlat` with the words of its ellipsoid and its datum. A code: the base of its row among the projected CRS of the database. -/
theorem u1_geographic_base (self : Catalog α) (definition : String) : self.geographic_base definition =
    (match object_text (α := α) definition with
    | some (.Projected projected) => (Gen.iso19111.model.Crs.export_to_wkt (α := α) (.Geodetic projected.base_crs) (Gen.iso19111.wkt.WktFormatter.create .Wkt2_2019)).toOption.map Prod.fst
    | some _ => none
    | none => if (explicit_proj (α := α) definition).isSome = true then some (synthesize_longlat (α := α) definition)
      else ((first_auth (α := α) definition).or (init_authority (α := α) definition)).bind fun crs => self.db.bind fun db =>
        (projected_base db crs.1 crs.2).map fun (base : String × String) => base.1 ++ ":" ++ base.2) := by
  unfold Catalog.geographic_base
  dsimp only [bind, Option.bind]
  cases object_text (α := α) definition with
  | some crs =>
    cases crs with
    | Projected projected =>
      dsimp only
      cases Gen.iso19111.model.Crs.export_to_wkt (α := α) (.Geodetic projected.base_crs) (Gen.iso19111.wkt.WktFormatter.create .Wkt2_2019) <;> rfl
    | _ => rfl
  | none =>
    dsimp only
    split_ifs with h
    · rfl
    cases (first_auth (α := α) definition).or (init_authority (α := α) definition) with
    | none => rfl
    | some c =>
      dsimp only
      cases self.db with
      | none => rfl
      | some db =>
        dsimp only
        cases projected_base db c.1 c.2 <;> rfl

end ProjModel.U1Sides
