import ProjProofs.LemmasC
import ProjModel.Gen.bin.cs2cs

/-! # `cs2cs`: the small functions -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.U1Small

open Gen.bin.cs2cs Gen.height_axis LotC

variable {α : Type} [Num α]

/-- The names of the three paths, all different. -/
theorem u1_path_name (p q : BuildPath) :
    BuildPath.name (α := α) .Iso = "iso" ∧ BuildPath.name (α := α) .SidePair = "side-pair" ∧ BuildPath.name (α := α) .Facade = "facade" ∧
      (BuildPath.name (α := α) p = BuildPath.name (α := α) q ↔ p = q) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  cases p <;> cases q <;> simp [BuildPath.name]

/-- A refusal of the command line holds its code and its message; only the first kind is printed with the release and the name of the program. -/
theorem u1_refusals (code : Int) (message : String) :
    fail (α := α) code message = ⟨code, message, false⟩ ∧ fail_plain (α := α) code message = ⟨code, message, true⟩ := ⟨rfl, rfl⟩

/-- A code from 0 to 255 is the exit code, any other one gives 1. In particular the exit code is 0 only for the code 0. -/
theorem u1_exit_code (code : Int) :
    exit_code (α := α) code = (if 0 ≤ code ∧ code ≤ 255 then code else 1) ∧ (exit_code (α := α) code = 0 ↔ code = 0) := by
  have e : exit_code (α := α) code = (if 0 ≤ code ∧ code ≤ 255 then code else 1) := by
    unfold exit_code
    norm_num only []
    split_ifs <;> rfl
  refine ⟨e, ?_⟩
  rw [e]; split_ifs with h <;> omega

/-- `-I` exchanges the two definitions and nothing else does. -/
theorem u1_sides (opts : Options α) :
    opts.sides = (if opts.inverse then (opts.target, opts.source) else (opts.source, opts.target)) ∧
      (Side.other (α := α)).layout = .Other ∧ (Side.other (α := α)).dynamic = false ∧ (Side.other (α := α)).lat_first = false := ⟨rfl, rfl, rfl, rfl⟩

/-- A side is geographic exactly when its layout is that of angles, in degrees or in another unit. -/
theorem u1_is_geographic (layout : Layout α) : layout.is_geographic = true ↔ layout = .DegreeLongLat ∨ ∃ k, layout = .AngularLongLat k := by
  cases layout <;> simp [Layout.is_geographic]

/-- A height axis that points up keeps the height; one that points down changes its sign, and twice gives the height back. -/
theorem u1_height_apply (z : ℝ) :
    HeightAxis.apply (α := ℝ) .Up z = z ∧ HeightAxis.apply (α := ℝ) .Down z = -z ∧
      ∀ a : HeightAxis, a.apply (a.apply z) = z := by
  have e : ∀ z, HeightAxis.apply (α := ℝ) .Down z = -z := by intro z; simp [HeightAxis.apply, zero_lit]
  refine ⟨rfl, e z, fun a => ?_⟩
  cases a
  · rfl
  · rw [e, e, neg_neg]

/-- The format `%.Nf`: no sign asked, no width, the letter `f`. -/
theorem u1_fixed_fmt (n : Int) : fixed_fmt (α := α) n = ⟨false, false, none, some n, 102⟩ := rfl

/-- What `ONLY_BEST` says where the command line says nothing: `On` is yes, `Discard` is no, anything else leaves the choice open. -/
theorem u1_default_only_best :
    (default_only_best (α := α) = some true ↔ Gen.iso19111.select.only_best_default (α := α) = .On) ∧
    (default_only_best (α := α) = some false ↔ Gen.iso19111.select.only_best_default (α := α) = .Discard) := by
  unfold default_only_best
  cases Gen.iso19111.select.only_best_default (α := α) <;> simp

/-- The ellipsoid of each named datum; any other name has none, and case counts. -/
theorem u1_datum_ellipsoid (name : String) : datum_ellipsoid (α := α) name =
    (([("WGS84", "WGS84"), ("NAD83", "GRS80"), ("GRS80", "GRS80"), ("GGRS87", "GRS80"), ("NAD27", "clrk66"), ("potsdam", "bessel"),
      ("carthage", "clrk80ign"), ("hermannskogel", "bessel"), ("ire65", "mod_airy"), ("nzgd49", "intl"), ("OSGB36", "airy")] : List (String × String)).lookup name) := by
  unfold datum_ellipsoid
  split <;> simp_all [List.lookup]
  have h : ∀ s : String, ¬ name = s → (name == s) = false := fun s => beq_eq_false_iff_ne.2
  simp only [h "WGS84" ‹_›, h "NAD83" ‹_›, h "GRS80" ‹_›, h "GGRS87" ‹_›, h "NAD27" ‹_›, h "potsdam" ‹_›, h "carthage" ‹_›, h "hermannskogel" ‹_›, h "ire65" ‹_›, h "nzgd49" ‹_›, h "OSGB36" ‹_›]

/-- The first place of the output is a latitude or a northing: what the engine says of its operation. A pair of PROJ strings and an engine that only fails say no. -/
theorem u1_lat_first (engine : Engine α) : engine.lat_first = (match engine with
    | .Pipe pipe => pipe.lat_or_northing_first
    | .Logged logged => logged.pipe.lat_or_northing_first
    | .Alternatives alternatives => alternatives.lat_or_northing_first
    | .Facade facade => facade.swap_out
    | _ => false) := by
  cases engine <;> rfl

/-- A CRS has three axes exactly when it is a compound one, or when its coordinate system has three axes; a vertical, a temporal, an engineering or a bound CRS has not. -/
theorem u1_is_3d_crs (crs : Gen.iso19111.model.Crs α) : is_3d_crs crs = true ↔ (∃ c, crs = .Compound c) ∨
    (∃ g, crs = .Geographic g ∧ (g.coordinate_system'.axes').size = 3) ∨ (∃ g, crs = .Geodetic g ∧ (g.coordinate_system.axes).size = 3) ∨
    (∃ p, crs = .Projected p ∧ (p.coordinate_system'.axes').size = 3) ∨ (∃ d, crs = .DerivedProjected d ∧ (d.coordinate_system'.axes).size = 3) := by
  have h : ∀ n : ℕ, (Int.ofNat n = 3) ↔ n = 3 := fun n => by simp; omega
  cases crs <;> simp [is_3d_crs, h] <;> omega

/-- The catalogue holds the embedded database when it opens, nothing when it does not. -/
theorem u1_catalog_open : (Catalog.open' (α := α)).db = (Gen.root.embedded_proj_db (α := α)).toOption := rfl

/-- What follows a number in degrees, minutes and seconds. At the end of the text: nothing. `d`, `D` or the byte 176 alone: degrees, one byte; the bytes 194 176 (the sign of degree in UTF-8): degrees, two bytes. A quote: minutes. A double quote: seconds. `r` or `R`: radians. Any other byte: nothing. -/
theorem u1_dms_marker (bytes : Array Int) (s : ℕ) : dms_marker (α := α) bytes s = (match bytes[s]? with
    | none => .Plain
    | some b => if b = 68 ∨ b = 100 ∨ b = 176 then .Unit 0 1 else if b = 39 then .Unit 1 1 else if b = 34 then .Unit 2 1
      else if b = 194 ∧ bytes[s + 1]? = some 176 then .Unit 0 2 else if b = 114 ∨ b = 82 then .Radians else .Plain) := by
  unfold dms_marker
  by_cases h : s < bytes.size
  · have e : Rs.idx bytes s = bytes[s] := by simp [Rs.idx, Array.getD, h]
    have q : bytes[s]? = some bytes[s] := Array.getElem?_eq_getElem h
    rw [q]
    have n : ¬ ((s : ℤ) ≥ Int.ofNat bytes.size) := by simp; omega
    have k : (((s : ℤ) + 1 < Int.ofNat bytes.size ∧ bytes[s] = 194) ∧ Rs.idx bytes ((s : ℤ) + 1) = 176) ↔ (bytes[s] = 194 ∧ bytes[s + 1]? = some 176) := by
      by_cases h1 : s + 1 < bytes.size
      · have e1 : Rs.idx bytes ((s : ℤ) + 1) = bytes[s + 1] := by
          have : ((s : ℤ) + 1).toNat = s + 1 := by omega
          simp [Rs.idx, Array.getD, this, h1]
        rw [e1, Array.getElem?_eq_getElem h1]
        simp; omega
      · rw [Array.getElem?_eq_none (by omega)]
        simp; omega
    simp only [e, n, k, or_assoc, ite_false]
    split_ifs <;> rfl
  · have q : bytes[s]? = none := Array.getElem?_eq_none (by omega)
    rw [q]
    have n : ((s : ℤ) ≥ Int.ofNat bytes.size) := by simp; omega
    simp only [n, ite_true]
    rfl

/-- An epoch is refused exactly when the database does not open, when the definition gives no CRS, or when this CRS takes no epoch; the text is that of the error. -/
theorem u1_epoch_on_side (definition : String) (epoch : α) :
    epoch_on_side definition epoch = (match Gen.iso19111.factory.DatabaseContext.create (α := α) with
      | .error e => .error ((e.fmt (α := α) "").toOption.getD "")
      | .ok db => match Gen.iso19111.json.create_from_user_input (Gen.iso19111.factory.add_type_crs_if_needed (α := α) definition) db with
        | .error e => .error ((e.fmt (α := α) "").toOption.getD "")
        | .ok crs => match Gen.iso19111.coordinate_metadata.CoordinateMetadata.create crs epoch db with
          | .error e => .error ((e.fmt (α := α) "").toOption.getD "")
          | .ok _ => .ok ()) := by
  unfold epoch_on_side
  dsimp only [bind, Except.bind, Except.mapError]
  cases Gen.iso19111.factory.DatabaseContext.create (α := α) with
  | error e => rfl
  | ok db =>
    dsimp only
    cases Gen.iso19111.json.create_from_user_input (Gen.iso19111.factory.add_type_crs_if_needed (α := α) definition) db with
    | error e => rfl
    | ok crs =>
      dsimp only
      cases Gen.iso19111.coordinate_metadata.CoordinateMetadata.create crs epoch db <;> rfl

end ProjModel.U1Small
