import ProjProofs.Reals
import ProjModel.Gen.crs.s15

/-! # PROJJSON: coordinate metadata, and an object for the user -/

namespace ProjModel.U7JsonCrs

open ProjModel Gen.iso19111.json_read Gen.iso19111.model

local notation "Obj" => Gen.crs_text.Object

variable {α : Type} [Num α]

local notation "Db" => Gen.iso19111.factory.DatabaseContext α
/-- The functions of the same recursive group, one level down. -/
local notation "sub" => Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel ()

theorem u7_bind_ok {ε β γ : Type} {x : Except ε β} {f : β → Except ε γ} {c : γ} :
    (x >>= f) = .ok c ↔ ∃ b, x = .ok b ∧ f b = .ok c := by
  cases x with
  | error e => exact ⟨fun h => (nomatch h), fun ⟨_, h, _⟩ => (nomatch h)⟩
  | ok b => exact ⟨fun h => ⟨b, rfl, h⟩, fun ⟨_, h, k⟩ => by cases h; exact k⟩

/-- Coordinate metadata are given exactly when the CRS is read and: without an epoch, `create_without_epoch` takes the CRS (a dynamic one is
refused); with one, there is a database and `create` takes the CRS, the epoch and it. The reader that comes back is the one of the CRS. -/
theorem u7_coordinate_metadata (r q : Reader α) (o : Obj α) (m : Gen.iso19111.coordinate_metadata.CoordinateMetadata α) :
    r.build_coordinate_metadata o = .ok (m, q) ↔ ∃ x c, get_object o "crs" = .ok x ∧
      (sub).part2.iso19111_json_read_Reader_build_crs r (.Object x) = .ok (c, q) ∧
      ((get_optional_number o "coordinateEpoch" = .ok none ∧
          Crs.is_dynamic_with c .Static = false ∧ m = { crs := c, epoch := none }) ∨
        ∃ t db, get_optional_number o "coordinateEpoch" = .ok (some t) ∧ q.db = some db ∧
          (sub).part0.iso19111_coordinate_metadata_CoordinateMetadata_create c t db = .ok m) := by
  unfold Reader.build_coordinate_metadata Reader.build_coordinate_metadata.once
  simp only [u7_bind_ok]
  constructor
  · rintro ⟨x, hx, ⟨c, s⟩, hc, e, he, h⟩
    dsimp only at he h
    split at h
    · split at h
      · next t db hd =>
        obtain ⟨n, hn, h⟩ := u7_bind_ok.1 h
        cases h
        exact ⟨x, c, hx, hc, .inr ⟨_, _, he, hd, hn⟩⟩
      · cases h
    · obtain ⟨n, hn, h⟩ := u7_bind_ok.1 h
      cases h
      refine ⟨x, c, hx, hc, .inl ⟨?_, ?_⟩⟩
      · cases e with
        | none => exact he
        | some t => simp_all
      · unfold Gen.iso19111.coordinate_metadata.CoordinateMetadata.create_without_epoch at hn
        split at hn
        · cases hn
        · next k => cases hn; exact ⟨by simpa using k, rfl⟩
  · rintro ⟨x, c, hx, hc, h⟩
    refine ⟨x, hx, (c, q), hc, ?_⟩
    rcases h with ⟨he, k, rfl⟩ | ⟨t, db, he, hd, hm⟩
    · refine ⟨none, he, u7_bind_ok.2 ⟨_, ?_, rfl⟩⟩
      unfold Gen.iso19111.coordinate_metadata.CoordinateMetadata.create_without_epoch
      simp only [k]
      rfl
    · refine ⟨some t, he, ?_⟩
      simp only [hd]
      exact u7_bind_ok.2 ⟨m, hm, rfl⟩

/-- The object of a PROJJSON text is the one that the strict reader builds with this database, of the same kind; an axis alone is refused with the
text of an unknown type, and any other refusal is the one of the reader. -/
theorem u7_import_json_object (t : String) (db : Db) :
    (∀ u, Gen.iso19111.json.import_json_object t db = .ok u ↔ ∃ j,
      (sub).part2.iso19111_json_read_create_object_from_json t (some db) = .ok j ∧ Gen.iso19111.json.user_object j = .ok u) ∧
    ∀ e, Gen.iso19111.json.import_json_object t db = .error e ↔
      (sub).part2.iso19111_json_read_create_object_from_json t (some db) = .error e ∨
      (∃ a, (sub).part2.iso19111_json_read_create_object_from_json t (some db) = .ok (.Axis a)) ∧
        e = .Invalid "Unsupported value of \"type\"" := by
  unfold Gen.iso19111.json.import_json_object Gen.iso19111.json.import_json_object.once
  cases (sub).part2.iso19111_json_read_create_object_from_json t (some db) with
  | error e => simp [bind, Except.bind]
  | ok j =>
    cases j <;> simp [bind, Except.bind, Gen.iso19111.json.user_object, Except.mapError, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw, Gen.iso19111.json.invalid, eq_comm]

end ProjModel.U7JsonCrs
