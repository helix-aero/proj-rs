import ProjProofs.LemmasC
import ProjModel.Gen.proj.proj_export.s22
import ProjModel.Gen.proj.proj_export.s19
import ProjModel.Gen.proj.s18
import ProjModel.Gen.iso19111.coordinate_metadata.s02

/-! # `Proj` seen from the outside: written texts, transformed points; bound CRS read from JSON -/

set_option linter.unusedSectionVars false

namespace ProjModel.N8Entry

open ProjModel Gen.iso19111 Gen.proj

variable {α : Type} [Num α]

theorem mapError_err {β ε ε' : Type} (f : ε → ε') (x : Except ε β) (e : ε') (h : Except.mapError f x = .error e) : ∃ y, e = f y := by
  cases x with
  | error y => cases h; exact ⟨y, rfl⟩
  | ok _ => cases h

/-- `as_wkt` has one error only, `ExportToWkt`; it is always the answer when there is nothing to write. -/
theorem n8_as_wkt (p : Proj α) (v : Option WktVersion) (o : Option WktOptions) :
    (∀ e, proj_export.as_wkt p v o = .error e → e = .ExportToWkt) ∧
      (proj_export.exportable_of p = none → proj_export.as_wkt p v o = .error .ExportToWkt) := by
  unfold proj_export.as_wkt
  cases hx : proj_export.exportable_of p with
  | none => exact ⟨fun e h => by cases h; rfl, fun _ => rfl⟩
  | some x =>
    refine ⟨fun e h => ?_, fun h => by cases h⟩
    obtain ⟨x, db⟩ := x
    have key : ∀ q : Except model.FactoryError String, Except.mapError (fun _ => ProjError.ExportToWkt) q = .error e → e = .ExportToWkt :=
      fun q h => (mapError_err _ q e h).elim fun _ h => h
    have key2 : ∀ q : Except model.FactoryError (String × wkt.WktFormatter α), (match q with
        | .ok (_, _) => Except.mapError (fun _ => ProjError.ExportToWkt) (Except.map (fun (x : String × wkt.WktFormatter α) => x.1) q)
        | .error _ => Except.mapError (fun _ => ProjError.ExportToWkt) (Except.map (fun (x : String × wkt.WktFormatter α) => x.1) q)) = .error e → e = .ExportToWkt := by
      intro q h
      rcases q with _ | ⟨_, _⟩ <;> exact key _ h
    revert h
    generalize o.getD default = o
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := o
    dsimp only [Rs.okOr, LotC.except_bind_ok]
    clear hx p
    cases x <;> rcases o1 with _ | _ <;> rcases o3 with _ | (_ | _ | _) <;> rcases o4 with _ | _ <;> rcases o5 with _ | _ <;> rcases o6 with _ | _ <;>
      exact key2 _

/-- `to_projjson` has one error only, `ExportToJson`; it is always the answer when there is nothing to write. -/
theorem n8_to_projjson (p : Proj α) (m : Option Bool) (w : Option Int) (s : Option String) :
    (∀ e, proj_export.to_projjson p m w s = .error e → e = .ExportToJson) ∧
      (proj_export.exportable_of p = none → proj_export.to_projjson p m w s = .error .ExportToJson) := by
  unfold proj_export.to_projjson
  cases hx : proj_export.exportable_of p with
  | none => exact ⟨fun e h => by cases h; rfl, fun _ => rfl⟩
  | some x =>
    obtain ⟨x, db⟩ := x
    refine ⟨fun e h => ?_, fun h => by cases h⟩
    have key : ∀ q : Except model.FactoryError String, Except.mapError (fun _ => ProjError.ExportToJson) q = .error e → e = .ExportToJson :=
      fun q h => (mapError_err _ q e h).elim fun _ h => h
    cases w <;> cases s <;> exact key _ h

/-- What a definition can write: nothing from a native pipeline without `+type=crs`. -/
theorem n8_exportable_native (p : Proj α) (o : Gen.engine.Operation α) (h : p.body = .Native o)
    (hd : proj_export.has_crs_token (α := α) p.definition = false) : proj_export.exportable_of p = none := by
  unfold proj_export.exportable_of
  cases (factory.DatabaseContext.create (α := α)).toOption with
  | none => rfl
  | some db =>
    dsimp only [Option.bind_eq_bind, Option.bind_some]
    rw [h]
    dsimp only
    rw [ite_eq_right (by rw [hd]; decide)]

/-- For a native pipeline or a definition that cannot transform, the logged transformation gives the point of `trans_coord`, or its error;
the lines already in the log stay in front. -/
theorem n8_trans_coord_logged (p : Proj α) (c : Gen.engine.Coord α) (d : Direction) (log : Array alternatives.LogLine)
    (h : ∀ q, p.body ≠ .Iso q) :
    (∀ e, p.trans_coord_logged c d log = .error e ↔ ∃ x, p.trans_coord c d = .error x ∧ e = raw.PairError.Step x) ∧
      (∀ y l, p.trans_coord_logged c d log = .ok (y, l) ↔ p.trans_coord c d = .ok y ∧ l = log) := by
  unfold Proj.trans_coord_logged
  cases hb : p.body with
  | Iso q => exact absurd hb (h q)
  | Single =>
    dsimp only
    cases p.trans_coord c d with
    | error x => exact ⟨fun e => ⟨fun g => (by cases g; exact ⟨x, rfl, rfl⟩), by rintro ⟨y, a, rfl⟩; cases a; rfl⟩, fun y l => ⟨fun g => (by cases g), fun g => (by cases g.1)⟩⟩
    | ok x => exact ⟨fun e => ⟨fun g => (by cases g), by rintro ⟨y, a, rfl⟩; cases a⟩, fun y l => ⟨fun g => (by cases g; exact ⟨rfl, rfl⟩), by rintro ⟨a, rfl⟩; cases a; rfl⟩⟩
  | Native o =>
    dsimp only
    cases p.trans_coord c d with
    | error x =>
      cases hq : o.failure_message c d <;>
        exact ⟨fun e => ⟨fun g => (by cases g; exact ⟨x, rfl, rfl⟩), by rintro ⟨y, a, rfl⟩; cases a; rfl⟩, fun y l => ⟨fun g => (by cases g), fun g => (by cases g.1)⟩⟩
    | ok x => exact ⟨fun e => ⟨fun g => (by cases g), by rintro ⟨y, a, rfl⟩; cases a⟩, fun y l => ⟨fun g => (by cases g; exact ⟨rfl, rfl⟩), by rintro ⟨a, rfl⟩; cases a; rfl⟩⟩

/-- Every place says that there is no inverse. -/
def AllFailed (n : ℕ) (r : Array (Option Gen.engine.TransformError)) : Prop := r.size = n ∧ ∀ k (hk : k < r.size), r[k] = some .NoInverse

/-- A definition of one CRS alone transforms nothing: every point of a batch is marked `NoInverse`, and none moves. -/
theorem n8_trans_batch_single (p : Proj α) (c : Array (Gen.engine.Coord α)) (d : Direction) (f : Array (Option Gen.engine.TransformError))
    (h : p.body = .Single) : (p.trans_batch c d f).1 = c ∧ (p.trans_batch c d f).2.size = f.size ∧
      ∀ k (hk : k < (p.trans_batch c d f).2.size), (p.trans_batch c d f).2[k] = some .NoInverse := by
  let P (r : Array (Gen.engine.Coord α) × Array (Option Gen.engine.TransformError)) : Prop :=
    r.1 = c ∧ r.2.size = f.size ∧ ∀ k (hk : k < r.2.size), r.2[k] = some .NoInverse
  change P _
  unfold Proj.trans_batch
  rw [h]
  dsimp only
  have loop : AllFailed f.size
      (Id.run (forIn (Rs.rangeI 0 (Int.ofNat f.size)) f fun k r => pure (ForInStep.yield (Rs.setIdx r k (some Gen.engine.TransformError.NoInverse))))) := by
    refine LotC.range_inv 0 (Int.ofNat f.size) (Int.natCast_nonneg _) _ _ (fun (i : ℤ) (r : Array (Option Gen.engine.TransformError)) => r.size = f.size ∧
      ∀ k (hk : k < r.size), (k : ℤ) < i → r[k] = some .NoInverse) (AllFailed f.size) ⟨rfl, fun k _ a => by omega⟩ ?_ ?_
    · rintro r ⟨a, b⟩
      exact ⟨a, fun k hk => b k hk (by show (k : ℤ) < (f.size : ℤ); omega)⟩
    · rintro i r i0 i1 ⟨a, b⟩
      refine Or.inr ⟨_, rfl, by simpa using a, fun k hk q => ?_⟩
      change (r.setIfInBounds i.toNat _)[k]'(by simpa using hk) = _
      rw [Array.getElem_setIfInBounds (by simpa using hk)]
      split
      · rfl
      · next g => exact b k (by simpa using hk) (by omega)
  exact ⟨rfl, loop⟩

/-- The geodetic part of a CRS: its own for a geographic, geocentric or projected CRS; none for the other simple ones, a bound CRS included. -/
theorem n8_extract_geodetic (c : model.Crs α) (g : model.GeodeticCRS α) (hc : ∀ x, c ≠ .Compound x) :
    coordinate_metadata.extract_geodetic c = some g ↔
      (∃ x, c = .Geographic x ∧ g = .Geographic x) ∨ c = .Geodetic g ∨ ∃ p, c = .Projected p ∧ p.base_crs = g := by
  unfold coordinate_metadata.extract_geodetic coordinate_metadata.extract_geodetic.once
  cases c with
  | Compound x => exact absurd rfl (hc x)
  | _ => simp [eq_comm]

end ProjModel.N8Entry
