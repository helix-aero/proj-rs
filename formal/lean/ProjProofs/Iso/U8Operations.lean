import ProjProofs.Iso.N1Filter
import ProjModel.Gen.api.transformer
import ProjModel.Gen.crs.s18

/-! # The operations of a transformer, and the choice between two `EPSG` codes -/

set_option linter.unusedSectionVars false

namespace ProjModel.U8Operations

open ProjModel LotC Gen.iso19111.factory Gen.iso19111.model

variable {α : Type} [Num α]

private theorem u8_map_ok {T ε δ : Type} (x : Except ε T) (g : ε → δ) (v : T) : Except.mapError g x = .ok v ↔ x = .ok v := by
  cases x <;> simp [Except.mapError]

/-- What a transformer tells of the operations between its two CRSs, whatever the database answers. They are those the factory found for the pair, all
of them, in its order, each with its own name, accuracy and mark of an approximate step. And when the caller forbade the approximate ones, no
operation told has such a step. -/
theorem u8_operations (self : Gen.api.transformer.Transformer α) (infos : Array (Gen.api.transformer.OperationInfo α))
    (h : self.operations = .ok infos) :
    (∃ request found, (CoordinateOperationFactory.create (α := α)).create_operations self.source.object self.target.object request = .ok found ∧
      (request.ballpark = .Forbid ↔ self.ballpark = .Forbidden) ∧ infos.size = found.size ∧
      ∀ (i : ℕ) (o : CoordinateOperation α), found[i]? = some o → ∃ info, infos[i]? = some info ∧ info.name = some o.name ∧
        info.accuracy = o.accuracy ∧ info.ballpark = o.has_ballpark_transformation) ∧
    (self.ballpark = .Forbidden → ∀ info ∈ infos, info.ballpark = false) := by
  unfold Gen.api.transformer.Transformer.operations at h
  obtain ⟨db, _, h⟩ := bind_eq_ok h
  obtain ⟨area, _, h⟩ := bind_eq_ok h
  obtain ⟨found, h1, h⟩ := bind_eq_ok h
  have h1 := (u8_map_ok _ _ _).1 h1
  have h := Except.ok.inj h
  subst h
  constructor
  · refine ⟨_, found, h1, ?_, by simp, fun i o ho => ⟨_, by rw [Array.getElem?_map, ho]; rfl, rfl, rfl, rfl⟩⟩
    dsimp only
    cases self.ballpark <;> simp
  · intro b info hi
    obtain ⟨o, ho, rfl⟩ := Array.mem_map.1 hi
    refine (N1Filter.n1_create_operations _ _ _ _ found h1 o ho).2 ?_
    dsimp only
    rw [b]

/-- The choice between two codes, every answer and every refusal. It answers exactly when both texts, without the blanks around them, are codes of `EPSG`
and the selection between these two codes answers, with the same answer. It says `authority string` exactly when one of the texts is no code, and `crs`
for every refusal of the selection. -/
theorem u8_epsg_selection (source target : String) :
    (∀ s, Gen.crs.epsg_selection (α := α) source target = .ok s ↔ ∃ a b, Gen.crs.authority_code (α := α) (Rs.trim source) = some a ∧
      Gen.crs.authority_code (α := α) (Rs.trim target) = some b ∧ Gen.iso19111.select.select_alternatives ("EPSG:" ++ toString a) ("EPSG:" ++ toString b)
        .Warn (Gen.iso19111.select.CandidateFilter.NONE (α := α)) = .ok s) ∧
    (Gen.crs.epsg_selection (α := α) source target = .error (.Unsupported "authority string") ↔
      Gen.crs.authority_code (α := α) (Rs.trim source) = none ∨ Gen.crs.authority_code (α := α) (Rs.trim target) = none) ∧
    (∀ e, Gen.crs.epsg_selection (α := α) source target = .error e → e = .Unsupported "authority string" ∨ e = .Unsupported "crs") := by
  unfold Gen.crs.epsg_selection
  generalize (@Gen.iso19111.select.select_alternatives α _) = select
  generalize Gen.iso19111.select.CandidateFilter.NONE (α := α) = every
  dsimp only
  cases Gen.crs.authority_code (α := α) (Rs.trim source) with
  | none => exact ⟨fun s => ⟨fun h => (by cases h), by rintro ⟨_, _, h, _⟩; cases h⟩, ⟨fun _ => Or.inl rfl, fun _ => rfl⟩, fun e h => (by cases h; exact Or.inl rfl)⟩
  | some a =>
    cases Gen.crs.authority_code (α := α) (Rs.trim target) with
    | none => exact ⟨fun s => ⟨fun h => (by cases h), by rintro ⟨_, _, _, h, _⟩; cases h⟩, ⟨fun _ => Or.inr rfl, fun _ => rfl⟩, fun e h => (by cases h; exact Or.inl rfl)⟩
    | some b =>
      simp only [Option.map_some, Rs.okOr, except_bind_ok]
      cases k : select ("EPSG:" ++ toString a) ("EPSG:" ++ toString b) .Warn every with
      | ok r =>
        dsimp only [Except.mapError]
        refine ⟨fun s => ⟨fun h => ⟨a, b, rfl, rfl, k.trans (by cases h; rfl)⟩, ?_⟩, iff_of_false (fun h => (by cases h)) (by rintro (h | h) <;> cases h), fun e h => (by cases h)⟩
        rintro ⟨_, _, h1, h2, h⟩
        cases h1; cases h2
        have h := k.symm.trans h
        cases h; rfl
      | error e =>
        dsimp only [Except.mapError]
        refine ⟨fun s => ⟨fun h => (by cases h), ?_⟩, iff_of_false (fun h => ?_) (by rintro (h | h) <;> cases h), fun e h => (by cases h; exact Or.inr rfl)⟩
        · rintro ⟨_, _, h1, h2, h⟩
          cases h1; cases h2
          cases k.symm.trans h
        · exact absurd (Gen.engine.CreateError.Unsupported.inj (Except.error.inj h)) (by decide)

end ProjModel.U8Operations
