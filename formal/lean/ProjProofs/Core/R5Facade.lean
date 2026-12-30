import ProjProofs.LemmasC
import ProjModel.Gen.api.transformer
import ProjModel.Gen.info.s04
import ProjModel.Gen.crs.s08
import ProjModel.Gen.proj.s05

/-! # What the public objects tell: names, versions, refusals -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ProjModel.R5Facade

open LotC

variable {α : Type} [Num α]

/-- The way the points of a list are computed never changes the answer for one point, neither one way nor the other: only the setting itself is different in what is built. -/
theorem r5_backend (b : Gen.api.transformer.TransformerBuilder α) (k : Gen.api.backend.Backend) (t : Gen.api.transformer.Transformer α)
    (h : b.build (α := α) = .ok t) : ∃ t', (b.backend' (α := α) k).build (α := α) = .ok t' ∧ t'.backend = k ∧
      ∀ p, t'.forward (α := α) p = t.forward (α := α) p ∧ t'.inverse (α := α) p = t.inverse (α := α) p := by
  unfold Gen.api.transformer.TransformerBuilder.build at h ⊢
  obtain ⟨route, hr, h⟩ := bind_eq_ok h
  refine ⟨{ t with backend := k }, ?_, rfl, fun p => ⟨rfl, rfl⟩⟩
  cases h
  have e : Gen.api.transformer.TransformerBuilder.select (α := α) (b.backend' (α := α) k) = Gen.api.transformer.TransformerBuilder.select (α := α) b := rfl
  dsimp only at hr ⊢
  rw [e]
  have e2 : (b.backend' (α := α) k).only_best = b.only_best := rfl
  have e3 : (b.backend' (α := α) k).source = b.source := rfl
  rw [e2, e3, hr]
  rfl

/-- The rule for the operations of low quality and the way of computing can be given in any order, the last word wins, and neither touches the two CRS, the area or the axes. -/
theorem r5_allow_ballpark (b : Gen.api.transformer.TransformerBuilder α) (x y : Gen.api.transformer.Ballpark) (k : Gen.api.backend.Backend) :
    (b.allow_ballpark (α := α) x).backend' (α := α) k = (b.backend' (α := α) k).allow_ballpark (α := α) x ∧
      (b.allow_ballpark (α := α) y).allow_ballpark (α := α) x = b.allow_ballpark (α := α) x ∧ b.allow_ballpark (α := α) b.ballpark = b ∧
      ((b.allow_ballpark (α := α) x).backend' (α := α) k).source = b.source ∧ ((b.allow_ballpark (α := α) x).backend' (α := α) k).target = b.target ∧
      ((b.allow_ballpark (α := α) x).backend' (α := α) k).area = b.area ∧ ((b.allow_ballpark (α := α) x).backend' (α := α) k).order = b.order :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The axes of a CRS are exchanged for a map exactly when it has a horizontal part whose first axis is not the one a map puts first; a CRS without one keeps its own. -/
theorem r5_swap (c : Gen.api.crs.Crs α) : Gen.api.transformer.Swap.of (α := α) c = .Swapped ↔
    ∃ part, Gen.proj_iso.horizontal_part (α := α) c.object = some part ∧ Gen.proj_iso.is_horizontal (α := α) part = true ∧
      Gen.iso19111.normalize.must_axis_order_be_switched (α := α) part = true := by
  unfold Gen.api.transformer.Swap.of Gen.proj_iso.swaps_for_visualization
  cases Gen.proj_iso.horizontal_part (α := α) c.object with
  | none => simp
  | some part =>
    cases h : Gen.proj_iso.is_horizontal (α := α) part <;> cases k : Gen.iso19111.normalize.must_axis_order_be_switched (α := α) part <;> simp [Option.filter, h, k]

/-- The last operation used always has a name: the one of the candidate that served, whose PROJ text it keeps, or the one of the only operation of the pair, and then it is the
pair itself. -/
theorem r5_last_used_name (p q : Gen.proj.Proj α) (h : p.last_used_operation (α := α) = some q) :
    ∃ pair, p.body = .Iso pair ∧
      ((∃ item, pair.current_item (α := α) = some item ∧ q.name (α := α) = some item.name ∧ item.definition = some q.definition) ∨
        (pair.is_alternatives (α := α) = false ∧ q = p ∧ q.name (α := α) = some (pair.chosen.name (α := α)))) := by
  unfold Gen.proj.Proj.last_used_operation at h
  cases hb : p.body with
  | Native o => rw [hb] at h; cases h
  | Single => rw [hb] at h; cases h
  | Iso pair =>
    refine ⟨pair, rfl, ?_⟩
    rw [hb] at h
    dsimp only at h
    cases hc : pair.current_item (α := α) with
    | some item =>
      left
      rw [hc] at h
      dsimp only at h
      cases hd : item.definition with
      | none => rw [hd] at h; cases h
      | some d =>
        cases ho : item.operation with
        | none => rw [hd, ho] at h; cases h
        | some o =>
          cases o with
          | none => rw [hd, ho] at h; cases h
          | some op =>
            rw [hd, ho] at h
            cases h
            exact ⟨item, rfl, rfl, hd⟩
    | none =>
      right
      rw [hc] at h
      dsimp only at h
      cases ha : pair.is_alternatives (α := α) with
      | true => rw [ha] at h; cases h
      | false =>
        rw [ha] at h
        cases h
        refine ⟨rfl, rfl, ?_⟩
        unfold Gen.proj.Proj.name
        rw [hb]
        dsimp only
        unfold Gen.proj_iso.IsoPipeline.is_alternatives at ha
        unfold Gen.proj_iso.IsoPipeline.operation_name
        cases hr : pair.route with
        | Alternatives a => rw [hr] at ha; cases ha
        | Single a => dsimp only

/-- The version and the date of a table of codes are those the database holds under its name: anything told was read there, and nothing is told when the database cannot be
opened. No file is ever named. -/
theorem r5_database_init_info (name origin : String) :
    let i := Gen.info.database_init_info (α := α) name origin
    i.name = name ∧ i.origin = origin ∧ i.filename = none ∧
      (i.version ≠ "" → ∃ db, Gen.iso19111.factory.DatabaseContext.create (α := α) = .ok db ∧
        Gen.iso19111.factory.DatabaseContext.metadata (α := α) db (origin ++ "." ++ "VERSION") = .ok (some i.version)) ∧
      (i.lastupdate ≠ "" → ∃ db, Gen.iso19111.factory.DatabaseContext.create (α := α) = .ok db ∧
        Gen.iso19111.factory.DatabaseContext.metadata (α := α) db (origin ++ "." ++ "DATE") = .ok (some i.lastupdate)) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩ <;>
  · unfold Gen.info.database_init_info
    dsimp only
    cases Gen.iso19111.factory.DatabaseContext.create (α := α) with
    | error e => exact fun h => absurd rfl h
    | ok db =>
      intro h
      refine ⟨db, rfl, ?_⟩
      revert h
      simp only [Except.toOption, Option.bind_some]
      split
      · rename_i x hx
        cases x with
        | none => exact fun h => absurd rfl h
        | some v => exact fun _ => hx
      · exact fun h => absurd rfl h

/-- A failure of the database while two EPSG codes are joined is always told as something that is not built: a grid exactly when the reason speaks of a grid step, a CRS
otherwise. So the only refusals of `epsg_pipeline` are these two and a text that is not an authority and a code. -/
theorem r5_epsg_pipeline (error : Gen.projdb.DbFail) (source target : String) (e : Gen.engine.CreateError)
    (h : Gen.crs.epsg_pipeline (α := α) source target = .error e) :
    (Gen.crs.pipeline_error (α := α) error = .Unsupported "grid" ∨ Gen.crs.pipeline_error (α := α) error = .Unsupported "crs") ∧
      (e = .Unsupported "authority string" ∨ e = .Unsupported "grid" ∨ e = .Unsupported "crs") := by
  have two : ∀ error, Gen.crs.pipeline_error (α := α) error = .Unsupported "grid" ∨ Gen.crs.pipeline_error (α := α) error = .Unsupported "crs" := by
    intro error
    unfold Gen.crs.pipeline_error
    cases error <;> dsimp only <;> split
    · exact .inl rfl
    · exact .inr rfl
    · exact .inl rfl
    · exact .inr rfl
  refine ⟨two _, ?_⟩
  unfold Gen.crs.epsg_pipeline at h
  cases hs : Gen.crs.authority_code (α := α) (Rs.trim source) with
  | none => rw [hs] at h; cases h; exact .inl rfl
  | some a =>
    cases ht : Gen.crs.authority_code (α := α) (Rs.trim target) with
    | none => rw [hs, ht] at h; cases h; exact .inl rfl
    | some b =>
      rw [hs, ht] at h
      revert h
      simp only [Rs.okOr, except_bind_ok]
      intro h
      right
      cases hw : (Gen.projdb.with_db (α := α) (fun connection => Gen.crs.pipeline_of (α := α) connection a b) : Except Gen.projdb.DbFail (String × Bool)) with
      | ok r => rw [hw] at h; cases h
      | error x => rw [hw] at h; cases h; exact two x

/-- An EPSG code that is not there is refused by a message with its number: two codes never have the same one, and the message goes to the caller word for word. -/
theorem r5_missing_code (a b : Int) :
    (Gen.crs.db_fail (α := α) (.Sql (Gen.crs.missing (α := α) a)) = Gen.crs.db_fail (α := α) (.Sql (Gen.crs.missing (α := α) b)) ↔ a = b) ∧
      ∀ text, Gen.crs.db_fail (α := α) (.Sql (Gen.crs.unsupported (α := α) text)) = .ProjError text ∧ Gen.crs.db_fail (α := α) (.Open text) = .ProjError text := by
  refine ⟨⟨fun h => ?_, fun h => by rw [h]⟩, fun text => ⟨rfl, rfl⟩⟩
  unfold Gen.crs.db_fail Gen.crs.missing at h
  injection h with h
  have h' := congrArg String.toList h
  simp only [Gen.outside.SqlError.to_string, Gen.outside.IoError.to_string, Gen.outside.IoError.new, String.toList_append, List.append_cancel_left_eq,
    List.append_cancel_right_eq, String.toList_inj] at h'
  exact Int.repr_inj.1 h'

end ProjModel.R5Facade
