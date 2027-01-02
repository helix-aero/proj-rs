import ProjProofs.LemmasC
import ProjModel.Gen.projections.gridshift.s06
import ProjModel.Gen.projections.gridshift.s07
import ProjModel.Gen.projections.gridshift.public'.s06
import ProjModel.Gen.projections.gridshift.geotiff.georef.s00
import ProjModel.Gen.projections.gridshift.geotiff.samples.s01
import ProjModel.Gen.projections.models.grid.s02
import ProjModel.Gen.projections.models.deformation.s00
import ProjModel.Gen.projections.models.defmodel.s00
import ProjModel.Gen.engine.datum_ops.s03

/-! # Grids seen from outside: the grid at a point, its texts, missing files, offsets of a step -/

namespace ProjModel.Gen.projections.gridshift.Q5Values

open ProjModel ProjModel.Gen.projections.gridshift

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

variable {α : Type} [Num α]

/-- **The grid at a point**: there is none exactly when the point is in no grid of the file; the one given belongs to the file asked, and it has
no node exactly for the empty grid `null`. -/
theorem q5_grid_at (self : public'.Opened α) (lon lat : α) (eps : Eps) :
    (public'.Opened.grid_at self lon lat eps = none ↔ GridSet.locate self.grids lon lat eps = none) ∧
      ∀ g, public'.Opened.grid_at self lon lat eps = some g → g.set = self ∧
        (g.node = none ↔ GridSet.locate self.grids lon lat eps = some .Null) ∧
        ∀ id, g.node = some id ↔ GridSet.locate self.grids lon lat eps = some (.Grid id) := by
  unfold public'.Opened.grid_at
  cases h : GridSet.locate self.grids lon lat eps with
  | none => exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun g h => by cases h⟩
  | some hit =>
    cases hit with
    | Null => exact ⟨⟨fun h => by (cases h), fun h => by cases h⟩, fun g h => by cases h; simp⟩
    | Grid i => exact ⟨⟨fun h => by (cases h), fun h => by cases h⟩, fun g h => by cases h; simp⟩

/-- **The description and the unit of a band** are its items `DESCRIPTION` and `UNITTYPE`, empty when the file has none; a number of band that
does not fit in 32 bits reads the items of the whole grid. -/
theorem q5_band_texts (g : public'.Grid α) (sample : Int) (h0 : 0 ≤ sample) :
    (sample ≤ 2 ^ 31 - 1 → public'.Grid.description g sample = (public'.Grid.metadata_item_for_sample g "DESCRIPTION" sample).getD "" ∧
      public'.Grid.unit g sample = (public'.Grid.metadata_item_for_sample g "UNITTYPE" sample).getD "") ∧
    (2 ^ 31 - 1 < sample → public'.Grid.description g sample = (public'.Grid.metadata_item g "DESCRIPTION").getD "" ∧
      public'.Grid.unit g sample = (public'.Grid.metadata_item g "UNITTYPE").getD "") := by
  unfold public'.Grid.metadata_item public'.Grid.description public'.Grid.unit public'.Grid.metadata_item_for_sample Node.own_meta
  constructor
  · intro c
    rw [if_pos ⟨by omega, c⟩]
    cases public'.Grid.node' g with
    | none => exact ⟨rfl, rfl⟩
    | some n => constructor <;> simp [Except.toOption]
  · intro c
    rw [if_neg (by omega)]
    cases public'.Grid.node' g with
    | none => exact ⟨rfl, rfl⟩
    | some n => constructor <;> simp [Except.toOption]

/-- **A list of grids misses a file that the network could give** exactly when one of its names, with or without `@`, is a bare file name (not
empty, no `/`, `\\` or `:`), is not on the disk, and the network may fetch it. A grid is opened under the path found, or under the name asked. -/
theorem q5_missing (grids name path : String) :
    (missing_downloadable (α := α) grids = true ↔ ∃ raw ∈ Rs.split grids (Rs.pChar ','), ∃ n, n = (Rs.stripPrefix raw (Rs.pChar '@')).getD raw ∧
      n ≠ "" ∧ Rs.contains n (Rs.pAny #['/', '\\', ':']) = false ∧ gridpath.resolve (α := α) n = none ∧ network.decide_download (α := α) n ≠ none) ∧
    (opened_name (α := α) name = path ↔ gridpath.resolve (α := α) name = some path ∨ (gridpath.resolve (α := α) name = none ∧ path = name)) := by
  constructor
  · unfold missing_downloadable
    simp only [Array.any_eq_true', Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none, Option.isSome_iff_ne_none]
    refine exists_congr fun raw => and_congr_right fun _ => ?_
    constructor
    · rintro ⟨⟨⟨a, b⟩, c⟩, d⟩
      exact ⟨_, rfl, by simpa using a, b, c, d⟩
    · rintro ⟨n, rfl, a, b, c, d⟩
      exact ⟨⟨⟨by simpa using a, b⟩, c⟩, d⟩
  · unfold opened_name
    cases gridpath.resolve (α := α) name with
    | none => simp [eq_comm]
    | some p => simp

theorem q5_bind {ε β γ : Type} {x : Except ε β} {k : β → Except ε γ} {c : γ} (h : (x >>= k) = .ok c) :
    ∃ b, x = .ok b ∧ k b = .ok c := by
  cases x with
  | error e => cases h
  | ok b => exact ⟨b, rfl, h⟩

/-- **The offsets of a shift of projected points are added after the grids and removed before them**: the inverse of a point given by the
forward step reads the grids at the very point that the grids gave, over the reals. -/
theorem q5_offsets (self : Generic ℝ) (coord out : engine.Coord ℝ) (h : Generic.forward self coord = .ok out) :
    ∃ mid : engine.Coord ℝ, with_reloads (α := ℝ) self.sets (fun sets => Generic.apply self sets coord Way.Forward) = .ok mid ∧
      out = { mid with x := mid.x + self.model.offset_x, y := mid.y + self.model.offset_y } ∧
      Generic.inverse self out = with_reloads (α := ℝ) self.sets (fun sets => Generic.apply self sets mid Way.Inverse) := by
  unfold Generic.forward at h
  obtain ⟨mid, h1, h⟩ := q5_bind h
  cases h
  refine ⟨mid, h1, rfl, ?_⟩
  unfold Generic.inverse
  dsimp only
  have hx : mid.x + self.model.offset_x - self.model.offset_x = mid.x := add_sub_cancel_right _ _
  have hy : mid.y + self.model.offset_y - self.model.offset_y = mid.y := add_sub_cancel_right _ _
  rw [hx, hy]

/-- **The sizes of a grid as numbers**: made from whole numbers of 32 bits, they keep their order and are never confused, in the grids of the
shifts and in the three readers of models. Over the reals. -/
theorem q5_sizes (a b : Int) :
    (geotiff.georef.f64_u32 (α := ℝ) a < geotiff.georef.f64_u32 b ↔ a < b) ∧ (models.grid.dim (α := ℝ) a < models.grid.dim b ↔ a < b) ∧
      (models.deformation.dim (α := ℝ) a < models.deformation.dim b ↔ a < b) ∧
      (models.deformation.dim_i (α := ℝ) a < models.deformation.dim_i b ↔ a < b) ∧
      (models.defmodel.dim (α := ℝ) a < models.defmodel.dim b ↔ a < b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact Int.cast_lt

/-- **The edge of a grid is wider than the grid by a hundred-thousandth of the two steps**, and never narrower, for cells of positive size. A
value rounded to 32 bits is the product itself over the reals, where nothing is rounded. -/
theorem q5_epsilon (e : Extent ℝ) (hx : 0 < e.res_x) (hy : 0 < e.res_y) (raw factor : ℝ) :
    0 < Extent.epsilon e ∧ Extent.epsilon e = (e.res_x + e.res_y) / 100000 ∧ round_factor raw factor = raw * factor := by
  unfold Extent.epsilon REL
  simp only [LotC.num_add, LotC.num_mul]
  exact ⟨by positivity, by norm_num; ring, rfl⟩

/-- **A grid file is known by its extension, then by its first bytes**: a file named `.gtx` is always read as GTX, and a TIFF of little-endian
order is known by its first four bytes, `II`, 42, 0. What is opened comes from one of the three readers. -/
theorem q5_open_named (name : String) (bytes : Array Int) :
    (models.grid.is_le_tiff (α := α) bytes = true ↔ ∃ rest, bytes.toList = [73, 73, 42, 0] ++ rest) ∧
      (models.grid.name_ends (α := α) name ".gtx" = true → models.grid.open_named (α := α) name bytes = models.grid.open_gtx bytes) ∧
      ∀ g, models.grid.open_named (α := α) name bytes = some g →
        models.grid.open_gtx bytes = some g ∨ models.grid.open_ctable2 bytes = some g ∨ models.grid_tiff.open_tiff bytes = some g := by
  refine ⟨?_, fun h => by unfold models.grid.open_named; rw [if_pos h], fun g h => ?_⟩
  · obtain ⟨l⟩ := bytes
    unfold models.grid.is_le_tiff
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩ <;> simp [Rs.idx, Rs.getO]
    omega
  · unfold models.grid.open_named at h
    split at h
    · exact .inl h
    split at h
    · exact .inr (.inl h)
    split at h
    · exact .inr (.inr h)
    · cases h

/-- **A datum shift is prepared once for all points exactly when nothing in it depends on time**: a shift in space with the seven rates at
zero; the frame, the shift, the rates, the epoch and the law are those given. Over the reals. -/
theorem q5_epoch_shift (frame : engine.Frame ℝ) (t r : Array ℝ) (epoch : ℝ) (law : engine.datum_ops.Law ℝ) :
    let s := engine.datum_ops.EpochShift.new frame t r epoch law
    (s.frame = frame ∧ s.t_epoch = epoch ∧ s.law = law ∧ (s.tx, s.ty, s.tz) = (Rs.idx t 0, Rs.idx t 1, Rs.idx t 2) ∧
      (s.dtx, s.dty, s.dtz) = (Rs.idx r 0, Rs.idx r 1, Rs.idx r 2)) ∧
    (s.fixed ≠ none ↔ Rs.idx r 0 = 0 ∧ Rs.idx r 1 = 0 ∧ Rs.idx r 2 = 0 ∧
      ∃ angles convention ppm rx ry rz px py pz, law = .Spatial angles convention ppm 0 rx ry rz 0 0 0 px py pz) := by
  dsimp only
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  unfold engine.datum_ops.EpochShift.new
  cases law with
  | Planar a b c d =>
    constructor
    · intro h; exact absurd rfl h
    · rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, h⟩; cases h
  | Spatial angles convention ppm dppm rx ry rz drx dry drz px py pz =>
    simp only [Id.run, bind, pure]
    unfold engine.datum_ops.helmert_batch.Fixed.new
    simp [Id.run, bind, pure]
    norm_num

end ProjModel.Gen.projections.gridshift.Q5Values
