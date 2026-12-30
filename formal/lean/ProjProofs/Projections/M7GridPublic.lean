import ProjProofs.LemmasA
import ProjModel.Gen.projections.gridshift.public'.s07
import ProjModel.Gen.projections.models.defmodel_grids.s12

/-! # The public view of a grid file: what a caller reads from a grid, a null grid, an unknown number -/

namespace ProjModel.Gen.projections.gridshift.public'

open ProjModel.LotA

variable {α : Type} [Num α]

/-- The public extent keeps the seven numbers of the private one. -/
theorem m7_from_extent (e : Extent α) :
    let r := ExtentAndRes.from_Extent e
    r.is_geographic = e.geographic ∧ r.west = e.west ∧ r.south = e.south ∧ r.east = e.east ∧
      r.north = e.north ∧ r.res_x = e.res_x ∧ r.res_y = e.res_y :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Equality of two extents over the reals is equality of all their fields. -/
theorem m7_extent_beq_iff (a b : ExtentAndRes ℝ) : ExtentAndRes.beq a b = true ↔ a = b := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := b
  simp only [ExtentAndRes.beq, num_eq, Bool.and_eq_true, decide_eq_true_eq, ExtentAndRes.mk.injEq]
  tauto

/-- The null grid is the only one without a node. -/
theorem m7_null_iff (g : Grid α) : Grid.is_null_grid g = true ↔ g.node = none := by
  unfold Grid.is_null_grid
  cases g.node <;> simp

/-- A null grid: the whole earth in 3 columns and 3 rows, no sample, no text, no sub-grid, no missing value. -/
theorem m7_null_grid (g : Grid α) (h : Grid.is_null_grid g = true) :
    Grid.width g = 3 ∧ Grid.height g = 3 ∧ Grid.samples_per_pixel g = 0 ∧
    Grid.extent g = NULL_EXTENT (α := α) ∧ (∀ k, Grid.description g k = "" ∧ Grid.unit g k = "") ∧
    (∀ k, Grid.metadata_item g k = none) ∧ Grid.sub_grids g = #[] ∧ ∀ v m, Grid.is_nodata g v m = false := by
  have h : g.node = none := (m7_null_iff g).mp h
  have h' : Grid.node' g = none := by unfold Grid.node'; rw [h]; rfl
  refine ⟨?_, ?_, ?_, ?_, fun k => ⟨?_, ?_⟩, fun k => ?_, ?_, fun v m => ?_⟩
  · unfold Grid.width; rw [h']; rfl
  · unfold Grid.height; rw [h']; rfl
  · unfold Grid.samples_per_pixel; rw [h']; rfl
  · unfold Grid.extent; rw [h']; rfl
  · unfold Grid.description; rw [h']; rfl
  · unfold Grid.unit; rw [h']; rfl
  · unfold Grid.metadata_item Grid.metadata_item_for_sample; rw [h']; rfl
  · unfold Grid.sub_grids; rw [h']; first | done | rfl
  · unfold Grid.is_nodata; rw [h']; first | done | rfl

/-- The null grid shifts nothing: zero at every node asked for, inside its 3 by 3 nodes or not. -/
theorem m7_null_shift (g : Grid α) (h : Grid.is_null_grid g = true) (x y k : Int) :
    Grid.value_at g x y k = some (0.0 : α) ∧ Grid.horizontal_shift g x y = some ((0.0 : α), (0.0 : α)) := by
  have h : g.node = none := (m7_null_iff g).mp h
  have h' : Grid.node' g = none := by unfold Grid.node'; rw [h]; rfl
  constructor
  · unfold Grid.value_at; rw [h']
  · unfold Grid.horizontal_shift Grid.horizontal_value_at; rw [h']

/-- The nodes of the null grid cover its extent exactly: 2 steps of longitude, 2 of latitude. -/
theorem m7_null_extent_steps :
    let e := NULL_EXTENT (α := ℝ)
    e.west + (3 - 1) * e.res_x = e.east ∧ e.south + (3 - 1) * e.res_y = e.north := by
  unfold NULL_EXTENT
  change -Real.pi + (3 - 1) * Real.pi = Real.pi ∧
    -(Rs.fracPi2 : ℝ) + (3 - 1) * Rs.fracPi2 = Rs.fracPi2
  constructor <;> ring

/-- Outside an `i32`, a column or a row has no value in a real grid. -/
theorem m7_value_index (g : Grid α) (n : Node α) (hn : Grid.node' g = some n) (x y k : Int)
    (h : ¬ (-(2 ^ 31) ≤ x ∧ x ≤ 2 ^ 31 - 1) ∨ ¬ (-(2 ^ 31) ≤ y ∧ y ≤ 2 ^ 31 - 1)) :
    Grid.value_at g x y k = none ∧ Grid.horizontal_shift g x y = none := by
  constructor
  · unfold Grid.value_at
    rw [hn]
    by_cases hx : -(2 ^ 31) ≤ x ∧ x ≤ 2 ^ 31 - 1
    · rcases h with h | h
      · exact absurd hx h
      · simp only [hx, h]; rfl
    · simp only [hx]; rfl
  · unfold Grid.horizontal_shift Grid.horizontal_value_at
    rw [hn]
    by_cases hx : -(2 ^ 31) ≤ x ∧ x ≤ 2 ^ 31 - 1
    · rcases h with h | h
      · exact absurd hx h
      · simp only [hx, h]; rfl
    · simp only [hx]; rfl

/-- The sub-grids of a grid are its children, in order and in the same file. -/
theorem m7_sub_grids (g : Grid α) (n : Node α) (h : Grid.node' g = some n) :
    (Grid.sub_grids g).size = n.children.size ∧ (Grid.sub_grids g).map (·.node) = n.children.map some ∧
    ∀ s ∈ Grid.sub_grids g, s.set = g.set := by
  have e : Grid.sub_grids g = n.children.map fun i => { set := g.set, node := some i } := by
    unfold Grid.sub_grids; rw [h]; rfl
  rw [e]
  refine ⟨by simp, by simp [Function.comp_def], ?_⟩
  intro s hs
  obtain ⟨i, _, rfl⟩ := Array.mem_map.mp hs
  rfl

/-- A null file has one grid, the null one; any other has one grid for each root. -/
theorem m7_grids (o : Opened α) :
    (o.grids.null = true → (Opened.grids' o).size = 1 ∧ ∀ g ∈ Opened.grids' o, Grid.is_null_grid g = true) ∧
    (o.grids.null = false → (Opened.grids' o).map (·.node) = o.grids.roots.map some ∧
      ∀ g ∈ Opened.grids' o, Grid.is_null_grid g = false) := by
  unfold Opened.grids'
  constructor <;> intro h <;> rw [h]
  · exact ⟨rfl, by intro g hg; simp [Id.run, pure] at hg; subst hg; rfl⟩
  · constructor
    · simp [Id.run, pure, Function.comp_def]
    · intro g hg
      obtain ⟨i, _, rfl⟩ := Array.mem_map.mp hg
      rfl

/-- A null file answers everywhere, with the null grid, for every kind of shift. -/
theorem m7_grid_at_null (o : Opened α) (h : o.grids.null = true) (lon lat : α) :
    HorizontalShiftGridSet.grid_at ⟨o⟩ lon lat = some ⟨o, none⟩ ∧
    VerticalShiftGridSet.grid_at ⟨o⟩ lon lat = some ⟨o, none⟩ ∧
    GenericShiftGridSet.grid_at ⟨o⟩ lon lat = some ⟨o, none⟩ := by
  have e : ∀ m, Opened.grid_at o lon lat m = some ⟨o, none⟩ := by
    intro m
    unfold Opened.grid_at GridSet.locate
    rw [h]; rfl
  exact ⟨e _, e _, e _⟩

/-- The number of the grid at a point, given back to `grid_by_id`, is the grid at that point. -/
theorem m7_id_round (s : GenericShiftGridSet α) (lon lat : α) (i : Option Int)
    (h : GenericShiftGridSet.grid_id_at s lon lat = some i) :
    GenericShiftGridSet.grid_at s lon lat = some (GenericShiftGridSet.grid_by_id s i) := by
  unfold GenericShiftGridSet.grid_id_at at h
  unfold GenericShiftGridSet.grid_at Opened.grid_at at h ⊢
  cases hl : GridSet.locate s.opened.grids lon lat .Horizontal with
  | none => rw [hl] at h; cases h
  | some hit =>
    rw [hl] at h
    cases hit <;> (injection h with h; subst h; rfl)

/-- A number that is not the one of a node gives a grid that is read as the null grid, but does not say so. -/
theorem m7_by_unknown_id (s : GenericShiftGridSet α) (i : Int)
    (h : GenericShiftGridSet.grid_count s ≤ i) :
    Grid.width (GenericShiftGridSet.grid_by_id s (some i)) = 3 ∧
    Grid.value_at (GenericShiftGridSet.grid_by_id s (some i)) 0 0 0 = some (0.0 : α) ∧
    Grid.is_null_grid (GenericShiftGridSet.grid_by_id s (some i)) = false := by
  have h' : Grid.node' (GenericShiftGridSet.grid_by_id s (some i)) = none := by
    unfold Grid.node' GenericShiftGridSet.grid_by_id Rs.getO
    unfold GenericShiftGridSet.grid_count at h
    change s.opened.grids.nodes[i.toNat]? = none
    have : (s.opened.grids.nodes.size : Int) ≤ i := h
    exact Array.getElem?_eq_none (by omega)
  refine ⟨?_, ?_, rfl⟩
  · unfold Grid.width; rw [h']; rfl
  · unfold Grid.value_at; rw [h']

/-- The two errors of a grid file name it, and never read the same. -/
theorem m7_grid_error_text (n f : String) :
    GridError.fmt (α := α) (.NotFound n) f = .ok (f ++ ("grid not found: " ++ n)) ∧
    GridError.fmt (α := α) (.Invalid n) f = .ok (f ++ ("invalid grid: " ++ n)) := ⟨rfl, rfl⟩

end ProjModel.Gen.projections.gridshift.public'

/-! ## The grids of a deformation model, read through the same reader -/

namespace ProjModel.Gen.projections.models.defmodel_grids

open ProjModel.LotA ProjModel.Gen.projections.gridshift

variable {α : Type} [Num α]

/-- The size, the corner and the step of a node are those of its grid. -/
theorem m7_node_reads (n : ShiftGridNode α) :
    let g := ShiftGridNode.grid n
    ShiftGridNode.width n = public'.Grid.width g ∧ ShiftGridNode.height n = public'.Grid.height g ∧
    ShiftGridNode.min_x n = (public'.Grid.extent g).west ∧ ShiftGridNode.min_y n = (public'.Grid.extent g).south ∧
    ShiftGridNode.res_x n = (public'.Grid.extent g).res_x ∧ ShiftGridNode.res_y n = (public'.Grid.extent g).res_y ∧
    ∀ x y k, ShiftGridNode.value n x y k = public'.Grid.value_at g x y k := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun x y k => ?_⟩
  unfold ShiftGridNode.value
  cases public'.Grid.value_at (ShiftGridNode.grid n) x y k <;> rfl

/-- The null grid gives a deformation model no value to use: no horizontal offset and no vertical one. -/
theorem m7_null_node (n : ShiftGridNode α) (h : n.id' = none) (x y : Int) :
    ShiftGridNode.width n = 3 ∧ ShiftGridNode.height n = 3 ∧
    ShiftGridNode.easting_northing_offset n x y = none ∧ ShiftGridNode.long_lat_offset n x y = none ∧
    ShiftGridNode.z_offset n x y = none := by
  have g : public'.Grid.is_null_grid (ShiftGridNode.grid n) = true := by
    unfold ShiftGridNode.grid public'.GenericShiftGridSet.grid_by_id public'.Grid.is_null_grid
    simp [h]
  obtain ⟨w, hh, s, -, d, -, -, -⟩ := public'.m7_null_grid _ g
  have p : band_pair (ShiftGridNode.grid n) = none := by
    unfold band_pair
    simp [s, Id.run, pure]
  have z : band_z (ShiftGridNode.grid n) = none := by
    unfold band_z
    simp [s, (d 0).1, Id.run, pure]
  refine ⟨w, hh, ?_, ?_, ?_⟩
  · unfold ShiftGridNode.easting_northing_offset; rw [p]; rfl
  · unfold ShiftGridNode.long_lat_offset; rw [p]; rfl
  · unfold ShiftGridNode.z_offset; rw [z]; rfl

/-- The offsets in longitude and latitude are the two same samples as in easting and northing, from degrees to
radians. -/
theorem m7_long_lat_offset (n : ShiftGridNode α) (x y : Int) :
    ShiftGridNode.long_lat_offset n x y = (ShiftGridNode.easting_northing_offset n x y).map fun p =>
      (p.1 * defmodel.DEG_TO_RAD, p.2 * defmodel.DEG_TO_RAD) := by
  unfold ShiftGridNode.long_lat_offset ShiftGridNode.easting_northing_offset
  cases band_pair (ShiftGridNode.grid n) with
  | none => rfl
  | some b =>
    obtain ⟨i, j⟩ := b
    simp only [bind, Option.bind]
    cases ShiftGridNode.value n x y i with
    | none => rfl
    | some e => cases ShiftGridNode.value n x y j <;> rfl

/-- The three offsets are there exactly when the horizontal pair and the vertical one are, and are the same. -/
theorem m7_three_offsets (n : ShiftGridNode α) (x y : Int) (e m z : α) :
    (ShiftGridNode.easting_northing_z_offset n x y = some (e, m, z) ↔
      ShiftGridNode.easting_northing_offset n x y = some (e, m) ∧ ShiftGridNode.z_offset n x y = some z) ∧
    (ShiftGridNode.long_lat_z_offset n x y = some (e, m, z) ↔
      ShiftGridNode.long_lat_offset n x y = some (e, m) ∧ ShiftGridNode.z_offset n x y = some z) := by
  unfold ShiftGridNode.easting_northing_z_offset ShiftGridNode.long_lat_z_offset
  constructor
  · cases ShiftGridNode.easting_northing_offset n x y with
    | none => simp [bind, Option.bind]
    | some p => cases ShiftGridNode.z_offset n x y <;> simp [bind, Option.bind, Prod.ext_iff, and_assoc]
  · cases ShiftGridNode.long_lat_offset n x y with
    | none => simp [bind, Option.bind]
    | some p => cases ShiftGridNode.z_offset n x y <;> simp [bind, Option.bind, Prod.ext_iff, and_assoc]

/-- An opened file has one empty place for each of its grids, and nothing read yet. -/
theorem m7_open (name : String) (f : ShiftGridFile α) (h : ShiftGridProvider.open' ⟨⟩ name = some f) :
    public'.GenericShiftGridSet.open' name = .ok f.set ∧ f.null = none ∧ ∀ c ∈ f.grids, c = none := by
  unfold ShiftGridProvider.open' at h
  cases o : public'.GenericShiftGridSet.open' (α := α) name with
  | error e => simp [o, Except.toOption, bind, Option.bind] at h
  | ok s =>
    simp only [o, Except.toOption, bind, Option.bind, Option.some.injEq] at h
    subst h
    refine ⟨rfl, rfl, fun c hc => ?_⟩
    simp only [Array.mem_map] at hc
    obtain ⟨_, _, e⟩ := hc
    exact e.symm

/-- The grid found at a point, when nothing is kept yet, is the one the public reader finds there. -/
theorem m7_grid_at (s : public'.GenericShiftGridSet α) (cells : Array (Option (ShiftGridNode α)))
    (hc : ∀ i c, Rs.getO cells i = some c → c = none) (x y : α) (n : ShiftGridNode α)
    (h : ShiftGridFile.grid_at ⟨s, none, cells⟩ x y = some n) :
    public'.GenericShiftGridSet.grid_at s x y = some (ShiftGridNode.grid n) := by
  unfold ShiftGridFile.grid_at at h
  cases hi : public'.GenericShiftGridSet.grid_id_at s x y with
  | none => simp [hi, bind, Option.bind] at h
  | some i =>
    have k := public'.m7_id_round s x y i hi
    have : n = ⟨s, i⟩ := by
      cases i with
      | none => simp [hi, bind, Option.bind] at h; exact h.symm
      | some j =>
        cases hg : Rs.getO cells j with
        | none => simp [hi, hg, bind, Option.bind] at h
        | some c =>
          have := hc j c hg
          subst this
          simp [hi, hg, bind, Option.bind] at h
          exact h.symm
    subst this
    exact k

end ProjModel.Gen.projections.models.defmodel_grids
