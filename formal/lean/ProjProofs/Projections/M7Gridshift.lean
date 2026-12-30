import ProjProofs.LemmasA
import ProjProofs.Reals
import ProjModel.Gen.projections.gridshift.s06
import ProjModel.Gen.projections.gridshift.s07
import ProjModel.Gen.projections.gridshift.s10

/-! Grid shifts: which errors say "grid not found", what a null grid does, metadata, and the steps put off until
the grids are there. -/

namespace ProjModel.Gen.projections.gridshift
open ProjModel ProjModel.LotA

variable {α : Type} [Num α]

/-- Whatever goes wrong with a grid file, absent or unreadable, the error is the one the crate recognises as
"grid not found". -/
theorem m7_not_found_known (fail : Fail) :
    as_create (α := α) fail = grid_not_found (α := α) ∧
    is_grid_not_found (α := α) (as_create (α := α) fail) = true := by
  cases fail <;> refine ⟨rfl, ?_⟩ <;>
    simp [as_create, grid_not_found, is_grid_not_found, Gen.engine.CreateError.file, Gen.engine.CreateError.rejected]

/-- An error is taken for "grid not found" only when it is a refusal with exactly that text. -/
theorem m7_not_found_iff (e : Gen.engine.CreateError) :
    is_grid_not_found (α := α) e = true ↔
      ∃ code, e = Gen.engine.CreateError.Rejected code "could not find required grid(s)." := by
  cases e with
  | Rejected code text =>
    by_cases h : text = "could not find required grid(s)." <;> simp [is_grid_not_found, GRID_NOT_FOUND, h]
  | _ => simp [is_grid_not_found]

/-- The null grid answers everywhere, with no shift; a set with no grid in it answers nowhere. -/
theorem m7_null_everywhere (x y : α) (m : Eps) (kind : String) :
    (GridSet.null_grid (α := α)).locate x y m = some Hit.Null ∧
    (GridSet.null_grid (α := α)).locate_type kind x y = some Hit.Null ∧
    (GridSet.fresh (α := α)).locate x y m = none ∧
    (GridSet.fresh (α := α)).locate_type kind x y = none := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [GridSet.null_grid, GridSet.locate, Id.run, pure]
  · simp [GridSet.null_grid, GridSet.locate_type, Id.run, pure]
  · simp [GridSet.fresh, GridSet.locate, Id.run, pure]; rfl
  · simp [GridSet.fresh, GridSet.locate_type, Id.run, pure]; rfl

/-- A metadata item written on the grid itself is the one read; an item it lacks is read on the grid it inherits
from, and is empty when there is none. -/
theorem m7_meta_inherits (s : GridSet α) (id' sample : Int) (key : String) :
    s.meta_of id' sample key =
      if (Node.own_meta (Rs.idx s.nodes id') sample key).isEmpty = true then
        match (Rs.idx s.nodes id').inherit with
        | some source => Node.own_meta (Rs.idx s.nodes source) sample key
        | none => ""
      else Node.own_meta (Rs.idx s.nodes id') sample key := by
  unfold GridSet.meta_of
  by_cases h : (Node.own_meta (Rs.idx s.nodes id') sample key).isEmpty = true
  · cases hi : (Rs.idx s.nodes id').inherit <;> simp [h, Id.run, pure]
  · simp [h, Id.run, pure]

/-- The type of a grid is its own TYPE item when it has one, whatever it inherits from. -/
theorem m7_kind_own (s : GridSet α) (id' : Int) (h : (s.local_type id').isEmpty = false) :
    s.kind_of id' = s.local_type id' := by
  unfold GridSet.local_type at h ⊢
  unfold GridSet.kind_of
  rw [m7_meta_inherits, h]
  simp

/-- A value read in a grid counts as "no data" when it is the value the grid names for that, or not a number. -/
theorem m7_nodata_iff (n : Node α) (v : α) :
    n.nodata_value v = true ↔ (∃ d, n.nodata = some d ∧ Num.eq v d) ∨ Num.isNan v = true := by
  unfold Node.nodata_value
  cases n.nodata <;> simp

/-- A shift with dates is used at a date `t` when one of the two dates is 0 (not given), or when `t` is before the
epoch and the epoch before the final date. -/
theorem m7_in_window (tf te t : ℝ) :
    in_window tf te t = true ↔ tf = 0 ∨ te = 0 ∨ (t < te ∧ te < tf) := by
  unfold in_window
  have z : (0.0 : ℝ) = 0 := by norm_num
  simp [or_assoc, z]

/-- The keys the four grid operations take; any other name is not one of them. -/
theorem m7_extra_keys (name : String) :
    extra_keys (α := α) "hgridshift" = some #["grids", "t_epoch", "t_final"] ∧
    extra_keys (α := α) "vgridshift" = some #["grids", "multiplier", "t_epoch", "t_final"] ∧
    extra_keys (α := α) "gridshift" = some #["grids", "interpolation", "no_z_transform", "coord_type"] ∧
    extra_keys (α := α) "xyzgridshift" = some #["grids", "grid_ref", "multiplier"] ∧
    ((extra_keys (α := α) name).isSome = true ↔
      name = "hgridshift" ∨ name = "vgridshift" ∨ name = "gridshift" ∨ name = "xyzgridshift") := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  unfold extra_keys
  split <;> simp_all

/-- Horizontal and vertical shifts take and give angles, geocentric shifts take and give metres, and a generic
shift gives the kind it takes: projected for a grid in projected coordinates, angles otherwise. -/
theorem m7_kinds (h : Horizontal α) (v : Vertical α) (x : XyzShift α) (g : Generic α) :
    h.input_kind = Gen.engine.IoKind.Angular ∧ h.output_kind = Gen.engine.IoKind.Angular ∧
    v.input_kind = Gen.engine.IoKind.Angular ∧ v.output_kind = Gen.engine.IoKind.Angular ∧
    x.input_kind = Gen.engine.IoKind.Cartesian ∧ x.output_kind = Gen.engine.IoKind.Cartesian ∧
    g.output_kind = g.input_kind ∧
    (g.input_kind = Gen.engine.IoKind.Projected ↔ g.model.space = Domain.Projected) ∧
    (g.input_kind = Gen.engine.IoKind.Angular ↔ g.model.space = Domain.Geographic) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩ <;> unfold Generic.input_kind <;>
    cases g.model.space <;> simp

/-- An offset left out of a grid file is 0. -/
theorem m7_no_offset : parse_offset (α := α) "" = .ok 0.0 := by
  unfold parse_offset; rfl

/-- An offset that is not a number refuses the grid file, with a message that says so. -/
theorem m7_bad_offset (text : String) (h : text.isEmpty = false)
    (e : (Rs.parseF text : Except Unit α) = .error ()) :
    parse_offset (α := α) text = .error (Gen.engine.CreateError.file (α := α) "Invalid offset value") := by
  unfold parse_offset; simp [h, e]

/-- Without `+t_final` the final date is 0, which reads as "not given". -/
theorem m7_no_final (p : Gen.engine.Params) (h : p.text (α := α) "t_final" = none) :
    parse_t_final (α := α) p = .ok 0.0 := by
  unfold parse_t_final; simp [h]

/-- Without `+grids` the operation is refused with the message that names it. -/
theorem m7_grids_required (p : Gen.engine.Params) :
    (p.text (α := α) "grids" = none →
      required_grids (α := α) p = .error (Gen.engine.CreateError.missing (α := α) "+grids parameter missing.")) ∧
    ∀ g, p.text (α := α) "grids" = some g → required_grids (α := α) p = .ok g := by
  unfold required_grids
  constructor
  · intro h; rw [h]; rfl
  · intro g h; rw [h]; rfl

/-- A point whose coordinates are not all finite never reaches a grid, whether the angles were prepared or not. -/
theorem m7_not_finite (p : Gen.engine.Prepare) (w : Way) (c : Gen.engine.Coord α)
    (h : (Num.isFinite c.x && Num.isFinite c.y && Num.isFinite c.z) = false) :
    enter p w c = .error Gen.engine.TransformError.NonFinite := by
  unfold enter; simp only [h]; rfl

/-- When the pipeline prepared the angles already, a finite point goes to the grid as it is. -/
theorem m7_prepared (w : Way) (c : Gen.engine.Coord α)
    (h : (Num.isFinite c.x && Num.isFinite c.y && Num.isFinite c.z) = true) :
    enter Gen.engine.Prepare.Skip w c = .ok c := by
  unfold enter; simp [h]

/-- A longitude and latitude in the usual range go to the grid unchanged; a latitude past the pole by more than
1e-12 radian, or a longitude past 10 radians, is refused. -/
theorem m7_geographic_in (c : Gen.engine.Coord ℝ) :
    (|c.y| ≤ Real.pi / 2 → |c.x| ≤ Real.pi → geographic_in c = .ok c) ∧
    (Real.pi / 2 + 1e-12 < |c.y| → geographic_in c = .error Gen.engine.TransformError.InvalidCoord) := by
  have e : Real.pi / 2 + (1000000000000 : ℝ)⁻¹ = Real.pi / 2 + 1e-12 := by norm_num
  have p : (0 : ℝ) < 1e-12 := by norm_num
  constructor
  · intro hy hx
    have h1 : |c.y| ≤ Real.pi / 2 + 1e-12 := by linarith
    unfold geographic_in
    simp [not_lt.mpr hx]
    norm_num at h1 ⊢
    linarith
  · intro hy
    have h1 : ¬ |c.y| ≤ Real.pi / 2 + (1000000000000 : ℝ)⁻¹ := by rw [e]; exact not_le.mpr hy
    unfold geographic_in
    simp
    norm_num
    intro h2
    exact absurd (by rw [← one_div]; exact h2) h1

/-- The file signature of a CTable2 grid: its first nine bytes read "CTABLE V2". -/
theorem m7_ctable2 (bytes : Array Int) :
    is_ctable2 (α := α) bytes = true ↔ ∃ rest, bytes.toList = [67, 84, 65, 66, 76, 69, 32, 86, 50] ++ rest := by
  unfold is_ctable2
  rw [List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨r, h⟩; exact ⟨r, h.symm⟩
  · rintro ⟨r, h⟩; exact ⟨r, h.symm⟩

/-- A geocentric grid that names no component reads x, y and z in its first three bands. -/
theorem m7_bands_default (n : Node α) (h : n.meta' = #[]) : translation_bands n = (0, 1, 2) := by
  have own (s : Int) (k : String) : n.own_meta s k = "" := by simp [Node.own_meta, Rs.mapGet, h]
  have keep (l : Array Int) (b : Int × Int × Int) :
      (forIn (m := Id) l b fun _ s => ForInStep.yield s) = b := by
    rw [← Array.forIn_toList]
    induction l.toList with
    | nil => rfl
    | cons _ _ ih => rw [List.forIn_cons]; exact ih
  unfold translation_bands
  simp only [own]
  simp [Id.run, pure]
  exact keep _ _

/-- The grids given when a step is made are the ones it uses: nothing is read again. -/
theorem m7_sets_kept (grids : String) (op : String → Except Fail (GridSet α)) (sets : Array (GridSet α)) :
    (GridSets.new grids op sets).current' = .ok sets := by
  unfold GridSets.current' GridSets.new
  simp [Except.toOption]

/-- A computation on grids already in memory runs once, on those grids, and its answer or its error is the
answer. -/
theorem m7_one_pass {T : Type} [Inhabited T] (grids : String) (op : String → Except Fail (GridSet α))
    (sets : Array (GridSet α)) (body : Array (GridSet α) → Except Gen.engine.TransformError T) :
    with_reloads (GridSets.new grids op sets) body = body sets := by
  unfold with_reloads
  have r : Rs.rangeI 0 (MAX_RELOADS (α := α) : Int) = Rs.rangeI 0 8 := rfl
  rw [r, show Rs.rangeI 0 8 = #[0, 1, 2, 3, 4, 5, 6, 7] from by
    simp [Rs.rangeI, Array.range_succ, show Array.range 0 = #[] from rfl]]
  simp only [← Array.forIn_toList, List.forIn_cons, m7_sets_kept, tiles.with_tiles_watch]
  cases hb : body sets <;> simp [hb]

/-- A step put off until its grids are there says of itself what its stand-in says. -/
theorem m7_deferred_stands_in (d : Deferred α) :
    d.input_kind = d.placeholder.input_kind ∧ d.output_kind = d.placeholder.output_kind ∧
    d.computes_height = d.placeholder.computes_height ∧
    d.needs_pipeline_stack = d.placeholder.needs_pipeline_stack ∧
    d.distance_ellipsoid = d.placeholder.distance_ellipsoid := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Once its grids are loaded, a step put off is the loaded step, both ways. -/
theorem m7_deferred_loaded (d : Deferred α) (s : Gen.engine.Step α) (h : d.loaded = some s)
    (c : Gen.engine.Coord α) :
    d.resolve = .ok s ∧ d.only_probed = false ∧ d.forward c = s.forward c ∧ d.inverse c = s.inverse c := by
  have r : d.resolve = .ok s := by unfold Deferred.resolve; simp [h]
  have p : d.only_probed = false := by simp [Deferred.only_probed, h]
  refine ⟨r, p, ?_, ?_⟩
  · unfold Deferred.forward; simp [r, p]
  · unfold Deferred.inverse; simp [r, p]

/-- A step put off at creation whose download failed once does not ask again: it answers "network unavailable". -/
theorem m7_deferred_failed (d : Deferred α) (hl : d.loaded = none) (ho : d.once = true) (hf : d.failed = true) :
    d.resolve = .error Gen.engine.TransformError.NetworkUnavailable := by
  unfold Deferred.resolve; simp [hl, ho, hf]

/-- The distances of a grid step are measured on the ellipsoid it was given. -/
theorem m7_distance_ellipsoid (h : Horizontal α) (v : Vertical α) (x : XyzShift α) (g : Generic α) :
    h.distance_ellipsoid = (h.a, h.es) ∧ v.distance_ellipsoid = (v.a, v.es) ∧
    x.distance_ellipsoid = (x.a, x.es) ∧ g.distance_ellipsoid = (g.a, g.es) := ⟨rfl, rfl, rfl, rfl⟩

/-- Outside its dates a horizontal or vertical grid shift leaves the point as it is, without looking at a grid. -/
theorem m7_outside_dates (h : Horizontal α) (v : Vertical α) (c : Gen.engine.Coord α) (g : String)
    (op : String → Except Fail (GridSet α)) (sets : Array (GridSet α)) :
    (in_window h.t_final h.t_epoch c.t = false → h.forward c = .ok c) ∧
    (in_window v.t_final v.t_epoch c.t = false → v.sets = GridSets.new g op sets →
      v.forward c = .ok c ∧ v.inverse c = .ok c) := by
  constructor
  · intro e; unfold Horizontal.forward; simp [e]
  · intro e hs
    unfold Vertical.forward Vertical.inverse Vertical.transform
    rw [hs, m7_one_pass, m7_one_pass]
    unfold Vertical.shift
    simp [e]

/-- A vertical shift, with its grids in memory, adds the same value going and takes it off coming back: a point
the way out sends up is brought back to its height, whatever the grid says there. -/
theorem m7_vertical_back (v : Vertical ℝ) (c d : Gen.engine.Coord ℝ) (g : String)
    (op : String → Except Fail (GridSet ℝ)) (sets : Array (GridSet ℝ)) (hs : v.sets = GridSets.new g op sets)
    (hp : v.prepare = Gen.engine.Prepare.Skip) (h : v.forward c = .ok d) : v.inverse d = .ok c := by
  have fin (e : Gen.engine.Coord ℝ) : (Num.isFinite e.x && Num.isFinite e.y && Num.isFinite e.z) = true := by simp
  unfold Vertical.forward Vertical.transform at h
  unfold Vertical.inverse Vertical.transform
  rw [hs, m7_one_pass] at h ⊢
  unfold Vertical.shift at h ⊢
  by_cases w : in_window v.t_final v.t_epoch c.t = true
  · simp only [w, hp, m7_prepared _ _ (fin c)] at h
    by_cases se : sets.isEmpty = true
    · simp [se] at h
      subst h
      simp only [w, hp, m7_prepared _ _ (fin c)]
      simp [se]
    · cases hf : find_vertical sets c.x c.y with
      | none => simp [se, hf] at h
      | some l =>
        cases l with
        | Null =>
          simp [se, hf] at h
          subst h
          simp only [w, hp, m7_prepared _ _ (fin c)]
          simp [se, hf]
        | At set id' =>
          cases hv : v_sample (Rs.idx set.nodes id') c.x c.y with
          | error e => simp [se, hf, hv] at h
          | ok q =>
            simp [se, hf, hv] at h
            subst h
            simp only [w, hp, m7_prepared _ _ (fin _)]
            simp [se, hf, hv]
  · simp [w] at h
    subst h
    simp [w]

/-- With the null grid a geocentric shift moves nothing: the point comes out as it went in. -/
theorem m7_xyz_null (x : XyzShift ℝ) (c : Gen.engine.Coord ℝ) (factor : ℝ) :
    direct_xyz x #[GridSet.null_grid] c factor = .ok c := by
  have f (a b : ℝ) : find_horizontal #[GridSet.null_grid (α := ℝ)] a b = some Located.Null := by
    unfold find_horizontal
    simp [(m7_null_everywhere a b Eps.Horizontal "").1, Id.run, pure]
    rfl
  have z : (0.0 : ℝ) = 0 := by norm_num
  unfold direct_xyz grid_delta
  simp [f, z]

/-- A geocentric shift going and coming back uses opposite signs, and exactly one of the two ways iterates: the
one whose input is not in the grid's frame. -/
theorem m7_xyz_ways (x : XyzShift α) (c : Gen.engine.Coord α) :
    x.forward c = x.transform c 1.0
      (if x.grid_ref_is_input then XyzIteration.Direct else XyzIteration.Iterative) ∧
    x.inverse c = x.transform c (-1.0)
      (if x.grid_ref_is_input then XyzIteration.Iterative else XyzIteration.Direct) := by
  unfold XyzShift.forward XyzShift.inverse XyzShift.iteration
  cases x.grid_ref_is_input <;> exact ⟨rfl, rfl⟩

/-- A node where either of the two offsets has no data gives no corner, so no shift is made up there. -/
theorem m7_corner_nodata (n : Node α) (s : HorizSpec α) (x y : Int) (lat lon : α) (hs : n.horizontal = some s)
    (h1 : n.value s.lat x y = some lat) (h2 : n.value s.lon x y = some lon)
    (h : n.nodata_value lat = true ∨ n.nodata_value lon = true) : h_corner n x y = none := by
  unfold h_corner
  simp [hs, h1, h2, h]

end ProjModel.Gen.projections.gridshift
