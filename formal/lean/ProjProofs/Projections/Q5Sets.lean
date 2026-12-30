import ProjProofs.LemmasC
import ProjModel.Gen.projections.gridshift.public'.s11
import ProjModel.Gen.projections.gridshift.geotiff.gdal.s01
import ProjModel.Gen.projections.models.grid_tiff.s00
import ProjModel.Gen.projections.gridshift.geotiff.samples.s01

/-! # The three public sets of grids: opened, opened again, and the grid at a point; the value that means no data -/

namespace ProjModel.Gen.projections.gridshift.Q5Sets

open ProjModel ProjModel.Gen.projections.gridshift ProjModel.Gen.projections.gridshift.public'

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false

variable {α : Type} [Num α]

theorem q5_bind {ε β γ : Type} {x : Except ε β} {k : β → Except ε γ} {c : γ} (h : (x >>= k) = .ok c) :
    ∃ b, x = .ok b ∧ k b = .ok c := by
  cases x with
  | error e => cases h
  | ok b => exact ⟨b, rfl, h⟩

theorem q5_opened (kind : Kind) (request : String) (o : Opened α) (h : Opened.open' kind request = .ok o) :
    o.request = request ∧ o.name = (if request = "null" then "null" else opened_name (α := α) request) ∧
      o.format = format_of (α := α) kind request ∧ Opened.reopen o kind = .ok o := by
  have key : o.request = request ∧ o.name = (if request = "null" then "null" else opened_name (α := α) request) ∧
      o.format = format_of (α := α) kind request := by
    unfold Opened.open' at h
    obtain ⟨g, _, h⟩ := q5_bind h
    cases h
    exact ⟨rfl, rfl, rfl⟩
  refine ⟨key.1, key.2.1, key.2.2, ?_⟩
  unfold Opened.reopen
  dsimp only
  rw [key.1, h]
  rfl

/-- What the list of the grids of a file is. -/
def q5_list (o : Opened α) (grids : Array (public'.Grid α)) : Prop :=
  (∀ g ∈ grids, g.set = o) ∧ (o.grids.null = true → grids.size = 1 ∧ ∀ g ∈ grids, g.node = none) ∧
    (o.grids.null = false → grids.map (fun g => g.node) = o.grids.roots.map some)

/-- **The list of the grids of a file** holds the grids that are in no other, in their order, each of this very file; the empty file `null` has
one, without node. The same for the three kinds of shift. -/
theorem q5_grids (o : Opened α) : q5_list o (GenericShiftGridSet.grids ⟨o⟩) ∧ q5_list o (HorizontalShiftGridSet.grids ⟨o⟩) ∧
    q5_list o (VerticalShiftGridSet.grids ⟨o⟩) := by
  have key : q5_list o (Opened.grids' o) := by
    unfold Opened.grids'
    cases h : o.grids.null with
    | true =>
      rw [if_pos rfl]
      exact ⟨by simp [Id.run, pure], fun _ => by simp [Id.run, pure], fun k => by rw [h] at k; cases k⟩
    | false =>
      rw [if_neg (by simp)]
      exact ⟨by simp [Id.run, pure], fun k => (by rw [h] at k; cases k), fun _ => by simp [Id.run, pure, Function.comp_def]⟩
  exact ⟨key, key, key⟩

/-- **A set of grids opened for a generic shift** has the path of the file for name (`null` for the request `null`) and the format of this
file; opened again on the same disk, it is the very same set. -/
theorem q5_generic_set (request : String) (s : GenericShiftGridSet α) (h : GenericShiftGridSet.open' request = .ok s) :
    GenericShiftGridSet.name s = (if request = "null" then "null" else opened_name (α := α) request) ∧
      GenericShiftGridSet.format s = format_of (α := α) .Generic request ∧ GenericShiftGridSet.reopen s = .ok s := by
  unfold GenericShiftGridSet.open' at h
  obtain ⟨o, ho, h⟩ := q5_bind h
  cases h
  obtain ⟨-, h1, h2, h3⟩ := q5_opened _ _ _ ho
  refine ⟨h1, h2, ?_⟩
  unfold GenericShiftGridSet.reopen
  simp only [h3]
  rfl

/-- **A set of grids opened for a horizontal shift** has the path of the file for name (`null` for the request `null`) and the format of this
file; opened again on the same disk, it is the very same set. -/
theorem q5_horizontal_set (request : String) (s : HorizontalShiftGridSet α) (h : HorizontalShiftGridSet.open' request = .ok s) :
    HorizontalShiftGridSet.name s = (if request = "null" then "null" else opened_name (α := α) request) ∧
      HorizontalShiftGridSet.format s = format_of (α := α) .Horizontal request ∧ HorizontalShiftGridSet.reopen s = .ok s := by
  unfold HorizontalShiftGridSet.open' at h
  obtain ⟨o, ho, h⟩ := q5_bind h
  cases h
  obtain ⟨-, h1, h2, h3⟩ := q5_opened _ _ _ ho
  refine ⟨h1, h2, ?_⟩
  unfold HorizontalShiftGridSet.reopen
  simp only [h3]
  rfl

/-- **A set of grids opened for a vertical shift** has the path of the file for name (`null` for the request `null`) and the format of this
file; opened again on the same disk, it is the very same set. -/
theorem q5_vertical_set (request : String) (s : VerticalShiftGridSet α) (h : VerticalShiftGridSet.open' request = .ok s) :
    VerticalShiftGridSet.name s = (if request = "null" then "null" else opened_name (α := α) request) ∧
      VerticalShiftGridSet.format s = format_of (α := α) .Vertical request ∧ VerticalShiftGridSet.reopen s = .ok s := by
  unfold VerticalShiftGridSet.open' at h
  obtain ⟨o, ho, h⟩ := q5_bind h
  cases h
  obtain ⟨-, h1, h2, h3⟩ := q5_opened _ _ _ ho
  refine ⟨h1, h2, ?_⟩
  unfold VerticalShiftGridSet.reopen
  simp only [h3]
  rfl

/-- **The number of the grid at a point** is the one of the node which the search of the file finds; none for a point in no grid. -/
theorem q5_grid_id_at (s : GenericShiftGridSet α) (lon lat : α) (id : Int) :
    (GenericShiftGridSet.grid_id_at s lon lat = none ↔ GridSet.locate s.opened.grids lon lat .Horizontal = none) ∧
      (GenericShiftGridSet.grid_id_at s lon lat = some (some id) ↔ GridSet.locate s.opened.grids lon lat .Horizontal = some (.Grid id)) := by
  unfold GenericShiftGridSet.grid_id_at GenericShiftGridSet.grid_at Opened.grid_at
  cases h : GridSet.locate s.opened.grids lon lat .Horizontal with
  | none => constructor <;> constructor <;> intro h <;> first | rfl | cases h
  | some hit => cases hit <;> simp

/-- **The text of no data of a grid** is read by the two readers of GeoTIFF as a number, and one that is none is as if there was no text. -/
theorem q5_nodata (entries : Array models.grid_tiff.Entry) (bytes : Array Int) (text : String) :
    (geotiff.gdal.parse_nodata (α := α) text = none ↔
      (Rs.parseF (α := α) (Rs.trimMatches text (Rs.pFn fun ch => (decide (ch = '\x00')) || (Rs.isWs ch)))).toOption = none) ∧
    (models.grid_tiff.gdal_nodata (α := α) entries bytes = none ↔ ∀ t, models.grid_tiff.ascii (α := α) entries bytes 42113 = some t →
      (Rs.parseF (α := α) (Rs.trim t)).toOption = none) := by
  constructor
  · unfold geotiff.gdal.parse_nodata
    dsimp only
    cases (Rs.parseF (α := α) (Rs.trimMatches text (Rs.pFn fun ch => (decide (ch = '\x00')) || (Rs.isWs ch)))).toOption <;> simp
  · unfold models.grid_tiff.gdal_nodata
    cases models.grid_tiff.ascii (α := α) entries bytes 42113 with
    | none => simp
    | some t => cases h : (Rs.parseF (α := α) (Rs.trim t)).toOption <;> simp [h]

end ProjModel.Gen.projections.gridshift.Q5Sets
