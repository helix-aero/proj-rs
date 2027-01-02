import ProjModel.Gen.projections.gridshift.public'.s06
import ProjModel.Gen.projections.gridshift.tiles.s04
import ProjModel.Gen.projections.ob_tran.s03
import ProjModel.Gen.projections.s2.s02
import ProjModel.Gen.projections.topocentric.s02

/-! # The grids shown to the outside, the lazy images, the kinds of three steps -/

namespace ProjModel.S5Grids

open ProjModel Gen.projections

variable {α : Type} [Num α]

/-- The grid of number `id` of a set has a node exactly when `id` is below the number of grids, and it is the one at that place; the null grid has none.
A grid without a node has no sample, any other one those of its node, and no grid ever says that it changed. -/
theorem s5_grid_node (s : gridshift.public'.GenericShiftGridSet α) (id : Int) (h : 0 ≤ id) :
    ((s.grid_by_id (some id)).node'.isSome ↔ id < s.grid_count)
      ∧ (∀ n, (s.grid_by_id (some id)).node' = some n ↔ s.opened.grids.nodes[id.toNat]? = some n)
      ∧ (s.grid_by_id none).node'.isNone ∧ (s.grid_by_id none).samples_per_pixel = 0
      ∧ (s.grid_count ≤ id → (s.grid_by_id (some id)).samples_per_pixel = 0)
      ∧ (∀ n, s.opened.grids.nodes[id.toNat]? = some n → (s.grid_by_id (some id)).samples_per_pixel = n.spp)
      ∧ ∀ g : gridshift.public'.Grid α, g.has_changed = false := by
  have e : (s.grid_by_id (some id)).node' = s.opened.grids.nodes[id.toNat]? := rfl
  refine ⟨?_, fun n => by rw [e], rfl, rfl, fun k => ?_, fun n k => ?_, fun _ => rfl⟩
  · rw [e, Option.isSome_iff_ne_none, ne_eq, Array.getElem?_eq_none_iff]
    show _ ↔ id < (s.opened.grids.nodes.size : Int)
    omega
  · have : s.opened.grids.nodes.size ≤ id.toNat := by
      have : (s.opened.grids.nodes.size : Int) ≤ id := k
      omega
    unfold gridshift.public'.Grid.samples_per_pixel
    rw [e, Array.getElem?_eq_none this]; rfl
  · unfold gridshift.public'.Grid.samples_per_pixel
    rw [e, k]; rfl

/-- The file behind the lock is the one of the image, and the image has changed exactly when that file is a remote one marked as changed. -/
theorem s5_lazy_ifd (l : gridshift.tiles.LazyIfd α) :
    l.lock = l.file ∧ (l.has_changed = true ↔ ∃ f, l.file = .Remote f ∧ f.changed = true) := by
  refine ⟨rfl, ?_⟩
  show Gen.grid_file.GridFile.has_changed l.file = true ↔ _
  cases l.file <;> simp [Gen.grid_file.GridFile.has_changed, Gen.network_chunks.RemoteFile.has_changed]

/-- The step built on an oblique projection or on S2 turns angles into metres with the axis and the squared eccentricity of the ellipsoid of its frame,
the one built on a topocentric system with a unit sphere; the first takes angles, the last takes and gives geocentric metres. -/
theorem s5_steps (o : ob_tran.ObTran α) (s : s2.S2 α) (t : topocentric.Topo α) :
    o.distance_ellipsoid = (o.frame.earth.a, o.frame.earth.es) ∧ o.toStep.distance_ellipsoid = o.distance_ellipsoid
      ∧ s.distance_ellipsoid = (s.frame.earth.a, s.frame.earth.es) ∧ s.toStep.distance_ellipsoid = s.distance_ellipsoid
      ∧ t.distance_ellipsoid = (1.0, 0.0) ∧ t.toStep.distance_ellipsoid = t.distance_ellipsoid
      ∧ o.input_kind = .Angular ∧ o.toStep.input_kind = .Angular
      ∧ t.input_kind = .Cartesian ∧ t.output_kind = .Cartesian ∧ t.toStep.input_kind = .Cartesian ∧ t.toStep.output_kind = .Cartesian :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end ProjModel.S5Grids
