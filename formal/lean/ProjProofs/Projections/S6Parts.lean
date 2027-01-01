import ProjProofs.Core.Infinite
import ProjProofs.Reals
import ProjModel.Gen.projections.gridshift.geotiff.samples.s00
import ProjModel.Gen.projections.gridshift.geotiff.samples.s01
import ProjModel.Gen.projections.mod_ster.s00
import ProjModel.Gen.projections.models.defmodel.s00
import ProjModel.Gen.projections.models.tinshift.s00
import ProjModel.Gen.projections.sch.s02
import ProjModel.Gen.projections.simple.s02

/-! # Samples, offsets, vertices and steps -/

namespace ProjModel.S6Parts

open ProjModel Gen.projections

variable {α : Type} [Num α]

/-! ### Samples of a grid -/

/-- A sample of any number type is stored as the single precision number nearest to its value: a signed and an unsigned integer
of the same value give the same sample, that of the `f64` of this value. -/
theorem s6_sample_types (n : Int) (x : α) :
    gridshift.geotiff.samples.f32_from_i32 (α := α) n = gridshift.geotiff.samples.f32_from_f64 (Num.ofInt n) ∧
      gridshift.geotiff.samples.f32_from_u32 (α := α) n = gridshift.geotiff.samples.f32_from_i32 n ∧
      gridshift.geotiff.samples.f32_from_f64 x = Num.toF32 x :=
  ⟨rfl, rfl, rfl⟩

/-- The samples of an image come out as they were decoded, and none is refused. -/
theorem s6_to_f32 (d : Gen.outside.DecodingResult α) :
    ∃ v, d = .F32 v ∧ gridshift.geotiff.samples.to_f32 d = .ok v := by
  cases d with | F32 v => exact ⟨v, rfl, rfl⟩

/-! ### Complex numbers -/

/-- A complex number is given back by its two parts, and its parts are those it was made of. -/
theorem s6_complex (z : mod_ster.Complex α) (a b : α) :
    mod_ster.c z.re z.im = z ∧ (mod_ster.c a b).re = a ∧ (mod_ster.c a b).im = b :=
  ⟨rfl, rfl, rfl⟩

/-! ### Deformation models -/

/-- A grid that declares no offset of a kind has none, at any node. -/
theorem s6_grid_without_offsets (g : models.defmodel.Grid α) (ix iy : Int) :
    g.long_lat_offset' ix iy = none ∧ g.long_lat_z_offset' ix iy = none ∧ g.easting_northing_offset' ix iy = none ∧
      g.easting_northing_z_offset' ix iy = none ∧ g.z_offset' ix iy = none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The two makers of an error always refuse, keep the message, and are never taken one for the other. -/
theorem s6_defmodel_errors {T : Type} [Inhabited T] (m m' : String) :
    (∀ v : T, models.defmodel.eval_error (α := α) m ≠ .ok v ∧ models.defmodel.parsing (α := α) m ≠ .ok v) ∧
      ((models.defmodel.eval_error (α := α) m : Except _ T) = models.defmodel.eval_error (α := α) m' ↔ m = m') ∧
      ((models.defmodel.parsing (α := α) m : Except _ T) = models.defmodel.parsing (α := α) m' ↔ m = m') ∧
      (models.defmodel.eval_error (α := α) m : Except _ T) ≠ models.defmodel.parsing (α := α) m' := by
  refine ⟨fun v => ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
    first
    | (intro h; cases h; done)
    | (intro h; cases h; rfl)

/-- The ellipsoid for distances is the one the model or the triangulation was made with. -/
theorem s6_model_ellipsoids (m : models.defmodel.Model α) (t : models.tinshift.TinShift α) (a es : α) :
    ({ m with a := a, es := es } : models.defmodel.Model α).distance_ellipsoid = (a, es) ∧
      ({ t with a := a, es := es } : models.tinshift.TinShift α).distance_ellipsoid = (a, es) :=
  ⟨rfl, rfl⟩

/-- In a file of `n` vertices with `columns` numbers each, every number is read inside of the array and at its own place. -/
theorem s6_tin_vertex (t : models.tinshift.Tin α) (n : Int) (hs : (t.vertices.size : Int) = n * t.columns)
    (i c : Int) (hi : 0 ≤ i ∧ i < n) (hc : 0 ≤ c ∧ c < t.columns) :
    (∃ h : (i * t.columns + c).toNat < t.vertices.size, t.vertex i c = t.vertices[(i * t.columns + c).toNat]) ∧
      ∀ i' c', 0 ≤ i' → 0 ≤ c' → c' < t.columns →
        (i' * t.columns + c').toNat = (i * t.columns + c).toNat → i' = i ∧ c' = c := by
  have h0 : 0 ≤ i * t.columns := mul_nonneg hi.1 (by omega)
  have h1 : (i + 1) * t.columns ≤ n * t.columns := mul_le_mul_of_nonneg_right (by omega) (by omega)
  have h2 : i * t.columns + c < t.vertices.size := by rw [hs]; nlinarith
  refine ⟨⟨by omega, ?_⟩, fun i' c' hi' hc' hc2 e => ?_⟩
  · unfold models.tinshift.Tin.vertex
    simp only [Rs.idx]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
  · have h3 : 0 ≤ i' * t.columns := mul_nonneg hi' (by omega)
    have e' : i' * t.columns + c' = i * t.columns + c := by omega
    have k : i' = i := by
      have := congrArg (· / t.columns) e'
      rw [add_comm, Int.add_mul_ediv_right _ _ (by omega), add_comm (i * _), Int.add_mul_ediv_right _ _ (by omega),
        Int.ediv_eq_zero_of_lt hc' hc2, Int.ediv_eq_zero_of_lt hc.1 hc.2] at this
      omega
    exact ⟨k, by subst k; omega⟩

/-! ### Steps -/

/-- The step of `+proj=sch` reads angles, writes metres, computes heights, and measures distances on the ellipsoid of its frame, not on
its sphere. -/
theorem s6_sch_step (s : sch.Sch α) :
    s.toStep.input_kind = .Angular ∧ s.toStep.output_kind = .Cartesian ∧ s.toStep.computes_height = true ∧
      s.toStep.distance_ellipsoid = (s.frame.earth.a', s.frame.earth.es') ∧
      (s.input_kind = .Angular ∧ s.output_kind = .Cartesian ∧ s.computes_height = true ∧
        s.distance_ellipsoid = (s.frame.earth.a', s.frame.earth.es')) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A simple projection is never refused here. Its step refuses a place exactly when the frame or the formula does, and otherwise scales
what the formula draws by the ellipsoid and the units; the height is only shifted and scaled, and the time kept. An infinite coordinate is
refused first. -/
theorem s6_simple_unit (f : Gen.engine.Frame α) (k : Gen.engine.Kernel α) :
    ∃ s, simple.unit f k = .ok s ∧ ∀ c : Gen.engine.Coord α, Num.isNan c.x = false → Num.isNan c.y = false →
      s.forward c = (do
        let _ ← Gen.engine.refuse_infinite c
        let p ← Gen.engine.prepare_forward f c.x c.y
        let q ← k.forward p.1 p.2
        .ok { x := f.fr_meter * (f.earth.a' * q.1 + f.x0), y := f.fr_meter * (f.earth.a' * q.2 + f.y0),
              z := f.vfr_meter * (c.z + f.z0), t := c.t }) := by
  refine ⟨_, rfl, fun c hx hy => ?_⟩
  change Gen.engine.Classic.forward _ c = _
  unfold Gen.engine.Classic.forward Gen.engine.Classic.new
  simp only [hx, hy, Bool.false_eq_true, or_self, ite_false]
  rfl

end ProjModel.S6Parts
