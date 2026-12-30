import ProjProofs.LemmasC
import ProjModel.Gen.crs.s15
import ProjModel.Gen.iso19111.model.s16

/-! # From two to three dimensions and back -/

namespace ProjModel.M8Promote

open ProjModel Gen.iso19111 Gen.iso19111.model

variable {α : Type} [Num α]

theorem slice_two {β : Type} (x y : β) (l : List β) : Rs.slice (x :: y :: l).toArray 0 2 = #[x, y] := by
  simp [Rs.slice]

theorem geog_demote (r : Unit → Gen.crs.ignf_definition.Cycle α) (g : GeographicCRS α) (h : g.coordinate_system.axes.size = 3) :
    GeographicCRS.demote_to_2d.once r g none
      = { g with coordinate_system := { g.coordinate_system with axes := Rs.slice g.coordinate_system.axes 0 2 },
                 identified := { g.identified with identifiers := #[] } } := by
  unfold GeographicCRS.demote_to_2d.once
  rw [ite_eq_right (by rw [h]; decide)]
  rfl

theorem geog_third (g : GeographicCRS α) (h : g.coordinate_system.axes.size = 2) :
    g.promote_to_3d = { g with coordinate_system := { g.coordinate_system with
      axes := g.coordinate_system.axes.push (Axis.new "Ellipsoidal height" "h" "up" .metre) } } := by
  unfold GeographicCRS.promote_to_3d
  rw [ite_eq_right (by rw [h]; decide)]
  rfl

theorem geog_promote (r : Unit → Gen.crs.ignf_definition.Cycle α) (g : GeographicCRS α) (h : g.coordinate_system.axes.size = 2) :
    GeographicCRS.promote_to_3d_with_db.once r g none
      = { g with coordinate_system := { g.coordinate_system with
                    axes := g.coordinate_system.axes.push (Axis.new "Ellipsoidal height" "h" "up" .metre) },
                 identified := identify.promoted_properties g.identified } := by
  unfold GeographicCRS.promote_to_3d_with_db.once
  rw [ite_eq_right (by rw [h]; decide)]
  change ({ g.promote_to_3d with identified := identify.promoted_properties g.identified } : GeographicCRS α) = _
  rw [geog_third g h]

theorem demote_any (r q : Unit → Gen.crs.ignf_definition.Cycle α) (g : GeographicCRS α) :
    GeographicCRS.demote_to_2d.once r g none = GeographicCRS.demote_to_2d.once q g none := rfl

theorem promote_any (r q : Unit → Gen.crs.ignf_definition.Cycle α) (g : GeographicCRS α) :
    GeographicCRS.promote_to_3d_with_db.once r g none = GeographicCRS.promote_to_3d_with_db.once q g none := rfl

/-- `GeographicCRS::demote_to_2d`: only three axes are reduced; without the database, the first two stay, with the name, the
datum and the remarks, and the identifiers go. -/
theorem m8_geographic_demote (g : GeographicCRS α) (db : Option (factory.DatabaseContext α)) :
    (g.coordinate_system.axes.size ≠ 3 → g.demote_to_2d db = g)
      ∧ (g.coordinate_system.axes.size = 3 →
          (g.demote_to_2d none).coordinate_system.axes = Rs.slice g.coordinate_system.axes 0 2
            ∧ (g.demote_to_2d none).name = g.name ∧ (g.demote_to_2d none).datum = g.datum
            ∧ (g.demote_to_2d none).ensemble = g.ensemble ∧ (g.demote_to_2d none).identified.identifiers = #[]) := by
  constructor
  · intro h
    unfold GeographicCRS.demote_to_2d GeographicCRS.demote_to_2d.once
    rw [ite_eq_left (by simpa using by omega)]; rfl
  · intro h
    unfold GeographicCRS.demote_to_2d
    rw [geog_demote _ g h]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `GeographicCRS::promote_to_3d_with_db`: only two axes are completed; without the database, the third is an ellipsoidal
height in metres, upwards. -/
theorem m8_geographic_promote (g : GeographicCRS α) (db : Option (factory.DatabaseContext α)) :
    (g.coordinate_system.axes.size ≠ 2 → g.promote_to_3d_with_db db = g)
      ∧ (g.coordinate_system.axes.size = 2 →
          (g.promote_to_3d_with_db none).coordinate_system.axes
              = g.coordinate_system.axes.push (Axis.new "Ellipsoidal height" "h" "up" .metre)
            ∧ (g.promote_to_3d_with_db none).datum = g.datum ∧ (g.promote_to_3d_with_db none).ensemble = g.ensemble
            ∧ (g.promote_to_3d_with_db none).identified = identify.promoted_properties g.identified) := by
  constructor
  · intro h
    unfold GeographicCRS.promote_to_3d_with_db GeographicCRS.promote_to_3d_with_db.once
    rw [ite_eq_left (by simpa using by omega)]; rfl
  · intro h
    unfold GeographicCRS.promote_to_3d_with_db
    rw [geog_promote _ g h]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- Without the database, two dimensions, then three, then two again: the same axes and the same datum. -/
theorem m8_geographic_round_trip (g : GeographicCRS α) (h : g.coordinate_system.axes.size = 2) :
    ((g.promote_to_3d_with_db none).demote_to_2d none).coordinate_system = g.coordinate_system
      ∧ ((g.promote_to_3d_with_db none).demote_to_2d none).datum = g.datum := by
  unfold GeographicCRS.promote_to_3d_with_db GeographicCRS.demote_to_2d
  rw [geog_promote _ g h, geog_demote _ _ (by simp [h])]
  refine ⟨?_, rfl⟩
  obtain ⟨i, d, e, ⟨j, ⟨l⟩⟩, c⟩ := g
  match l, h with
  | [x, y], _ => simp [Rs.slice]

/-- A given vertical axis is put as the third one, as it is, when there is no database. -/
theorem m8_geographic_promote_axis (g : GeographicCRS α) (a : Axis α) (h : g.coordinate_system.axes.size = 2) :
    (g.promote_to_3d_with_axis none (some a)).coordinate_system.axes = g.coordinate_system.axes.push a
      ∧ (g.promote_to_3d_with_axis none (some a)).datum = g.datum := by
  obtain ⟨i, d, e, ⟨j, ⟨l⟩⟩, c⟩ := g
  match l, h with
  | [x, y], _ => exact ⟨rfl, rfl⟩

/-- `ProjectedCRS`: `promote_with_base` completes two axes with a height in the unit of the first one, on the base given; any
other number of axes is left alone, in both directions. -/
theorem m8_projected (p : ProjectedCRS α) (b : GeodeticCRS α) (db : Option (factory.DatabaseContext α)) :
    (p.coordinate_system.axes.size ≠ 2 → p.promote_with_base b = p ∧ p.promote_to_3d db = p)
      ∧ (p.coordinate_system.axes.size ≠ 3 → p.demote_to_2d db = p)
      ∧ (p.coordinate_system.axes.size = 2 → (p.promote_with_base b).base = b ∧ (p.promote_with_base b).conversion = p.conversion
          ∧ (p.promote_with_base b).coordinate_system.axes = p.coordinate_system.axes.push
              (Axis.new "Ellipsoidal height" "h" "up" (Rs.idx p.coordinate_system.axes 0).unit)) := by
  have k (c : GeodeticCRS α) (h : p.coordinate_system.axes.size ≠ 2) : p.promote_with_base c = p := by
    unfold ProjectedCRS.promote_with_base
    rw [ite_eq_left (by simpa using by omega)]; rfl
  refine ⟨fun h => ⟨k b h, k _ h⟩, ?_, ?_⟩
  · intro h
    unfold ProjectedCRS.demote_to_2d ProjectedCRS.demote_to_2d.once
    rw [ite_eq_left (by simpa using by omega)]; rfl
  · intro h
    unfold ProjectedCRS.promote_with_base
    rw [ite_eq_right (by rw [h]; decide)]
    exact ⟨rfl, rfl, rfl⟩

/-- `ProjectedCRS::demote_to_2d` keeps the name, the projection and the first two axes, and drops the identifiers. -/
theorem m8_projected_demote (p : ProjectedCRS α) (db : Option (factory.DatabaseContext α)) (h : p.coordinate_system.axes.size = 3) :
    (p.demote_to_2d db).coordinate_system.axes = Rs.slice p.coordinate_system.axes 0 2 ∧ (p.demote_to_2d db).conversion = p.conversion
      ∧ (p.demote_to_2d db).identified = .named p.name := by
  unfold ProjectedCRS.demote_to_2d ProjectedCRS.demote_to_2d.once
  rw [ite_eq_right (by rw [h]; decide)]
  exact ⟨rfl, rfl, rfl⟩

/-- A projected CRS derived from another: two axes completed or three reduced, the derivation kept. -/
theorem m8_derived_projected (d : DerivedProjectedCRS α) (c : CartesianCS α) (db : Option (factory.DatabaseContext α))
    (h : d.coordinate_system = .Cartesian c) :
    (c.axes.size ≠ 2 → d.promote_to_3d db = d) ∧ (c.axes.size ≠ 3 → d.demote_to_2d db = d)
      ∧ (c.axes.size = 2 → (d.promote_to_3d db).conversion = d.conversion ∧ (d.promote_to_3d db).coordinate_system
          = .Cartesian { c with axes := c.axes.push (Axis.new "Ellipsoidal height" "h" "up" (Rs.idx c.axes 0).unit) })
      ∧ (c.axes.size = 3 → (d.demote_to_2d db).conversion = d.conversion ∧ (d.demote_to_2d db).coordinate_system
          = .Cartesian { c with axes := Rs.slice c.axes 0 2 }) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro k <;>
    first
    | unfold DerivedProjectedCRS.promote_to_3d DerivedProjectedCRS.promote_to_3d.once
    | unfold DerivedProjectedCRS.demote_to_2d DerivedProjectedCRS.demote_to_2d.once
  all_goals simp only [h]
  · rw [ite_eq_left (by simpa using by omega)]; rfl
  · rw [ite_eq_left (by simpa using by omega)]; rfl
  · rw [ite_eq_right (by rw [k]; decide)]; exact ⟨rfl, rfl⟩
  · rw [ite_eq_right (by rw [k]; decide)]; exact ⟨rfl, rfl⟩

/-- An engineering CRS: the third axis is `Up`, in the unit of the first one; reduced again, the two axes and the datum are
back. -/
theorem m8_engineering (e : EngineeringCRS α) (x y : Axis α) (h : CoordinateSystem.axes e.coordinate_system = #[x, y]) :
    CoordinateSystem.axes e.promote_to_3d.coordinate_system = #[x, y, Axis.new "Up" "Z" "up" x.unit]
      ∧ CoordinateSystem.axes e.promote_to_3d.demote_to_2d.coordinate_system = #[x, y]
      ∧ e.promote_to_3d.demote_to_2d.datum = e.datum ∧ e.demote_to_2d = e := by
  have s : Rs.slice #[x, y] 0 (Int.ofNat (#[x, y] : Array (Axis α)).size) = #[x, y] := by simp [Rs.slice]
  have a : e.promote_to_3d = ⟨identify.promoted_properties e.identified, e.datum,
      .Cartesian ⟨.default', #[x, y, Axis.new "Up" "Z" "up" x.unit]⟩⟩ := by
    unfold EngineeringCRS.promote_to_3d EngineeringCRS.promote_to_3d_with_axis
    simp only [h, s]; rfl
  refine ⟨by rw [a]; rfl, by rw [a]; rfl, by rw [a]; rfl, ?_⟩
  unfold EngineeringCRS.demote_to_2d
  simp only [h, s]; rfl

/-- A bound CRS keeps its hub and its transformation when that transformation has no TOWGS84 parameters. -/
theorem m8_bound (b : BoundCRS α) (db : Option (factory.DatabaseContext α)) (h : crs_ops.operation_has_towgs84 b.transformation = false) :
    (∃ r, crs_ops.demote_bound b db = .Bound r ∧ r.target = b.target ∧ r.transformation = b.transformation)
      ∧ ∃ r, crs_ops.promote_bound b db = .Bound r ∧ r.target = b.target ∧ r.transformation = b.transformation := by
  constructor
  · unfold crs_ops.demote_bound crs_ops.demote_bound.once
    simp only [h, Bool.false_eq_true, ite_false]
    exact ⟨_, rfl, rfl, rfl⟩
  · unfold crs_ops.promote_bound crs_ops.promote_bound.once
    simp only [h, Bool.false_eq_true, ite_false]
    exact ⟨_, rfl, rfl, rfl⟩

/-- Only the two ends of a transformation change dimension: its method, its parameters and its accuracy stay; a conversion or a
concatenation is left alone. -/
theorem m8_operation (t : Transformation α) (c : Conversion α) (k : ConcatenatedOperation α) (db : Option (factory.DatabaseContext α)) :
    (∃ r, crs_ops.demote_operation (.Transformation t) db = .Transformation r ∧ r.method = t.method ∧ r.parameters = t.parameters
        ∧ r.accuracy = t.accuracy ∧ r.source.isSome = t.source.isSome ∧ r.target.isSome = t.target.isSome)
      ∧ (∃ r, crs_ops.promote_operation (.Transformation t) db = .Transformation r ∧ r.method = t.method
        ∧ r.parameters = t.parameters ∧ r.accuracy = t.accuracy ∧ r.source.isSome = t.source.isSome
        ∧ r.target.isSome = t.target.isSome)
      ∧ crs_ops.demote_operation (.Conversion c) db = .Conversion c ∧ crs_ops.promote_operation (.Conversion c) db = .Conversion c
      ∧ crs_ops.demote_operation (.Concatenated k) db = .Concatenated k
      ∧ crs_ops.promote_operation (.Concatenated k) db = .Concatenated k := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl⟩
  · unfold crs_ops.demote_operation
    generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = r
    unfold crs_ops.demote_operation.once
    simp only []
    cases hs : t.source <;> cases ht : t.target <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · unfold crs_ops.promote_operation
    generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = r
    unfold crs_ops.promote_operation.once
    simp only []
    cases hs : t.source <;> cases ht : t.target <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A derived geographic CRS keeps its name and its conversion; other numbers of axes are left alone. -/
theorem m8_derived_geographic (d : niche.DerivedCRS α) (c : EllipsoidalCS α) (db : Option (factory.DatabaseContext α))
    (h : d.coordinate_system = .Ellipsoidal c) :
    (c.axes.size ≠ 2 → crs_ops.promote_derived_geographic d db = .Derived d)
      ∧ (c.axes.size ≠ 3 → crs_ops.demote_derived_geographic d db = .Derived d)
      ∧ (c.axes.size = 2 → ∃ r, crs_ops.promote_derived_geographic d db = .Derived r ∧ r.name = d.name ∧ r.conversion = d.conversion
          ∧ r.coordinate_system = .Ellipsoidal { c with axes := c.axes.push (Axis.new "Ellipsoidal height" "h" "up" .metre) })
      ∧ (c.axes.size = 3 → ∃ r, crs_ops.demote_derived_geographic d db = .Derived r ∧ r.name = d.name ∧ r.conversion = d.conversion
          ∧ r.coordinate_system = .Ellipsoidal { c with axes := Rs.slice c.axes 0 2 }) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro k <;>
    first
    | unfold crs_ops.promote_derived_geographic crs_ops.promote_derived_geographic.once
    | unfold crs_ops.demote_derived_geographic crs_ops.demote_derived_geographic.once
  all_goals simp only [h]
  · rw [ite_eq_left (by simpa using by omega)]; rfl
  · rw [ite_eq_left (by simpa using by omega)]; rfl
  · rw [ite_eq_right (by rw [k]; decide)]; exact ⟨_, rfl, rfl, rfl, rfl⟩
  · rw [ite_eq_right (by rw [k]; decide)]; exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- `Crs::demote_to_2d` and `strip_vertical_component`: a compound CRS gives its first component, a vertical CRS stays; a
geographic CRS follows `GeographicCRS::demote_to_2d`. -/
theorem m8_crs_demote (g : GeographicCRS α) (v : VerticalCRS α) (k : CompoundCRS α) (a : Crs α) (h : k.components[0]? = some a) :
    Crs.strip_vertical_component (.Compound k) = a ∧ Crs.strip_vertical_component (.Vertical v) = .Vertical v
      ∧ Crs.strip_vertical_component (.Geographic g) = .Geographic (g.demote_to_2d none)
      ∧ Crs.strip_vertical_component (.Geodetic (.Geographic g)) = .Geographic (g.demote_to_2d none) := by
  have e (n : ℕ) (x : Crs α) (hx : x = .Geographic g ∨ x = .Geodetic (.Geographic g)) :
      Crs.demote_to_2d.once (Gen.crs.ignf_definition.deep (α := α) (n + 1)) x none
        = .Geographic (GeographicCRS.demote_to_2d.once (Gen.crs.ignf_definition.deep (α := α) n) g none) := by
    rcases hx with rfl | rfl <;> rfl
  have f (x : Crs α) (hx : x = .Geographic g ∨ x = .Geodetic (.Geographic g)) :
      Crs.strip_vertical_component x = .Geographic (g.demote_to_2d none) := by
    unfold Crs.strip_vertical_component Crs.demote_to_2d GeographicCRS.demote_to_2d
    rw [show Rs.loopFuel = 999999 + 1 from rfl, e _ x hx]
    exact congrArg _ (demote_any _ _ g)
  refine ⟨?_, ?_, f _ (Or.inl rfl), f _ (Or.inr rfl)⟩
  · unfold Crs.strip_vertical_component Crs.demote_to_2d
    generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = r
    change (Rs.getO k.components 0).getD (.Compound k) = a
    have : Rs.getO k.components 0 = some a := h
    rw [this]; rfl
  · unfold Crs.strip_vertical_component Crs.demote_to_2d
    generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = r
    rfl

/-- `Crs::promote_to_3d` leaves a vertical and a compound CRS alone; a geographic CRS follows `promote_to_3d_with_db`. -/
theorem m8_crs_promote (g : GeographicCRS α) (v : VerticalCRS α) (k : CompoundCRS α) :
    Crs.promote_to_3d (.Vertical v) none = .Vertical v ∧ Crs.promote_to_3d (.Compound k) none = .Compound k
      ∧ Crs.promote_to_3d (.Geographic g) none = .Geographic (g.promote_to_3d_with_db none) := by
  have e (n : ℕ) : Crs.promote_to_3d.once (Gen.crs.ignf_definition.deep (α := α) (n + 1)) (.Geographic g) none
        = .Geographic (GeographicCRS.promote_to_3d_with_db.once (Gen.crs.ignf_definition.deep (α := α) n) g none) := rfl
  refine ⟨?_, ?_, ?_⟩
  · unfold Crs.promote_to_3d
    generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = r
    rfl
  · unfold Crs.promote_to_3d
    generalize Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel = r
    rfl
  · unfold Crs.promote_to_3d GeographicCRS.promote_to_3d_with_db
    rw [show Rs.loopFuel = 999999 + 1 from rfl, e]
    exact congrArg _ (promote_any _ _ g)

/-- The special case of WGS 84 only adds dynamic CRS, and only when it is asked for. -/
theorem m8_is_dynamic_with (c : Crs α) (w : crs_ops.Wgs84Dynamic) :
    c.is_dynamic_with w = true ↔ (w = .TreatAsDynamic ∧ crs_ops.named_wgs84 c = true) ∨ c.is_dynamic = true := by
  unfold Crs.is_dynamic_with
  by_cases h : w = .TreatAsDynamic ∧ crs_ops.named_wgs84 c = true
  · rw [ite_eq_left h]; exact ⟨fun _ => Or.inl h, fun _ => rfl⟩
  · rw [ite_eq_right h]; exact ⟨fun k => Or.inr k, fun k => k.resolve_left h⟩

/-- The angular unit changes on a geographic CRS only. -/
theorem m8_alter_angular (g : GeographicCRS α) (u : UnitOfMeasure α) (c : Crs α) :
    Crs.alter_cs_angular_unit (.Geographic g) u = .Geographic (crs_ops.geographic_angular_unit g u)
      ∧ (factory.geographic_of c = none → c.alter_cs_angular_unit u = c) := by
  refine ⟨rfl, ?_⟩
  intro h
  cases c with
  | Geographic g => cases h
  | Geodetic d => cases d <;> first | rfl | cases h
  | _ => rfl

end ProjModel.M8Promote
