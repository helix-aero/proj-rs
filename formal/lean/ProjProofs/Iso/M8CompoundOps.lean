import ProjProofs.Reals
import ProjModel.Gen.iso19111.compound.s04
import ProjModel.Gen.iso19111.geodetic_ops.s04
import ProjModel.Gen.iso19111.geodetic_ops.s02
import ProjModel.Gen.iso19111.compound.s05
import ProjModel.Gen.iso19111.compound.s06
import ProjModel.Gen.iso19111.compound.s10
import ProjModel.Gen.iso19111.compound.s12

/-! # Compound CRS: what is kept, what is refused -/

namespace ProjModel.M8CompoundOps

open ProjModel Gen.iso19111 Gen.iso19111.model

variable {α : Type} [Num α]

theorem idx_get {β : Type} [Inhabited β] (a : Array β) (i : ℕ) (h : i < a.size) : Rs.idx a (i : ℤ) = a[i] := by
  simp [Rs.idx, Array.getD, h]

/-- Between CGVD28 and CGVD2013a, `cgvd_transition` holds only for `CGVD28 height` with one of the three HT2 grids, towards
the CGVD2013a height of the same year, itself without geoid model. -/
theorem m8_cgvd_transition (v o : VerticalCRS α) (h : compound.cgvd_transition v o = true) :
    v.name = "CGVD28 height" ∧ o.geoid_models' = #[] ∧
      ((Option.map GeoidModel.name' (Rs.getO v.geoid_models' 0) = some "HT2_1997" ∧ o.name = "CGVD2013a(1997) height")
      ∨ (Option.map GeoidModel.name' (Rs.getO v.geoid_models' 0) = some "HT2_2002" ∧ o.name = "CGVD2013a(2002) height")
      ∨ (Option.map GeoidModel.name' (Rs.getO v.geoid_models' 0) = some "HT2_2010" ∧ o.name = "CGVD2013a(2010) height")) := by
  unfold compound.cgvd_transition at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, ?_⟩
  split at h2 <;> simp_all

/-- The remarks of a concatenation of operations without remarks are empty. -/
theorem m8_get_remarks (a : Array (CoordinateOperation α)) (h : ∀ o ∈ a, o.remarks = "") :
    compound.get_remarks a = "" := by
  obtain ⟨l⟩ := a
  replace h : ∀ o ∈ l, o.remarks = "" := fun o m => h o (by simpa using m)
  unfold compound.get_remarks
  simp only [List.forIn_toArray]
  induction l with
  | nil => rfl
  | cons c t ih =>
    rw [List.forIn_cons]
    have e : c.remarks.isEmpty = true := by rw [h c (by simp)]; rfl
    simp only [e, ite_true]
    exact ih fun o m => h o (by simp [m])

/-- `with_remarks` writes the remarks of a concatenation, and leaves everything else and every other operation alone.
Doing it twice is doing it once. -/
theorem m8_with_remarks (o : CoordinateOperation α) (a : Array (CoordinateOperation α)) :
    (∀ c, o = .Concatenated c → compound.with_remarks o a
        = .Concatenated { c with identified := { c.identified with remarks := compound.get_remarks a } })
      ∧ ((∀ c, o ≠ .Concatenated c) → compound.with_remarks o a = o)
      ∧ (compound.with_remarks o a).name = o.name
      ∧ compound.with_remarks (compound.with_remarks o a) a = compound.with_remarks o a := by
  cases o with
  | Concatenated c => exact ⟨fun d h => by cases h; rfl, fun h => absurd rfl (h c), rfl, rfl⟩
  | Conversion c => exact ⟨fun d h => (by cases h), fun _ => rfl, rfl, rfl⟩
  | Transformation c => exact ⟨fun d h => (by cases h), fun _ => rfl, rfl, rfl⟩

/-- `set_crss_update_inverse` of a single operation writes the two ends and nothing else. -/
theorem m8_set_crss_single (s t : Crs α) :
    (∀ c : Conversion α, compound.set_crss_update_inverse (.Conversion c) s t
        = .Conversion { c with source := some s.share, target := some t.share })
      ∧ (∀ c : Transformation α, compound.set_crss_update_inverse (.Transformation c) s t
        = .Transformation { c with source := some s.share, target := some t.share }) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- For a concatenation: the number of steps, the name and the accuracy stay, the two ends are the ones asked for, and only
the first and the last steps can change. -/
theorem m8_set_crss_concatenated (c : ConcatenatedOperation α) (s t : Crs α) :
    ∃ d : ConcatenatedOperation α, compound.with_endpoints (.Concatenated c) s t = .Concatenated d
      ∧ d.source = some s.share ∧ d.target = some t.share ∧ d.identified = c.identified ∧ d.accuracy = c.accuracy
      ∧ d.steps.size = c.steps.size
      ∧ ∀ i : ℕ, 0 < i → i + 1 < c.steps.size → d.steps[i]? = c.steps[i]? := by
  unfold compound.with_endpoints compound.set_crss_update_inverse
  generalize compound.set_crss_update_inverse.deep (α := α) Rs.loopFuel = r
  unfold compound.set_crss_update_inverse.once
  by_cases h : c.steps.size = 0
  · have a : ¬ ((0 : ℤ) ≤ 0 ∧ (0 : ℤ) < Int.ofNat c.steps.size) := by simp [h]
    have b : ¬ ((0 : ℤ) ≤ Int.ofNat c.steps.size - 1 ∧ Int.ofNat c.steps.size - 1 < Int.ofNat c.steps.size) := by simp [h]
    refine ⟨{ c with source := some s.share, target := some t.share }, ?_, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
    simp only [a, b, ite_false]; rfl
  · have a : ((0 : ℤ) ≤ 0 ∧ (0 : ℤ) < Int.ofNat c.steps.size) := ⟨le_refl _, by simp; omega⟩
    let u := Rs.setIdx c.steps 0 ((r ()).iso19111_compound_update_step_end (Rs.idx c.steps 0) .Source s.share)
    let w := Rs.setIdx u (Int.ofNat c.steps.size - 1)
      ((r ()).iso19111_compound_update_step_end (Rs.idx u (Int.ofNat c.steps.size - 1)) .Target t.share)
    refine ⟨{ c with source := some s.share, target := some t.share, steps := w }, ?_, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · have z (x : ConcatenatedStep α) : Int.ofNat (Rs.setIdx c.steps 0 x).size = Int.ofNat c.steps.size := by simp [Rs.setIdx]
      have b : ((0 : ℤ) ≤ Int.ofNat c.steps.size - 1 ∧ Int.ofNat c.steps.size - 1 < Int.ofNat c.steps.size) := by
        simp only [Int.ofNat_eq_natCast]; omega
      simp only [a, z, b, and_self, ite_true]; rfl
    · simp [w, u, Rs.setIdx]
    · intro i h0 h1
      have e : (Int.ofNat c.steps.size - 1).toNat = c.steps.size - 1 := by simp
      simp only [w, u, Rs.setIdx, e, Int.toNat_zero]
      rw [Array.getElem?_setIfInBounds_ne (by omega), Array.getElem?_setIfInBounds_ne (by omega)]

attribute [local irreducible] OperationMethod.epsg_text in
/-- A change of unit on the same datum is the method 1069 under a name without `ballpark`, in any case of the letters. -/
theorem m8_same_datum_unit_change (t : Transformation α) :
    compound.is_same_datum_unit_change t = true ↔
      t.method.epsg_text = "1069" ∧ Rs.contains (Rs.lower t.name) (Rs.pStr "ballpark") = false := by
  unfold compound.is_same_datum_unit_change
  rw [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']; rfl

attribute [local irreducible] OperationMethod.epsg_text in
/-- A geographic/geocentric conversion (`9602`), a point motion, a conversion or a concatenation is not a transformation step. -/
theorem m8_transformation_step (o : CoordinateOperation α) :
    compound.is_transformation_step o = true ↔
      ∃ t, o = .Transformation t ∧ t.method.epsg_text ≠ "9602" ∧ t.is_point_motion = false := by
  cases o with
  | Transformation t =>
    unfold compound.is_transformation_step
    by_cases h : t.method.epsg_text = "9602"
    · constructor
      · intro g
        have : ¬ ((OperationMethod.epsg_text (Transformation.method' t)) ≠ "9602" ∧ ¬ (t.is_point_motion = true)) := fun k => k.1 h
        simp only [this, ite_false] at g; cases g
      · rintro ⟨u, e, k, -⟩; cases e; exact absurd h k
    · by_cases p : t.is_point_motion = true
      · constructor
        · intro g
          have : ¬ ((OperationMethod.epsg_text (Transformation.method' t)) ≠ "9602" ∧ ¬ (t.is_point_motion = true)) := fun k => k.2 p
          simp only [this, ite_false] at g; cases g
        · rintro ⟨u, e, -, k⟩; cases e; rw [p] at k; cases k
      · have : ((OperationMethod.epsg_text (Transformation.method' t)) ≠ "9602" ∧ ¬ (t.is_point_motion = true)) := ⟨h, p⟩
        refine ⟨fun _ => ⟨t, rfl, h, by simpa using p⟩, fun _ => ?_⟩
        change (if _ then true else _) = true
        rw [ite_eq_left this]
  | Conversion c => exact ⟨fun h => (Bool.false_ne_true h).elim, fun ⟨_, h, _⟩ => by cases h⟩
  | Concatenated c => exact ⟨fun h => (Bool.false_ne_true h).elim, fun ⟨_, h, _⟩ => by cases h⟩

/-- The datum gives its name before the ensemble; without either there is no name. -/
theorem m8_datum_names (g : GeographicCRS α) (v : VerticalCRS α) :
    (∀ d, g.datum = some d → compound.geographic_datum_name g = some d.name)
      ∧ (g.datum = none → compound.geographic_datum_name g = g.ensemble.map DatumEnsemble.name)
      ∧ (∀ d, v.datum = some d → compound.vertical_datum_name v = some d.name)
      ∧ (v.datum = none → compound.vertical_datum_name v = v.ensemble.map DatumEnsemble.name) := by
  refine ⟨fun d h => ?_, fun h => ?_, fun d h => ?_, fun h => ?_⟩
  · unfold compound.geographic_datum_name GeographicCRS.datum'; rw [h]; rfl
  · unfold compound.geographic_datum_name GeographicCRS.datum'; rw [h]; rfl
  · unfold compound.vertical_datum_name VerticalCRS.datum'; rw [h]; rfl
  · unfold compound.vertical_datum_name VerticalCRS.datum'; rw [h]; rfl

/-- The unit of the height: the factor of the third axis, the metre when there are only two axes. `geodetic_ops` reads the
same one. -/
theorem m8_vertical_si (g : GeographicCRS α) :
    compound.vertical_si g = geodetic_ops.vertical_unit g
      ∧ (g.coordinate_system.axes.size ≤ 2 → compound.vertical_si g = 1.0)
      ∧ (∀ h : 2 < g.coordinate_system.axes.size, compound.vertical_si g = g.coordinate_system.axes[2].unit.conversion_to_si) := by
  refine ⟨rfl, fun h => ?_, fun h => ?_⟩
  · have : Rs.getO (EllipsoidalCS.axes' (GeographicCRS.coordinate_system' g)) 2 = none := Array.getElem?_eq_none h
    unfold compound.vertical_si; rw [this]; rfl
  · have : Rs.getO (EllipsoidalCS.axes' (GeographicCRS.coordinate_system' g)) 2 = some g.coordinate_system.axes[2] :=
      Array.getElem?_eq_getElem h
    unfold compound.vertical_si; rw [this]; rfl

/-- The metre version of a height CRS keeps the datum, drops the geoid models and has no identifier; an empty name gives
`unnamed`. -/
theorem m8_vertical_metre_crs (v : VerticalCRS α) :
    (compound.vertical_metre_crs v).datum = v.datum ∧ (compound.vertical_metre_crs v).ensemble = v.ensemble
      ∧ (compound.vertical_metre_crs v).geoid_models = #[]
      ∧ (compound.vertical_metre_crs v).identified.identifiers = #[]
      ∧ (compound.vertical_metre_crs v).coordinate_system.axis.unit = UnitOfMeasure.metre
      ∧ compound.vertical_metre_name (α := α) "" = "unnamed" :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Without a transformation step, no datum name is used. -/
theorem m8_datum_names_used (o : CoordinateOperation α)
    (h : ∀ s ∈ compound.flat_operations o, compound.is_transformation_step s = false) :
    compound.datum_names_used o = #[] := by
  unfold compound.datum_names_used
  generalize compound.flat_operations o = a at h
  obtain ⟨l⟩ := a
  replace h : ∀ s ∈ l, compound.is_transformation_step s = false := fun s m => h s (by simpa using m)
  simp only [List.forIn_toArray]
  induction l with
  | nil => rfl
  | cons c t ih =>
    rw [List.forIn_cons]
    have e := h c (by simp)
    simp only [e, Bool.false_eq_true, not_false_eq_true, ite_true]
    exact ih fun o m => h o (by simp [m])

/-- A null offset needs two geographic CRS on the same datum. -/
theorem m8_null_offset (s t : Crs α) (o : CoordinateOperation α) (h : compound.null_offset s t = some o) :
    (∃ a, factory.geographic_of s = some a) ∧ (∃ b, factory.geographic_of t = some b)
      ∧ equiv.same_geodetic_datum s t = true := by
  unfold compound.null_offset at h
  cases a : factory.geographic_of s with
  | none => rw [a] at h; cases h
  | some x =>
    cases b : factory.geographic_of t with
    | none => rw [a, b] at h; cases h
    | some y =>
      refine ⟨⟨x, rfl⟩, ⟨y, rfl⟩, ?_⟩
      by_contra g
      rw [a, b] at h
      simp only [g, Bool.false_eq_true, not_false_eq_true, ite_true, Option.bind_eq_bind, Option.bind_some] at h
      cases h

/-- A change of height unit between two geographic CRS exists only on the same datum, with the horizontal axes in the same
order, and between different units. -/
theorem m8_geographic_height_change (s t : Crs α) (o : CoordinateOperation α)
    (h : compound.geographic_height_change s t = some o) :
    ∃ a b, factory.geographic_of s = some a ∧ factory.geographic_of t = some b
      ∧ equiv.same_geodetic_datum s t = true ∧ compound.horizontal_axes_reversed a b = false
      ∧ ¬ Num.eq (compound.vertical_si a) (compound.vertical_si b) := by
  unfold compound.geographic_height_change at h
  cases a : factory.geographic_of s with
  | none => rw [a] at h; cases h
  | some x =>
    cases b : factory.geographic_of t with
    | none => rw [a, b] at h; cases h
    | some y =>
      refine ⟨x, y, rfl, rfl, ?_⟩
      rw [a, b] at h
      simp only [Option.bind_eq_bind, Option.bind_some] at h
      by_cases g : (¬ equiv.same_geodetic_datum s t = true) ∨ compound.horizontal_axes_reversed x y = true
      · rw [ite_eq_left g] at h; cases h
      · rw [ite_eq_right g] at h
        by_cases k : Num.eq (compound.vertical_si x) (compound.vertical_si y) ∨ Num.eq (compound.vertical_si y) (0.0 : α)
        · simp only [k, ite_true] at h; cases h
        · refine ⟨?_, ?_, fun e => k (Or.inl e)⟩
          · by_contra e; exact g (Or.inl e)
          · by_contra e; exact g (Or.inr (by simpa using e))

/-- A concatenation is not seen as a GTiff shift; a conversion is one exactly when its method says so. -/
theorem m8_is_gtiff_shift (x : factory.CoordinateOperationContext α) :
    (∀ c : ConcatenatedOperation α, compound.is_gtiff_shift (.Concatenated c) x = false)
      ∧ (∀ c : Conversion α, compound.is_gtiff_shift (.Conversion c) x
          = Rs.contains c.method.name (Rs.pStr (bound.HORIZONTAL_SHIFT_GTIFF (α := α))))
      ∧ (∀ t : Transformation α, Rs.contains t.method.name (Rs.pStr (bound.HORIZONTAL_SHIFT_GTIFF (α := α))) = true →
          compound.is_gtiff_shift (.Transformation t) x = true) := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun t h => ?_⟩
  unfold compound.is_gtiff_shift
  simp only [OperationMethod.name', Transformation.method', h, ite_true]; rfl

/-- Two operations of which the first has no transformation step never contradict each other. -/
theorem m8_compatible_transformations (a b : CoordinateOperation α)
    (h : ∀ s ∈ compound.flat_operations a, compound.is_transformation_step s = false) :
    compound.compatible_transformations a b = true := by
  unfold compound.compatible_transformations
  generalize compound.flat_operations a = x at h
  obtain ⟨l⟩ := x
  replace h : ∀ s ∈ l, compound.is_transformation_step s = false := fun s m => h s (by simpa using m)
  simp only [List.forIn_toArray]
  induction l with
  | nil => rfl
  | cons c t ih =>
    rw [List.forIn_cons]
    have e := h c (by simp)
    simp only [e, Bool.false_eq_true, not_false_eq_true, ite_true]
    exact ih fun o m => h o (by simp [m])

/-- `vertical_geog_synthesized` needs a vertical CRS at one end. -/
theorem m8_vertical_geog_synthesized (s t : Crs α) (h : ∀ v, s ≠ .Vertical v) (g : ∀ v, t ≠ .Vertical v) :
    compound.vertical_geog_synthesized s t = none := by
  unfold compound.vertical_geog_synthesized
  cases s <;> cases t <;> first | rfl | exact absurd rfl (h _) | exact absurd rfl (g _)

/-- `same_datum_derived_vertical` is only for a derived vertical CRS. -/
theorem m8_same_datum_derived_vertical (v g : Crs α) (h : GeographicCRS α) (o : CoordinateOperation α)
    (e : compound.same_datum_derived_vertical v g h = some o) :
    ∃ d, v = .Derived d ∧ d.kind = .Vertical ∧ ∃ c, o = .Conversion c := by
  cases v with
  | Derived d =>
    refine ⟨d, rfl, ?_⟩
    unfold compound.same_datum_derived_vertical at e
    by_cases k : d.kind = .Vertical
    · refine ⟨k, ?_⟩
      simp only [k, ne_eq, not_true_eq_false, ite_false, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
      obtain ⟨⟨c, b⟩, -, e⟩ := e
      cases b <;> first | cases e | skip
      simp only at e
      split at e
      · cases e; exact ⟨_, rfl⟩
      · cases e
    · simp only [ne_eq, k, not_false_eq_true, ite_true] at e; cases e
  | _ => cases e

/-- An empty list has no transformation; one operation is kept as it is. -/
theorem m8_kept_steps (db : factory.DatabaseContext α) (o : CoordinateOperation α) :
    compound.has_nontrivial_transformation db (#[] : Array (CoordinateOperation α)) = false ∧ compound.kept_steps #[o] = #[o]
      ∧ (o.has_ballpark_transformation = false → compound.has_nontrivial_transformation db #[o] = true) := by
  refine ⟨rfl, rfl, fun h => ?_⟩
  have : compound.has_nontrivial_transformation db #[o] = (!o.has_ballpark_transformation || compound.has_known_grid db o) := rfl
  rw [this, h]; rfl

/-- A vertical ballpark is refused when both sides name the same datum, and when the scale cannot be computed. -/
theorem m8_vertical_ballpark (v : Crs α) (w : VerticalCRS α) (hd : Option String) (g : GeographicCRS α) (t : Crs α) (n : String)
    (hn : n ≠ "Ellipsoid") (h : compound.vertical_datum_name w = some n) :
    compound.vertical_ballpark v w hd (some n) g t = none := by
  unfold compound.vertical_ballpark
  cases compound.ballpark_scale (VerticalCS.axis' (VerticalCRS.coordinate_system' w))
    (Rs.getO (EllipsoidalCS.axes' (GeographicCRS.coordinate_system' g)) 2) with
  | none => rfl
  | some x => simp [h]

/-- The context that skips the horizontal part differs by the guards only, and skipping twice is skipping once. -/
theorem m8_skip_horizontal (c : factory.CoordinateOperationContext α) 
     : compound.skip_horizontal_context c = { c with guards := Rs.bitOr c.guards (factory.GUARD_SKIP_HORIZONTAL (α := α)) }
      ∧ compound.skip_horizontal_context (compound.skip_horizontal_context c) = compound.skip_horizontal_context c := by
  refine ⟨rfl, ?_⟩
  have : Rs.bitOr (Rs.bitOr c.guards (factory.GUARD_SKIP_HORIZONTAL (α := α))) (factory.GUARD_SKIP_HORIZONTAL (α := α))
      = Rs.bitOr c.guards (factory.GUARD_SKIP_HORIZONTAL (α := α)) := by
    unfold Rs.bitOr
    simp
  change ({ c with guards := _ } : factory.CoordinateOperationContext α) = { c with guards := _ }
  exact congrArg (fun g => ({ c with guards := g } : factory.CoordinateOperationContext α)) this

end ProjModel.M8CompoundOps
