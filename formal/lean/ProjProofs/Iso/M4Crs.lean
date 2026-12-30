import ProjProofs.Reals
import ProjModel.Gen.iso19111.wkt_import.s02
import ProjModel.Gen.iso19111.wkt_import.s03

/-! # The reader of WKT: what it does to a CRS already read

A bound CRS wraps another one: `wrap l c` is `c` inside the bound CRSs of `l`. -/

namespace ProjModel.M4Crs

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.wkt_import

variable {α : Type} [Num α]
set_option linter.unusedSectionVars false

/-- `c` as the source of the bound CRSs of `l`, the first one outside. -/
def wrap (l : List (BoundCRS α)) (c : Crs α) : Crs α :=
  l.foldr (fun b c => .Bound { b with source := c }) c

/-- One function through any number of bound CRSs, as deep as the program goes. -/
theorem through {β : Type} (once : (Crs α → β) → Crs α → β) (deep : Nat → Crs α → β)
    (hd : ∀ n, deep (n + 1) = once (deep n))
    (hb : ∀ r b, once r (.Bound b) = r b.source)
    (c : Crs α) (v : β) (hc : ∀ r, once r c = v) :
    ∀ (l : List (BoundCRS α)) (n : Nat), l.length < n → deep n (wrap l c) = v := by
  intro l
  induction l with
  | nil => intro n hn; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn); rw [Nat.succ_eq_add_one, hd]; exact hc _
  | cons b l ih =>
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hn))
    rw [Nat.succ_eq_add_one, hd]
    show once _ (.Bound { b with source := wrap l c }) = v
    rw [hb]
    exact ih m (by simpa using hn)

theorem through_map (once : (Crs α → Crs α) → Crs α → Crs α) (deep : Nat → Crs α → Crs α)
    (hd : ∀ n, deep (n + 1) = once (deep n))
    (hb : ∀ r b, once r (.Bound b) = .Bound { b with source := r b.source })
    (c v : Crs α) (hc : ∀ r, once r c = v) :
    ∀ (l : List (BoundCRS α)) (n : Nat), l.length < n → deep n (wrap l c) = wrap l v := by
  intro l
  induction l with
  | nil => intro n hn; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn); rw [Nat.succ_eq_add_one, hd]; exact hc _
  | cons b l ih =>
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hn))
    rw [Nat.succ_eq_add_one, hd]
    show once _ (.Bound { b with source := wrap l c }) = .Bound { b with source := wrap l v }
    rw [hb]
    simp only
    rw [ih m (by simpa using hn)]

/-- `projected_of` finds the projected CRS inside any number (up to `loopFuel`) of bound CRSs. -/
theorem m4_projected_of (l : List (BoundCRS α)) (p : ProjectedCRS α) (h : l.length ≤ Rs.loopFuel) :
    projected_of (α := α) (wrap l (.Projected p)) = some p :=
  through (projected_of.once (α := α)) (projected_of.deep (α := α)) (fun _ => rfl) (fun _ _ => rfl) _ _
    (fun _ => rfl) l (Rs.loopFuel + 1) (Nat.lt_succ_of_le h)

/-- `horizontal_geographic` finds the geographic CRS inside bound CRSs: itself, or the base of a projected CRS. -/
theorem m4_horizontal_geographic (l : List (BoundCRS α)) (g : GeographicCRS α) (h : l.length ≤ Rs.loopFuel) :
    horizontal_geographic (α := α) (wrap l (.Geographic g)) = some g ∧
    horizontal_geographic (α := α) (wrap l (.Geodetic (.Geographic g))) = some g ∧
    ∀ p : ProjectedCRS α, p.base = .Geographic g →
      horizontal_geographic (α := α) (wrap l (.Projected p)) = some g := by
  refine ⟨?_, ?_, fun p hp => ?_⟩ <;>
    refine through (horizontal_geographic.once (α := α)) (horizontal_geographic.deep (α := α)) (fun _ => rfl)
      (fun _ _ => rfl) _ _ (fun _ => ?_) l (Rs.loopFuel + 1) (Nat.lt_succ_of_le h)
  · rfl
  · rfl
  · simp only [horizontal_geographic.once, ProjectedCRS.base_crs, hp]

/-- The height axis added to a geographic CRS of two axes, inside bound CRSs: third axis, new name, nothing else. -/
theorem m4_add_height_axis (l : List (BoundCRS α)) (g : GeographicCRS α) (a : Axis α) (name : String)
    (h : l.length ≤ Rs.loopFuel) (h2 : g.coordinate_system.axes.size = 2) (hn : name ≠ "") :
    add_height_axis (α := α) (wrap l (.Geographic g)) a name = wrap l (.Geographic
      { g with identified := { g.identified with name := name },
               coordinate_system := { g.coordinate_system with axes := g.coordinate_system.axes.push a } }) := by
  refine through_map (fun r c => add_height_axis.once (α := α) (fun c _ _ => r c) c a name)
    (fun n c => add_height_axis.deep (α := α) n c a name) (fun _ => rfl) (fun _ _ => rfl) _ _ (fun _ => ?_) l
    (Rs.loopFuel + 1) (Nat.lt_succ_of_le h)
  simp [add_height_axis.once, h2, hn, String.isEmpty_iff]

/-- A CRS that has three axes already does not get a fourth one; without a new name it does not change at all. -/
theorem m4_add_height_axis_three (l : List (BoundCRS α)) (g : GeographicCRS α) (a : Axis α)
    (h : l.length ≤ Rs.loopFuel) (h3 : g.coordinate_system.axes.size ≠ 2) :
    add_height_axis (α := α) (wrap l (.Geographic g)) a "" = wrap l (.Geographic g) := by
  refine through_map (fun r c => add_height_axis.once (α := α) (fun c _ _ => r c) c a "")
    (fun n c => add_height_axis.deep (α := α) n c a "") (fun _ => rfl) (fun _ _ => rfl) _ _ (fun _ => ?_) l
    (Rs.loopFuel + 1) (Nat.lt_succ_of_le h)
  have : ¬ ((g.coordinate_system.axes.size : Int) = 2) := by exact_mod_cast h3
  simp [add_height_axis.once, this]

/-- The compound CRS a horizontal CRS comes from is noted on the horizontal CRS, inside bound CRSs; nothing else. -/
theorem m4_attach_compound (l : List (BoundCRS α)) (c : CompoundCRS α) (h : l.length ≤ Rs.loopFuel) :
    (∀ g : GeographicCRS α, attach_compound (α := α) (wrap l (.Geographic g)) c =
      wrap l (.Geographic { g with identified := { g.identified with original_compound := some c } })) ∧
    ∀ p : ProjectedCRS α, attach_compound (α := α) (wrap l (.Projected p)) c =
      wrap l (.Projected { p with identified := { p.identified with original_compound := some c } }) := by
  refine ⟨fun g => ?_, fun p => ?_⟩ <;>
    exact through_map (fun r x => attach_compound.once (α := α) (fun x _ => r x) x c)
      (fun n x => attach_compound.deep (α := α) n x c) (fun _ => rfl) (fun _ _ => rfl) _ _ (fun _ => rfl) l
      (Rs.loopFuel + 1) (Nat.lt_succ_of_le h)

/-- The mark "WKT 1 with an ellipsoidal height is allowed" is put on the CRS inside the bound CRSs; nothing else. -/
theorem m4_set_nonconformant (l : List (BoundCRS α)) (h : l.length ≤ Rs.loopFuel) :
    (∀ g : GeographicCRS α, set_nonconformant (α := α) (wrap l (.Geographic g)) =
      wrap l (.Geographic { g with identified := { g.identified with allow_non_conformant_wkt1 := true } })) ∧
    ∀ p : ProjectedCRS α, set_nonconformant (α := α) (wrap l (.Projected p)) =
      wrap l (.Projected { p with identified := { p.identified with allow_non_conformant_wkt1 := true } }) := by
  refine ⟨fun g => ?_, fun p => ?_⟩ <;>
    exact through_map (set_nonconformant.once (α := α)) (set_nonconformant.deep (α := α)) (fun _ => rfl)
      (fun _ _ => rfl) _ _ (fun _ => rfl) l (Rs.loopFuel + 1) (Nat.lt_succ_of_le h)

/-- The default height axis is in metres for a geographic CRS, and in the unit of the first axis for a projected one. -/
theorem m4_default_up_axis (l : List (BoundCRS α)) (h : l.length ≤ Rs.loopFuel) :
    (∀ g : GeographicCRS α, default_up_axis (α := α) (wrap l (.Geographic g)) =
      Axis.new (α := α) "Ellipsoidal height" "h" "up" (UnitOfMeasure.metre (α := α))) ∧
    ∀ (p : ProjectedCRS α) (a : Axis α), Rs.getO p.coordinate_system.axes 0 = some a →
      default_up_axis (α := α) (wrap l (.Projected p)) = Axis.new (α := α) "Ellipsoidal height" "h" "up" a.unit := by
  refine ⟨fun g => ?_, fun p a ha => ?_⟩ <;>
    refine through (default_up_axis.once (α := α)) (default_up_axis.deep (α := α)) (fun _ => rfl) (fun _ _ => rfl) _ _
      (fun _ => ?_) l (Rs.loopFuel + 1) (Nat.lt_succ_of_le h)
  · rfl
  · simp only [default_up_axis.once, CartesianCS.axes', ProjectedCRS.coordinate_system', ha]
    rfl

/-! ## Compound CRSs and steps of a chain -/

/-- `derived_projected` looks at the first component of a compound CRS, and nowhere else. -/
theorem m4_derived_projected (c : CompoundCRS α) (p : ProjectedCRS α)
    (h : Rs.getO c.components 0 = some (.Projected p)) :
    derived_projected (α := α) (.Compound c) = some p ∧ derived_projected (α := α) (.Projected p) = some p ∧
      leading_crs (α := α) (.Compound c) = .Projected p := by
  refine ⟨?_, rfl, ?_⟩
  · simp only [derived_projected, CompoundCRS.components', h]
  · simp only [leading_crs, CompoundCRS.components', h, Option.getD_some]

/-- The ends of a conversion of a chain are the two given; its method and its parameters stay. -/
theorem m4_set_operation_crss (c : Conversion α) (s t : Crs α) :
    let o := set_operation_crss (α := α) (.Conversion c) s t
    CoordinateOperation.source_crs (α := α) o = some s ∧ CoordinateOperation.target_crs (α := α) o = some t ∧
      o = .Conversion { c with source := some s, target := some t } := ⟨rfl, rfl, rfl⟩

/-- An operation that is not a conversion keeps its own ends. -/
theorem m4_set_operation_crss_other (o : CoordinateOperation α) (s t : Crs α) (h : ∀ c, o ≠ .Conversion c) :
    set_operation_crss (α := α) o s t = o := by
  cases o with
  | Conversion c => exact absurd rfl (h c)
  | Transformation t => rfl
  | Concatenated t => rfl

/-- A step taken backwards has the ends of the step, swapped. -/
theorem m4_effective (o : CoordinateOperation α) :
    effective (α := α) { operation := o, reverse := true } = (effective (α := α) { operation := o, reverse := false }).swap :=
  rfl

/-- A bare reversal of axes is a conversion without ends whose method is EPSG 9843 or 9844. -/
theorem m4_bare_reversal (o : CoordinateOperation α) : is_bare_axis_order_reversal (α := α) o = true ↔
    ∃ c, o = .Conversion c ∧ c.source = none ∧ c.target = none ∧ (c.method.epsg_text = "9843" ∨ c.method.epsg_text = "9844") := by
  cases o with
  | Transformation t => simp [is_bare_axis_order_reversal]
  | Concatenated t => simp [is_bare_axis_order_reversal]
  | Conversion c =>
    simp only [is_bare_axis_order_reversal, Conversion.source_crs, Conversion.target_crs, OperationMethod.code',
      Conversion.method', CoordinateOperation.Conversion.injEq, exists_eq_left', Bool.and_eq_true,
      Option.isNone_iff_eq_none, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    split <;> simp_all

/-- Once the ends are set, the reversal is no longer bare: it is set once. -/
theorem m4_bare_reversal_once (o : CoordinateOperation α) (s t : Crs α) :
    is_bare_axis_order_reversal (α := α) (set_operation_crss (α := α) o s t) = false := by
  cases o <;> rfl

/-! ## Heights -/

/-- A geographic CRS and an ellipsoidal height give the axes of the first, then the height in the unit of the second,
downward when the second is. -/
theorem m4_promote_height (g : GeographicCRS α) (v : VerticalCRS α) :
    (promote_ellipsoidal_height (α := α) g v).coordinate_system.axes = g.coordinate_system.axes.push
      (if v.coordinate_system.axis.direction = "down" then
        Axis.new (α := α) "Ellipsoidal depth" "d" "down" v.coordinate_system.axis.unit
      else Axis.new (α := α) "Ellipsoidal height" "h" "up" v.coordinate_system.axis.unit) ∧
    (promote_ellipsoidal_height (α := α) g v).identified = g.identified ∧
    (promote_ellipsoidal_height (α := α) g v).datum = g.datum := by
  unfold promote_ellipsoidal_height
  refine ⟨?_, rfl, rfl⟩
  by_cases h : v.coordinate_system.axis.direction = "down" <;> simp [Id.run, Axis.direction', Axis.unit', h] <;> rfl

theorem m4_promote_projected_height (p : ProjectedCRS α) (v : VerticalCRS α) :
    (promote_projected_height (α := α) p v).coordinate_system.axes = p.coordinate_system.axes.push
      (if v.coordinate_system.axis.direction = "down" then
        Axis.new (α := α) "Ellipsoidal depth" "d" "down" v.coordinate_system.axis.unit
      else Axis.new (α := α) "Ellipsoidal height" "h" "up" v.coordinate_system.axis.unit) ∧
    (promote_projected_height (α := α) p v).base = p.base ∧
    (promote_projected_height (α := α) p v).conversion = p.conversion := by
  unfold promote_projected_height
  refine ⟨?_, rfl, rfl⟩
  by_cases h : v.coordinate_system.axis.direction = "down" <;> simp [Id.run, Axis.direction', Axis.unit', h] <;> rfl

/-! ## The object read -/

/-- An object gives at most one kind of CRS: what is projected is neither geographic, vertical, compound nor bound. -/
theorem m4_object_kinds (o : WktObject α) (p : ProjectedCRS α) (h : WktObject.projected (α := α) o = some p) :
    WktObject.crs (α := α) o = some (.Projected p) ∧ WktObject.geographic (α := α) o = none ∧
      WktObject.vertical (α := α) o = none ∧ WktObject.compound (α := α) o = none ∧
      WktObject.bound (α := α) o = none ∧ WktObject.geodetic_crs (α := α) o = none := by
  cases o with
  | Crs c => cases c <;> simp_all [WktObject.projected, WktObject.crs, WktObject.geographic, WktObject.vertical,
      WktObject.compound, WktObject.bound, WktObject.geodetic_crs]
  | _ => simp [WktObject.projected] at h

end ProjModel.M4Crs
