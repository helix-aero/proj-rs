import ProjProofs.Reals
import ProjModel.Gen.iso19111.json_read.s00
import ProjModel.Gen.iso19111.json_read.s01
import ProjModel.Gen.iso19111.json_read.s02
import ProjModel.Gen.iso19111.json_read.s04
import ProjModel.Gen.iso19111.json_read.s05
import ProjModel.Gen.iso19111.json_read.s03
import ProjModel.Gen.crs.s15

/-! # The objects the strict PROJJSON reader builds: ellipsoids, meridians, axes, frames, parameters -/

namespace ProjModel.M3JsonBuild

open ProjModel Gen.iso19111.json_read Gen.iso19111.model

local notation "Obj" => Gen.crs_text.Object

variable {α : Type} [Num α]

theorem bind_ok {ε β γ : Type} {x : Except ε β} {f : β → Except ε γ} {c : γ} (h : (x >>= f) = .ok c) :
    ∃ b, x = .ok b ∧ f b = .ok c := by
  cases x with
  | error e => cases h
  | ok b => exact ⟨b, rfl, h⟩

theorem not_invalid {β γ : Type} {i : Inhabited β} {m : String} {f : β → Except FactoryError γ} {c : γ}
    (h : (invalid (α := α) m >>= f) = .ok c) : False := by
  obtain ⟨_, k, -⟩ := bind_ok h
  cases k

theorem loop_inv {β σ ε : Type} (P : σ → Prop) (l : Array β) (a b : σ) (f : β → σ → Except ε (ForInStep σ))
    (hf : ∀ x s r, P s → f x s = .ok r → ∃ t, r = ForInStep.yield t ∧ P t) (ha : P a)
    (h : forIn l a f = .ok b) : P b := by
  rw [← Array.forIn_toList] at h
  generalize l.toList = l at h
  induction l generalizing a with
  | nil => rw [List.forIn_nil] at h; cases h; exact ha
  | cons c l ih =>
    rw [List.forIn_cons] at h
    obtain ⟨r, h1, h2⟩ := bind_ok h
    obtain ⟨t, rfl, h3⟩ := hf c a r ha h1
    exact ih t h3 h2

theorem get_value_some (o : Obj α) (k : String) (v : Gen.crs_text.Value α) (h : get_value o k = .ok v) :
    o.get k = some v := by
  unfold get_value at h
  cases e : o.get k with
  | none => rw [e] at h; cases h
  | some w => rw [e] at h; cases h; rfl

/-- An ellipsoid is read from its semi-major axis with the semi-minor one or the inverse flattening, or from its radius:
what is read is kept, and the inverse flattening is 0 only when the file says a sphere or writes 0. -/
theorem m3_build_ellipsoid (r : Reader α) (o : Obj α) (e : Ellipsoid α) (h : r.build_ellipsoid o = .ok e) :
    (get_length o "semi_major_axis" = .ok e.semi_major ∧
      ((∃ b, get_length o "semi_minor_axis" = .ok b ∧ e.semi_minor = some b ∧ e.inverse_flattening = none) ∨
       (∃ f, get_number o "inverse_flattening" = .ok f ∧ e.inverse_flattening = some f ∧ e.semi_minor = none))) ∨
    (get_length o "radius" = .ok e.semi_major ∧ e.inverse_flattening = some (0.0 : α) ∧ e.semi_minor = none) := by
  unfold Reader.build_ellipsoid at h
  obtain ⟨p, -, h⟩ := bind_ok h
  dsimp only at h
  split at h
  · obtain ⟨a, ha, h⟩ := bind_ok h
    split at h
    · obtain ⟨b, hb, h⟩ := bind_ok h
      cases h
      exact .inl ⟨ha, .inl ⟨b, hb, rfl, rfl⟩⟩
    · split at h
      · obtain ⟨b, hb, h⟩ := bind_ok h
        cases h
        exact .inl ⟨ha, .inr ⟨b, hb, rfl, rfl⟩⟩
      · cases h
  · split at h
    · obtain ⟨a, ha, h⟩ := bind_ok h
      cases h
      exact .inr ⟨ha, rfl, rfl⟩
    · cases h

/-- The longitude of a prime meridian is a number of degrees, or a value in the unit the file gives. It is never left out. -/
theorem m3_build_prime_meridian (r : Reader α) (o : Obj α) (m : PrimeMeridian α)
    (h : r.build_prime_meridian o = .ok m) :
    (∃ x, o.get "longitude" = some (.Number x) ∧ m.longitude = { value := x, unit := UnitOfMeasure.degree (α := α) }) ∨
    (∃ i, o.get "longitude" = some (.Object i) ∧ get_measure i = .ok m.longitude) := by
  unfold Reader.build_prime_meridian at h
  obtain ⟨p, -, h⟩ := bind_ok h
  obtain ⟨v, hv, h⟩ := bind_ok h
  have g := get_value_some _ _ _ hv
  dsimp only at h
  split at h
  · cases h
    exact .inl ⟨_, g, rfl⟩
  · obtain ⟨x, hx, h⟩ := bind_ok h
    cases h
    exact .inr ⟨_, g, hx⟩
  · cases h

/-- An axis has one of the directions of the standard, and its unit is the one written, or no unit when none is. -/
theorem m3_build_axis (r : Reader α) (o : Obj α) (a : Axis α) (h : r.build_axis o = .ok a) :
    (AXIS_DIRECTIONS (α := α) : Array String).contains a.direction = true ∧
    get_string o "direction" = .ok a.direction ∧ get_string o "abbreviation" = .ok a.abbreviation ∧
    get_optional_number o "minimum_value" = .ok a.minimum ∧ get_optional_number o "maximum_value" = .ok a.maximum ∧
    (a.range_meaning = none ∨ a.range_meaning = some "exact" ∨ a.range_meaning = some "wraparound") := by
  unfold Reader.build_axis at h
  simp only [bind, Except.bind, pure, Except.pure, invalid] at h
  repeat' split at h
  all_goals try cases h
  all_goals
    refine ⟨by simp_all, by assumption, by assumption, by assumption, by assumption, ?_⟩
  all_goals first
    | exact .inl rfl
    | (right; dsimp only; simp only [Option.some.injEq]; by_contra c; simp_all)

/-- A dynamic model written in the frame wins over the one of the CRS above it. -/
theorem m3_dynamic_model (r : Reader α) (o : Obj α) (h : contains o "deformation_model" = false) :
    r.dynamic_model o = .ok r.deformation_model := by
  unfold Reader.dynamic_model
  simp [h, pure, Except.pure]

theorem m3_dynamic_model_own (r : Reader α) (o : Obj α) (m : Option String) (h : r.dynamic_model o = .ok m)
    (c : contains o "deformation_model" = true) : ∃ s, get_string o "deformation_model" = .ok s ∧ m = some s := by
  unfold Reader.dynamic_model at h
  simp only [c, ite_true] at h
  obtain ⟨s, hs, h⟩ := bind_ok h
  cases h
  exact ⟨s, hs, rfl⟩

/-- A dynamic vertical frame has the epoch of the file; a static one has none, nor a deformation model. -/
theorem m3_build_vertical_frame (r : Reader α) (o : Obj α) (d : Bool) (f : VerticalReferenceFrame α)
    (h : r.build_vertical_frame o d = .ok f) :
    (d = true ∧ ∃ t, get_number o "frame_reference_epoch" = .ok t ∧ f.frame_epoch = some t) ∨
    (d = false ∧ f.frame_epoch = none ∧ f.deformation_model = none) := by
  unfold Reader.build_vertical_frame at h
  obtain ⟨p, -, h⟩ := bind_ok h
  obtain ⟨a, -, h⟩ := bind_ok h
  dsimp only at h
  split at h
  · obtain ⟨t, ht, h⟩ := bind_ok h
    obtain ⟨m, -, h⟩ := bind_ok h
    cases h
    exact .inl ⟨by assumption, t, ht, rfl⟩
  · obtain ⟨t, -, h⟩ := bind_ok h
    cases h
    exact .inr ⟨by simp_all, rfl, rfl⟩

/-- A geodetic frame has the ellipsoid of the file. Greenwich is used only when no prime meridian is written. -/
theorem m3_build_geodetic_frame (r : Reader α) (o : Obj α) (d : Bool) (f : GeodeticReferenceFrame α)
    (h : r.build_geodetic_frame o d = .ok f) :
    (∃ e, get_object o "ellipsoid" = .ok e ∧ r.build_ellipsoid e = .ok f.ellipsoid) ∧
    ((contains o "prime_meridian" = false ∧ f.prime_meridian = PrimeMeridian.greenwich (α := α)) ∨
      ∃ m, get_object o "prime_meridian" = .ok m ∧ r.build_prime_meridian m = .ok f.prime_meridian) ∧
    ((d = true ∧ ∃ t, get_number o "frame_reference_epoch" = .ok t ∧ f.frame_epoch = some t) ∨
      (d = false ∧ f.frame_epoch = none ∧ f.deformation_model = none)) := by
  unfold Reader.build_geodetic_frame at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals try cases h
  all_goals refine ⟨⟨_, by assumption, by assumption⟩, ?_, ?_⟩
  all_goals first
    | exact .inr ⟨_, by assumption, by assumption⟩
    | exact .inl ⟨by simp_all, rfl⟩
    | exact .inl ⟨by assumption, _, by assumption, rfl⟩
    | exact .inr ⟨by simp_all, rfl, rfl⟩

/-- An object without a name is refused, and the name read is the name of the identified part. -/
theorem m3_properties_name (r : Reader α) (o : Obj α) (i : Identified α) (h : r.properties o = .ok i) :
    ∃ n, get_string o "name" = .ok n ∧ r.properties_named o n = .ok i := by
  unfold Reader.properties at h
  exact bind_ok h

/-- The axis a member of `axis` is: an object that `build_axis` reads. -/
def axis_of (r : Reader α) (v : Gen.crs_text.Value α) : Except FactoryError (Axis α) :=
  match v with
  | .Object x => r.build_axis x
  | _ => invalid (α := α) "Unexpected type for value of a \"axis\" member"

/-- The system of a subtype with these axes: two or three for the ellipsoidal, Cartesian, spherical and affine ones, one for the
vertical, parametric and temporal ones, any number for the ordinal one. -/
def system_of (s : String) (axes : Array (Axis α)) : Except FactoryError (CoordinateSystem α) :=
  if s = "ordinal" then .ok (.Ordinal { identified := Identified.default' (α := α), axes := axes })
  else if s = "ellipsoidal" ∨ s = "Cartesian" ∨ s = "spherical" ∨ s = "affine" then
    if axes.size = 2 ∨ axes.size = 3 then
      if s = "ellipsoidal" then .ok (.Ellipsoidal { identified := Identified.default' (α := α), axes := axes })
      else if s = "spherical" then .ok (.Spherical { identified := Identified.default' (α := α), axes := axes })
      else if s = "Cartesian" then (CartesianCS.create_allowing_mixed_units axes).map .Cartesian
      else (CartesianCS.create_allowing_mixed_units axes).map .Affine
    else invalid (α := α) "Expected 2 or 3 axis"
  else if s = "vertical" ∨ s = "parametric" ∨ s = "TemporalDateTime" ∨ s = "TemporalCount" ∨ s = "TemporalMeasure" then
    if axes.size = 1 then
      let x := Rs.idx axes 0
      .ok (if s = "vertical" then .Vertical { identified := Identified.default' (α := α), axis := x }
        else if s = "parametric" then .Parametric { identified := Identified.default' (α := α), axis := x }
        else temporal_cs x (if s = "TemporalDateTime" then .DateTime else if s = "TemporalCount" then .Count else .Measure))
    else invalid (α := α) "Expected 1 axis"
  else invalid (α := α) "Unhandled value for subtype"

theorem loop_mapM {β σ ρ ε : Type} (g : β → Except ε σ) (l : Array β) (f : β → Option ρ × Array σ → Except ε (ForInStep (Option ρ × Array σ)))
    (hf : ∀ x s, f x s = (g x).map fun y => ForInStep.yield (none, s.2.push y)) :
    ∀ a : Array σ, (forIn l (none, a) f : Except ε _) = (l.toList.mapM g).map fun y => (none, a ++ y.toArray) := by
  intro a
  rw [← Array.forIn_toList]
  generalize l.toList = l
  induction l generalizing a with
  | nil => simp [pure, Except.pure, Except.map]
  | cons c l ih =>
    rw [List.forIn_cons, hf, List.mapM_cons]
    cases g c with
    | error e => rfl
    | ok y =>
      show (forIn l (none, a.push y) f : Except ε _) = _
      rw [ih]
      cases l.mapM g with
      | error e => rfl
      | ok z => simp [bind, Except.bind, pure, Except.pure, Except.map]

set_option maxHeartbeats 4000000 in
/-- What `coordinate_system` gives, for every object: the subtype, then the axes in the order of the file, then the system of that
subtype; the refusals are the ones of `system_of`, of a member of `axis` that is not an object and of `axis` that is not a list. -/
theorem m3_build_cs (r : Reader α) (o : Obj α) : r.build_cs o = (do
    let s ← get_string o "subtype"
    let v ← get_value o "axis"
    match v with
    | .Array items => do
      let axes ← items.toList.mapM (axis_of r)
      system_of s axes.toArray
    | _ => invalid (α := α) "Unexpected type for value of \"axis\"") := by
  unfold Reader.build_cs
  cases get_string o "subtype" with
  | error e => rfl
  | ok s =>
  cases get_value o "axis" with
  | error e => rfl
  | ok v =>
  cases v with
  | Array items =>
    simp only [bind, Except.bind]
    rw [loop_mapM (axis_of r) items _ (by
      intro x s
      cases x with
      | Object x =>
        simp only [axis_of]
        cases r.build_axis x <;> rfl
      | _ => rfl)]
    cases items.toList.mapM (axis_of r) with
    | error e => rfl
    | ok l =>
      simp only [Except.map, Array.empty_append]
      generalize l.toArray = a
      have e1 : (Int.ofNat a.size = (1 : Int)) = (a.size = 1) := by simp only [Int.ofNat_eq_natCast, eq_iff_iff]; omega
      have e2 : (Int.ofNat a.size = (2 : Int) ∨ Int.ofNat a.size = (3 : Int)) = (a.size = 2 ∨ a.size = 3) := by
        simp only [Int.ofNat_eq_natCast, eq_iff_iff]; omega
      simp only [e1, e2]
      by_cases h1 : s = "ellipsoidal"
      · subst h1; by_cases n2 : a.size = 2 ∨ a.size = 3 <;> simp [n2, system_of]; rfl
      by_cases h2 : s = "Cartesian"
      · subst h2
        by_cases n2 : a.size = 2 ∨ a.size = 3 <;> simp [n2, system_of]
        cases CartesianCS.create_allowing_mixed_units a <;> rfl
      by_cases h3 : s = "spherical"
      · subst h3; by_cases n2 : a.size = 2 ∨ a.size = 3 <;> simp [n2, system_of]; rfl
      by_cases h4 : s = "affine"
      · subst h4
        by_cases n2 : a.size = 2 ∨ a.size = 3 <;> simp [n2, system_of]
        cases CartesianCS.create_allowing_mixed_units a <;> rfl
      by_cases h5 : s = "ordinal"
      · subst h5; simp [system_of]; rfl
      by_cases h6 : s = "vertical" ∨ s = "parametric" ∨ s = "TemporalDateTime" ∨ s = "TemporalCount" ∨ s = "TemporalMeasure"
      · by_cases n1 : a.size = 1 <;> rcases h6 with rfl | rfl | rfl | rfl | rfl <;> simp [n1, system_of] <;> rfl
      · simp only [not_or] at h6
        simp [h1, h2, h3, h4, h5, h6, system_of]
  | _ => rfl
theorem m3_coordinate_system_from_json (t : String) (c : CoordinateSystem α)
    (h : coordinate_system_from_json t = .ok c) :
    ∃ o, Gen.crs_text.parse_json (α := α) t = .ok (.Object o) ∧ get_string o "type" = .ok "CoordinateSystem" ∧
      Reader.build_cs { db := none, deformation_model := none } o = .ok c := by
  unfold coordinate_system_from_json at h
  obtain ⟨v, hv, h⟩ := bind_ok h
  dsimp only at h
  split at h
  · next o =>
    obtain ⟨s, hs, h⟩ := bind_ok h
    split at h
    · cases h
    next k =>
    refine ⟨o, ?_, by rw [hs]; simpa using k, h⟩
    cases e : Gen.crs_text.parse_json (α := α) t with
    | error x => rw [e] at hv; cases hv
    | ok w => rw [e] at hv; cases hv; rfl
  · cases h

private theorem either {β : Type} {c : Prop} [Decidable c] {a b x : β} (h : (if c then a else b) = x) : (c ∧ a = x) ∨ (¬ c ∧ b = x) := by
  by_cases k : c
  · exact .inl ⟨k, by rwa [if_pos k] at h⟩
  · exact .inr ⟨k, by rwa [if_neg k] at h⟩

/-- The value of a parameter is the one of the file: an integer for the EPSG code of an interpolation or horizontal CRS (parameters 1048
and 1037), else a file name or a measure. -/
theorem m3_build_parameter (r : Reader α) (o : Obj α) (p : Parameter α) (h : r.build_parameter o = .ok p) :
    (∃ n, get_integer o "value" = .ok n ∧ p.value = .Integer n ∧
      ((p.code_space = "EPSG" ∧ (p.code = "1048" ∨ p.code = "1037")) ∨
        p.name = "EPSG code for Interpolation CRS" ∨ p.name = "EPSG code for Horizontal CRS")) ∨
    (∃ s, o.get "value" = some (.String s) ∧ p.value = .Filename s) ∨
    (∃ m, get_measure o = .ok m ∧ p.value = .Measure m) := by
  unfold Reader.build_parameter at h
  obtain ⟨i, -, h⟩ := bind_ok h
  dsimp only at h
  rcases either h with ⟨k, h⟩ | ⟨-, h⟩
  · obtain ⟨n, hn, h⟩ := bind_ok h
    cases h
    rw [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at k
    refine .inl ⟨n, hn, rfl, ?_⟩
    rcases k with ⟨a, b⟩ | b
    · left
      refine ⟨a, ?_⟩
      split at b
      · next e => exact .inl e
      · next e => exact .inr e
      · cases b
    · right
      split at b
      · next e => exact .inl e
      · next e => exact .inr e
      · cases b
  · split at h
    · next s hs =>
      cases h
      exact .inr (.inl ⟨s, hs, rfl⟩)
    · obtain ⟨m, hm, h⟩ := bind_ok h
      cases h
      exact .inr (.inr ⟨m, hm, rfl⟩)

end ProjModel.M3JsonBuild
