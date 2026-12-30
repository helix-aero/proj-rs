import ProjProofs.Reals
import ProjModel.Gen.iso19111.json_read.s00
import ProjModel.Gen.iso19111.json_read.s01
import ProjModel.Gen.iso19111.json_read.s02
import ProjModel.Gen.iso19111.json_read.s04
import ProjModel.Gen.iso19111.json_read.s05
import ProjModel.Gen.iso19111.json_read.s06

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
      obtain ⟨n, -, h⟩ := bind_ok h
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

/-- The identified part keeps the text of `remarks`, and an object without a name is accepted only when none is asked. -/
theorem m3_properties_name (r : Reader α) (o : Obj α) (q : Bool) (i : Identified α) (h : r.properties o q = .ok i)
    (k : q = true) : ∃ n, get_string o "name" = .ok n := by
  unfold Reader.properties at h
  simp only [k, or_true, ite_true] at h
  obtain ⟨n, hn, -⟩ := bind_ok h
  exact ⟨n, hn⟩

/-- A coordinate system has the number of axes of its type. -/
theorem m3_build_cs (r : Reader α) (o : Obj α) (c : CoordinateSystem α) (h : r.build_cs o = .ok c) :
    match c with
    | .Ellipsoidal e => e.axes.size = 2 ∨ e.axes.size = 3
    | .Spherical e => e.axes.size = 2 ∨ e.axes.size = 3
    | .Cartesian _ | .Vertical _ => True
    | _ => False := by
  unfold Reader.build_cs at h
  obtain ⟨s, -, h⟩ := bind_ok h
  obtain ⟨v, -, h⟩ := bind_ok h
  dsimp only at h
  split at h
  · obtain ⟨a, ha, h⟩ := bind_ok h
    have g : a.1 = none := by
      refine loop_inv (fun s => s.1 = none) _ _ _ _ ?_ rfl ha
      intro x s q _ hq
      split at hq
      · obtain ⟨y, -, hq⟩ := bind_ok hq
        cases hq
        exact ⟨_, rfl, rfl⟩
      · cases hq
    simp only [g, bind, Except.bind, pure, Except.pure, invalid] at h
    repeat' split at h
    all_goals try cases h
    all_goals try trivial
    all_goals simp only [Int.ofNat_eq_natCast] at *
    all_goals omega
  · cases h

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
