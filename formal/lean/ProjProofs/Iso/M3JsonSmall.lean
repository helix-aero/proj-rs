import ProjProofs.Reals
import ProjModel.Gen.iso19111.json.s00
import ProjModel.Gen.iso19111.json.s01
import ProjModel.Gen.iso19111.json.s02
import ProjModel.Gen.iso19111.json.s03
import ProjModel.Gen.iso19111.json.s04
import ProjModel.Gen.iso19111.json.s06

/-!
Small functions of `src/iso19111/json.rs`: where an `id` is written, the lenient reader of units, axes and
coordinate systems, and the arguments of the `AUTO` codes.
-/

namespace ProjModel.M3JsonSmall

open Gen.iso19111.json Gen.iso19111.model

variable {α : Type} [Num α]

/-! ### Where an `id` is written -/

theorem m3_ident_has (i : Array Identifier) : ident (α := α) i = Ident.Has ↔ i.size ≠ 0 := by
  unfold ident
  split <;> simp_all [Array.isEmpty_iff]

theorem m3_code_ident_has (s : String) : code_ident (α := α) s = Ident.Has ↔ s ≠ "" := by
  unfold code_ident
  split <;> simp_all [String.isEmpty_iff]

theorem m3_chain_of (i : Ident) : chain_of (α := α) i = Chain.Has ↔ i = Ident.Has := by
  unfold chain_of
  split <;> simp_all

/-- Below an object that has an `id`, only an object whose `id` is asked for writes its own. -/
theorem m3_place_inside (p : Chain) (i : Ident) (a : Allow) :
    (Place.inside (α := α) p i a).id_out = true ↔ a = Allow.Asked ∨ p = Chain.Clear := by
  unfold Place.inside
  simp

/-- Once an ancestor or the object itself has an `id`, the whole branch below knows it. -/
theorem m3_place_inside_chain (p : Chain) (i : Ident) (a : Allow) :
    (Place.inside (α := α) p i a).chain = Chain.Has ↔ p = Chain.Has ∨ i = Ident.Has := by
  unfold Place.inside chain_of
  dsimp only
  repeat' split
  all_goals simp_all

theorem m3_place_top (i : Ident) :
    (Place.top' (α := α) i).id_out = true ∧ ((Place.top' (α := α) i).chain = Chain.Has ↔ i = Ident.Has) := by
  refine ⟨rfl, ?_⟩
  exact m3_chain_of (α := α) i

theorem m3_write_id_if_silent (w : Writer) (p : Place) (i : Array Identifier)
    (db : Gen.iso19111.factory.DatabaseContext α) (h : p.id_out = false) : write_id_if w p i db = w := by
  unfold write_id_if
  simp [Id.run, pure, h]

/-! ### Comparison of tokens -/

theorem m3_same_token_refl (a : String) : same_token (α := α) a a = true := by
  unfold same_token; simp

theorem m3_same_token_symm (a b : String) : same_token (α := α) a b = same_token (α := α) b a := by
  unfold same_token
  simp only [decide_eq_decide]
  exact eq_comm

theorem m3_same_token_trans (a b c : String) (h : same_token (α := α) a b = true)
    (k : same_token (α := α) b c = true) : same_token (α := α) a c = true := by
  unfold same_token at *
  simp only [decide_eq_true_eq] at *
  exact h.trans k

theorem m3_is_integer_token (t : String) :
    is_integer_token (α := α) t = true ↔ t ≠ "" ∧ (∀ c ∈ Rs.chars t, Rs.isDigit (Rs.cp c) = true) ∧
      (t = "0" ∨ Rs.startsWith t (Rs.pChar '0') = false) := by
  unfold is_integer_token
  rw [Bool.and_eq_true, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem]
  simp [and_assoc]

/-- A number token without a point is an integer token, its sign aside. -/
theorem m3_is_number_token (t : String) (h : is_number_token (α := α) t = true)
    (n : Rs.splitOnce ((Rs.stripPrefix t (Rs.pChar '-')).getD t) (Rs.pChar '.') = none) :
    is_integer_token (α := α) ((Rs.stripPrefix t (Rs.pChar '-')).getD t) = true := by
  unfold is_number_token at h
  simp only [n] at h
  exact h

/-! ### Layout settings -/

theorem m3_with_indent_width (f : JsonFormat) (n : ℤ) :
    (JsonFormat.with_indent_width (α := α) f n).indent_width = n ∧
    (JsonFormat.with_indent_width (α := α) f n).lines = f.lines ∧
    (JsonFormat.with_indent_width (α := α) f n).schema = f.schema := ⟨rfl, rfl, rfl⟩

theorem m3_with_schema (f : JsonFormat) (s : String) :
    (JsonFormat.with_schema (α := α) f s).schema = s ∧
    (JsonFormat.with_schema (α := α) f s).lines = f.lines ∧
    (JsonFormat.with_schema (α := α) f s).indent_width = f.indent_width := ⟨rfl, rfl, rfl⟩

/-! ### Required keys -/

theorem m3_required_ok (o : Gen.crs_text.Object α) (k : String) (v : Gen.crs_text.Value α) :
    required o k = .ok v ↔ Gen.crs_text.Object.get (α := α) o k = some v := by
  unfold required Rs.okOr
  cases Gen.crs_text.Object.get (α := α) o k <;> simp

theorem m3_required_str_ok (o : Gen.crs_text.Object α) (k s : String) :
    required_str o k = .ok s ↔ ∃ v, Gen.crs_text.Object.get (α := α) o k = some v ∧
      Gen.crs_text.Value.as_str (α := α) v = some s := by
  unfold required_str required Rs.okOr
  cases Gen.crs_text.Object.get (α := α) o k with
  | none => simp [bind, Except.bind]
  | some v => cases h : Gen.crs_text.Value.as_str (α := α) v <;> simp [bind, Except.bind, h]

theorem m3_child_object_ok (o r : Gen.crs_text.Object α) (k : String) :
    child_object o k = .ok r ↔ ∃ v, Gen.crs_text.Object.get (α := α) o k = some v ∧
      Gen.crs_text.Value.as_object (α := α) v = some r := by
  unfold child_object required Rs.okOr
  cases Gen.crs_text.Object.get (α := α) o k with
  | none => simp [bind, Except.bind]
  | some v => cases h : Gen.crs_text.Value.as_object (α := α) v <;> simp [bind, Except.bind, h]

theorem m3_require_database (db : Option (Gen.iso19111.factory.DatabaseContext α)) :
    (∃ x, require_database db = .ok x) ↔ db.isSome = true := by
  unfold require_database Rs.okOr
  cases db <;> simp

/-! ### Units and axes -/

theorem m3_auto_unit (c : ℤ) : (∃ u, auto_unit (α := α) c = .ok u) ↔ c = 9001 ∨ c = 9002 ∨ c = 9003 := by
  unfold auto_unit
  split <;> simp_all

theorem m3_unit_kind_name (s : String) : unit_kind_name (α := α) s = UnitKind.Unknown ↔
    s ≠ "LinearUnit" ∧ s ≠ "AngularUnit" ∧ s ≠ "ScaleUnit" ∧ s ≠ "TimeUnit" ∧ s ≠ "ParametricUnit" := by
  unfold unit_kind_name
  split <;> simp_all

/-- A unit with its own name keeps the name and the factor of the file. -/
theorem m3_read_unit (o : Gen.crs_text.Object α) (n : String) (f : α)
    (hn : (Gen.crs_text.Object.get (α := α) o "name").bind (Gen.crs_text.Value.as_str (α := α)) = some n)
    (hf : (Gen.crs_text.Object.get (α := α) o "conversion_factor").bind (Gen.crs_text.Value.as_f64 (α := α)) = some f)
    (h1 : Rs.eqIgnoreCase n "degree" = false) (h2 : Rs.eqIgnoreCase n "metre" = false)
    (h3 : Rs.eqIgnoreCase n "meter" = false) (h4 : Rs.eqIgnoreCase n "unity" = false) :
    ∃ u, read_unit o = .ok u ∧ u.name = n ∧ u.factor = f := by
  unfold read_unit
  simp [hn, hf, h1, h2, h3, h4, pure, Except.pure]

theorem m3_named_unit_total (n : String) (f : Option α) : ∃ u, named_unit n f = .ok u := by
  unfold named_unit
  simp only [pure, Except.pure]
  repeat' split
  all_goals exact ⟨_, rfl⟩

theorem m3_one_axis (a : Array (Axis α)) : (∃ x, one_axis a = .ok x) ↔ a.size = 1 := by
  unfold one_axis
  simp only [pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  split <;> simp_all

theorem m3_temporal_cs (a : Array (Axis α)) (k : Gen.iso19111.niche.TemporalCsKind)
    (c : Gen.iso19111.niche.TemporalCS α) (h : temporal_cs a k = .ok c) : a.size = 1 ∧ c.kind = k := by
  unfold temporal_cs at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  next v hv => cases h; exact ⟨(m3_one_axis a).1 ⟨_, hv⟩, rfl⟩

/-- An ellipsoidal coordinate system read from PROJJSON has 2 or 3 axes. -/
theorem m3_read_ellipsoidal_cs (o : Gen.crs_text.Object α) (c : EllipsoidalCS α)
    (h : read_ellipsoidal_cs o = .ok c) :
    c.axes.size = 2 ∨ c.axes.size = 3 := by
  unfold read_ellipsoidal_cs at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals cases h
  · next k => simp at k; rcases k with k | k <;> [left; right] <;> (dsimp only; omega)
  all_goals exact .inl rfl

theorem m3_read_coordinate_system_ellipsoidal (o : Gen.crs_text.Object α) (e : EllipsoidalCS α)
    (h : read_coordinate_system o = .ok (CoordinateSystem.Ellipsoidal e)) : e.axes.size = 2 ∨ e.axes.size = 3 := by
  unfold read_coordinate_system at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals cases h
  next k =>
  dsimp only
  by_contra c
  exact k ⟨fun q => c (.inl (by simp at q; omega)), fun q => c (.inr (by simp at q; omega))⟩

theorem m3_geographic_dimension (c : Crs α) (n : ℤ) (h : geographic_dimension c = some n) :
    ∃ g, (c = Crs.Geographic g ∨ c = Crs.Geodetic (GeodeticCRS.Geographic g)) ∧ n = g.coordinate_system.axes.size := by
  unfold geographic_dimension at h
  split at h
  · cases h; exact ⟨_, .inl rfl, rfl⟩
  · cases h; exact ⟨_, .inr rfl, rfl⟩
  · cases h

theorem m3_dynamic_model_static (d : GeodeticReferenceFrame α)
    (h : GeodeticReferenceFrame.frame_reference_epoch (α := α) d = none) : dynamic_model (some d) = none := by
  unfold dynamic_model
  simp [h]

/-- A parameter without a unit of its own takes the metre, the degree or 1: never a unit of time or no unit. -/
theorem m3_parameter_unit (m : Gen.iso19111.parammap.MethodMap) (n : String) (i : Option Identifier)
    (u : UnitOfMeasure α) (h : parameter_unit m n i = .ok u) :
    u = UnitOfMeasure.metre (α := α) ∨ u = UnitOfMeasure.degree (α := α) ∨ u = UnitOfMeasure.unity (α := α) := by
  unfold parameter_unit at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals cases h
  all_goals simp

theorem m3_read_cs_object (o : Gen.crs_text.Object α) (c : CoordinateSystem α) (h : read_cs_object o = .ok c) :
    ∃ r, child_object o "coordinate_system" = .ok r ∧ read_coordinate_system r = .ok c := by
  unfold read_cs_object at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  next v hv => exact ⟨v, hv, h⟩

/-- The interpolation CRS is written as an `EPSG` integer parameter, 1037 for the method 1046 and 1048 for the others. -/
theorem m3_interpolation_parameter (c : Conversion α) (p : Parameter α) (h : interpolation_parameter c = some p) :
    p.code_space = "EPSG" ∧ (p.code = "1037" ∨ p.code = "1048") ∧ ∃ n, p.value = ParameterValue.Integer n := by
  unfold interpolation_parameter at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨c', -, h⟩ := h
  split at h
  · simp at h
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨n, -, h⟩ := h
    split at h <;> (injection h with h; subst h; simp)

/-- Only the methods 1068, 1069 and 1104 of EPSG rename a vertical CRS. -/
theorem m3_vertical_renamed (b u : String) (m : OperationMethod α)
    (h : m.epsg_number ≠ 1068 ∧ m.epsg_number ≠ 1069 ∧ m.epsg_number ≠ 1104) : vertical_renamed b m u = none := by
  unfold vertical_renamed
  simp only [Id.run, pure, bind]
  split
  · rename_i k; exact absurd k (by first | exact h.1 | exact h.2.1 | exact h.2.2)
  all_goals first | rfl | (rename_i k; exact absurd k (by first | exact h.1 | exact h.2.1 | exact h.2.2))

/-! ### `AUTO` codes -/

theorem m3_auto_arguments_size (m : ℤ) (p : Array String) (r : ℤ × α × α) (h : auto_arguments m p = .ok r) :
    p.size = 4 ∨ p.size = 3 ∨ (p.size = 2 ∧ m = 42005) := by
  unfold auto_arguments at h
  by_contra c
  simp only [not_or, not_and] at c
  obtain ⟨c1, c2, c3⟩ := c
  have e1 : ¬ Int.ofNat p.size = 4 := by simp; omega
  have e2 : ¬ Int.ofNat p.size = 3 := by simp; omega
  have e3 : ¬ (Int.ofNat p.size = 2 ∧ m = 42005) := by
    rintro ⟨x, y⟩; exact c3 (by simp at x; omega) y
  simp only [e1, e2, e3, false_and, ite_false, throw, throwThe, MonadExceptOf.throw] at h
  cases h

/-- Without a unit code, the unit is the metre (9001). -/
theorem m3_auto_arguments_metre (m : ℤ) (p : Array String) (r : ℤ × α × α) (h : auto_arguments m p = .ok r)
    (s : p.size = 2 ∨ (p.size = 3 ∧ m ≠ 42005)) : r.1 = 9001 := by
  unfold auto_arguments at h
  have e1 : ¬ Int.ofNat p.size = 4 := by simp; omega
  have e2 : ¬ (Int.ofNat p.size = 3 ∧ m = 42005) := by
    rintro ⟨x, y⟩
    rcases s with s | ⟨_, s⟩
    · simp at x; omega
    · exact s y
  simp only [e1, e2, ite_false, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals cases h
  all_goals rfl

theorem m3_split_title_none (t : String) (h : Rs.find t (Rs.pStr "title=") = none) :
    split_title (α := α) t = (none, t) := by
  unfold split_title
  simp [Id.run, pure, h]

theorem m3_finite_integer_whole (x : α) (n : ℤ) (h : finite_integer x = some n) :
    Num.isFinite x = true ∧ Num.eq (x - Num.trunc x) (0.0 : α) := by
  unfold finite_integer at h
  simp only [Id.run, pure] at h
  split at h
  · cases h
  next k => simp only [not_or, not_not] at k; exact k

theorem m3_crs_ident_bound (b : BoundCRS α) : crs_ident (Crs.Bound b) = Ident.Lacks := rfl

end ProjModel.M3JsonSmall
