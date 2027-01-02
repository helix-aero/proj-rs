import ProjProofs.LemmasA
import ProjModel.Gen.projections.models.defmodel.s00

/-! # The master file of a deformation model: what its reader refuses, and equality of what it read -/

namespace ProjModel.Gen.projections.models.defmodel

open ProjModel.LotA ProjModel.Gen.projections.models

variable {α : Type} [Num α]

theorem m7_okOr {β ε : Type} (x : Option β) (e : ε) (v : β) : Rs.okOr x e = .ok v ↔ x = some v := by
  unfold Rs.okOr
  cases x <;> simp

/-- A required value exists exactly when the object has the key; otherwise the error names the key. -/
theorem m7_member (o : Array (String × json.Value α)) (k : String) :
    (∀ v, member o k = .ok v ↔ Rs.mapGet o k = some v) ∧
    (Rs.mapGet o k = none → member o k = .error (.Parsing ("Missing \"" ++ k ++ "\" key"))) := by
  unfold member
  refine ⟨fun v => m7_okOr _ _ _, fun h => ?_⟩
  rw [h]; rfl

/-- `req_string` answers exactly the text stored under the key, never a number or a boolean made text. -/
theorem m7_req_string (o : Array (String × json.Value α)) (k s : String) :
    req_string o k = .ok s ↔ Rs.mapGet o k = some (.String s) := by
  unfold req_string member
  cases h : Rs.mapGet o k with
  | none => simp [Rs.okOr, bind, Except.bind]
  | some v => cases v <;> simp [Rs.okOr, bind, Except.bind, json.Value.as_str]

/-- `req_number` answers exactly the number stored under the key, never a text that looks like one. -/
theorem m7_req_number (o : Array (String × json.Value α)) (k : String) (x : α) :
    req_number o k = .ok x ↔ Rs.mapGet o k = some (.Number x) := by
  unfold req_number member
  cases h : Rs.mapGet o k with
  | none => simp [Rs.okOr, bind, Except.bind]
  | some v => cases v <;> simp [Rs.okOr, bind, Except.bind, json.Value.as_f64]

/-- `req_array` answers exactly the array stored under the key. -/
theorem m7_req_array (o : Array (String × json.Value α)) (k : String) (x : Array (json.Value α)) :
    req_array o k = .ok x ↔ Rs.mapGet o k = some (.Array x) := by
  unfold req_array member
  cases h : Rs.mapGet o k with
  | none => simp [Rs.okOr, bind, Except.bind]
  | some v => cases v <;> simp [Rs.okOr, bind, Except.bind, json.Value.as_array]

/-- `req_object` answers exactly the object stored under the key. -/
theorem m7_req_object (o : Array (String × json.Value α)) (k : String) (x : Array (String × json.Value α)) :
    req_object o k = .ok x ↔ Rs.mapGet o k = some (.Object x) := by
  unfold req_object member
  cases h : Rs.mapGet o k with
  | none => simp [Rs.okOr, bind, Except.bind]
  | some v => cases v <;> simp [Rs.okOr, bind, Except.bind, json.Value.as_object]

/-- An optional text that is absent is empty; one that is there is read as strictly as a required one. -/
theorem m7_opt_string (o : Array (String × json.Value α)) (k : String) :
    (Rs.mapHas o k = false → opt_string o k = .ok "") ∧ (Rs.mapHas o k = true → opt_string o k = req_string o k) := by
  unfold opt_string
  constructor <;> intro h <;> simp [h]

/-- An optional number that is absent is `NaN`; one that is there is read as strictly as a required one. -/
theorem m7_opt_number (o : Array (String × json.Value α)) (k : String) :
    (Rs.mapHas o k = false → opt_number o k = .ok (Num.nan : α)) ∧
    (Rs.mapHas o k = true → opt_number o k = req_number o k) := by
  unfold opt_number
  constructor <;> intro h <;> simp [h]

/-- An epoch keeps its text; an empty one is year 0, any other is the decimal year of the date. -/
theorem m7_epoch_parse (t : String) (e : Epoch α) (h : Epoch.parse t = .ok e) :
    e.text = t ∧ (t.isEmpty = true → e.decimal_year = (0.0 : α)) ∧
    (t.isEmpty = false → iso8601_to_decimal_year t = some e.decimal_year) := by
  unfold Epoch.parse at h
  cases ht : t.isEmpty
  · rw [ht] at h
    cases hd : iso8601_to_decimal_year (α := α) t with
    | none => simp [decimal_year_from_iso8601, hd, Rs.okOr, bind, Except.bind] at h
    | some y =>
      simp [decimal_year_from_iso8601, hd, Rs.okOr, bind, Except.bind, pure, Except.pure] at h
      subst h
      exact ⟨rfl, by simp, fun _ => rfl⟩
  · rw [ht] at h
    simp [pure, Except.pure] at h
    subst h
    exact ⟨rfl, fun _ => rfl, by simp⟩

/-- A date that is not one is refused, with the text in the message. -/
theorem m7_bad_date (t : String) (h : iso8601_to_decimal_year (α := α) t = none) :
    decimal_year_from_iso8601 (α := α) t =
      .error (.Parsing ("Wrong formatting / invalid date-time for " ++ t)) := by
  unfold decimal_year_from_iso8601
  rw [h]; rfl

/-- A spatial model that is read interpolates in one of the two ways the evaluator knows. -/
theorem m7_spatial_model_parse (o : Array (String × json.Value α)) (m : SpatialModel)
    (h : SpatialModel.parse o = .ok m) :
    (m.interpolation_method = "bilinear" ∨ m.interpolation_method = "geocentric_bilinear") ∧
    Rs.mapGet o "filename" = some (.String m.filename) ∧ Rs.mapGet o "type" = some (.String m.model_type) := by
  unfold SpatialModel.parse at h
  cases h1 : req_string o "type" with
  | error e => simp [h1, bind, Except.bind] at h
  | ok a =>
  cases h2 : req_string o "interpolation_method" with
  | error e => simp [h1, h2, bind, Except.bind] at h
  | ok b =>
  by_cases hb : b ≠ "bilinear" ∧ b ≠ "geocentric_bilinear"
  · simp [h1, h2, hb, parsing, bind, Except.bind] at h
  · cases h3 : req_string o "filename" with
    | error e => simp [h1, h2, hb, h3, bind, Except.bind] at h
    | ok c =>
    cases h4 : opt_string o "md5_checksum" with
    | error e => simp [h1, h2, hb, h3, h4, bind, Except.bind] at h
    | ok d =>
    simp only [h1, h2, hb, h3, h4, bind, Except.bind, pure, Except.pure] at h
    simp at h
    subst h
    exact ⟨by tauto, (m7_req_string _ _ _).mp h3, (m7_req_string _ _ _).mp h1⟩

/-- The two messages of the module are printed as they are. -/
theorem m7_error_text (m f : String) :
    DefmodelError.fmt (α := α) (.Parsing m) f = .ok (f ++ m) ∧
    DefmodelError.fmt (α := α) (.Evaluator m) f = .ok (f ++ m) := ⟨rfl, rfl⟩

/-! ## Equality -/

theorem m7_spatial_extent_beq (a b : SpatialExtent ℝ) : SpatialExtent.beq a b = true ↔ a = b := by
  obtain ⟨a1, a2, a3, a4⟩ := a
  obtain ⟨b1, b2, b3, b4⟩ := b
  simp only [SpatialExtent.beq, num_eq, Bool.and_eq_true, decide_eq_true_eq, SpatialExtent.mk.injEq]
  tauto

theorem m7_epoch_beq (a b : Epoch ℝ) : Epoch.beq a b = true ↔ a = b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only [Epoch.beq, num_eq, Bool.and_eq_true, decide_eq_true_eq, Epoch.mk.injEq]

theorem m7_scale_factor_beq (a b : EpochScaleFactor ℝ) : EpochScaleFactor.beq a b = true ↔ a = b := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only [EpochScaleFactor.beq, m7_epoch_beq, num_eq, Bool.and_eq_true, decide_eq_true_eq,
    EpochScaleFactor.mk.injEq]

theorem m7_rows_beq (a b : Array (EpochScaleFactor ℝ)) :
    (a.size == b.size && (a.zip b).all fun x => EpochScaleFactor.beq x.1 x.2) = true ↔ a = b := by
  rw [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true]
  constructor
  · rintro ⟨hs, h⟩
    apply Array.ext hs
    intro i h1 h2
    have := h i (by simp [h1, h2])
    simpa [m7_scale_factor_beq] using this
  · rintro rfl
    refine ⟨rfl, ?_⟩
    intro i hi
    simp [m7_scale_factor_beq]

/-- Two time functions are equal exactly when all that they hold is, over the reals. -/
theorem m7_time_function_beq (a b : TimeFunction ℝ) : TimeFunction.beq a b = true ↔ a = b := by
  cases a <;> cases b <;>
    simp only [TimeFunction.beq, m7_epoch_beq, reduceCtorEq, Bool.false_eq_true, TimeFunction.Velocity.injEq,
      TimeFunction.Step.injEq, TimeFunction.ReverseStep.injEq]
  case Piecewise.Piecewise x0 x1 x2 y0 y1 y2 =>
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, m7_rows_beq,
      TimeFunction.Piecewise.injEq]
    tauto
  case Exponential.Exponential x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 =>
    cases x1 <;> cases y1 <;>
      simp only [num_eq, m7_epoch_beq, Bool.and_eq_true, decide_eq_true_eq, TimeFunction.Exponential.injEq,
        reduceCtorEq, Option.some.injEq, Bool.false_eq_true] <;> tauto

theorem m7_component_beq (a b : Component ℝ) : Component.beq a b = true ↔ a = b := by
  cases a; cases b
  simp only [Component.beq, m7_time_function_beq, m7_spatial_extent_beq, num_eq, Bool.and_eq_true,
    decide_eq_true_eq, Component.mk.injEq]
  tauto

/-- Equal time functions have the same name, and only a constant one is named so. -/
theorem m7_type_name (f : TimeFunction α) :
    TimeFunction.type_name f ∈ ["constant", "velocity", "step", "reverse_step", "piecewise", "exponential"] ∧
    (TimeFunction.type_name f = "constant" ↔ f = .Constant) := by
  cases f <;> simp [TimeFunction.type_name]

/-- The height of a cell between its corners: weights that are not negative and sum to 1 keep it in range. -/
theorem m7_cell_third (c : Cell ℝ) (w : Weights ℝ) (lo hi : ℝ) (h00 : 0 ≤ w.m00) (h01 : 0 ≤ w.m01)
    (h10 : 0 ≤ w.m10) (h11 : 0 ≤ w.m11) (hs : w.m00 + w.m01 + w.m10 + w.m11 = 1)
    (l : lo ≤ c.c00.2.2 ∧ lo ≤ c.c01.2.2 ∧ lo ≤ c.c10.2.2 ∧ lo ≤ c.c11.2.2)
    (u : c.c00.2.2 ≤ hi ∧ c.c01.2.2 ≤ hi ∧ c.c10.2.2 ≤ hi ∧ c.c11.2.2 ≤ hi) :
    lo ≤ Cell.third c w ∧ Cell.third c w ≤ hi := by
  unfold Cell.third
  change lo ≤ c.c00.2.2 * w.m00 + c.c01.2.2 * w.m01 + c.c10.2.2 * w.m10 + c.c11.2.2 * w.m11 ∧
    c.c00.2.2 * w.m00 + c.c01.2.2 * w.m01 + c.c10.2.2 * w.m10 + c.c11.2.2 * w.m11 ≤ hi
  obtain ⟨l1, l2, l3, l4⟩ := l
  obtain ⟨u1, u2, u3, u4⟩ := u
  constructor
  · have e : lo = lo * w.m00 + lo * w.m01 + lo * w.m10 + lo * w.m11 := by
      rw [← mul_add, ← mul_add, ← mul_add, hs, mul_one]
    linarith [mul_le_mul_of_nonneg_right l1 h00, mul_le_mul_of_nonneg_right l2 h01,
      mul_le_mul_of_nonneg_right l3 h10, mul_le_mul_of_nonneg_right l4 h11]
  · have e : hi = hi * w.m00 + hi * w.m01 + hi * w.m10 + hi * w.m11 := by
      rw [← mul_add, ← mul_add, ← mul_add, hs, mul_one]
    linarith [mul_le_mul_of_nonneg_right u1 h00, mul_le_mul_of_nonneg_right u2 h01,
      mul_le_mul_of_nonneg_right u3 h10, mul_le_mul_of_nonneg_right u4 h11]

end ProjModel.Gen.projections.models.defmodel
