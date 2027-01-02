import ProjProofs.Core.Pipeline
import ProjModel.Gen.iso19111.transform_export.s05
import ProjModel.Gen.iso19111.pipeline.s01

/-! # `iso19111::transform_export`: the Helmert, axis and unit steps it writes -/

set_option linter.unusedSimpArgs false

namespace ProjProofs.PipeHelmert
open ProjModel ProjModel.Gen.iso19111.pipeline ProjModel.Gen.iso19111.transform_export ProjModel.Gen.iso19111.model LotC

/-- `add_step`, then parameters: the shape of every step written here. -/
def built (f : PipelineFormatter) (name : String) (ps : List (String × String)) : PipelineFormatter :=
  { f with steps := f.steps.push ⟨name, false, (ps.map fun kv => (⟨kv.1, kv.2⟩ : Param)).toArray⟩ }

theorem add_step_built (f : PipelineFormatter) (name : String) :
    PipelineFormatter.add_step (α := ℝ) f name = built f name [] := rfl

theorem push_built (f : PipelineFormatter) (name : String) (ps : List (String × String)) (k v : String) :
    PipelineFormatter.push_param (α := ℝ) (built f name ps) k v = built f name (ps ++ [(k, v)]) := by
  obtain ⟨st, g, inv, ou, gn, gs, z, hz, tm⟩ := f
  unfold PipelineFormatter.push_param built
  dsimp only
  set c : Step := ⟨name, false, (ps.map fun kv => (⟨kv.1, kv.2⟩ : Param)).toArray⟩ with hc
  have e : Int.ofNat (st.push c).size - 1 = (st.size : ℤ) := by simp
  have c1 : 0 ≤ (st.size : ℤ) ∧ (st.size : ℤ) < Int.ofNat (st.push c).size := by simp
  have gi : Rs.idx (st.push c) (st.size : ℤ) = c := by simp [Rs.idx]
  have si (v : Step) : Rs.setIdx (st.push c) (st.size : ℤ) v = st.push v := by
    simp [Rs.setIdx, Array.setIfInBounds_def, Array.set_push]
  have em : (st.push c).isEmpty = false := by simp
  simp only [Id.run, em, Bool.false_eq_true, ↓reduceIte, e, if_pos c1, gi, si]
  simp [hc]

theorem param_built (f : PipelineFormatter) (name : String) (ps : List (String × String)) (k v : String) :
    PipelineFormatter.add_param (α := ℝ) (built f name ps) k v = built f name (ps ++ [(k, v)]) := push_built ..

theorem flag_built (f : PipelineFormatter) (name : String) (ps : List (String × String)) (k : String) :
    PipelineFormatter.add_flag (α := ℝ) (built f name ps) k = built f name (ps ++ [(k, "")]) := push_built ..

theorem number_built (f : PipelineFormatter) (name : String) (ps : List (String × String)) (k : String) (x : ℝ) :
    PipelineFormatter.add_number (α := ℝ) (built f name ps) k x =
      built f name (ps ++ [(k, proj_number (α := ℝ) x)]) := push_built ..

/-! ## Helmert -/

/-- A parameter of the operation, written in the unit of size `u`. -/
noncomputable def written (op : Transformation ℝ) (code : ℤ) (u : ℝ) : String :=
  proj_number (α := ℝ) (si_value (α := ℝ) op code / u)

noncomputable def translations (op : Transformation ℝ) : List (String × String) :=
  [("x", proj_number (α := ℝ) (si_value (α := ℝ) op 8605)), ("y", proj_number (α := ℝ) (si_value (α := ℝ) op 8606)),
   ("z", proj_number (α := ℝ) (si_value (α := ℝ) op 8607))]

/-- Arc-seconds and parts per million. -/
noncomputable def rotations (op : Transformation ℝ) : List (String × String) :=
  [("rx", written op 8608 (Real.pi / 180 / 3600)), ("ry", written op 8609 (Real.pi / 180 / 3600)),
   ("rz", written op 8610 (Real.pi / 180 / 3600)), ("s", written op 8611 (1 / 1000000))]

/-- Per year of 31 556 925.445 s; the reference epoch in years. -/
noncomputable def rates (op : Transformation ℝ) : List (String × String) :=
  [("dx", written op 1040 (1 / 31556925.445)), ("dy", written op 1041 (1 / 31556925.445)),
   ("dz", written op 1042 (1 / 31556925.445)), ("drx", written op 1043 (Real.pi / 180 / 3600 / 31556925.445)),
   ("dry", written op 1044 (Real.pi / 180 / 3600 / 31556925.445)),
   ("drz", written op 1045 (Real.pi / 180 / 3600 / 31556925.445)),
   ("ds", written op 1046 (1 / 1000000 / 31556925.445)), ("t_epoch", written op 1047 31556925.445)]

noncomputable def helmertParams (op : Transformation ℝ) (kind : HelmertKind) : List (String × String) :=
  (if kind.full_matrix = true then [("exact", "")] else []) ++ translations op ++
    match kind.params with
    | .Three => []
    | p => rotations op ++ (if p = .Fifteen then rates op else []) ++
        [("convention", if kind.position_vector = true then "position_vector" else "coordinate_frame")]

theorem units :
    ARC_SECOND (α := ℝ) = Real.pi / 180 / 3600 ∧ PARTS_PER_MILLION (α := ℝ) = 1 / 1000000 ∧
    METRE_PER_YEAR (α := ℝ) = 1 / 31556925.445 ∧
    ARC_SECOND_PER_YEAR (α := ℝ) = Real.pi / 180 / 3600 / 31556925.445 ∧
    PARTS_PER_MILLION_PER_YEAR (α := ℝ) = 1 / 1000000 / 31556925.445 ∧ YEAR (α := ℝ) = 31556925.445 := by
  have h1 : (180.0 : ℝ) = 180 := by norm_num
  have h2 : (3600.0 : ℝ) = 3600 := by norm_num
  have h3 : (1.0e-6 : ℝ) = 1 / 1000000 := by norm_num
  have h4 : (1.0 : ℝ) = 1 := by norm_num
  have hp : (Num.pi : ℝ) = Real.pi := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl⟩
  · unfold ARC_SECOND; rw [hp, h1, h2]
  · exact h3
  · unfold METRE_PER_YEAR YEAR; rw [h4]
  · unfold ARC_SECOND_PER_YEAR YEAR; rw [hp, h1, h2]
  · unfold PARTS_PER_MILLION_PER_YEAR YEAR; rw [h3]

/-- `+proj=set +v_4=year`, when there is a year. -/
noncomputable def epochStep (f : PipelineFormatter) : Option ℝ → PipelineFormatter
  | none => f
  | some y => built f "set" [("v_4", proj_number (α := ℝ) y)]

theorem add_epoch_built (f : PipelineFormatter) (y : ℝ) :
    add_epoch_step (α := ℝ) y f = built f "set" [("v_4", proj_number (α := ℝ) y)] := by
  unfold add_epoch_step
  simp only [Id.run, add_step_built, number_built, List.nil_append, pure_bind]
  rfl

/-- **The `helmert` step**, without CRSs: one `helmert` step, holding the translations in metres, then for a 7 or 15
parameter method rotations in arc-seconds, scale in ppm, the rates per year, and the convention of the method (a
3 parameter method writes no convention); between a `set` step of the source year and one of the target year, when the
operation has epochs. -/
theorem helmert_step (op : Transformation ℝ) (kind : HelmertKind) (f : PipelineFormatter) (sy ty : Option ℝ)
    (h : set_step_years (α := ℝ) op.source_epoch op.target_epoch = (sy, ty)) :
    helmert (α := ℝ) op kind none none f =
      .ok (epochStep (built (epochStep f sy) "helmert" (helmertParams op kind)) ty) := by
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ := units
  obtain ⟨pv, p, full⟩ := kind
  unfold helmert
  simp only [h, Option.bind_none, Option.isNone_none, pure_bind]
  cases sy <;> cases ty <;> cases full <;> cases p <;>
    simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, not_false_eq_true, reduceCtorEq, flag_built,
      number_built, param_built, pure_bind, numeric, u1, u2, u3, u4, u5, u6, helmertParams, translations, rotations,
      rates, written, List.nil_append, List.cons_append, List.append_nil, List.append_assoc, add_step_built,
      add_epoch_built, epochStep] <;> rfl

/-- Either both sides get a year or neither does. -/
theorem set_step_years_both (a b : Option ℝ) :
    (set_step_years (α := ℝ) a b).1.isSome = (set_step_years (α := ℝ) a b).2.isSome := by
  unfold set_step_years
  simp only
  generalize Option.filter _ (Option.map _ a) = x
  generalize Option.filter _ (Option.map _ b) = y
  cases x <;> cases y <;> rfl

/-- The year written is the epoch to within a millionth of a year. -/
theorem rounded_epoch_close (y : ℝ) :
    |Gen.iso19111.json.rounded_epoch_in_decimal_year (α := ℝ) y - y| ≤ 1 / 1000000 := by
  have a : (1000.0 : ℝ) = 1000 := by norm_num
  have b : (1.0e-3 : ℝ) = 1 / 1000 := by norm_num
  unfold Gen.iso19111.json.rounded_epoch_in_decimal_year
  simp only [a, b, num_abs]
  split
  · next h =>
    have e : (Num.round (y * 1000) : ℝ) / 1000 - y = -(y * 1000 - Num.round (y * 1000)) / 1000 := by ring
    rw [e, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1000), div_le_iff₀ (by norm_num)]
    linarith
  · simp

/-- **`formatDouble`**: zero is written `0`; any other number is written as a number within 1e-9 of it (a value
within 1e-8 of a tenth, after scaling by ten, is snapped to that tenth). -/
theorem proj_number_close (v : ℝ) :
    (v = 0 ∧ proj_number (α := ℝ) v = "0") ∨
      ∃ w, |w - v| ≤ 1 / 1000000000 ∧ proj_number (α := ℝ) v = g15 (α := ℝ) w := by
  have z : (0.0 : ℝ) = 0 := by norm_num
  have a : (10.0 : ℝ) = 10 := by norm_num
  have b : (1.0e-8 : ℝ) = 1 / 100000000 := by norm_num
  unfold proj_number
  by_cases h : v = 0
  · refine .inl ⟨h, ?_⟩
    simp only [Id.run, z, num_eq, h, ↓reduceIte]
    rfl
  · right
    simp only [Id.run, z, a, b, num_eq, h, ↓reduceIte, num_abs]
    refine ⟨_, ?_, rfl⟩
    split
    · next c =>
      have e : (Num.round (v * 10) : ℝ) / 10 - v = -(v * 10 - Num.round (v * 10)) / 10 := by ring
      rw [e, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 10), div_le_iff₀ (by norm_num)]
      linarith
    · simp

/-! ## The convention of a method code -/

/-- The coordinate frame codes give `coordinate_frame`, whatever the method is called. -/
theorem helmert_kind_coordinate_frame (op : Transformation ℝ)
    (h : epsg_method_code (α := ℝ) op = 1032 ∨ epsg_method_code (α := ℝ) op = 9607 ∨
      epsg_method_code (α := ℝ) op = 1038 ∨ epsg_method_code (α := ℝ) op = 1149) :
    helmert_kind (α := ℝ) op = some ⟨false, .Seven, false⟩ := by
  unfold helmert_kind
  have a : ¬ (epsg_method_code (α := ℝ) op = 1132 ∨ epsg_method_code (α := ℝ) op = 1133 ∨
      epsg_method_code (α := ℝ) op = 1140) := by omega
  simp only [a, decide_false, Bool.false_eq_true, ↓reduceIte, h, decide_true, or_true]

/-- The full matrix codes 1132, 1133 and 1140 give a coordinate frame step with `exact`. -/
theorem helmert_kind_full_matrix (op : Transformation ℝ)
    (h : epsg_method_code (α := ℝ) op = 1132 ∨ epsg_method_code (α := ℝ) op = 1133 ∨
      epsg_method_code (α := ℝ) op = 1140) :
    helmert_kind (α := ℝ) op = some ⟨false, .Seven, true⟩ := by
  unfold helmert_kind
  simp only [h, decide_true, ↓reduceIte]

/-- The position vector codes give `position_vector` when the name does not say coordinate frame. -/
theorem helmert_kind_position_vector (op : Transformation ℝ)
    (h : epsg_method_code (α := ℝ) op = 1033 ∨ epsg_method_code (α := ℝ) op = 9606 ∨
      epsg_method_code (α := ℝ) op = 1037)
    (n1 : ci_contains (α := ℝ) (op.method'.name' (α := ℝ)) "Coordinate Frame" = false)
    (n2 : ci_contains (α := ℝ) (op.method'.name' (α := ℝ)) "CF" = false) :
    helmert_kind (α := ℝ) op = some ⟨true, .Seven, false⟩ := by
  unfold helmert_kind
  have a : ¬ (epsg_method_code (α := ℝ) op = 1132 ∨ epsg_method_code (α := ℝ) op = 1133 ∨
      epsg_method_code (α := ℝ) op = 1140) := by omega
  have b : ¬ (epsg_method_code (α := ℝ) op = 1032 ∨ epsg_method_code (α := ℝ) op = 9607 ∨
      epsg_method_code (α := ℝ) op = 1038 ∨ epsg_method_code (α := ℝ) op = 1149) := by omega
  have c : ¬ (1056 ≤ epsg_method_code (α := ℝ) op ∧ epsg_method_code (α := ℝ) op ≤ 1058) := by omega
  simp only [a, b, c, h, n1, n2, decide_false, decide_true, Bool.or_false, Bool.false_eq_true, and_false, false_and,
    or_false, or_true, or_self, ↓reduceIte]

/-! ## Molodensky-Badekas -/

/-- The six method codes and their convention; only the geographic 2D forms keep the height aside. -/
theorem molodensky_badekas_kind_table (code : ℤ) :
    molodensky_badekas_kind (α := ℝ) code =
      if code = 1034 ∨ code = 1039 then some ⟨false, .No⟩
      else if code = 9636 then some ⟨false, .Yes⟩
      else if code = 1061 ∨ code = 1062 then some ⟨true, .No⟩
      else if code = 1063 then some ⟨true, .Yes⟩
      else none := by
  by_cases h1 : code = 1034
  · subst h1; rfl
  by_cases h2 : code = 1039
  · subst h2; rfl
  by_cases h3 : code = 9636
  · subst h3; rfl
  by_cases h4 : code = 1061
  · subst h4; rfl
  by_cases h5 : code = 1062
  · subst h5; rfl
  by_cases h6 : code = 1063
  · subst h6; rfl
  simp only [h1, h2, h3, h4, h5, h6, or_self, ↓reduceIte]
  unfold molodensky_badekas_kind
  simp only [Id.run]
  rfl

/-- **The `molobadekas` step**, without CRSs: translations in metres, rotations in arc-seconds, scale in ppm, the pivot
in metres and the convention of the method, in that order. -/
theorem molodensky_badekas_step (op : Transformation ℝ) (kind : MolodenskyBadekasKind) (f : PipelineFormatter) :
    molodensky_badekas (α := ℝ) op kind none none f = .ok (built f "molobadekas"
      (translations op ++ rotations op ++
        [("px", proj_number (α := ℝ) (si_value (α := ℝ) op 8617)), ("py", proj_number (α := ℝ) (si_value (α := ℝ) op 8618)),
         ("pz", proj_number (α := ℝ) (si_value (α := ℝ) op 8667)),
         ("convention", if kind.position_vector = true then "position_vector" else "coordinate_frame")])) := by
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ := units
  unfold molodensky_badekas
  simp only [pure_bind, add_step_built, number_built, param_built, numeric, u1, u2, translations, rotations, written,
    List.nil_append, List.cons_append, List.append_assoc]
  rfl

/-! ## Axes and units -/

/-- **`addAxisSwap`**: with two horizontal directions, nothing for east, north, and otherwise `axisswap` whose order is
the signed position of each direction. -/
theorem axis_swap_eq (a b : Axis ℝ) (l : List (Axis ℝ)) (f : PipelineFormatter) (p q : String)
    (ha : axis_order (α := ℝ) a = some p) (hb : axis_order (α := ℝ) b = some q) :
    axis_swap (α := ℝ) (a :: b :: l).toArray f =
      if p = "1" ∧ q = "2" then f else built f "axisswap" [("order", p ++ "," ++ q)] := by
  unfold axis_swap
  have h2 : ¬ Int.ofNat (a :: b :: l).toArray.size < 2 := by simp
  have i0 : Rs.idx (a :: b :: l).toArray 0 = a := rfl
  have i1 : Rs.idx (a :: b :: l).toArray 1 = b := rfl
  simp only [Id.run, h2, ↓reduceIte, i0, i1, ha, hb, add_step_built, param_built]
  by_cases h : p = "1" ∧ q = "2"
  · obtain ⟨rfl, rfl⟩ := h
    simp only [ne_eq, not_true_eq_false, or_self, and_self, ↓reduceIte]
    rfl
  · have h' : p ≠ "1" ∨ q ≠ "2" := by tauto
    simp only [if_neg h, if_pos h', param_built]
    rfl

/-- `approximate_unit` refuses every code outside the Helmert parameters. -/
theorem approximate_unit_none (code : ℤ) (h : ¬ (8605 ≤ code ∧ code ≤ 8611)) (h' : ¬ (1040 ≤ code ∧ code ≤ 1046)) :
    approximate_unit (α := ℝ) code = none := by
  unfold approximate_unit
  have a : ¬ (8605 ≤ code ∧ code ≤ 8607) := by omega
  have b : ¬ (8608 ≤ code ∧ code ≤ 8610) := by omega
  have c : ¬ (1040 ≤ code ∧ code ≤ 1042) := by omega
  have d : ¬ (1043 ≤ code ∧ code ≤ 1045) := by omega
  simp only [Id.run, if_neg a, if_neg b, if_neg c, if_neg d]
  split
  · omega
  · split
    · omega
    · rfl

end ProjProofs.PipeHelmert
