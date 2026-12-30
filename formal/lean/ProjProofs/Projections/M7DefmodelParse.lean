import ProjProofs.LemmasA
import ProjProofs.LemmasC
import ProjProofs.Reals
import ProjModel.Gen.projections.models.defmodel.s00
import ProjModel.Gen.projections.models.defmodel.s01

/-! What is known of a deformation model once its file has been accepted. -/

namespace ProjModel.Gen.projections.models.defmodel
open ProjModel ProjModel.LotA

variable {α : Type} [Num α]

theorem m7_three (u a b : String) (h : ¬((¬(u.isEmpty = true) ∧ u ≠ a) ∧ u ≠ b)) : u = "" ∨ u = a ∨ u = b := by
  by_cases h1 : u = a
  · exact Or.inr (Or.inl h1)
  by_cases h2 : u = b
  · exact Or.inr (Or.inr h2)
  left
  by_contra h3
  exact h ⟨⟨by simpa using h3, h1⟩, h2⟩

theorem m7_two (u a : String) (h : ¬(¬(u.isEmpty = true) ∧ u ≠ a)) : u = "" ∨ u = a := by
  by_cases h1 : u = a
  · exact Or.inr h1
  left
  by_contra h3
  exact h ⟨by simpa using h3, h1⟩

theorem m7_imp (u m a b : String) (h : ¬(u = a ∧ m ≠ b)) : u = a → m = b := by
  intro e; by_contra c; exact h ⟨e, c⟩

/-- Walks through a reader that succeeded, step by step. -/
local macro "walk" h:ident : tactic =>
  `(tactic| repeat' (first
    | (replace $h := ProjModel.LotC.bind_eq_ok $h; obtain ⟨_, _, $h⟩ := $h)
    | split at $h:ident
    | dsimp only at $h:ident
    | contradiction))

/-- A loop that never leaves early gives no early answer. -/
theorem m7_loop {β γ ρ ε : Type} (l : Array β) (b : γ)
    (f : β → Option ρ × γ → Except ε (ForInStep (Option ρ × γ)))
    (hf : ∀ x s r, f x s = .ok r → ∃ c, r = ForInStep.yield (none, c)) (s : Option ρ × γ)
    (h : forIn l (none, b) f = .ok s) : s.1 = none := by
  rw [← Array.forIn_toList] at h
  generalize l.toList = items at h
  induction items generalizing b with
  | nil => cases h; rfl
  | cons x xs ih =>
    rw [List.forIn_cons] at h
    obtain ⟨r, hr, h⟩ := ProjModel.LotC.bind_eq_ok h
    obtain ⟨c, rfl⟩ := hf x _ r hr
    exact ih c h

/-- The end of `MasterFile.parse`, after the optional authority and links: the same text, so that the proof goes
through it once and not once for each of the four ways to get there. -/
private def masterTail (object : Array (String × json.Value α)) (file_type format_version name version license
    description publication_date : String) (authority : Authority) (links : Array Link) :
    Except DefmodelError (MasterFile α) := do
  let t'22 ← (req_string (α := α)) object "source_crs"
  let source_crs := t'22
  let t'23 ← (req_string (α := α)) object "target_crs"
  let target_crs := t'23
  let t'24 ← (req_string (α := α)) object "definition_crs"
  let definition_crs := t'24
  if source_crs ≠ definition_crs then
    return (← ((parsing (α := α)) "source_crs != definition_crs not currently supported" : (Except DefmodelError (MasterFile α))))
  let t'25 ← (opt_string (α := α)) object "reference_epoch"
  let reference_epoch := t'25
  let t'26 ← (opt_string (α := α)) object "uncertainty_reference_epoch"
  let uncertainty_reference_epoch := t'26
  let t'27 ← (opt_string (α := α)) object "horizontal_offset_unit"
  let horizontal_offset_unit := t'27
  if ((¬ (horizontal_offset_unit.isEmpty = true)) ∧ (horizontal_offset_unit ≠ "metre")) ∧ (horizontal_offset_unit ≠ "degree") then
    return (← ((parsing (α := α)) "Unsupported value for horizontal_offset_unit" : (Except DefmodelError (MasterFile α))))
  let t'28 ← (opt_string (α := α)) object "vertical_offset_unit"
  let vertical_offset_unit := t'28
  if (¬ (vertical_offset_unit.isEmpty = true)) ∧ (vertical_offset_unit ≠ "metre") then
    return (← ((parsing (α := α)) "Unsupported value for vertical_offset_unit" : (Except DefmodelError (MasterFile α))))
  let t'29 ← (opt_string (α := α)) object "horizontal_uncertainty_type"
  let horizontal_uncertainty_type := t'29
  let t'30 ← (opt_string (α := α)) object "horizontal_uncertainty_unit"
  let horizontal_uncertainty_unit := t'30
  let t'31 ← (opt_string (α := α)) object "vertical_uncertainty_type"
  let vertical_uncertainty_type := t'31
  let t'32 ← (opt_string (α := α)) object "vertical_uncertainty_unit"
  let vertical_uncertainty_unit := t'32
  let t'33 ← (opt_string (α := α)) object "horizontal_offset_method"
  let horizontal_offset_method := t'33
  if ((¬ (horizontal_offset_method.isEmpty = true)) ∧ (horizontal_offset_method ≠ "addition")) ∧ (horizontal_offset_method ≠ "geocentric") then
    return (← ((parsing (α := α)) "Unsupported value for horizontal_offset_method" : (Except DefmodelError (MasterFile α))))
  let t'34 ← (req_object (α := α)) object "extent"
  let t'35 ← (SpatialExtent.parse (α := α)) t'34
  let extent := t'35
  let t'36 ← (req_object (α := α)) object "time_extent"
  let time := t'36
  let t'37 ← (req_string (α := α)) time "first"
  let t'38 ← (Epoch.parse (α := α)) t'37
  let t'39 ← (req_string (α := α)) time "last"
  let t'40 ← (Epoch.parse (α := α)) t'39
  let time_extent := ({ first := t'38, last := t'40 } : (TimeExtent α))
  let mut components : (Array (Component α)) := #[]
  let t'41 ← (req_array (α := α)) object "components"
  for item in t'41 do
    let t'42 ← (Component.parse (α := α)) item
    let component := t'42
    let displacement := component.displacement
    if (match displacement with | Displacement.Horizontal | Displacement.ThreeD => true | _ => false) = true then
      if horizontal_offset_unit.isEmpty = true then
        return (← ((parsing (α := α)) "horizontal_offset_unit should be defined as there is a component with displacement_type = horizontal/3d" : (Except DefmodelError (MasterFile α))))
      if horizontal_offset_method.isEmpty = true then
        return (← ((parsing (α := α)) "horizontal_offset_method should be defined as there is a component with displacement_type = horizontal/3d" : (Except DefmodelError (MasterFile α))))
    if ((match displacement with | Displacement.Vertical | Displacement.ThreeD => true | _ => false) = true) ∧ (vertical_offset_unit.isEmpty = true) then
      return (← ((parsing (α := α)) "vertical_offset_unit should be defined as there is a component with displacement_type = vertical/3d" : (Except DefmodelError (MasterFile α))))
    if (horizontal_offset_unit = "degree") ∧ (component.spatial_model.interpolation_method ≠ "bilinear") then
      return (← ((parsing (α := α)) "horizontal_offset_unit = degree can only be used with interpolation_method = bilinear" : (Except DefmodelError (MasterFile α))))
    components := components.push component
  if (horizontal_offset_unit = "degree") ∧ (horizontal_offset_method ≠ "addition") then
    return (← ((parsing (α := α)) "horizontal_offset_unit = degree can only be used with horizontal_offset_method = addition" : (Except DefmodelError (MasterFile α))))
  return ({ file_type := file_type, format_version := format_version, name := name, version := version, license := license, description := description, publication_date := publication_date, authority := authority, links := links, source_crs := source_crs, target_crs := target_crs, definition_crs := definition_crs, reference_epoch := reference_epoch, uncertainty_reference_epoch := uncertainty_reference_epoch, horizontal_offset_unit := horizontal_offset_unit, vertical_offset_unit := vertical_offset_unit, horizontal_uncertainty_type := horizontal_uncertainty_type, horizontal_uncertainty_unit := horizontal_uncertainty_unit, vertical_uncertainty_type := vertical_uncertainty_type, vertical_uncertainty_unit := vertical_uncertainty_unit, horizontal_offset_method := horizontal_offset_method, extent := extent, time_extent := time_extent, components := components } : (MasterFile α))

private theorem master_tail_rules (object : Array (String × json.Value α)) (f v n w l d p : String)
    (a : Authority) (k : Array Link) (m : MasterFile α) (h : masterTail object f v n w l d p a k = .ok m) :
    m.source_crs = m.definition_crs ∧
    (m.horizontal_offset_unit = "" ∨ m.horizontal_offset_unit = "metre" ∨ m.horizontal_offset_unit = "degree") ∧
    (m.vertical_offset_unit = "" ∨ m.vertical_offset_unit = "metre") ∧
    (m.horizontal_offset_method = "" ∨ m.horizontal_offset_method = "addition" ∨
      m.horizontal_offset_method = "geocentric") ∧
    (m.horizontal_offset_unit = "degree" → m.horizontal_offset_method = "addition") := by
  unfold masterTail at h
  simp only [parsing] at h
  walk h
  all_goals
    cases h
    first
    | exact ⟨Decidable.not_not.mp (by assumption), m7_three _ _ _ (by assumption), m7_two _ _ (by assumption),
        m7_three _ _ _ (by assumption), m7_imp _ _ _ _ (by assumption)⟩
    | exfalso
      rename_i loop _ early
      have q := m7_loop _ _ _ (by intro x s r e; walk e; all_goals (cases e; exact ⟨_, rfl⟩)) _ loop
      rw [early] at q
      cases q

/-- An accepted master file has the same source and definition CRS, metres or degrees for its horizontal offsets,
metres for the vertical ones, one of the two known ways to add the offsets, and never degrees added in geocentric
coordinates. -/
theorem m7_master_file_rules (text : String) (m : MasterFile α) (h : MasterFile.parse text = .ok m) :
    m.source_crs = m.definition_crs ∧
    (m.horizontal_offset_unit = "" ∨ m.horizontal_offset_unit = "metre" ∨ m.horizontal_offset_unit = "degree") ∧
    (m.vertical_offset_unit = "" ∨ m.vertical_offset_unit = "metre") ∧
    (m.horizontal_offset_method = "" ∨ m.horizontal_offset_method = "addition" ∨
      m.horizontal_offset_method = "geocentric") ∧
    (m.horizontal_offset_unit = "degree" → m.horizontal_offset_method = "addition") := by
  unfold MasterFile.parse at h
  obtain ⟨_root, _, h⟩ := ProjModel.LotC.bind_eq_ok h
  obtain ⟨object, _, h⟩ := ProjModel.LotC.bind_eq_ok h
  obtain ⟨f, _, h⟩ := ProjModel.LotC.bind_eq_ok h
  obtain ⟨v, _, h⟩ := ProjModel.LotC.bind_eq_ok h
  obtain ⟨n, _, h⟩ := ProjModel.LotC.bind_eq_ok h
  obtain ⟨w, _, h⟩ := ProjModel.LotC.bind_eq_ok h
  obtain ⟨l, _, h⟩ := ProjModel.LotC.bind_eq_ok h
  obtain ⟨d, _, h⟩ := ProjModel.LotC.bind_eq_ok h
  obtain ⟨p, _, h⟩ := ProjModel.LotC.bind_eq_ok h
  dsimp only at h
  split at h
  · split at h
    · obtain ⟨_, _, h⟩ := ProjModel.LotC.bind_eq_ok h
      obtain ⟨links, _, h⟩ := ProjModel.LotC.bind_eq_ok h
      exact master_tail_rules object f v n w l d p _ links m h
    · exact master_tail_rules object f v n w l d p _ _ m h
  · obtain ⟨_, _, h⟩ := ProjModel.LotC.bind_eq_ok h
    obtain ⟨n1, _, h⟩ := ProjModel.LotC.bind_eq_ok h
    obtain ⟨n2, _, h⟩ := ProjModel.LotC.bind_eq_ok h
    obtain ⟨n3, _, h⟩ := ProjModel.LotC.bind_eq_ok h
    obtain ⟨n4, _, h⟩ := ProjModel.LotC.bind_eq_ok h
    split at h
    · obtain ⟨_, _, h⟩ := ProjModel.LotC.bind_eq_ok h
      obtain ⟨links, _, h⟩ := ProjModel.LotC.bind_eq_ok h
      exact master_tail_rules object f v n w l d p ⟨n1, n2, n3, n4⟩ links m h
    · exact master_tail_rules object f v n w l d p ⟨n1, n2, n3, n4⟩ _ m h

/-- An accepted exponential time function has a relaxation constant above zero: the evaluation never divides by
zero. -/
theorem m7_relaxation_positive (object : Array (String × json.Value ℝ)) (e : Epoch ℝ) (end' : Option (Epoch ℝ))
    (r b i f : ℝ) (h : TimeFunction.parse object = .ok (TimeFunction.Exponential e end' r b i f)) : 0 < r := by
  have z : (0.0 : ℝ) = 0 := by norm_num
  unfold TimeFunction.parse at h
  simp only [parsing] at h
  walk h
  all_goals
    cases h
  all_goals
    have q : ¬ (r ≤ (0.0 : ℝ)) := by assumption
    rw [z] at q
    exact not_le.mp q

/-- A constant time function needs no parameter, and nothing else in its object is looked at. -/
theorem m7_constant (object : Array (String × json.Value α))
    (h : req_string (α := α) object "type" = .ok "constant") :
    TimeFunction.parse object = .ok TimeFunction.Constant := by
  unfold TimeFunction.parse; simp [h]

/-- The extent of a model is a box in degrees of kind "bbox"; any other kind is refused. -/
theorem m7_extent_kind (object : Array (String × json.Value α)) (e : SpatialExtent α)
    (h : SpatialExtent.parse object = .ok e) : req_string (α := α) object "type" = .ok "bbox" := by
  unfold SpatialExtent.parse at h
  obtain ⟨t, ht, h⟩ := ProjModel.LotC.bind_eq_ok h
  by_cases c : t = "bbox"
  · rw [ht, c]
  · simp [c, parsing] at h

/-- An accepted component keeps what its own objects say: its extent, its displacement, its grid and its time
function are the ones read there, none is made up. -/
theorem m7_component_read (value : json.Value α) (c : Component α) (h : Component.parse value = .ok c) :
    ∃ object extent model time kind,
      value.as_object = some object ∧
      req_object (α := α) object "extent" = .ok extent ∧ SpatialExtent.parse extent = .ok c.extent ∧
      req_object (α := α) object "spatial_model" = .ok model ∧ SpatialModel.parse model = .ok c.spatial_model ∧
      req_object (α := α) object "time_function" = .ok time ∧ TimeFunction.parse time = .ok c.time_function ∧
      req_string (α := α) object "displacement_type" = .ok kind ∧
      Displacement.parse (α := α) kind = .ok c.displacement := by
  unfold Component.parse at h
  obtain ⟨object, h1, h⟩ := ProjModel.LotC.bind_eq_ok h
  obtain ⟨_, _, h⟩ := ProjModel.LotC.bind_eq_ok h
  obtain ⟨extent, h3, h⟩ := ProjModel.LotC.bind_eq_ok h
  obtain ⟨_, h4, h⟩ := ProjModel.LotC.bind_eq_ok h
  obtain ⟨kind, h5, h⟩ := ProjModel.LotC.bind_eq_ok h
  obtain ⟨_, h6, h⟩ := ProjModel.LotC.bind_eq_ok h
  obtain ⟨_, _, h⟩ := ProjModel.LotC.bind_eq_ok h
  obtain ⟨_, _, h⟩ := ProjModel.LotC.bind_eq_ok h
  obtain ⟨_, _, h⟩ := ProjModel.LotC.bind_eq_ok h
  obtain ⟨model, h10, h⟩ := ProjModel.LotC.bind_eq_ok h
  obtain ⟨_, h11, h⟩ := ProjModel.LotC.bind_eq_ok h
  obtain ⟨time, h12, h⟩ := ProjModel.LotC.bind_eq_ok h
  obtain ⟨_, h13, h⟩ := ProjModel.LotC.bind_eq_ok h
  cases h
  refine ⟨object, extent, model, time, kind, ?_, h3, h4, h10, h11, h12, h13, h5, h6⟩
  cases ho : value.as_object with
  | none => rw [ho] at h1; cases h1
  | some o => rw [ho] at h1; cases h1; rfl

/-- The step of a deformation model works on angles for a geographic definition and on projected coordinates
otherwise, the same on both sides. -/
theorem m7_model_kinds (m : Model α) :
    m.output_kind = m.input_kind ∧ (m.input_kind = Gen.engine.IoKind.Angular ↔ m.geographic = true) := by
  refine ⟨rfl, ?_⟩
  unfold Model.input_kind
  cases m.geographic <;> simp

/-- A deformation model moves nothing for a point without a date: it asks for one. -/
theorem m7_needs_time (m : Model α) (c : Gen.engine.Coord α) (h : Num.isFinite c.t = false) :
    m.forward c = .error Gen.engine.TransformError.MissingTime := by
  unfold Model.forward; simp [h]

end ProjModel.Gen.projections.models.defmodel
