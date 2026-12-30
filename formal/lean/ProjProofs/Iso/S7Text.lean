import ProjProofs.Core.PipeTextInvert
import ProjModel.Gen.iso19111.pipeline.s01
import ProjModel.Gen.iso19111.property.s02

/-! # The text of a pipeline and of its inverse; the keys of a property map -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.S7Text

open Gen.iso19111.pipeline Gen.iso19111.property LotC

section
variable {α : Type} [Num α]

/-! ## Numbers and steps -/

/-- A number is written with 15 significant digits, or with 14 exactly when the 15 hold a run of ten nines; a run of ten nines is left only when 14 digits have one too. -/
theorem s7_g15 (x : α) :
    (Rs.contains (Gen.iso19111.wkt.format_g (α := α) x 15) (Rs.pStr "9999999999") = false → g15 (α := α) x = Gen.iso19111.wkt.format_g (α := α) x 15) ∧
      (Rs.contains (Gen.iso19111.wkt.format_g (α := α) x 15) (Rs.pStr "9999999999") = true → g15 (α := α) x = Gen.iso19111.wkt.format_g (α := α) x 14) ∧
      (Rs.contains (g15 (α := α) x) (Rs.pStr "9999999999") = true →
        Rs.contains (Gen.iso19111.wkt.format_g (α := α) x 14) (Rs.pStr "9999999999") = true ∧ g15 (α := α) x = Gen.iso19111.wkt.format_g (α := α) x 14) := by
  unfold g15
  dsimp only
  cases h : Rs.contains (Gen.iso19111.wkt.format_g (α := α) x 15) (Rs.pStr "9999999999")
  · exact ⟨fun _ => rfl, fun h => (nomatch h), fun k => by simp [h] at k⟩
  · exact ⟨fun h => (nomatch h), fun _ => rfl, fun k => ⟨by simpa using k, rfl⟩⟩

/-- A new step has its name, no parameter and runs forward; it is the one that is put after the others when a step is added by name. -/
theorem s7_new_step (f : PipelineFormatter) (name : String) :
    new_step (α := α) name = ⟨name, false, #[]⟩ ∧ f.add_step (α := α) name = { f with steps := f.steps.push (new_step (α := α) name) } := ⟨rfl, rfl⟩

/-- The steps of grids are asked for by one setting, off in a new formatter, whatever names of grids it is given; once on it stays on, and it changes nothing else. -/
theorem s7_grid_steps (names : Array (String × String × Bool)) (f : PipelineFormatter) (name : String) :
    (PipelineFormatter.with_grid_names (α := α) names).grid_steps' (α := α) = false ∧ (f.with_grid_steps (α := α)).grid_steps' (α := α) = true ∧
      ((f.with_grid_steps (α := α)).add_step (α := α) name).grid_steps' (α := α) = true ∧
      (f.grid_steps' (α := α) = true → f.with_grid_steps (α := α) = f) := by
  refine ⟨rfl, rfl, rfl, fun h => ?_⟩
  obtain ⟨a, b, c, d, e, g, i, j, k⟩ := f
  change g = true at h
  subst h
  rfl

/-- The text of a pipeline depends on its steps alone. Read from a text without global parameters, it is written as the formatter writes this text, in any layout. -/
theorem s7_render (text : String) (layout : ProjStringLayout) (p q : Pipeline) (hg : (parse_proj_string (α := α) text #[]).2 = #[]) :
    (p.steps = q.steps → p.render (α := α) layout = q.render (α := α) layout) ∧
      (Pipeline.parse (α := α) text).render (α := α) layout =
        ((PipelineFormatter.with_grid_names (α := α) #[]).ingest_proj_string (α := α) text).finish_layout (α := α) layout := by
  refine ⟨fun h => by unfold Pipeline.render; rw [h], ?_⟩
  have e : (PipelineFormatter.with_grid_names (α := α) #[]).ingest_proj_string (α := α) text =
      { (default : PipelineFormatter) with globals := (parse_proj_string (α := α) text #[]).2, steps := #[] ++ (parse_proj_string (α := α) text #[]).1 } := rfl
  rw [e, hg, Array.empty_append]
  rfl

/-! ## Properties -/

/-- The error of a property of the wrong type keeps the key it is made for, and its message ends with it: two keys never have the same message. -/
theorem s7_invalid_value_type (key other before : String) :
    (InvalidValueTypeError.for_key (α := α) key).key' (α := α) = key ∧
      (InvalidValueTypeError.for_key (α := α) key).fmt (α := α) before = .ok (before ++ ("Invalid value type for " ++ key)) ∧
      ((InvalidValueTypeError.for_key (α := α) key).fmt (α := α) before = (InvalidValueTypeError.for_key (α := α) other).fmt (α := α) before ↔ key = other) := by
  refine ⟨rfl, rfl, fun h => ?_, fun h => by rw [h]⟩
  have h : (Except.ok (before ++ ("Invalid value type for " ++ key)) : Except Unit String) = .ok (before ++ ("Invalid value type for " ++ other)) := h
  injection h with h
  have := congrArg String.toList h
  simp only [String.toList_append, List.append_cancel_left_eq] at this
  exact String.toList_inj.1 this

/-- A new map has no property. The first one set is then the only one it has. -/
theorem s7_property_map (key asked : String) (value : PropertyValue) :
    (PropertyMap.new (α := α)).get (α := α) asked = none ∧
      ((PropertyMap.new (α := α)).set (α := α) key value).1.get (α := α) asked = if key = asked then some value else none := by
  refine ⟨rfl, ?_⟩
  have e : ((PropertyMap.new (α := α)).set (α := α) key value).1 = ⟨#[(key, value)]⟩ := by
    have r : Rs.rangeI (0 : Int) (Int.ofNat (PropertyMap.new (α := α)).entries.size) = #[] := rangeI_nil _ _ (Int.le_refl 0)
    unfold PropertyMap.set
    dsimp only
    rw [r]
    rfl
  rw [e]
  unfold PropertyMap.get
  by_cases h : key = asked <;> simp [h]

end

/-! ## The inverse of a text -/

/-- The inverse of a text is the text of its steps in the reverse order, each run the other way with `omit_fwd` and `omit_inv` exchanged; its global parameters stay in front. With
none it is what the pipeline of these steps writes on one line. -/
theorem s7_inverted_string (text : String) :
    let read := parse_proj_string (α := ℝ) text #[]
    inverted_string (α := ℝ) text = PipelineFormatter.finish (α := ℝ)
      { (default : PipelineFormatter) with steps := (read.1.map ProjProofs.PipeInv.flip).reverse, globals := read.2 } .Single ∧
    (read.2 = #[] → inverted_string (α := ℝ) text = Pipeline.render (α := ℝ) ⟨(read.1.map ProjProofs.PipeInv.flip).reverse⟩ .Single) := by
  intro read
  have main : inverted_string (α := ℝ) text = PipelineFormatter.finish (α := ℝ)
      { (default : PipelineFormatter) with steps := (read.1.map ProjProofs.PipeInv.flip).reverse, globals := read.2 } .Single := by
    have e : inverted_string (α := ℝ) text = PipelineFormatter.finish (α := ℝ) (PipelineFormatter.stop_inversion (α := ℝ)
        { (default : PipelineFormatter) with steps := #[] ++ read.1, globals := read.2, inversions := #[].push (((#[] : Array Step).size : ℕ) : ℤ) }) .Single := rfl
    rw [e, ProjProofs.PipeInv.stop_inversion_eq _ #[] read.1 #[] rfl rfl, Array.empty_append]
    rfl
  refine ⟨main, fun h => ?_⟩
  rw [main, h]
  rfl

end ProjModel.S7Text
