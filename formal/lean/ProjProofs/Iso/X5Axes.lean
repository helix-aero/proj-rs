import ProjProofs.Reals
import ProjProofs.Iso.Equiv
import ProjModel.Gen.iso19111.transform_export.s05
import ProjModel.Gen.projections.axisswap.s02
import ProjModel.Gen.projections.conversions.s02

/-! # The unit and axis steps of a CRS give its coordinates -/

namespace ProjModel.X5Axes
open ProjModel Gen.iso19111.model
set_option linter.unusedSimpArgs false

/-- A parameter `+k=v` as the engine holds it once read. -/
def X5Item (k v : String) : Gen.engine.Item := ⟨k, some v, "+" ++ k ++ "=" ++ v, true, false⟩

private theorem x5_neg : ¬ (-1 : ℝ) = 1 := by norm_num
private theorem x5_two : List.range 2 = [0, 1] := by decide
private theorem x5_one : (1.0 : ℝ) = 1 := by norm_num

private theorem x5_strips : Rs.stripPrefix "1" (Rs.pChar '-') = none ∧ Rs.stripPrefix "2" (Rs.pChar '-') = none ∧
    Rs.stripPrefix "-1" (Rs.pChar '-') = some "1" ∧ Rs.stripPrefix "-2" (Rs.pChar '-') = some "2" ∧
    (Rs.parseInt (-2147483648) 2147483647 ((Rs.getO (Rs.split "1" (Rs.pChar '-')) 0).getD "")).toOption.getD (0 : Int) = 1 ∧
    (Rs.parseInt (-2147483648) 2147483647 ((Rs.getO (Rs.split "2" (Rs.pChar '-')) 0).getD "")).toOption.getD (0 : Int) = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The coordinate of a point along a direction: east and north are the first and the second one. -/
def X5Along (direction : String) (c : Gen.engine.Coord ℝ) : ℝ :=
  match direction with | "east" => c.x | "west" => -c.x | "north" => c.y | "south" => -c.y | _ => 0

private theorem x5_flags (o : String) : Gen.engine.Params.flag (α := ℝ) ⟨#[X5Item "proj" "axisswap", X5Item "order" o]⟩ "order" = true := by
  simp [X5Item, Gen.engine.Params.flag, Gen.engine.Params.read, Gen.engine.Params.lookup]
private theorem x5_flags' (o : String) : Gen.engine.Params.flag (α := ℝ) ⟨#[X5Item "proj" "axisswap", X5Item "order" o]⟩ "axis" = false := by
  simp [X5Item, Gen.engine.Params.flag, Gen.engine.Params.read, Gen.engine.Params.lookup]
private theorem x5_text (o : String) : (Gen.engine.Params.text (α := ℝ) ⟨#[X5Item "proj" "axisswap", X5Item "order" o]⟩ "order").getD "" = o := by
  simp [X5Item, Gen.engine.Params.text, Gen.engine.Params.read, Gen.engine.Params.lookup]

/-- The point whose coordinates along `d` and `d'` are the two first ones of `c`. -/
def X5Point (d d' : String) (c : Gen.engine.Coord ℝ) : Gen.engine.Coord ℝ :=
  { c with x := if d = "east" then c.x else if d = "west" then -c.x else if d' = "east" then c.y else -c.y
           y := if d = "north" then c.x else if d = "south" then -c.x else if d' = "north" then c.y else -c.y }

/-- The step built from `+order=o` puts the coordinate along `d` first and the one along `d'` second,
and its inverse finds the point again. -/
def X5Swaps (fr : Gen.engine.Frame ℝ) (o d d' : String) : Prop :=
  ∃ e, Gen.projections.axisswap.build "axisswap" ⟨#[X5Item "proj" "axisswap", X5Item "order" o]⟩ fr =
    .ok (some e) ∧ (∀ c, e.forward c = .ok { c with x := X5Along d c, y := X5Along d' c }) ∧
    ∀ c, e.inverse c = .ok (X5Point d d' c)

private theorem x5_order_0 (fr : Gen.engine.Frame ℝ) : X5Swaps fr "1,-2" "east" "south" := by
  obtain ⟨p1, p2, p3, p4, q1, q2⟩ := x5_strips
  have h1 : (Rs.bytes "1,-2").find? (fun (byte : Int) => !(#[(49 : Int), (50 : Int), (51 : Int), (52 : Int), (45 : Int), (44 : Int)].contains byte)) = none := by decide +kernel
  have h2 : Rs.split "1,-2" (Rs.pChar ',') = #["1", "-2"] := by decide +kernel
  have h3 : Rs.endsWith "1,-2" (Rs.pChar ',') = false := by decide +kernel
  have h4 : "1,-2".isEmpty = false := by decide +kernel
  refine ⟨?e, ?h, ?k, ?b⟩
  case h =>
    unfold Gen.projections.axisswap.build
    simp only [x5_flags, x5_flags', x5_text, h1, h2, h3, h4]
    have r4 : (Rs.rangeI 0 4).toList = [0, 1, 2, 3] := by decide +kernel
    have n1 : Int.ofNat (Int.natAbs 1) = 1 := rfl
    have n2 : Int.ofNat (Int.natAbs 2) = 2 := rfl
    have z4 : ¬ (0 : ℤ) = 4 := by decide
    simp only [ne_eq, not_true_eq_false, Bool.false_eq_true, Bool.true_eq_false, or_self, ↓reduceIte, ← Array.forIn_toList,
      List.forIn_cons, List.forIn_nil, pure_bind, p1, p2, p3, p4, Int.reducePow, Int.reduceNeg, Int.reduceSub, q1, q2, r4, n1, n2, z4]
    rfl
  case k =>
    intro c
    simp [Gen.projections.axisswap.AxisSwap.toStep, Gen.projections.axisswap.AxisSwap.forward,
      Gen.projections.axisswap.AxisSwap.permute, Id.run, X5Along, Rs.setIdx, Rs.rangeI, Rs.idx, x5_one,
      ← Array.forIn_toList, Array.toList_range, x5_two, x5_neg]
    rfl
  case b =>
    intro c
    simp [Gen.projections.axisswap.AxisSwap.toStep, Gen.projections.axisswap.AxisSwap.inverse,
      Gen.projections.axisswap.AxisSwap.permute, Id.run, X5Point, Rs.setIdx, Rs.rangeI, Rs.idx, x5_one,
      ← Array.forIn_toList, Array.toList_range, x5_two, x5_neg]
    rfl

private theorem x5_order_1 (fr : Gen.engine.Frame ℝ) : X5Swaps fr "-1,2" "west" "north" := by
  obtain ⟨p1, p2, p3, p4, q1, q2⟩ := x5_strips
  have h1 : (Rs.bytes "-1,2").find? (fun (byte : Int) => !(#[(49 : Int), (50 : Int), (51 : Int), (52 : Int), (45 : Int), (44 : Int)].contains byte)) = none := by decide +kernel
  have h2 : Rs.split "-1,2" (Rs.pChar ',') = #["-1", "2"] := by decide +kernel
  have h3 : Rs.endsWith "-1,2" (Rs.pChar ',') = false := by decide +kernel
  have h4 : "-1,2".isEmpty = false := by decide +kernel
  refine ⟨?e, ?h, ?k, ?b⟩
  case h =>
    unfold Gen.projections.axisswap.build
    simp only [x5_flags, x5_flags', x5_text, h1, h2, h3, h4]
    have r4 : (Rs.rangeI 0 4).toList = [0, 1, 2, 3] := by decide +kernel
    have n1 : Int.ofNat (Int.natAbs 1) = 1 := rfl
    have n2 : Int.ofNat (Int.natAbs 2) = 2 := rfl
    have z4 : ¬ (0 : ℤ) = 4 := by decide
    simp only [ne_eq, not_true_eq_false, Bool.false_eq_true, Bool.true_eq_false, or_self, ↓reduceIte, ← Array.forIn_toList,
      List.forIn_cons, List.forIn_nil, pure_bind, p1, p2, p3, p4, Int.reducePow, Int.reduceNeg, Int.reduceSub, q1, q2, r4, n1, n2, z4]
    rfl
  case k =>
    intro c
    simp [Gen.projections.axisswap.AxisSwap.toStep, Gen.projections.axisswap.AxisSwap.forward,
      Gen.projections.axisswap.AxisSwap.permute, Id.run, X5Along, Rs.setIdx, Rs.rangeI, Rs.idx, x5_one,
      ← Array.forIn_toList, Array.toList_range, x5_two, x5_neg]
    rfl
  case b =>
    intro c
    simp [Gen.projections.axisswap.AxisSwap.toStep, Gen.projections.axisswap.AxisSwap.inverse,
      Gen.projections.axisswap.AxisSwap.permute, Id.run, X5Point, Rs.setIdx, Rs.rangeI, Rs.idx, x5_one,
      ← Array.forIn_toList, Array.toList_range, x5_two, x5_neg]
    rfl

private theorem x5_order_2 (fr : Gen.engine.Frame ℝ) : X5Swaps fr "-1,-2" "west" "south" := by
  obtain ⟨p1, p2, p3, p4, q1, q2⟩ := x5_strips
  have h1 : (Rs.bytes "-1,-2").find? (fun (byte : Int) => !(#[(49 : Int), (50 : Int), (51 : Int), (52 : Int), (45 : Int), (44 : Int)].contains byte)) = none := by decide +kernel
  have h2 : Rs.split "-1,-2" (Rs.pChar ',') = #["-1", "-2"] := by decide +kernel
  have h3 : Rs.endsWith "-1,-2" (Rs.pChar ',') = false := by decide +kernel
  have h4 : "-1,-2".isEmpty = false := by decide +kernel
  refine ⟨?e, ?h, ?k, ?b⟩
  case h =>
    unfold Gen.projections.axisswap.build
    simp only [x5_flags, x5_flags', x5_text, h1, h2, h3, h4]
    have r4 : (Rs.rangeI 0 4).toList = [0, 1, 2, 3] := by decide +kernel
    have n1 : Int.ofNat (Int.natAbs 1) = 1 := rfl
    have n2 : Int.ofNat (Int.natAbs 2) = 2 := rfl
    have z4 : ¬ (0 : ℤ) = 4 := by decide
    simp only [ne_eq, not_true_eq_false, Bool.false_eq_true, Bool.true_eq_false, or_self, ↓reduceIte, ← Array.forIn_toList,
      List.forIn_cons, List.forIn_nil, pure_bind, p1, p2, p3, p4, Int.reducePow, Int.reduceNeg, Int.reduceSub, q1, q2, r4, n1, n2, z4]
    rfl
  case k =>
    intro c
    simp [Gen.projections.axisswap.AxisSwap.toStep, Gen.projections.axisswap.AxisSwap.forward,
      Gen.projections.axisswap.AxisSwap.permute, Id.run, X5Along, Rs.setIdx, Rs.rangeI, Rs.idx, x5_one,
      ← Array.forIn_toList, Array.toList_range, x5_two, x5_neg]
    rfl
  case b =>
    intro c
    simp [Gen.projections.axisswap.AxisSwap.toStep, Gen.projections.axisswap.AxisSwap.inverse,
      Gen.projections.axisswap.AxisSwap.permute, Id.run, X5Point, Rs.setIdx, Rs.rangeI, Rs.idx, x5_one,
      ← Array.forIn_toList, Array.toList_range, x5_two, x5_neg]
    rfl

private theorem x5_order_3 (fr : Gen.engine.Frame ℝ) : X5Swaps fr "2,1" "north" "east" := by
  obtain ⟨p1, p2, p3, p4, q1, q2⟩ := x5_strips
  have h1 : (Rs.bytes "2,1").find? (fun (byte : Int) => !(#[(49 : Int), (50 : Int), (51 : Int), (52 : Int), (45 : Int), (44 : Int)].contains byte)) = none := by decide +kernel
  have h2 : Rs.split "2,1" (Rs.pChar ',') = #["2", "1"] := by decide +kernel
  have h3 : Rs.endsWith "2,1" (Rs.pChar ',') = false := by decide +kernel
  have h4 : "2,1".isEmpty = false := by decide +kernel
  refine ⟨?e, ?h, ?k, ?b⟩
  case h =>
    unfold Gen.projections.axisswap.build
    simp only [x5_flags, x5_flags', x5_text, h1, h2, h3, h4]
    have r4 : (Rs.rangeI 0 4).toList = [0, 1, 2, 3] := by decide +kernel
    have n1 : Int.ofNat (Int.natAbs 1) = 1 := rfl
    have n2 : Int.ofNat (Int.natAbs 2) = 2 := rfl
    have z4 : ¬ (0 : ℤ) = 4 := by decide
    simp only [ne_eq, not_true_eq_false, Bool.false_eq_true, Bool.true_eq_false, or_self, ↓reduceIte, ← Array.forIn_toList,
      List.forIn_cons, List.forIn_nil, pure_bind, p1, p2, p3, p4, Int.reducePow, Int.reduceNeg, Int.reduceSub, q1, q2, r4, n1, n2, z4]
    rfl
  case k =>
    intro c
    simp [Gen.projections.axisswap.AxisSwap.toStep, Gen.projections.axisswap.AxisSwap.forward,
      Gen.projections.axisswap.AxisSwap.permute, Id.run, X5Along, Rs.setIdx, Rs.rangeI, Rs.idx, x5_one,
      ← Array.forIn_toList, Array.toList_range, x5_two, x5_neg]
  case b =>
    intro c
    simp [Gen.projections.axisswap.AxisSwap.toStep, Gen.projections.axisswap.AxisSwap.inverse,
      Gen.projections.axisswap.AxisSwap.permute, Id.run, X5Point, Rs.setIdx, Rs.rangeI, Rs.idx, x5_one,
      ← Array.forIn_toList, Array.toList_range, x5_two, x5_neg]

private theorem x5_order_4 (fr : Gen.engine.Frame ℝ) : X5Swaps fr "2,-1" "north" "west" := by
  obtain ⟨p1, p2, p3, p4, q1, q2⟩ := x5_strips
  have h1 : (Rs.bytes "2,-1").find? (fun (byte : Int) => !(#[(49 : Int), (50 : Int), (51 : Int), (52 : Int), (45 : Int), (44 : Int)].contains byte)) = none := by decide +kernel
  have h2 : Rs.split "2,-1" (Rs.pChar ',') = #["2", "-1"] := by decide +kernel
  have h3 : Rs.endsWith "2,-1" (Rs.pChar ',') = false := by decide +kernel
  have h4 : "2,-1".isEmpty = false := by decide +kernel
  refine ⟨?e, ?h, ?k, ?b⟩
  case h =>
    unfold Gen.projections.axisswap.build
    simp only [x5_flags, x5_flags', x5_text, h1, h2, h3, h4]
    have r4 : (Rs.rangeI 0 4).toList = [0, 1, 2, 3] := by decide +kernel
    have n1 : Int.ofNat (Int.natAbs 1) = 1 := rfl
    have n2 : Int.ofNat (Int.natAbs 2) = 2 := rfl
    have z4 : ¬ (0 : ℤ) = 4 := by decide
    simp only [ne_eq, not_true_eq_false, Bool.false_eq_true, Bool.true_eq_false, or_self, ↓reduceIte, ← Array.forIn_toList,
      List.forIn_cons, List.forIn_nil, pure_bind, p1, p2, p3, p4, Int.reducePow, Int.reduceNeg, Int.reduceSub, q1, q2, r4, n1, n2, z4]
    rfl
  case k =>
    intro c
    simp [Gen.projections.axisswap.AxisSwap.toStep, Gen.projections.axisswap.AxisSwap.forward,
      Gen.projections.axisswap.AxisSwap.permute, Id.run, X5Along, Rs.setIdx, Rs.rangeI, Rs.idx, x5_one,
      ← Array.forIn_toList, Array.toList_range, x5_two, x5_neg]
    rfl
  case b =>
    intro c
    simp [Gen.projections.axisswap.AxisSwap.toStep, Gen.projections.axisswap.AxisSwap.inverse,
      Gen.projections.axisswap.AxisSwap.permute, Id.run, X5Point, Rs.setIdx, Rs.rangeI, Rs.idx, x5_one,
      ← Array.forIn_toList, Array.toList_range, x5_two, x5_neg]
    rfl

private theorem x5_order_5 (fr : Gen.engine.Frame ℝ) : X5Swaps fr "-2,1" "south" "east" := by
  obtain ⟨p1, p2, p3, p4, q1, q2⟩ := x5_strips
  have h1 : (Rs.bytes "-2,1").find? (fun (byte : Int) => !(#[(49 : Int), (50 : Int), (51 : Int), (52 : Int), (45 : Int), (44 : Int)].contains byte)) = none := by decide +kernel
  have h2 : Rs.split "-2,1" (Rs.pChar ',') = #["-2", "1"] := by decide +kernel
  have h3 : Rs.endsWith "-2,1" (Rs.pChar ',') = false := by decide +kernel
  have h4 : "-2,1".isEmpty = false := by decide +kernel
  refine ⟨?e, ?h, ?k, ?b⟩
  case h =>
    unfold Gen.projections.axisswap.build
    simp only [x5_flags, x5_flags', x5_text, h1, h2, h3, h4]
    have r4 : (Rs.rangeI 0 4).toList = [0, 1, 2, 3] := by decide +kernel
    have n1 : Int.ofNat (Int.natAbs 1) = 1 := rfl
    have n2 : Int.ofNat (Int.natAbs 2) = 2 := rfl
    have z4 : ¬ (0 : ℤ) = 4 := by decide
    simp only [ne_eq, not_true_eq_false, Bool.false_eq_true, Bool.true_eq_false, or_self, ↓reduceIte, ← Array.forIn_toList,
      List.forIn_cons, List.forIn_nil, pure_bind, p1, p2, p3, p4, Int.reducePow, Int.reduceNeg, Int.reduceSub, q1, q2, r4, n1, n2, z4]
    rfl
  case k =>
    intro c
    simp [Gen.projections.axisswap.AxisSwap.toStep, Gen.projections.axisswap.AxisSwap.forward,
      Gen.projections.axisswap.AxisSwap.permute, Id.run, X5Along, Rs.setIdx, Rs.rangeI, Rs.idx, x5_one,
      ← Array.forIn_toList, Array.toList_range, x5_two, x5_neg]
    rfl
  case b =>
    intro c
    simp [Gen.projections.axisswap.AxisSwap.toStep, Gen.projections.axisswap.AxisSwap.inverse,
      Gen.projections.axisswap.AxisSwap.permute, Id.run, X5Point, Rs.setIdx, Rs.rangeI, Rs.idx, x5_one,
      ← Array.forIn_toList, Array.toList_range, x5_two, x5_neg]
    rfl

private theorem x5_order_6 (fr : Gen.engine.Frame ℝ) : X5Swaps fr "-2,-1" "south" "west" := by
  obtain ⟨p1, p2, p3, p4, q1, q2⟩ := x5_strips
  have h1 : (Rs.bytes "-2,-1").find? (fun (byte : Int) => !(#[(49 : Int), (50 : Int), (51 : Int), (52 : Int), (45 : Int), (44 : Int)].contains byte)) = none := by decide +kernel
  have h2 : Rs.split "-2,-1" (Rs.pChar ',') = #["-2", "-1"] := by decide +kernel
  have h3 : Rs.endsWith "-2,-1" (Rs.pChar ',') = false := by decide +kernel
  have h4 : "-2,-1".isEmpty = false := by decide +kernel
  refine ⟨?e, ?h, ?k, ?b⟩
  case h =>
    unfold Gen.projections.axisswap.build
    simp only [x5_flags, x5_flags', x5_text, h1, h2, h3, h4]
    have r4 : (Rs.rangeI 0 4).toList = [0, 1, 2, 3] := by decide +kernel
    have n1 : Int.ofNat (Int.natAbs 1) = 1 := rfl
    have n2 : Int.ofNat (Int.natAbs 2) = 2 := rfl
    have z4 : ¬ (0 : ℤ) = 4 := by decide
    simp only [ne_eq, not_true_eq_false, Bool.false_eq_true, Bool.true_eq_false, or_self, ↓reduceIte, ← Array.forIn_toList,
      List.forIn_cons, List.forIn_nil, pure_bind, p1, p2, p3, p4, Int.reducePow, Int.reduceNeg, Int.reduceSub, q1, q2, r4, n1, n2, z4]
    rfl
  case k =>
    intro c
    simp [Gen.projections.axisswap.AxisSwap.toStep, Gen.projections.axisswap.AxisSwap.forward,
      Gen.projections.axisswap.AxisSwap.permute, Id.run, X5Along, Rs.setIdx, Rs.rangeI, Rs.idx, x5_one,
      ← Array.forIn_toList, Array.toList_range, x5_two, x5_neg]
    rfl
  case b =>
    intro c
    simp [Gen.projections.axisswap.AxisSwap.toStep, Gen.projections.axisswap.AxisSwap.inverse,
      Gen.projections.axisswap.AxisSwap.permute, Id.run, X5Point, Rs.setIdx, Rs.rangeI, Rs.idx, x5_one,
      ← Array.forIn_toList, Array.toList_range, x5_two, x5_neg]
    rfl

/-- The eight pairs of horizontal directions at a right angle. -/
def X5Pairs : List (String × String) := [("east", "north"), ("east", "south"), ("west", "north"), ("west", "south"),
  ("north", "east"), ("north", "west"), ("south", "east"), ("south", "west")]

private theorem x5_built (f : Gen.iso19111.pipeline.PipelineFormatter) (name : String) (ps : Array Gen.iso19111.pipeline.Param) (k v : String) :
    Gen.iso19111.pipeline.PipelineFormatter.add_param (α := ℝ) { f with steps := f.steps.push ⟨name, false, ps⟩ } k v =
      { f with steps := f.steps.push ⟨name, false, ps.push ⟨k, v⟩⟩ } := by
  have h : ¬ (f.steps.push (⟨name, false, ps⟩ : Gen.iso19111.pipeline.Step)).isEmpty = true := by simp
  have e : (Int.ofNat (f.steps.push (⟨name, false, ps⟩ : Gen.iso19111.pipeline.Step)).size - 1) = Int.ofNat f.steps.size := by
    simp
  have g : (0 : ℤ) ≤ Int.ofNat f.steps.size ∧ Int.ofNat f.steps.size <
      Int.ofNat (f.steps.push (⟨name, false, ps⟩ : Gen.iso19111.pipeline.Step)).size := by simp
  unfold Gen.iso19111.pipeline.PipelineFormatter.add_param Gen.iso19111.pipeline.PipelineFormatter.push_param
  simp only [Id.run, ite_eq_right h, e, ite_eq_left g, pure_bind]
  simp [Rs.setIdx, Rs.idx, pure]
  apply Array.ext
  · simp
  · intro i h1 h2
    by_cases hi : i = f.steps.size
    · subst hi; simp
    · have : i < f.steps.size := by simp at h2; omega
      rw [Array.getElem_setIfInBounds_ne (by simp; omega) (Ne.symm hi)]
      simp [Array.getElem_push, this]

private theorem x5_step (f : Gen.iso19111.pipeline.PipelineFormatter) (name : String) :
    Gen.iso19111.pipeline.PipelineFormatter.add_step (α := ℝ) f name = { f with steps := f.steps.push ⟨name, false, #[]⟩ } := rfl

/-! ## The units -/

private theorem x5_unit_ids : ((Gen.projections.conversions.named_units (α := ℝ)).toList.map (·.id')).Nodup := by
  simp only [Gen.projections.conversions.named_units, List.map_cons, List.map_nil]
  decide

private theorem x5_unit_names : ∀ r ∈ (Gen.projections.conversions.named_units (α := ℝ)).toList,
    0 < r.factor ∧ (Gen.engine.proj_number (α := ℝ) r.id').isNone = true ∧ (r.linear = true → r.horizontal = .Whatever) := by
  simp only [Gen.projections.conversions.named_units, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true,
    Gen.projections.conversions.DEG_TO_RAD, Gen.projections.conversions.GRAD_TO_RAD]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact ⟨by norm_num, by decide +kernel⟩

/-- The engine reads the size written for a unit that has no PROJ name within `ε`, relative. -/
def X5Sized (ε : ℝ) (u : UnitOfMeasure ℝ) : Prop :=
  Gen.iso19111.projstring.proj_unit_name u = none →
    ∃ y, Gen.engine.proj_number (α := ℝ) (Gen.iso19111.pipeline.proj_number (α := ℝ) u.factor) = some y ∧
      |y - u.factor| ≤ ε * u.factor

private theorem x5_find {β : Type} (g : β → String) (l : List β) (n : (l.map g).Nodup) (r : β) (h : r ∈ l) :
    l.find? (fun x => decide (g x = g r)) = some r := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    rw [List.map_cons, List.nodup_cons] at n
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have : g x ≠ g r := fun e => n.1 (e ▸ List.mem_map_of_mem h)
      rw [List.find?_cons_of_neg (by simpa using this)]
      exact ih n.2 h

private theorem x5_resolved (id : String) (r : Gen.projections.conversions.NamedUnit ℝ) (key : String)
    (h : r ∈ (Gen.projections.conversions.named_units (α := ℝ)).toList) (hid : r.id' = id) :
    Gen.projections.conversions.resolve_unit (α := ℝ) id key = .ok ⟨r.factor, some r.linear, r.horizontal⟩ := by
  have f := x5_find (·.id') _ x5_unit_ids r h
  rw [Array.find?_toList, hid] at f
  unfold Gen.projections.conversions.resolve_unit
  rw [f]
  rfl

private theorem x5_ratio (u y δ : ℝ) (hu : 0 < u) (h0 : 0 ≤ δ) (h1 : δ ≤ 2 / 1000) (h : |y - u| ≤ δ * u) :
    0 < y ∧ |u / y - 1| ≤ 2 * δ := by
  have h' := abs_le.1 h
  have py : 0 < y := by nlinarith
  refine ⟨py, ?_⟩
  have : u / y - 1 = (u - y) / y := by field_simp
  rw [this, abs_div, abs_of_pos py, div_le_iff₀ py, abs_sub_comm]
  nlinarith

private theorem x5_unit (u : UnitOfMeasure ℝ) (key : String) (ε : ℝ) (hu : 0 < u.factor)
    (hk : u.kind = .Linear ∨ u.kind = .Angular) (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 1000) (hs : X5Sized ε u) :
    ∃ r, Gen.projections.conversions.resolve_unit (α := ℝ) (Gen.iso19111.transform_export.unit_text u) key = .ok r ∧
      0 < r.factor ∧ |u.factor / r.factor - 1| ≤ 2 * ε + 2e-10 ∧
      (r.linear = none ∨ r.linear = some (decide (u.kind = .Linear))) ∧
      (u.kind = .Linear → r.horizontal ≠ .Radians) := by
  have cs : UnitOfMeasure.conversion_to_si (α := ℝ) u = u.factor := rfl
  rcases hn : Gen.iso19111.projstring.proj_unit_name u with _ | id
  · obtain ⟨y, hy, ey⟩ := hs hn
    obtain ⟨py, ry⟩ := x5_ratio u.factor y ε hu h0 (by linarith) ey
    have t : Gen.iso19111.transform_export.unit_text u = Gen.iso19111.pipeline.proj_number (α := ℝ) u.factor := by
      unfold Gen.iso19111.transform_export.unit_text
      rw [hn]; rfl
    rw [t]
    set txt := Gen.iso19111.pipeline.proj_number (α := ℝ) u.factor
    have nf : (Gen.projections.conversions.named_units (α := ℝ)).find? (fun unit => decide (unit.id' = txt)) = none := by
      rw [← Array.find?_toList, List.find?_eq_none]
      intro r hr hc
      have e : r.id' = txt := by simpa using hc
      have := (x5_unit_names r hr).2.1
      rw [e, hy] at this
      cases this
    refine ⟨⟨y, none, .Whatever⟩, ?_, py, by linarith, Or.inl rfl, fun _ => by simp⟩
    unfold Gen.projections.conversions.resolve_unit
    have z : ¬ (Num.eq y (0.0 : ℝ) ∨ Num.eq ((1.0 : ℝ) / y) (0.0 : ℝ)) := by
      norm_num [num_ofScientific, num_eq, py.ne']
    simp only [nf, hy, bind, Except.bind, pure, Except.pure, ite_eq_right z]
  · have t : Gen.iso19111.transform_export.unit_text u = id := by
      unfold Gen.iso19111.transform_export.unit_text
      rw [hn]; rfl
    rw [t]
    have key' : ∃ r ∈ (Gen.projections.conversions.named_units (α := ℝ)).toList, r.id' = id ∧
        r.linear = decide (u.kind = .Linear) ∧ |r.factor - u.factor| < 1e-10 * u.factor := by
      unfold Gen.iso19111.projstring.proj_unit_name UnitOfMeasure.kind' at hn
      rcases hk with k | k <;> rw [k] at hn <;> simp only [cs] at hn
      · unfold Gen.projections.conversions.linear_proj_unit at hn
        rw [← Array.findSome?_toList] at hn
        obtain ⟨r, hr, hc⟩ := List.exists_of_findSome?_eq_some hn
        split at hc
        · rename_i c
          cases hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at c
          refine ⟨r, hr, rfl, by simp [k, c.1], ?_⟩
          have := c.2
          change |r.factor - u.factor| < _ * |u.factor| at this
          rw [abs_of_pos hu] at this
          norm_num at this ⊢
          exact this
        · cases hc
      · unfold Gen.projections.conversions.angular_proj_unit at hn
        rw [← Array.findSome?_toList] at hn
        obtain ⟨r, hr, hc⟩ := List.exists_of_findSome?_eq_some hn
        split at hc
        · rename_i c
          cases hc
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at c
          refine ⟨r, hr, rfl, by simp [k, c.1], ?_⟩
          have := c.2
          change |r.factor - u.factor| < _ * |u.factor| at this
          rw [abs_of_pos hu] at this
          norm_num at this ⊢
          exact this
        · cases hc
    obtain ⟨r, hr, e1, e2, e3⟩ := key'
    obtain ⟨py, ry⟩ := x5_ratio u.factor r.factor 1e-10 hu (by norm_num) (by norm_num) e3.le
    refine ⟨_, x5_resolved id r key hr e1, py, by norm_num at ry ⊢; linarith, Or.inr (by rw [e2]), fun k => ?_⟩
    have := (x5_unit_names r hr).2.2 (by rw [e2]; simp [k])
    simp [this]

/-! ## The steps, built and run -/

/-- The parameters of a step as the engine receives them. -/
def X5Params (s : Gen.iso19111.pipeline.Step) : Gen.engine.Params :=
  ⟨#[X5Item "proj" s.name] ++ s.params.map fun p => X5Item p.key p.value⟩

/-- The engine builds each step from its parameters and applies them in order, from `c` to `c'`. -/
def X5Run (fr : Gen.engine.Frame ℝ) : List Gen.iso19111.pipeline.Step → Gen.engine.Coord ℝ → Gen.engine.Coord ℝ → Prop
  | [], c, c' => c' = c
  | s :: l, c, c' => ∃ e m, (if s.name = "axisswap" then Gen.projections.axisswap.build s.name (X5Params s) fr
      else Gen.projections.conversions.build s.name (X5Params s) fr) = .ok (some e) ∧ s.inverted = false ∧
      e.forward c = .ok m ∧ X5Run fr l m c'

/-- The same steps backward: the last one first, each by its inverse. -/
def X5Back (fr : Gen.engine.Frame ℝ) : List Gen.iso19111.pipeline.Step → Gen.engine.Coord ℝ → Gen.engine.Coord ℝ → Prop
  | [], c, c' => c' = c
  | s :: l, c, c' => ∃ e m, (if s.name = "axisswap" then Gen.projections.axisswap.build s.name (X5Params s) fr
      else Gen.projections.conversions.build s.name (X5Params s) fr) = .ok (some e) ∧ s.inverted = false ∧
      X5Back fr l c m ∧ e.inverse m = .ok c'

/-- A frame without `+lon_wrap`, vertical unit, `+z_0`, `+lon_0`, `+pm` or `+geoc`. -/
structure X5Plain (fr : Gen.engine.Frame ℝ) : Prop where
  wrap : fr.lon_wrap = none
  vertical : fr.vfr_meter = 1
  z0 : fr.z0 = 0
  lam0 : fr.lam0 = 0
  greenwich : fr.from_greenwich = 0
  geoc : fr.geoc = false

/-- A unit of the kind asked, with a size, whose text the engine reads. -/
structure X5Good (ε : ℝ) (k : UnitKind) (u : UnitOfMeasure ℝ) : Prop where
  size : 0 < u.factor
  kind : u.kind = k
  read : X5Sized ε u

private theorem x5_base (key : String) :
    Gen.projections.conversions.resolve_unit (α := ℝ) "rad" key = .ok ⟨1.0, some false, .Radians⟩ ∧
    Gen.projections.conversions.resolve_unit (α := ℝ) "m" key = .ok ⟨1.0, some true, .Whatever⟩ := by
  constructor
  · exact x5_resolved "rad" ⟨"rad", 1.0, false, .Radians⟩ key (by simp [Gen.projections.conversions.named_units]) rfl
  · exact x5_resolved "m" ⟨"m", 1.0, true, .Whatever⟩ key (by simp [Gen.projections.conversions.named_units]) rfl

/-- The parameters of a unit step from `base` to `u`, and from metres to `v` for the height. -/
private noncomputable def x5_params (base : String) (u : UnitOfMeasure ℝ) (v : Option (UnitOfMeasure ℝ)) : Array Gen.iso19111.pipeline.Param :=
  match v with
  | none => #[⟨"xy_in", base⟩, ⟨"xy_out", Gen.iso19111.transform_export.unit_text u⟩]
  | some v => #[⟨"xy_in", base⟩, ⟨"z_in", "m"⟩, ⟨"xy_out", Gen.iso19111.transform_export.unit_text u⟩,
      ⟨"z_out", Gen.iso19111.transform_export.unit_text v⟩]

private theorem x5_same (l : Bool) (r : Option Bool) (key : String) (h : r = none ∨ r = some l) :
    Gen.projections.conversions.same_family (α := ℝ) (some l) r key = .ok () := by
  rcases h with rfl | rfl <;> simp [Gen.projections.conversions.same_family, pure, Except.pure, bind, Except.bind]

private theorem x5_made (fr : Gen.engine.Frame ℝ) (f1 : fr.lon_wrap = none) (f2 : fr.vfr_meter = 1) (f3 : fr.z0 = 0)
    (base : String) (k : UnitKind) (hb : base = "rad" ∧ k = .Angular ∨ base = "m" ∧ k = .Linear)
    (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 1000) (u : UnitOfMeasure ℝ) (v : Option (UnitOfMeasure ℝ))
    (hu : X5Good ε k u) (hv : ∀ w, v = some w → X5Good ε .Linear w) :
    ∃ q, Gen.projections.conversions.build "unitconvert" (X5Params ⟨"unitconvert", false, x5_params base u v⟩) fr =
        .ok (some (Gen.projections.conversions.UnitConvert.toStep (α := ℝ) q)) ∧
      (q.t_in = none ∧ q.t_out = none ∧ q.lon_wrap = none ∧ q.vfr_meter = 1 ∧ q.z0 = 0) ∧
      (q.lam0 = fr.lam0 ∧ q.from_greenwich = fr.from_greenwich ∧ q.geoc = fr.geoc ∧ (base = "m" → q.left = .Whatever)) ∧
      (∃ y, 0 < y ∧ q.xy_factor = 1 / y ∧ |u.factor / y - 1| ≤ 2 * ε + 2e-10) ∧ (v = none → q.z_factor = 1) ∧
      (∀ w, v = some w → ∃ y, 0 < y ∧ q.z_factor = 1 / y ∧ |w.factor / y - 1| ≤ 2 * ε + 2e-10) := by
  have hk : u.kind = .Linear ∨ u.kind = .Angular := by
    rw [hu.kind]; rcases hb with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp
  obtain ⟨r, r1, r2, r3, r4, -⟩ := x5_unit u "xy_out" ε hu.size hk h0 h1 hu.read
  obtain ⟨hz, b1, bz⟩ : ∃ z, Gen.projections.conversions.resolve_unit (α := ℝ) base "xy_in" = .ok ⟨1.0, some (decide (u.kind = .Linear)), z⟩ ∧
      (base = "m" → z = .Whatever) := by
    rcases hb with ⟨rfl, k⟩ | ⟨rfl, k⟩
    · exact ⟨_, by rw [(x5_base "xy_in").1, hu.kind, k]; rfl, by decide⟩
    · exact ⟨_, by rw [(x5_base "xy_in").2, hu.kind, k]; rfl, fun _ => rfl⟩
  have b2 := (x5_base "z_in").2
  have s1 := x5_same (decide (u.kind = .Linear)) r.linear "xy_in" r4
  have made : ∀ q, Gen.projections.conversions.UnitConvert.create (α := ℝ) (X5Params ⟨"unitconvert", false, x5_params base u v⟩) fr = .ok q →
      Gen.projections.conversions.build "unitconvert" (X5Params ⟨"unitconvert", false, x5_params base u v⟩) fr =
        .ok (some (Gen.projections.conversions.UnitConvert.toStep (α := ℝ) q)) := by
    intro q hq
    unfold Gen.projections.conversions.build
    simp only [hq, bind, Except.bind, pure, Except.pure]
  have s0 : Gen.projections.conversions.same_family (α := ℝ) none none "z_in" = .ok () := rfl
  rcases v with _ | w
  · have : ∃ q, Gen.projections.conversions.UnitConvert.create (α := ℝ) (X5Params ⟨"unitconvert", false, x5_params base u none⟩) fr = .ok q ∧
        (q.t_in = none ∧ q.t_out = none ∧ q.lon_wrap = none ∧ q.vfr_meter = 1 ∧ q.z0 = 0) ∧
        (q.lam0 = fr.lam0 ∧ q.from_greenwich = fr.from_greenwich ∧ q.geoc = fr.geoc ∧ q.left = hz) ∧
        q.xy_factor = 1 / r.factor ∧ q.z_factor = 1 := by
      unfold Gen.projections.conversions.UnitConvert.create
      simp [X5Params, x5_params, X5Item, Gen.projections.conversions.take_scale, Gen.projections.conversions.parse_time,
        Gen.engine.Params.flag, Gen.engine.Params.text, Gen.engine.Params.read, Gen.engine.Params.lookup, b1, r1, s1,
        bind, Except.bind, pure, Except.pure, f1, f2, f3, s0, x5_one]
    obtain ⟨q, q0, q1, ⟨q2, q3, q4, q5⟩, q6, q7⟩ := this
    exact ⟨q, made q q0, q1, ⟨q2, q3, q4, fun h => by rw [q5, bz h]⟩, ⟨_, r2, q6, r3⟩, fun _ => q7, by simp⟩
  · obtain ⟨r', r1', r2', r3', r4', -⟩ := x5_unit w "z_out" ε (hv w rfl).size (Or.inl (hv w rfl).kind) h0 h1 (hv w rfl).read
    rw [(hv w rfl).kind] at r4'
    have s2 := x5_same true r'.linear "z_in" (by simpa using r4')
    have : ∃ q, Gen.projections.conversions.UnitConvert.create (α := ℝ) (X5Params ⟨"unitconvert", false, x5_params base u (some w)⟩) fr = .ok q ∧
        (q.t_in = none ∧ q.t_out = none ∧ q.lon_wrap = none ∧ q.vfr_meter = 1 ∧ q.z0 = 0) ∧
        (q.lam0 = fr.lam0 ∧ q.from_greenwich = fr.from_greenwich ∧ q.geoc = fr.geoc ∧ q.left = hz) ∧
        q.xy_factor = 1 / r.factor ∧ q.z_factor = 1 / r'.factor := by
      unfold Gen.projections.conversions.UnitConvert.create
      simp [X5Params, x5_params, X5Item, Gen.projections.conversions.take_scale, Gen.projections.conversions.parse_time,
        Gen.engine.Params.flag, Gen.engine.Params.text, Gen.engine.Params.read, Gen.engine.Params.lookup, b1, b2, r1, r1', s1, s2,
        bind, Except.bind, pure, Except.pure, f1, f2, f3, x5_one]
    obtain ⟨q, q0, q1, ⟨q2, q3, q4, q5⟩, q6, q7⟩ := this
    refine ⟨q, made q q0, q1, ⟨q2, q3, q4, fun h => by rw [q5, bz h]⟩, ⟨_, r2, q6, r3⟩, by simp, ?_⟩
    rintro w' h
    cases h
    exact ⟨_, r2', q7, r3'⟩

private theorem x5_convert (fr : Gen.engine.Frame ℝ) (f1 : fr.lon_wrap = none) (f2 : fr.vfr_meter = 1) (f3 : fr.z0 = 0)
    (base : String) (k : UnitKind) (hb : base = "rad" ∧ k = .Angular ∨ base = "m" ∧ k = .Linear)
    (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 1000) (u : UnitOfMeasure ℝ) (v : Option (UnitOfMeasure ℝ))
    (hu : X5Good ε k u) (hv : ∀ w, v = some w → X5Good ε .Linear w) :
    ∃ e F H, Gen.projections.conversions.build "unitconvert" (X5Params ⟨"unitconvert", false, x5_params base u v⟩) fr = .ok (some e) ∧
      |u.factor * F - 1| ≤ 2 * ε + 2e-10 ∧ (v = none → H = 1) ∧ (∀ w, v = some w → |w.factor * H - 1| ≤ 2 * ε + 2e-10) ∧
      ∀ c, e.forward c = .ok { c with x := c.x * F, y := c.y * F, z := c.z * H } := by
  obtain ⟨q, q0, ⟨q1, q2, q3, q4, q5⟩, -, ⟨y, -, y1, y2⟩, z1, z2⟩ := x5_made fr f1 f2 f3 base k hb ε h0 h1 u v hu hv
  refine ⟨_, q.xy_factor, q.z_factor, q0, by rw [y1, mul_one_div]; exact y2, z1, ?_, ?_⟩
  · intro w hw
    obtain ⟨y', -, y1', y2'⟩ := z2 w hw
    rw [y1', mul_one_div]; exact y2'
  · intro c
    show Gen.projections.conversions.UnitConvert.forward (α := ℝ) q c = _
    unfold Gen.projections.conversions.UnitConvert.forward Gen.projections.conversions.UnitConvert.convert
    by_cases hr : q.right = .Radians <;>
    simp [hr, q1, q2, q3, q4, q5, Gen.projections.conversions.convert_time, Gen.engine.wrap_longitude, Id.run, pure, Except.pure, bind, Except.bind]

private theorem x5_flip (u y δ : ℝ) (py : 0 < y) (hu : 0 < u) (h1 : δ ≤ 1 / 400) (h0 : 0 ≤ δ) (h : |u / y - 1| ≤ δ) :
    |y - u| ≤ 3 / 2 * δ * u := by
  have : u / y - 1 = (u - y) / y := by field_simp
  rw [this, abs_div, abs_of_pos py, div_le_iff₀ py, abs_sub_comm] at h
  have := abs_le.1 h
  refine h.trans ?_
  nlinarith

private theorem x5_adjlon (x : ℝ) : ∃ k : ℤ, Gen.angle.adjlon x = x - 2 * Real.pi * k := by
  unfold Gen.angle.adjlon
  by_cases h : Num.abs x < (Num.pi : ℝ) + (1.0e-12 : ℝ)
  · refine ⟨0, ?_⟩
    simp only [ite_eq_left h, Id.run]
    simp [pure]
  · refine ⟨⌊(x + Real.pi) / Rs.tau⌋, ?_⟩
    have t : (Rs.tau : ℝ) = 2 * Real.pi := by show (2.0 : ℝ) * Real.pi = _; norm_num
    simp only [ite_eq_right h, Id.run]
    show x + Real.pi - Rs.tau * (⌊(x + Real.pi) / Rs.tau⌋ : ℝ) - Real.pi = _
    rw [t]; ring

private theorem x5_convert_back (fr : Gen.engine.Frame ℝ) (f1 : fr.lon_wrap = none) (f2 : fr.vfr_meter = 1) (f3 : fr.z0 = 0)
    (g1 : fr.lam0 = 0) (g2 : fr.from_greenwich = 0) (g3 : fr.geoc = false)
    (base : String) (k : UnitKind) (hb : base = "rad" ∧ k = .Angular ∨ base = "m" ∧ k = .Linear)
    (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 1000) (u : UnitOfMeasure ℝ) (v : Option (UnitOfMeasure ℝ))
    (hu : X5Good ε k u) (hv : ∀ w, v = some w → X5Good ε .Linear w) :
    ∃ e y y', Gen.projections.conversions.build "unitconvert" (X5Params ⟨"unitconvert", false, x5_params base u v⟩) fr = .ok (some e) ∧
      |y - u.factor| ≤ (3 * ε + 3e-10) * u.factor ∧ (v = none → y' = 1) ∧
      (∀ w, v = some w → |y' - w.factor| ≤ (3 * ε + 3e-10) * w.factor) ∧
      ∀ c, ∃ n : ℤ, (base = "m" → n = 0) ∧
        e.inverse c = .ok { c with x := c.x * y - 2 * Real.pi * n, y := c.y * y, z := c.z * y' } := by
  obtain ⟨q, q0, ⟨q1, q2, q3, q4, q5⟩, ⟨l1, l2, l3, l4⟩, ⟨y, py, y1, y2⟩, z1, z2⟩ := x5_made fr f1 f2 f3 base k hb ε h0 h1 u v hu hv
  have flip : ∀ a b : ℝ, 0 < a → 0 < b → |b / a - 1| ≤ 2 * ε + 2e-10 → |a - b| ≤ (3 * ε + 3e-10) * b := by
    intro a b pa pb h
    have := x5_flip b a _ pa pb (by norm_num; linarith) (by positivity) h
    have e : 3 / 2 * (2 * ε + 2e-10) = 3 * ε + 3e-10 := by norm_num; ring
    rwa [e] at this
  refine ⟨_, y, 1 / q.z_factor, q0, flip _ _ py hu.size y2, fun h => by rw [z1 h]; norm_num, ?_, ?_⟩
  · intro w hw
    obtain ⟨y', py', y1', y2'⟩ := z2 w hw
    rw [y1', one_div_one_div]; exact flip _ _ py' (hv w hw).size y2'
  · intro c
    have inv : (1.0 : ℝ) / q.xy_factor = y := by rw [y1, x5_one, one_div_one_div]
    obtain ⟨n, hn⟩ := x5_adjlon (c.x * y)
    by_cases hl : q.left = .Radians
    · have nm : base ≠ "m" := fun h => by rw [l4 h] at hl; cases hl
      by_cases ho : q.over = true
      · refine ⟨0, fun h => absurd h nm, ?_⟩
        show Gen.projections.conversions.UnitConvert.inverse (α := ℝ) q c = _
        unfold Gen.projections.conversions.UnitConvert.inverse Gen.projections.conversions.UnitConvert.convert
        simp [hl, ho, q1, q2, l1, l2, l3, g1, g2, g3, inv, x5_one, y1, Gen.projections.conversions.convert_time_inverse, Gen.projections.conversions.convert_time, Id.run, pure, Except.pure, bind, Except.bind]
      · refine ⟨n, fun h => absurd h nm, ?_⟩
        show Gen.projections.conversions.UnitConvert.inverse (α := ℝ) q c = _
        unfold Gen.projections.conversions.UnitConvert.inverse Gen.projections.conversions.UnitConvert.convert
        simp [hl, ho, q1, q2, l1, l2, l3, g1, g2, g3, inv, x5_one, y1, hn, Gen.projections.conversions.convert_time_inverse, Gen.projections.conversions.convert_time, Id.run, pure, Except.pure, bind, Except.bind]
    · refine ⟨0, fun _ => rfl, ?_⟩
      show Gen.projections.conversions.UnitConvert.inverse (α := ℝ) q c = _
      unfold Gen.projections.conversions.UnitConvert.inverse Gen.projections.conversions.UnitConvert.convert
      simp [hl, q1, q2, inv, x5_one, y1, Gen.projections.conversions.convert_time_inverse, Gen.projections.conversions.convert_time, Id.run, pure, Except.pure, bind, Except.bind]

/-- The text of `+order` for two directions, none for east then north. -/
private def x5_order (d d' : String) : Option String :=
  if d = "east" ∧ d' = "north" then none else some ((match d with | "west" => "-1" | "east" => "1" | "south" => "-2" | _ => "2") ++
    "," ++ (match d' with | "west" => "-1" | "east" => "1" | "south" => "-2" | _ => "2"))

private theorem x5_order_run (fr : Gen.engine.Frame ℝ) (d d' : String) (h : (d, d') ∈ X5Pairs) (c : Gen.engine.Coord ℝ) :
    X5Run fr ((x5_order d d').toList.map fun o => ⟨"axisswap", false, #[⟨"order", o⟩]⟩) c
      { c with x := X5Along d c, y := X5Along d' c } := by
  simp only [X5Pairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  have go : ∀ o d d', X5Swaps fr o d d' → x5_order d d' = some o →
      X5Run fr ((x5_order d d').toList.map fun o => ⟨"axisswap", false, #[⟨"order", o⟩]⟩) c
        { c with x := X5Along d c, y := X5Along d' c } := by
    intro o d d' ⟨e, he, hf, _⟩ ho
    rw [ho]
    exact ⟨e, _, by simpa [X5Params] using he, rfl, hf c, rfl⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact rfl
  · exact go _ _ _ (x5_order_0 fr) (by decide)
  · exact go _ _ _ (x5_order_1 fr) (by decide)
  · exact go _ _ _ (x5_order_2 fr) (by decide)
  · exact go _ _ _ (x5_order_3 fr) (by decide)
  · exact go _ _ _ (x5_order_4 fr) (by decide)
  · exact go _ _ _ (x5_order_5 fr) (by decide)
  · exact go _ _ _ (x5_order_6 fr) (by decide)

private theorem x5_order_back (fr : Gen.engine.Frame ℝ) (d d' : String) (h : (d, d') ∈ X5Pairs) (c : Gen.engine.Coord ℝ) :
    X5Back fr ((x5_order d d').toList.map fun o => ⟨"axisswap", false, #[⟨"order", o⟩]⟩) c (X5Point d d' c) ∧
      X5Along d (X5Point d d' c) = c.x ∧ X5Along d' (X5Point d d' c) = c.y := by
  simp only [X5Pairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  have go : ∀ o d d', X5Swaps fr o d d' → x5_order d d' = some o →
      X5Back fr ((x5_order d d').toList.map fun o => ⟨"axisswap", false, #[⟨"order", o⟩]⟩) c (X5Point d d' c) := by
    intro o d d' ⟨e, he, _, hf⟩ ho
    rw [ho]
    exact ⟨e, _, by simpa [X5Params] using he, rfl, rfl, hf c⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨by simp [x5_order, X5Back, X5Point], by simp [X5Along, X5Point], by simp [X5Along, X5Point]⟩
  · exact ⟨go _ _ _ (x5_order_0 fr) (by decide), by simp [X5Along, X5Point], by simp [X5Along, X5Point]⟩
  · exact ⟨go _ _ _ (x5_order_1 fr) (by decide), by simp [X5Along, X5Point], by simp [X5Along, X5Point]⟩
  · exact ⟨go _ _ _ (x5_order_2 fr) (by decide), by simp [X5Along, X5Point], by simp [X5Along, X5Point]⟩
  · exact ⟨go _ _ _ (x5_order_3 fr) (by decide), by simp [X5Along, X5Point], by simp [X5Along, X5Point]⟩
  · exact ⟨go _ _ _ (x5_order_4 fr) (by decide), by simp [X5Along, X5Point], by simp [X5Along, X5Point]⟩
  · exact ⟨go _ _ _ (x5_order_5 fr) (by decide), by simp [X5Along, X5Point], by simp [X5Along, X5Point]⟩
  · exact ⟨go _ _ _ (x5_order_6 fr) (by decide), by simp [X5Along, X5Point], by simp [X5Along, X5Point]⟩

private theorem x5_scale (d : String) (c : Gen.engine.Coord ℝ) (F H : ℝ) :
    X5Along d { c with x := c.x * F, y := c.y * F, z := c.z * H } = X5Along d c * F := by
  unfold X5Along
  split <;> simp

private theorem x5_error (u F X δ : ℝ) (h : |u * F - 1| ≤ δ) : |u * (X * F) - X| ≤ δ * |X| := by
  have : u * (X * F) - X = (u * F - 1) * X := by ring
  rw [this, abs_mul]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

private theorem x5_error_back (u y X δ : ℝ) (hu : 0 < u) (h : |y - u| ≤ δ * u) : |X * y - u * X| ≤ δ * |u * X| := by
  have : X * y - u * X = (y - u) * X := by ring
  rw [this, abs_mul, abs_mul, abs_of_pos hu, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

private theorem x5_push {β : Type} (S : Array β) (a b : β) : (S.push a).push b = S ++ #[a, b] := by
  apply Array.toList_inj.mp; simp

private theorem x5_built' (f : Gen.iso19111.pipeline.PipelineFormatter) (S : Array Gen.iso19111.pipeline.Step) (name : String)
    (ps : Array Gen.iso19111.pipeline.Param) (k v : String) :
    Gen.iso19111.pipeline.PipelineFormatter.add_param (α := ℝ) { f with steps := S.push ⟨name, false, ps⟩ } k v =
      { f with steps := S.push ⟨name, false, ps.push ⟨k, v⟩⟩ } := x5_built { f with steps := S } name ps k v

private theorem x5_axis_swap (a b : Axis ℝ) (h : Option (Axis ℝ)) (f : Gen.iso19111.pipeline.PipelineFormatter)
    (hd : (a.direction, b.direction) ∈ X5Pairs) :
    Gen.iso19111.transform_export.axis_swap (α := ℝ) (#[a, b] ++ h.toArray) f =
      { f with steps := f.steps ++ ((x5_order a.direction b.direction).toList.map fun o =>
        (⟨"axisswap", false, #[⟨"order", o⟩]⟩ : Gen.iso19111.pipeline.Step)).toArray } := by
  have n : ¬ Int.ofNat (#[a, b] ++ h.toArray).size < 2 := by simp; omega
  have i0 : Rs.idx (#[a, b] ++ h.toArray) 0 = a := by simp [Rs.idx]
  have i1 : Rs.idx (#[a, b] ++ h.toArray) 1 = b := by cases h <;> simp [Rs.idx]
  have oa : Gen.iso19111.transform_export.axis_order (α := ℝ) a = (match a.direction with | "west" => some "-1" | "east" => some "1" | "south" => some "-2" | "north" => some "2" | _ => none) := rfl
  have ob : Gen.iso19111.transform_export.axis_order (α := ℝ) b = (match b.direction with | "west" => some "-1" | "east" => some "1" | "south" => some "-2" | "north" => some "2" | _ => none) := rfl
  unfold Gen.iso19111.transform_export.axis_swap
  simp only [Id.run, ite_eq_right n, i0, i1, oa, ob]
  simp only [X5Pairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hd
  rcases hd with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ <;>
    simp [p, q, x5_step, x5_built, x5_order, pure]

/-- The step or steps written for the axes of a geographic CRS, built and run by the engine, turn a longitude, a latitude
(radians) and a height (metres) into the coordinates of this CRS: each one times its unit is the physical quantity. Run
backward they give this quantity again, the longitude to a whole number of turns. -/
theorem x5_geographic_axes_physical (fr : Gen.engine.Frame ℝ) (pl : X5Plain fr)
    (f : Gen.iso19111.pipeline.PipelineFormatter) (a b : Axis ℝ) (h : Option (Axis ℝ)) (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 1000)
    (hd : (a.direction, b.direction) ∈ X5Pairs) (ha : X5Good ε .Angular a.unit) (hh : ∀ w, h = some w → X5Good ε .Linear w.unit) :
    ∃ steps, Gen.iso19111.transform_export.angular_unit_and_axis_swap (α := ℝ) (#[a, b] ++ h.toArray) f =
        .ok { f with steps := f.steps ++ steps } ∧
      (∀ c, ∃ c', X5Run fr steps.toList c c' ∧ c'.t = c.t ∧
        |a.unit.factor * c'.x - X5Along a.direction c| ≤ (2 * ε + 2e-10) * |X5Along a.direction c| ∧
        |a.unit.factor * c'.y - X5Along b.direction c| ≤ (2 * ε + 2e-10) * |X5Along b.direction c| ∧
        ((h = none ∨ 0 < f.omit_z_unit_depth) → c'.z = c.z) ∧
        (∀ w, h = some w → f.omit_z_unit_depth ≤ 0 → |w.unit.factor * c'.z - c.z| ≤ (2 * ε + 2e-10) * |c.z|)) ∧
      ∀ c, ∃ c' p, ∃ n : ℤ, X5Back fr steps.toList c c' ∧ p = { c' with x := c'.x + 2 * Real.pi * n } ∧ p.t = c.t ∧
        |X5Along a.direction p - a.unit.factor * c.x| ≤ (3 * ε + 3e-10) * |a.unit.factor * c.x| ∧
        |X5Along b.direction p - a.unit.factor * c.y| ≤ (3 * ε + 3e-10) * |a.unit.factor * c.y| ∧
        ((h = none ∨ 0 < f.omit_z_unit_depth) → p.z = c.z) ∧
        (∀ w, h = some w → f.omit_z_unit_depth ≤ 0 → |p.z - w.unit.factor * c.z| ≤ (3 * ε + 3e-10) * |w.unit.factor * c.z|) := by
  obtain ⟨v, hv⟩ : ∃ v, v = if 0 < f.omit_z_unit_depth then none else h.map (·.unit) := ⟨_, rfl⟩
  have good : ∀ w, v = some w → X5Good ε .Linear w := by
    intro w hw
    rw [hv] at hw
    split at hw
    · cases hw
    · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hw
      exact hh x hx
  refine ⟨#[⟨"unitconvert", false, x5_params "rad" a.unit v⟩] ++ ((x5_order a.direction b.direction).toList.map fun o =>
      (⟨"axisswap", false, #[⟨"order", o⟩]⟩ : Gen.iso19111.pipeline.Step)).toArray, ?_, ?_, ?_⟩
  · have g0 : Rs.getO (#[a, b] ++ h.toArray) 0 = some a := by simp [Rs.getO]
    have g2 : Rs.getO (#[a, b] ++ h.toArray) 2 = h := by cases h <;> simp [Rs.getO]
    unfold Gen.iso19111.transform_export.angular_unit_and_axis_swap
    simp only [g0, g2, x5_step, x5_built, x5_axis_swap a b h _ hd]
    rw [hv]
    by_cases o : 0 < f.omit_z_unit_depth <;> rcases h with _ | w <;>
    simp [o, Gen.iso19111.pipeline.PipelineFormatter.omits_z_unit_conversion, x5_built, x5_params, bind, Except.bind, pure,
      Except.pure, x5_axis_swap a b _ _ hd, Axis.unit']
  · intro c
    obtain ⟨e, F, H, e1, e2, e3, e4, e5⟩ := x5_convert fr pl.wrap pl.vertical pl.z0 "rad" .Angular (Or.inl ⟨rfl, rfl⟩) ε h0 h1 a.unit v ha good
    have run := x5_order_run fr _ _ hd { c with x := c.x * F, y := c.y * F, z := c.z * H }
    rw [x5_scale, x5_scale] at run
    have whole : X5Run fr (#[(⟨"unitconvert", false, x5_params "rad" a.unit v⟩ : Gen.iso19111.pipeline.Step)] ++ ((x5_order a.direction b.direction).toList.map fun o =>
        (⟨"axisswap", false, #[⟨"order", o⟩]⟩ : Gen.iso19111.pipeline.Step)).toArray).toList c
        { c with x := X5Along a.direction c * F, y := X5Along b.direction c * F, z := c.z * H } := by
      simp only [Array.toList_append, List.cons_append, List.nil_append]
      exact ⟨e, _, by simpa using e1, rfl, e5 c, run⟩
    refine ⟨_, whole, rfl, x5_error _ _ _ _ e2, x5_error _ _ _ _ e2, ?_, ?_⟩
    · intro k
      have : v = none := by
        rw [hv]
        rcases k with rfl | k
        · simp
        · simp [k]
      simp [e3 this]
    · intro w hw k
      exact x5_error _ _ _ _ (e4 w.unit (by rw [hv, hw]; simp [not_lt.2 k]))
  · intro c
    obtain ⟨e, y, y', e1, e2, e3, e4, e5⟩ := x5_convert_back fr pl.wrap pl.vertical pl.z0 pl.lam0 pl.greenwich pl.geoc "rad" .Angular
      (Or.inl ⟨rfl, rfl⟩) ε h0 h1 a.unit v ha good
    obtain ⟨o1, o2, o3⟩ := x5_order_back fr _ _ hd c
    obtain ⟨n, -, hn⟩ := e5 (X5Point a.direction b.direction c)
    set m := X5Point a.direction b.direction c with hm
    have whole : X5Back fr (#[(⟨"unitconvert", false, x5_params "rad" a.unit v⟩ : Gen.iso19111.pipeline.Step)] ++ ((x5_order a.direction b.direction).toList.map fun o =>
        (⟨"axisswap", false, #[⟨"order", o⟩]⟩ : Gen.iso19111.pipeline.Step)).toArray).toList c
        { m with x := m.x * y - 2 * Real.pi * n, y := m.y * y, z := m.z * y' } := by
      simp only [Array.toList_append, List.cons_append, List.nil_append]
      exact ⟨e, m, by simpa using e1, rfl, o1, hn⟩
    refine ⟨_, { m with x := m.x * y, y := m.y * y, z := m.z * y' }, n, whole, by simp, rfl, ?_, ?_, ?_, ?_⟩
    · rw [x5_scale, o2]; exact x5_error_back _ _ _ _ ha.size e2
    · rw [x5_scale, o3]; exact x5_error_back _ _ _ _ ha.size e2
    · intro k
      have : v = none := by
        rw [hv]
        rcases k with rfl | k
        · simp
        · simp [k]
      simp only [e3 this, mul_one]
      rfl
    · intro w hw k
      exact x5_error_back _ _ _ _ (hh w hw).size (e4 w.unit (by rw [hv, hw]; simp [not_lt.2 k]))

private theorem x5_axes_order (a b : Axis ℝ) (h : Option (Axis ℝ)) (hd : (a.direction, b.direction) ∈ X5Pairs) :
    Gen.iso19111.projstring.axes_order (α := ℝ) (#[a, b] ++ h.toArray) = x5_order a.direction b.direction := by
  have n : ¬ Int.ofNat (#[a, b] ++ h.toArray).size < 2 := by simp; omega
  have i0 : Rs.idx (#[a, b] ++ h.toArray) 0 = a := by simp [Rs.idx]
  have i1 : Rs.idx (#[a, b] ++ h.toArray) 1 = b := by cases h <;> simp [Rs.idx]
  unfold Gen.iso19111.projstring.axes_order
  simp only [ite_eq_right n, i0, i1, Axis.direction']
  simp only [X5Pairs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hd
  rcases hd with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩ <;>
    simp [p, q, x5_order, Gen.iso19111.projstring.axis_slot]

private theorem x5_close (u : UnitOfMeasure ℝ) (hu : 0 < u.factor)
    (h : Gen.iso19111.transform_export.units_equivalent (α := ℝ) u UnitOfMeasure.metre = true) : |u.factor - 1| ≤ 1.5e-10 * u.factor := by
  have e : (UnitOfMeasure.metre (α := ℝ)).conversion_to_si = 1 := by show (1.0 : ℝ) = 1; norm_num
  have e' : u.conversion_to_si = u.factor := rfl
  unfold Gen.iso19111.transform_export.units_equivalent at h
  rw [Gen.iso19111.equiv.close_si_eq, decide_eq_true_eq, e, e', abs_of_pos hu, abs_one] at h
  rcases le_total u.factor 1 with k | k
  · rw [max_eq_right k] at h
    have := abs_le.1 h
    norm_num at h this ⊢
    linarith
  · rw [max_eq_left k] at h
    norm_num at h ⊢
    linarith

private theorem x5_metre (u : UnitOfMeasure ℝ) (hu : 0 < u.factor)
    (h : Gen.iso19111.transform_export.units_equivalent (α := ℝ) u UnitOfMeasure.metre = true) (X : ℝ) :
    |u.factor * X - X| ≤ 2e-10 * |X| := by
  have h := x5_close u hu h
  norm_num at h
  have h' := abs_le.1 h
  have : u.factor * X - X = (u.factor - 1) * X := by ring
  rw [this, abs_mul]
  refine mul_le_mul_of_nonneg_right (h.trans ?_) (abs_nonneg _)
  norm_num
  linarith

private theorem x5_metre_back (ε : ℝ) (u : UnitOfMeasure ℝ) (hu : 0 < u.factor) (h0 : 0 ≤ ε)
    (h : Gen.iso19111.transform_export.units_equivalent (α := ℝ) u UnitOfMeasure.metre = true) (X : ℝ) :
    |X - u.factor * X| ≤ (3 * ε + 3e-10) * |u.factor * X| := by
  have h := x5_close u hu h
  norm_num at h
  have := x5_error_back u.factor 1 X (3 * ε + 3e-10) hu (by
    rw [abs_sub_comm]
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hu.le)
    norm_num
    linarith)
  rwa [mul_one] at this

/-- The same for a projected CRS: easting, northing and height in metres become its coordinates, in its units and along its
axes, whether or not a unit step is written; backward, the metres again. -/
theorem x5_projected_axes_physical (fr : Gen.engine.Frame ℝ) (pl : X5Plain fr)
    (f : Gen.iso19111.pipeline.PipelineFormatter) (a b : Axis ℝ) (h : Option (Axis ℝ)) (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 1000)
    (hd : (a.direction, b.direction) ∈ X5Pairs) (ha : X5Good ε .Linear a.unit) (hh : ∀ w, h = some w → X5Good ε .Linear w.unit) :
    ∃ steps, Gen.iso19111.transform_export.cartesian_unit_and_axis_swap (α := ℝ) (#[a, b] ++ h.toArray) f =
        { f with steps := f.steps ++ steps } ∧
      (∀ c, ∃ c', X5Run fr steps.toList c c' ∧ c'.t = c.t ∧
        |a.unit.factor * c'.x - X5Along a.direction c| ≤ (2 * ε + 2e-10) * |X5Along a.direction c| ∧
        |a.unit.factor * c'.y - X5Along b.direction c| ≤ (2 * ε + 2e-10) * |X5Along b.direction c| ∧
        (h = none → c'.z = c.z) ∧
        (∀ w, h = some w → |w.unit.factor * c'.z - c.z| ≤ (2 * ε + 2e-10) * |c.z|)) ∧
      ∀ c, ∃ p, X5Back fr steps.toList c p ∧ p.t = c.t ∧
        |X5Along a.direction p - a.unit.factor * c.x| ≤ (3 * ε + 3e-10) * |a.unit.factor * c.x| ∧
        |X5Along b.direction p - a.unit.factor * c.y| ≤ (3 * ε + 3e-10) * |a.unit.factor * c.y| ∧
        (h = none → p.z = c.z) ∧
        (∀ w, h = some w → |p.z - w.unit.factor * c.z| ≤ (3 * ε + 3e-10) * |w.unit.factor * c.z|) := by
  obtain ⟨m, hm⟩ : ∃ m, m = (Gen.iso19111.transform_export.units_equivalent (α := ℝ) a.unit UnitOfMeasure.metre &&
      (h.map fun w => Gen.iso19111.transform_export.units_equivalent (α := ℝ) w.unit UnitOfMeasure.metre).getD true) := ⟨_, rfl⟩
  refine ⟨(if m then #[] else #[⟨"unitconvert", false, x5_params "m" a.unit (h.map (·.unit))⟩]) ++
    ((x5_order a.direction b.direction).toList.map fun o =>
      (⟨"axisswap", false, #[⟨"order", o⟩]⟩ : Gen.iso19111.pipeline.Step)).toArray, ?_, ?_, ?_⟩
  · have g0 : Rs.getO (#[a, b] ++ h.toArray) 0 = some a := by simp [Rs.getO]
    have g2 : Rs.getO (#[a, b] ++ h.toArray) 2 = h := by cases h <;> simp [Rs.getO]
    unfold Gen.iso19111.transform_export.cartesian_unit_and_axis_swap
    simp only [g0, g2, x5_step, x5_built, x5_axes_order a b h hd]
    rw [hm]
    rcases h with _ | w
    · cases k : Gen.iso19111.transform_export.units_equivalent (α := ℝ) a.unit UnitOfMeasure.metre <;>
      cases o : x5_order a.direction b.direction <;>
      simp [k, x5_built', x5_params, Axis.unit', Id.run, pure]
      exact x5_push _ _ _
    · cases k : Gen.iso19111.transform_export.units_equivalent (α := ℝ) a.unit UnitOfMeasure.metre <;>
      cases k' : Gen.iso19111.transform_export.units_equivalent (α := ℝ) w.unit UnitOfMeasure.metre <;>
      cases o : x5_order a.direction b.direction <;>
      simp [k, k', x5_built', x5_params, Axis.unit', Id.run, pure] <;> exact x5_push _ _ _
  · intro c
    cases m
    · obtain ⟨e, F, H, e1, e2, e3, e4, e5⟩ := x5_convert fr pl.wrap pl.vertical pl.z0 "m" .Linear (Or.inr ⟨rfl, rfl⟩) ε h0 h1 a.unit
        (h.map (·.unit)) ha (by
          intro w hw
          obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hw
          exact hh x hx)
      have run := x5_order_run fr _ _ hd { c with x := c.x * F, y := c.y * F, z := c.z * H }
      rw [x5_scale, x5_scale] at run
      refine ⟨{ c with x := X5Along a.direction c * F, y := X5Along b.direction c * F, z := c.z * H }, ?_, rfl,
        x5_error _ _ _ _ e2, x5_error _ _ _ _ e2, fun k => by simp [e3 (by rw [k]; rfl)], ?_⟩
      · simp only [Bool.false_eq_true, ite_false, Array.toList_append, List.cons_append, List.nil_append]
        exact ⟨e, _, by simpa using e1, rfl, e5 c, run⟩
      · intro w hw
        exact x5_error _ _ _ _ (e4 w.unit (by rw [hw]; rfl))
    · have hm := hm.symm
      rw [Bool.and_eq_true] at hm
      have wide : ∀ X : ℝ, 2e-10 * |X| ≤ (2 * ε + 2e-10) * |X| := fun X =>
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      refine ⟨{ c with x := X5Along a.direction c, y := X5Along b.direction c }, by simpa using x5_order_run fr _ _ hd c, rfl,
        (x5_metre _ ha.size hm.1 _).trans (wide _),
        (x5_metre _ ha.size hm.1 _).trans (wide _), fun _ => rfl, ?_⟩
      intro w hw
      have q := hm.2
      rw [hw] at q
      exact (x5_metre _ (hh w hw).size q _).trans (wide _)
  · intro c
    obtain ⟨o1, o2, o3⟩ := x5_order_back fr _ _ hd c
    cases m
    · obtain ⟨e, y, y', e1, e2, e3, e4, e5⟩ := x5_convert_back fr pl.wrap pl.vertical pl.z0 pl.lam0 pl.greenwich pl.geoc "m" .Linear
        (Or.inr ⟨rfl, rfl⟩) ε h0 h1 a.unit (h.map (·.unit)) ha (by
          intro w hw
          obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hw
          exact hh x hx)
      obtain ⟨n, nz, hn⟩ := e5 (X5Point a.direction b.direction c)
      rw [nz rfl] at hn
      set m := X5Point a.direction b.direction c with hm
      refine ⟨{ m with x := m.x * y, y := m.y * y, z := m.z * y' }, ?_, rfl, ?_, ?_, ?_, ?_⟩
      · simp only [Bool.false_eq_true, ite_false, Array.toList_append, List.cons_append, List.nil_append]
        exact ⟨e, m, by simpa using e1, rfl, o1, by simpa using hn⟩
      · rw [x5_scale, o2]; exact x5_error_back _ _ _ _ ha.size e2
      · rw [x5_scale, o3]; exact x5_error_back _ _ _ _ ha.size e2
      · intro k
        simp only [e3 (by rw [k]; rfl), mul_one]
        rfl
      · intro w hw
        exact x5_error_back _ _ _ _ (hh w hw).size (e4 w.unit (by rw [hw]; rfl))
    · have hm := hm.symm
      rw [Bool.and_eq_true] at hm
      refine ⟨X5Point a.direction b.direction c, by simpa using o1, rfl, ?_, ?_, fun _ => rfl, ?_⟩
      · rw [o2]; exact x5_metre_back ε _ ha.size h0 hm.1 _
      · rw [o3]; exact x5_metre_back ε _ ha.size h0 hm.1 _
      · intro w hw
        have q := hm.2
        rw [hw] at q
        exact x5_metre_back ε _ (hh w hw).size h0 q _

end ProjModel.X5Axes
