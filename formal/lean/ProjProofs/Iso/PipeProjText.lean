import ProjProofs.LemmasA
import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.projstring.s03
import ProjModel.Gen.iso19111.transform_export.s05

/-! # `iso19111::projstring`: standard parallel from `k_0`, unit and axis order texts -/

set_option linter.unusedSimpArgs false

namespace ProjProofs.PipeProjText
open ProjModel ProjModel.Gen.iso19111.model ProjModel.Gen.iso19111.projstring
open ProjModel.Gen.iso19111.esri_parammap (squared_eccentricity)
open Real

/-- **`standard_parallel_of_scale`** inverts the scale factor of a secant cylinder: for `0 <= k <= 1` and
`0 <= es < 1` the latitude returned, in degrees, is in `[0, 90]` and the 2SP scale at the equator there is `k`. -/
theorem standard_parallel_inverts (text : String) (e : Ellipsoid ℝ) (k es : ℝ)
    (hp : (Rs.parseF text : Except Unit ℝ) = .ok k) (hes : squared_eccentricity (α := ℝ) e = es)
    (hk : 0 ≤ k) (hk1 : k ≤ 1) (h0 : 0 ≤ es) (h1 : es < 1) :
    ∃ phi, standard_parallel_of_scale (α := ℝ) text e = .ok (phi * 180 / π) ∧ 0 ≤ phi ∧ phi ≤ π / 2 ∧
      cos phi / √(1 - es * sin phi ^ 2) = k := by
  have z : (0.0 : ℝ) = 0 := by norm_num
  have o : (1.0 : ℝ) = 1 := by norm_num
  set q := (1 - es) / (1 - k * k * es) with hq
  have hkk : k * k ≤ 1 := by nlinarith
  have hkke : k * k * es ≤ es := by nlinarith
  have hden : 0 < 1 - k * k * es := by linarith
  have hq0 : 0 < q := div_pos (by linarith) hden
  have hq1 : q ≤ 1 := by rw [hq, div_le_one hden]; linarith
  have hx0 : 0 ≤ k * √q := mul_nonneg hk (sqrt_nonneg _)
  have hx1 : k * √q ≤ 1 := by
    have : √q ≤ 1 := sqrt_le_one.mpr hq1
    nlinarith [sqrt_nonneg q]
  refine ⟨arccos (k * √q), ?_, arccos_nonneg _, arccos_le_pi_div_two.mpr hx0, ?_⟩
  · unfold standard_parallel_of_scale
    rw [hp]
    have c1 : (decide ((0 : ℝ) ≤ k) && decide (k ≤ (1 : ℝ))) = true := by simp [hk, hk1]
    have c2 : ¬ (es < (0 : ℝ) ∨ Num.eq es (1 : ℝ)) := by
      rw [num_eq]; push Not; exact ⟨h0, h1.ne⟩
    have d : (180.0 : ℝ) = 180 := by norm_num
    have deg : Rs.toDegrees (arccos (k * √q)) = arccos (k * √q) * 180 / π := by
      show arccos (k * √q) * ((180.0 : ℝ) / π) = _
      rw [d, mul_div_assoc]
    simp only [Except.mapError, bind, Except.bind, z, o, c1, not_true_eq_false, ↓reduceIte, hes, if_neg c2, pure,
      Except.pure, num_acos, num_sqrt, ← hq, deg]
  · have hc : cos (arccos (k * √q)) = k * √q := cos_arccos (by linarith) hx1
    have hs : sin (arccos (k * √q)) ^ 2 = 1 - k * k * q := by
      rw [sin_sq, hc, mul_pow, sq_sqrt hq0.le]; ring
    have key : 1 - es * (1 - k * k * q) = q := by
      have : q * (1 - k * k * es) = 1 - es := by rw [hq]; exact div_mul_cancel₀ _ hden.ne'
      nlinarith
    rw [hc, hs, key]
    exact mul_div_cancel_right₀ _ (sqrt_pos.mpr hq0).ne'

/-- A scale factor outside `[0, 1]` is refused. -/
theorem standard_parallel_refused (text : String) (e : Ellipsoid ℝ) (k : ℝ)
    (hp : (Rs.parseF text : Except Unit ℝ) = .ok k) (hk : k < 0 ∨ 1 < k) :
    standard_parallel_of_scale (α := ℝ) text e = .error (.Invalid "k/k_0 should be in [0,1]") := by
  have z : (0.0 : ℝ) = 0 := by norm_num
  have o : (1.0 : ℝ) = 1 := by norm_num
  unfold standard_parallel_of_scale
  rw [hp]
  have c1 : ¬ (decide ((0.0 : ℝ) ≤ k) && decide (k ≤ (1.0 : ℝ))) = true := by
    rw [z, o]; simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_le]
    intro h; rcases hk with hk | hk
    · linarith
    · exact hk
  simp only [Except.mapError, bind, Except.bind, if_pos c1]
  rfl

/-! ## Units -/

/-- The four unit names `xy_out` may use, with their size in metres. -/
theorem unit_from_xy_out_named :
    unit_from_xy_out (α := ℝ) "m" = .ok (UnitOfMeasure.new (α := ℝ) "metre" 1 .Linear) ∧
    unit_from_xy_out (α := ℝ) "km" = .ok (UnitOfMeasure.new (α := ℝ) "kilometre" 1000 .Linear) ∧
    unit_from_xy_out (α := ℝ) "ft" = .ok (UnitOfMeasure.new (α := ℝ) "foot" (3048 / 10000) .Linear) ∧
    unit_from_xy_out (α := ℝ) "us-ft" =
      .ok (UnitOfMeasure.new (α := ℝ) "US survey foot" (304800609601219 / 1000000000000000) .Linear) := by
  have a : (1.0 : ℝ) = 1 := by norm_num
  have b : (1000.0 : ℝ) = 1000 := by norm_num
  have c : (0.3048 : ℝ) = 3048 / 10000 := by norm_num
  have d : (0.304800609601219 : ℝ) = 304800609601219 / 1000000000000000 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← a]; rfl
  · rw [← b]; rfl
  · rw [← c]; rfl
  · rw [← d]; rfl

/-! ## Axis order -/

/-- The import side and the export side agree: `addAxisSwap` writes `axisswap` with exactly the order that
`axis_order_text` reports, and writes nothing when it reports none. -/
theorem axis_order_text_agrees (axes : Array (Axis ℝ)) (f : Gen.iso19111.pipeline.PipelineFormatter) :
    Gen.iso19111.transform_export.axis_swap (α := ℝ) axes f =
      match axis_order_text (α := ℝ) axes with
      | none => f
      | some order => Gen.iso19111.pipeline.PipelineFormatter.add_param (α := ℝ)
          (Gen.iso19111.pipeline.PipelineFormatter.add_step (α := ℝ) f "axisswap") "order" order := by
  have same : ∀ a : Axis ℝ, Gen.iso19111.transform_export.axis_order (α := ℝ) a =
      axis_slot (α := ℝ) (a.direction' (α := ℝ)) := by
    intro a
    unfold Gen.iso19111.transform_export.axis_order axis_slot
    split <;> simp_all
  unfold Gen.iso19111.transform_export.axis_swap axis_order_text
  by_cases h : Int.ofNat axes.size < 2
  · simp only [Id.run, h, ↓reduceIte]
    rfl
  simp only [Id.run, h, ↓reduceIte, same]
  cases ha : axis_slot (α := ℝ) ((Rs.idx axes 0).direction' (α := ℝ)) with
  | none => rfl
  | some p =>
    cases hb : axis_slot (α := ℝ) ((Rs.idx axes 1).direction' (α := ℝ)) with
    | none => rfl
    | some q =>
      by_cases c : p = "1" ∧ q = "2"
      · obtain ⟨rfl, rfl⟩ := c
        rfl
      · have c' : p ≠ "1" ∨ q ≠ "2" := by tauto
        simp only [bind, Option.bind, if_neg c, if_pos c']
        rfl

/-- `axes_order` reports nothing for east, north. -/
theorem axes_order_east_north (a b : Axis ℝ) (l : List (Axis ℝ)) (ha : a.direction' (α := ℝ) = "east")
    (hb : b.direction' (α := ℝ) = "north") : axes_order (α := ℝ) (a :: b :: l).toArray = none := by
  have h : ¬ Int.ofNat (a :: b :: l).toArray.size < 2 := by simp
  have i0 : Rs.idx (a :: b :: l).toArray 0 = a := rfl
  have i1 : Rs.idx (a :: b :: l).toArray 1 = b := rfl
  unfold axes_order
  simp only [h, ↓reduceIte, i0, i1, ha, hb, and_self]

/-- Two axes with the same direction, as at a pole: `2,1` only for northing before easting along meridians. -/
theorem axes_order_polar (a b : Axis ℝ) (l : List (Axis ℝ)) (ha : a.direction' (α := ℝ) = "south")
    (hb : b.direction' (α := ℝ) = "south") :
    axes_order (α := ℝ) (a :: b :: l).toArray =
      if Rs.startsWith (Rs.lower (a.name' (α := ℝ))) (Rs.pStr "northing") = true ∧
          Rs.startsWith (Rs.lower (b.name' (α := ℝ))) (Rs.pStr "easting") = true then some "2,1" else none := by
  have h : ¬ Int.ofNat (a :: b :: l).toArray.size < 2 := by simp
  have i0 : Rs.idx (a :: b :: l).toArray 0 = a := rfl
  have i1 : Rs.idx (a :: b :: l).toArray 1 = b := rfl
  have ne : ¬ ("south" = "east" ∧ "south" = "north") := by decide
  unfold axes_order
  simp only [h, ↓reduceIte, i0, i1, ha, hb, ne, ne_eq, not_true_eq_false, Bool.and_eq_true, or_true, and_true]

end ProjProofs.PipeProjText
