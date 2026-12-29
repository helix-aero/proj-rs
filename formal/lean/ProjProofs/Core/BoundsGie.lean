import ProjProofs.LemmasC
import ProjModel.Gen.gie
import ProjModel.Gen.engine.s03

/-! # Small numeric rules of the gie runner and of the engine's parameter handling -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.all false

namespace ProjModel.Gen.gie

open LotC Real

/-- A tolerance is its number in metres: each unit suffix has its factor, a radian being the degree factor times
180/pi. -/
theorem BoundsG.scaled_tolerance_units (args rest : String) (n : ℝ)
    (h : take_tolerance_number (α := ℝ) (Rs.trim args) = some (n, rest)) :
    (Rs.trim rest = "km" → scaled_tolerance (α := ℝ) args = some (n * 1000)) ∧
    (Rs.trim rest = "m" → scaled_tolerance (α := ℝ) args = some n) ∧
    (Rs.trim rest = "mm" → scaled_tolerance (α := ℝ) args = some (n / 1000)) ∧
    (Rs.trim rest = "um" → scaled_tolerance (α := ℝ) args = some (n / 1000000)) ∧
    (Rs.trim rest = "deg" → scaled_tolerance (α := ℝ) args = some (n * 111319.4908)) ∧
    (Rs.trim rest = "rad" → scaled_tolerance (α := ℝ) args = some (n * (111319.4908 * (180 / π)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro u <;> unfold scaled_tolerance <;>
    simp only [h, u, bind, Option.bind, num_mul, num_div, pure] <;> congr 1 <;>
    (try show n * _ = _) <;> norm_num <;> ring_nf <;> rfl

/-- The deviation of two cartesian answers (no angular output, not a CRS pair in degrees) is their distance in
space: never negative, symmetric, and zero exactly when the three coordinates agree. -/
theorem BoundsG.deviation_cartesian (state : OpState ℝ) (op : ProjModel.Gen.engine.Operation ℝ)
    (got expected : ProjModel.Gen.engine.Coord ℝ) (inv : Bool)
    (ha : ProjModel.Gen.engine.Operation.angular_output op inv = false)
    (hd : ¬ (state.crs_pair = true ∧ ProjModel.Gen.engine.Operation.degree_output op inv = true)) :
    deviation state op got expected inv
      = Real.sqrt ((expected.x - got.x) ^ 2 + (expected.y - got.y) ^ 2 + (expected.z - got.z) ^ 2) ∧
    (deviation state op got expected inv = 0 ↔ expected.x = got.x ∧ expected.y = got.y ∧ expected.z = got.z) := by
  have nan : ∀ x : ℝ, Num.isNan x = false := fun _ => rfl
  have v : deviation state op got expected inv
      = Real.sqrt ((expected.x - got.x) ^ 2 + (expected.y - got.y) ^ 2 + (expected.z - got.z) ^ 2) := by
    unfold deviation
    simp only [nan, Bool.false_eq_true, and_self, if_false, ha, hd, id_run, id_pure, pure_bind]
    unfold ProjModel.Gen.engine.xyz_dist
    simp only [sq]
    rfl
  refine ⟨v, ?_⟩
  rw [v, Real.sqrt_eq_zero (by positivity)]
  constructor
  · intro h
    have a := sq_nonneg (expected.x - got.x)
    have b := sq_nonneg (expected.y - got.y)
    have c := sq_nonneg (expected.z - got.z)
    refine ⟨?_, ?_, ?_⟩ <;> apply sub_eq_zero.mp <;> apply pow_eq_zero_iff two_ne_zero |>.mp <;> linarith
  · rintro ⟨a, b, c⟩
    rw [a, b, c]; ring

end ProjModel.Gen.gie

namespace ProjModel.Gen.engine

open LotC Real

/-- The latitude handed back from geocentric latitude: away from the poles (1e-9) and on a flattened figure its
tangent is the given tangent divided by `1 - es`, and it stays strictly between the poles; at the poles' band or
on a sphere it is unchanged. -/
theorem BoundsG.geocentric_to_geographic_spec (phi one_es : ℝ) (h : 0 < one_es) :
    (|phi| ≤ π / 2 - 1e-9 → one_es ≠ 1 →
      tan (geocentric_to_geographic phi one_es) * one_es = tan phi ∧
      |geocentric_to_geographic phi one_es| < π / 2) ∧
    (π / 2 - 1e-9 < |phi| ∨ one_es = 1 → geocentric_to_geographic phi one_es = phi) := by
  have e9 : (1.0e-9 : ℝ) = 1e-9 := by norm_num
  have one : (1.0 : ℝ) = 1 := by norm_num
  have fp : (Rs.fracPi2 : ℝ) = π / 2 := by
    show (π : ℝ) / 2.0 = π / 2
    norm_num
  have v : geocentric_to_geographic phi one_es =
      if (π / 2 - 1e-9 < phi ∨ phi < -(π / 2 - 1e-9)) ∨ one_es = 1 then phi else arctan (tan phi / one_es) := by
    unfold geocentric_to_geographic
    rw [fp, e9, one]
    rfl
  have band : (π / 2 - 1e-9 < phi ∨ phi < -(π / 2 - 1e-9)) ↔ π / 2 - 1e-9 < |phi| := by
    rw [lt_abs]
    constructor
    · rintro (a | a)
      · exact Or.inl a
      · exact Or.inr (by linarith)
    · rintro (a | a)
      · exact Or.inl a
      · exact Or.inr (by linarith)
  constructor
  · intro a b
    have n : ¬ ((π / 2 - 1e-9 < phi ∨ phi < -(π / 2 - 1e-9)) ∨ one_es = 1) := by
      rw [band]
      rintro (c | c)
      · exact absurd c (not_lt.mpr a)
      · exact b c
    rw [v, if_neg n, tan_arctan]
    exact ⟨div_mul_cancel₀ _ h.ne', abs_lt.mpr ⟨neg_pi_div_two_lt_arctan _, arctan_lt_pi_div_two _⟩⟩
  · intro a
    rw [v, if_pos (by rw [band]; exact a)]

/-- Two adjacent steps fit when their kinds are equal or one accepts anything: a symmetric, reflexive test. -/
theorem BoundsG.kinds_compatible_spec (a b : IoKind) :
    (kinds_compatible (α := ℝ) a b = true ↔ a = IoKind.Any ∨ b = IoKind.Any ∨ a = b) ∧
    kinds_compatible (α := ℝ) a b = kinds_compatible (α := ℝ) b a ∧ kinds_compatible (α := ℝ) a a = true := by
  cases a <;> cases b <;> decide

/-- `+f`-like shape values are accepted exactly in [0, 1). -/
theorem BoundsG.shape_in_range_iff (v : ℝ) : shape_in_range v = true ↔ 0 ≤ v ∧ v < 1 := by
  have zero : (0.0 : ℝ) = 0 := by norm_num
  have one : (1.0 : ℝ) = 1 := by norm_num
  unfold shape_in_range
  rw [zero, one]
  simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]

/-- A ratio such as `+vto_meter=a/b` with a zero (or unreadable) denominator is refused; otherwise a success is the
quotient of the two numbers read. -/
theorem BoundsG.meter_ratio_spec (text key : String) (hs : Rs.contains text (Rs.pChar '/') = true) :
    let p := (Rs.splitOnce text (Rs.pChar '/')).getD (text, "")
    let num : ℝ := (proj_number (α := ℝ) p.1).getD 0
    let den : ℝ := (proj_number (α := ℝ) p.2).getD 0
    (den = 0 → meter_ratio (α := ℝ) text key
        = .error (CreateError.illegal (α := ℝ) ("Invalid value for " ++ key ++ " donominator"))) ∧
    (den ≠ 0 → meter_ratio (α := ℝ) text key = .ok (num / den)) := by
  intro p num den
  have zero : (0.0 : ℝ) = 0 := by norm_num
  constructor <;> intro d
  · unfold meter_ratio
    simp only [zero]
    rw [if_pos hs, if_pos (show Num.eq den (0 : ℝ) from d)]
    rfl
  · unfold meter_ratio
    simp only [zero]
    rw [if_pos hs, if_neg (show ¬ Num.eq den (0 : ℝ) from d)]
    rfl

private theorem forIn_still {β : Type} (l : List ℤ) (init : β) (f : ℤ → β → Id (ForInStep β))
    (h : ∀ i ∈ l, f i init = ForInStep.yield init) : (forIn l init f : Id β) = init := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.forIn_cons, h a (by simp)]
    exact ih fun i hi => h i (by simp [hi])

/-- What a step reads and what it writes, by its own declaration. -/
noncomputable def ownKinds (s : PipeStep ℝ) : IoKind × IoKind := (kind_in s.inverted s.inner, kind_out s.inverted s.inner)

/-- When every step declares a unit on one side at least, `step_kinds` changes nothing: only a step without any unit takes
that of its neighbours. -/
theorem BoundsG.step_kinds_known (steps : Array (PipeStep ℝ)) (h : ∀ s ∈ steps, ownKinds s ≠ (IoKind.Any, IoKind.Any)) :
    step_kinds steps = steps.map ownKinds := by
  have ne : ∀ i : ℤ, 0 ≤ i → i < Int.ofNat (steps.map ownKinds).size →
      Rs.idx (steps.map ownKinds) i ≠ (IoKind.Any, IoKind.Any) := by
    intro i i0 i1
    have b : i.toNat < steps.size := by simp at i1; omega
    unfold Rs.idx
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using b), Option.getD_some, Array.getElem_map]
    exact h _ (Array.getElem_mem b)
  have mem : ∀ i ∈ (Rs.rangeI 1 (Int.ofNat (steps.map ownKinds).size)).toList, 1 ≤ i ∧ i < Int.ofNat (steps.map ownKinds).size := by
    intro i hi
    simp only [Rs.rangeI, Array.toList_map, Array.toList_range, List.mem_map, List.mem_range] at hi
    obtain ⟨k, hk, rfl⟩ := hi
    omega
  unfold step_kinds
  simp only [id_bind, ← Array.forIn_toList, Array.toList_reverse]
  have back : ∀ f : ℤ → Array (IoKind × IoKind) → Id (ForInStep (Array (IoKind × IoKind))),
      (∀ i, 1 ≤ i → i < Int.ofNat (steps.map ownKinds).size → f i (steps.map ownKinds) = ForInStep.yield (steps.map ownKinds)) →
      (forIn (Rs.rangeI 1 (Int.ofNat (steps.map ownKinds).size)).toList.reverse (steps.map ownKinds) f : Id _) = steps.map ownKinds := by
    intro f hf
    exact forIn_still _ _ _ fun i hi => hf i (mem i (List.mem_reverse.mp hi)).1 (mem i (List.mem_reverse.mp hi)).2
  have forth : ∀ f : ℤ → Array (IoKind × IoKind) → Id (ForInStep (Array (IoKind × IoKind))),
      (∀ i, 1 ≤ i → i < Int.ofNat (steps.map ownKinds).size → f i (steps.map ownKinds) = ForInStep.yield (steps.map ownKinds)) →
      (forIn (Rs.rangeI 1 (Int.ofNat (steps.map ownKinds).size)).toList (steps.map ownKinds) f : Id _) = steps.map ownKinds := by
    intro f hf
    exact forIn_still _ _ _ fun i hi => hf i (mem i hi).1 (mem i hi).2
  erw [back _ ?_]
  · refine forth _ ?_
    intro i i0 i1
    exact if_neg (ne i (by omega) i1)
  · intro i i0 i1
    exact if_neg (ne (i - 1) (by omega) (by omega))

/-- Such a chain run backwards (steps reversed, each flipped) reads at each place what the forward one writes there, and
writes what it reads. -/
theorem BoundsG.step_kinds_reverse (steps : Array (PipeStep ℝ)) (h : ∀ s ∈ steps, ownKinds s ≠ (IoKind.Any, IoKind.Any)) :
    step_kinds (steps.reverse.map fun s => { s with inverted := !s.inverted }) = (step_kinds steps).reverse.map Prod.swap := by
  have flip : ∀ s : PipeStep ℝ, ownKinds { s with inverted := !s.inverted } = (ownKinds s).swap := by
    intro s; unfold ownKinds kind_in kind_out; cases s.inverted <;> rfl
  rw [BoundsG.step_kinds_known steps h, BoundsG.step_kinds_known, ← Array.map_reverse, Array.map_map, Array.map_map]
  · congr 1
    funext s
    exact flip s
  · intro s hs
    obtain ⟨x, hx, rfl⟩ := Array.mem_map.mp hs
    rw [flip]
    intro e
    exact h x (by simpa using hx) (by rw [← Prod.swap_swap (ownKinds x), e]; rfl)

/-- The transverse Mercator algorithm: `approx` wins, else `algo` names it, and no `algo` is the exact one. Here for
definitions that do not carry an `algo` key. -/
theorem BoundsG.tmerc_algo_no_algo (params : Params) (h : Params.flag (α := ℝ) params "algo" = false)
    (t : Params.text (α := ℝ) params "algo" = none) :
    tmerc_algo (α := ℝ) params
      = .ok (if Params.is_on (α := ℝ) params "approx" = true then TmercAlgo.Evenden else TmercAlgo.Exact) := by
  unfold tmerc_algo
  cases a : Params.is_on (α := ℝ) params "approx" <;>
    simp only [h, a, t, Bool.false_eq_true, if_false, if_true, pure_bind] <;> rfl

end ProjModel.Gen.engine
