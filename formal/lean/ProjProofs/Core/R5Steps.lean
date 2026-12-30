import ProjProofs.LemmasC
import ProjModel.Gen.engine.s03
import ProjModel.Gen.engine.s04

/-! # Steps of the engine: which points are refused, and where an answer lies -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.R5Steps

open LotC Gen.engine

private theorem r5_gate (lat : ℝ) : (|lat| ≤ Real.pi / 2 + 1.0e-12 → ∃ p, latitude_gate lat = .ok p ∧ |p| ≤ Real.pi / 2) ∧
    (Real.pi / 2 + 1.0e-12 < |lat| → latitude_gate lat = .error .InvalidCoord) := by
  have hp := Real.pi_pos
  have he : (0 : ℝ) < 1.0e-12 := by norm_num
  unfold latitude_gate EPS_LAT
  simp only [num_abs, fracPi2_real, num_ofScientific, num_lt, num_le, num_sub, num_add, num_neg, gt_iff_lt]
  have z : (0.0 : ℝ) = 0 := by norm_num
  rw [z]
  constructor
  · intro h
    by_cases a : |lat| ≤ Real.pi / 2
    · exact ⟨lat, by simp only [a, ite_true]; rfl, a⟩
    · simp only [a, ite_false]
      by_cases b : 0 < lat
      · rw [abs_of_pos b] at h
        simp only [b, ite_true, not_lt.mpr (show lat - Real.pi / 2 ≤ 1.0e-12 by linarith), ite_false]
        exact ⟨_, rfl, by rw [abs_of_pos (by linarith)]⟩
      · rw [abs_of_nonpos (not_lt.1 b)] at h
        simp only [b, ite_false, not_lt.mpr (show -1.0e-12 ≤ lat + Real.pi / 2 by linarith)]
        exact ⟨_, rfl, by rw [abs_neg, abs_of_pos (by linarith)]⟩
  · intro h
    have a : ¬ |lat| ≤ Real.pi / 2 := by linarith
    simp only [a, ite_false]
    by_cases b : 0 < lat
    · rw [abs_of_pos b] at h
      simp only [b, ite_true, show 1.0e-12 < lat - Real.pi / 2 by linarith]
      rfl
    · rw [abs_of_nonpos (not_lt.1 b)] at h
      simp only [b, ite_false, show lat + Real.pi / 2 < -1.0e-12 by linarith, ite_true]
      rfl

private theorem r5_ok_bind {ε β γ : Type} (x : β) (f : β → Except ε γ) : ((.ok x : Except ε β) >>= f) = f x := rfl
private theorem r5_error_bind {ε β γ : Type} (x : ε) (f : β → Except ε γ) : ((.error x : Except ε β) >>= f) = .error x := rfl

/-- The points a frame lets in: those within 10 radians of longitude and within the poles, a rounding of 1e-12 aside. Any other is refused, always in the same words. -/
theorem r5_prepare (f : Frame ℝ) (hr : f.prepare = .Run) (lon lat : ℝ) :
    ((∃ p, prepare_forward f lon lat = .ok p) ↔ |lon| ≤ 10 ∧ |lat| ≤ Real.pi / 2 + 1.0e-12) ∧
      ∀ e, prepare_forward f lon lat = .error e → e = .InvalidCoord := by
  have ten : (10.0 : ℝ) = 10 := by norm_num
  have h3 := Real.pi_lt_four
  unfold prepare_forward
  simp only [num_isFinite, not_true_eq_false, or_self, ite_false, hr, reduceCtorEq, num_abs, num_pi, num_lt, gt_iff_lt, num_ofScientific, ten]
  by_cases h : |lat| ≤ Real.pi / 2 + 1.0e-12
  · obtain ⟨p, hp, _⟩ := (r5_gate lat).1 h
    rw [hp]
    simp only [pure_bind, r5_ok_bind, h, and_true]
    by_cases a : Real.pi < |lon|
    · by_cases b : 10 < |lon|
      · simp only [a, b, ite_true]
        exact ⟨⟨fun ⟨_, h⟩ => (by cases h), fun h => absurd b (not_lt.2 h)⟩, fun e h => (by cases h; rfl)⟩
      · simp only [a, b, ite_true, ite_false]
        refine ⟨⟨fun _ => not_lt.1 b, fun _ => ?_⟩, ?_⟩ <;> cases f.over <;> cases f.geoc <;>
          first | exact ⟨_, rfl⟩ | exact fun e h => (by cases h)
    · simp only [a, ite_false]
      refine ⟨⟨fun _ => (not_lt.1 a).trans (by linarith), fun _ => ?_⟩, ?_⟩ <;> cases f.over <;> cases f.geoc <;>
          first | exact ⟨_, rfl⟩ | exact fun e h => (by cases h)
  · rw [(r5_gate lat).2 (not_le.1 h)]
    exact ⟨⟨fun ⟨_, h⟩ => (by cases h), fun q => absurd q.2 h⟩, fun e h => (by cases h; rfl)⟩

/-- `+proj=longlat` is never refused, and the step it makes takes exactly the points within 10 radians of longitude and within the poles (1e-12 aside); the same for
`+proj=cart` and `+proj=geocent`, in either of its two forms. -/
theorem r5_built_domain (params : Params) (f : Frame ℝ) (hr : f.prepare = .Run) (c : Coord ℝ) :
    (∃ s, build_longlat params f = .ok s ∧ ((∃ o, s.forward c = .ok o) ↔ |c.x| ≤ 10 ∧ |c.y| ≤ Real.pi / 2 + 1.0e-12)) ∧
      ∃ s, build_geocent params f = .ok s ∧ ((∃ o, s.forward c = .ok o) ↔ |c.x| ≤ 10 ∧ |c.y| ≤ Real.pi / 2 + 1.0e-12) := by
  have key : ∀ (k : ℝ × ℝ → Coord ℝ), (∃ o, (prepare_forward f c.x c.y >>= fun p => .ok (k p)) = .ok o) ↔ |c.x| ≤ 10 ∧ |c.y| ≤ Real.pi / 2 + 1.0e-12 := by
    intro k
    rw [← (r5_prepare f hr c.x c.y).1]
    cases prepare_forward f c.x c.y with
    | error e => exact ⟨fun ⟨_, h⟩ => (by cases h), fun ⟨_, h⟩ => (by cases h)⟩
    | ok p => exact ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩
  refine ⟨⟨_, rfl, key _⟩, ?_⟩
  unfold build_geocent
  split
  · exact ⟨_, rfl, key _⟩
  · exact ⟨_, rfl, key _⟩

private theorem r5_wrap (lon : ℝ) : |Gen.angle.adjlon lon| < Real.pi + 1.0e-12 := by
  unfold Gen.angle.adjlon
  simp only [Id.run, num_abs, num_pi, num_add, num_lt, num_ofScientific, tau_real, num_sub, num_mul, num_div, num_floor]
  split_ifs with h
  · exact h
  · have hp := Real.pi_pos
    have h2 : 0 < 2 * Real.pi := by linarith
    have h1 := Int.floor_le ((lon + Real.pi) / (2 * Real.pi))
    have h3 := Int.lt_floor_add_one ((lon + Real.pi) / (2 * Real.pi))
    rw [le_div_iff₀ h2] at h1
    rw [div_lt_iff₀ h2] at h3
    show |lon + Real.pi - 2 * Real.pi * ⌊(lon + Real.pi) / (2 * Real.pi)⌋ - Real.pi| < _
    rw [abs_lt]
    norm_num
    constructor <;> linarith

/-- Every longitude given back by the inverse of a step of a projection, of `longlat` or of `cart` is within half a turn (1e-12 aside), unless `+over` is asked. -/
theorem r5_inverse_longitude (f : Frame ℝ) (ho : f.over = false) (k : Kernel ℝ) (b : ProjectedBatch ℝ) (c o : Coord ℝ)
    (h : (classic_step f k).inverse c = .ok o ∨ (classic_step_batch f k b).inverse c = .ok o ∨ (LongLat.toStep ⟨f⟩).inverse c = .ok o ∨
      (CartStep.toStep ⟨f⟩).inverse c = .ok o) : |o.x| < Real.pi + 1.0e-12 ∧ o.t = c.t := by
  have cl : Classic.inverse (α := ℝ) ⟨f, k, none⟩ c = .ok o → |o.x| < Real.pi + 1.0e-12 ∧ o.t = c.t := by
    intro h
    unfold Classic.inverse at h
    simp only [num_isNan, Bool.false_eq_true, or_self, ite_false, ho, not_false_eq_true, ite_true] at h
    obtain ⟨p, _, h⟩ := bind_eq_ok h
    split at h <;> cases h <;> exact ⟨r5_wrap _, rfl⟩
  rcases h with h | h | h | h
  · exact cl h
  · exact cl h
  · change LongLat.inverse ⟨f⟩ c = .ok o at h
    unfold LongLat.inverse at h
    simp only [ho, Bool.false_eq_true, not_false_eq_true, ite_true] at h
    split at h <;> cases h <;> exact ⟨r5_wrap _, rfl⟩
  · change CartStep.inverse ⟨f⟩ c = .ok o at h
    unfold CartStep.inverse at h
    simp only [ho, Bool.false_eq_true, not_false_eq_true, ite_true] at h
    split at h <;> cases h <;> exact ⟨r5_wrap _, rfl⟩

private theorem r5_turns (lon : ℝ) : ∃ k : ℤ, Gen.angle.adjlon lon = lon - 2 * Real.pi * k := by
  unfold Gen.angle.adjlon
  simp only [Id.run, num_abs, num_pi, num_add, num_lt, num_ofScientific, tau_real, num_sub, num_mul, num_div, num_floor]
  split_ifs
  · exact ⟨0, by simp [pure]⟩
  · refine ⟨⌊(lon + Real.pi) / (2 * Real.pi)⌋, ?_⟩
    show lon + Real.pi - 2 * Real.pi * ⌊(lon + Real.pi) / (2 * Real.pi)⌋ - Real.pi = _
    ring

/-- Every answer of the inverse of a projection is the one of its unit form, on a sphere or an ellipsoid of radius one: the point without its unit, its false origin and its radius gives the
latitude as it is and the longitude counted from the central and the prime meridians, whole turns aside. Without `+geoc`. -/
theorem r5_classic_inverse (f : Frame ℝ) (hg : f.geoc = false) (k : Kernel ℝ) (c o : Coord ℝ) (h : (classic_step f k).inverse c = .ok o) :
    ∃ u q, (classic_step f k).unit_projection = some u ∧
      u.forward.unit_inverse ((f.to_meter * c.x - f.x0) * f.earth.ra' (α := ℝ)) ((f.to_meter * c.y - f.y0) * f.earth.ra' (α := ℝ)) = .ok q ∧
      o.y = q.2 ∧ ∃ n : ℤ, o.x = q.1 + f.from_greenwich + u.forward.lam0 - 2 * Real.pi * n := by
  change Classic.inverse ⟨f, k, none⟩ c = .ok o at h
  unfold Classic.inverse at h
  simp only [num_isNan, Bool.false_eq_true, or_self, ite_false, hg] at h
  obtain ⟨q, hq, h⟩ := bind_eq_ok h
  refine ⟨_, q, rfl, hq, ?_⟩
  split at h <;> cases h
  · exact ⟨rfl, r5_turns _⟩
  · exact ⟨rfl, 0, by simp; rfl⟩

/-- The unit form of `cart` is the step itself on the ellipsoid, before its unit: for a point at height 0 the plane coordinates are those of the unit form at the
longitude and latitude the frame prepares. The unit form of the identity in place of `cart` undoes itself. -/
theorem r5_unit_forms (f : Frame ℝ) (c o : Coord ℝ) (hz : c.z = 0) (h : (CartStep.toStep ⟨f⟩).forward c = .ok o) (lam phi : ℝ) :
    (∃ u, (CartStep.toStep (α := ℝ) ⟨f⟩).unit_projection = some u ∧ u.frame = f ∧ u.forward.lam0 = f.lam0 ∧
      ∃ p q, prepare_forward f c.x c.y = .ok p ∧ u.forward.unit_forward p.1 p.2 = .ok q ∧ o.x = f.fr_meter * q.1 ∧ o.y = f.fr_meter * q.2) ∧
    ∃ u, (GeocentIdentity.toStep (α := ℝ) ⟨f⟩).unit_projection = some u ∧ u.frame = f ∧
      (u.forward.unit_forward lam phi >>= fun q => u.forward.unit_inverse q.1 q.2) = .ok (lam, phi) := by
  refine ⟨⟨_, rfl, rfl, rfl, ?_⟩, _, rfl, rfl, rfl⟩
  change CartStep.forward ⟨f⟩ c = .ok o at h
  unfold CartStep.forward at h
  obtain ⟨p, hp, h⟩ := bind_eq_ok h
  have z : (0.0 : ℝ) = 0 := by norm_num
  refine ⟨p, _, hp, rfl, ?_, ?_⟩ <;> cases h <;> rw [hz] <;> simp only [num_ofScientific, z]

/-- An operation whose step says of its unit only what its two kinds say gives degrees one way exactly when the end it comes out by is in degrees; an end is never both in
degrees and in radians. A projection, `longlat` and `cart` never give degrees. -/
theorem r5_degree_output {α : Type} [Num α] (op : Operation α) (hi : op.step.degree_input_forward = op.step.degree_input_forward' (α := α))
    (ho : op.step.degree_output_forward = op.step.degree_output_forward' (α := α)) (inverse : Bool) :
    (op.degree_output (α := α) inverse = true ↔ kind_out (α := α) inverse op.step = .Degrees) ∧
      ¬ (op.step.angular_input_forward' (α := α) = true ∧ op.step.degree_input_forward' (α := α) = true) ∧
      ¬ (op.step.angular_output_forward' (α := α) = true ∧ op.step.degree_output_forward' (α := α) = true) := by
  unfold Operation.degree_output kind_out
  rw [hi, ho]
  unfold Step.degree_input_forward' Step.degree_output_forward' Step.angular_input_forward' Step.angular_output_forward'
  refine ⟨by cases inverse <;> simp, ?_, ?_⟩ <;> · rintro ⟨a, b⟩; simp only [decide_eq_true_eq] at a b; rw [a] at b; cases b

/-- `+proj=helmert` is built exactly as the rules of its parameters say, refusals included: the error kept for a method without a builder is never the reason. -/
theorem r5_build_helmert {α : Type} [Num α] (params : Params) (f : Frame α) : build_helmert params f = datum_ops.helmert (α := α) params f := by
  unfold build_helmert datum_ops.build
  cases datum_ops.helmert (α := α) params f <;> rfl

/-- A pipeline always answers for its failure itself, and has no line to tell when no step runs that way; a step that is not a pipeline leaves the question to its caller. -/
theorem r5_pipeline_answers {α : Type} [Num α] (p : Pipeline α) (s : Step α) (c : Coord α) (inverse : Bool) :
    (∃ line, p.pipeline_failure (α := α) c inverse = some line) ∧ s.pipeline_failure' (α := α) c inverse = none ∧
      ((∀ q ∈ p.steps, (if inverse then q.omit_inv else q.omit_fwd) = true) → p.pipeline_failure (α := α) c inverse = some none) := by
  refine ⟨⟨_, rfl⟩, rfl, fun h => ?_⟩
  have inside : ∀ i ∈ Rs.rangeI (0 : Int) (Int.ofNat p.steps.size), Rs.idx p.steps i ∈ p.steps := by
    intro i hi
    unfold Rs.rangeI at hi
    simp only [Array.mem_map, Array.mem_range] at hi
    obtain ⟨k, hk, rfl⟩ := hi
    have hk' : k < p.steps.size := by simpa using hk
    rw [idx_eq _ _ (by simpa using hk')]
    exact Array.getElem_mem _
  unfold Pipeline.pipeline_failure
  congr 1
  unfold failure_log.pipeline_failure
  have none' : (if inverse = true then ((Rs.rangeI (0 : Int) (Int.ofNat p.steps.size)).reverse.filter (fun (index : Int) => !(Rs.idx p.steps index).omit_inv))
      else ((Rs.rangeI (0 : Int) (Int.ofNat p.steps.size)).filter (fun (index : Int) => !(Rs.idx p.steps index).omit_fwd))) = #[] := by
    cases inverse with
    | true =>
      simp only [ite_true]
      rw [Array.filter_eq_empty_iff]
      intro i hi
      have := h _ (inside i (Array.mem_reverse.1 hi))
      simpa using this
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [Array.filter_eq_empty_iff]
      intro i hi
      have := h _ (inside i hi)
      simpa using this
  dsimp only
  rw [none']
  rfl

private theorem r5_gate_line (c : Coord ℝ) (hx : c.x ≠ Num.infinity) (hy : c.y ≠ Num.infinity) (hz : c.z ≠ Num.infinity) :
    (Real.pi / 2 + 1.0e-12 < |c.y| → failure_log.gate c = .Logged "Invalid latitude") ∧
    (|c.y| ≤ Real.pi / 2 → 10 < |c.x| → failure_log.gate c = .Logged "Invalid longitude") ∧
    (|c.y| ≤ Real.pi / 2 → |c.x| ≤ 10 → failure_log.gate c = .Pass) ∧
    (10 < |c.x| → failure_log.gate c = .Logged "Invalid longitude" ∨ failure_log.gate c = .Logged "Invalid latitude") := by
  have p4 := Real.pi_lt_four
  have hp := Real.pi_pos
  have ten : (10.0 : ℝ) = 10 := by norm_num
  have z : (0.0 : ℝ) = 0 := by norm_num
  have he : (0 : ℝ) < 1.0e-12 := by norm_num
  unfold failure_log.gate
  simp only [Id.run, pure, num_abs, fracPi2_real, num_eq, num_pi, num_ofScientific, EPS_LAT, gt_iff_lt, num_lt, num_sub, num_neg, hx, hy, hz, or_self, ite_false, ten, z]
  refine ⟨fun h => ?_, fun h g => ?_, fun h g => ?_, fun g => ?_⟩
  · rw [ite_eq_left (by linarith)]
    by_cases b : 0 < c.y
    · rw [abs_of_pos b] at h
      simp only [b, ite_true, decide_eq_true_eq]
      rw [ite_eq_left (by linarith)]
    · rw [abs_of_nonpos (not_lt.1 b)] at h
      simp only [b, ite_false, decide_eq_true_eq]
      rw [ite_eq_left (by linarith)]
  · rw [ite_eq_right (not_lt.2 h), ite_eq_left ⟨by linarith, g⟩]
  · rw [ite_eq_right (not_lt.2 h), ite_eq_right (fun k => absurd k.2 (not_lt.2 g))]
  · by_cases a : Real.pi / 2 < |c.y|
    · rw [ite_eq_left a, ite_eq_left (show Real.pi < |c.x| ∧ 10 < |c.x| from ⟨by linarith, g⟩)]
      split_ifs
      all_goals first | exact .inr rfl | exact .inl rfl
    · rw [ite_eq_right a, ite_eq_left ⟨by linarith, g⟩]
      exact .inl rfl

/-- The line told for a failure, for every operation that is one step reading radians: with finite coordinates, a latitude beyond a pole (by more than 1e-12) or, failing that, a
longitude beyond 10 radians is named with the operation; a point in range has no line, and the inverse never has one. -/
theorem r5_failure_message (op : Operation ℝ) (c : Coord ℝ) (hp : op.step.pipeline_failure = op.step.pipeline_failure' (α := ℝ)) (hk : op.step.input_kind = .Angular)
    (hn : op.name ≠ "unitconvert" ∧ op.name ≠ "axisswap" ∧ op.name ≠ "pipeline") (hx : c.x ≠ Num.infinity) (hy : c.y ≠ Num.infinity) (hz : c.z ≠ Num.infinity) :
    (Real.pi / 2 + 1.0e-12 < |c.y| → op.failure_message c .Forward = some (op.name ++ ": " ++ "Invalid latitude")) ∧
    (|c.y| ≤ Real.pi / 2 → 10 < |c.x| → op.failure_message c .Forward = some (op.name ++ ": " ++ "Invalid longitude")) ∧
    (|c.y| ≤ Real.pi / 2 → |c.x| ≤ 10 → op.failure_message c .Forward = none) ∧ op.failure_message c .Inverse = none := by
  have sk : failure_log.skips_prepare (α := ℝ) op.name = false := by
    unfold failure_log.skips_prepare
    split
    · exact absurd ‹_› hn.1
    · exact absurd ‹_› hn.2.1
    · exact absurd ‹_› hn.2.2
    · rfl
  have go : op.failure_message c .Forward = failure_log.operation_failure op.name op.step c := by
    unfold Operation.failure_message
    rw [hp]
    rfl
  obtain ⟨g1, g2, g3, _⟩ := r5_gate_line c hx hy hz
  have w : failure_log.operation_failure op.name op.step c = match failure_log.gate c with
      | .Logged text => some (op.name ++ ": " ++ text) | _ => none := by
    unfold failure_log.operation_failure
    simp only [sk, hk, Bool.false_eq_true, ne_eq, not_true_eq_false, or_self, ite_false]
    cases failure_log.gate c <;> rfl
  rw [go, w]
  refine ⟨fun h => ?_, fun h g => ?_, fun h g => ?_, ?_⟩
  · rw [g1 h]
  · rw [g2 h g]
  · rw [g3 h g]
  · unfold Operation.failure_message
    rw [hp]
    rfl

/-- No refusal of `longlat` or `cart` on finite coordinates is silent: whenever the point is refused, there is a line with the name of the operation. -/
theorem r5_refused_has_line (f : Frame ℝ) (hr : f.prepare = .Run) (op : Operation ℝ) (hs : op.step = LongLat.toStep ⟨f⟩ ∨ op.step = CartStep.toStep ⟨f⟩)
    (hn : op.name ≠ "unitconvert" ∧ op.name ≠ "axisswap" ∧ op.name ≠ "pipeline") (c : Coord ℝ) (hx : c.x ≠ Num.infinity) (hy : c.y ≠ Num.infinity)
    (hz : c.z ≠ Num.infinity) (e : TransformError) (h : op.step.forward c = .error e) :
    op.failure_message c .Forward = some (op.name ++ ": " ++ "Invalid latitude") ∨ op.failure_message c .Forward = some (op.name ++ ": " ++ "Invalid longitude") := by
  have hk : op.step.input_kind = .Angular := by rcases hs with h | h <;> rw [h] <;> rfl
  have hp : op.step.pipeline_failure = op.step.pipeline_failure' (α := ℝ) := by rcases hs with h | h <;> rw [h] <;> rfl
  have bad : ¬ (|c.x| ≤ 10 ∧ |c.y| ≤ Real.pi / 2 + 1.0e-12) := by
    intro k
    obtain ⟨p, hp⟩ := (r5_prepare f hr c.x c.y).1.2 k
    rcases hs with q | q <;> rw [q] at h
    · change LongLat.forward ⟨f⟩ c = _ at h
      unfold LongLat.forward at h
      rw [hp] at h
      cases h
    · change CartStep.forward ⟨f⟩ c = _ at h
      unfold CartStep.forward at h
      rw [hp] at h
      cases h
  obtain ⟨m1, m2, _, _⟩ := r5_failure_message op c hp hk hn hx hy hz
  by_cases a : Real.pi / 2 + 1.0e-12 < |c.y|
  · exact .inl (m1 a)
  · have b : 10 < |c.x| := by
      by_contra b
      exact bad ⟨not_lt.1 b, not_lt.1 a⟩
    by_cases d : |c.y| ≤ Real.pi / 2
    · exact .inr (m2 d b)
    · have sk : failure_log.skips_prepare (α := ℝ) op.name = false := by
        unfold failure_log.skips_prepare
        split
        · exact absurd ‹_› hn.1
        · exact absurd ‹_› hn.2.1
        · exact absurd ‹_› hn.2.2
        · rfl
      have go : op.failure_message c .Forward = failure_log.operation_failure op.name op.step c := by
        unfold Operation.failure_message
        rw [hp]
        rfl
      rw [go]
      unfold failure_log.operation_failure
      simp only [sk, hk, Bool.false_eq_true, ne_eq, not_true_eq_false, or_self, ite_false]
      rcases (r5_gate_line c hx hy hz).2.2.2 b with g | g <;> rw [g]
      · exact .inr rfl
      · exact .inl rfl

end ProjModel.R5Steps
