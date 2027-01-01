import ProjProofs.Core.Infinite
import ProjProofs.LemmasB
import ProjProofs.LemmasC
import ProjProofs.Core.TxCreate
import ProjProofs.Core.TxParams
import ProjModel.Gen.engine.s16
import ProjModel.Gen.engine.s19

/-! # `engine`: which transverse Mercator, which size, what the caller keeps -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace ProjModel.Q4Engine

open Gen.engine LotC

section any
variable {α : Type} [Num α]

theorem q4_mapError_ok {ε ε' β : Type} {f : ε → ε'} {x : Except ε β} {a : β} : Except.mapError f x = .ok a ↔ x = .ok a := by
  cases x with
  | error e => constructor <;> intro h <;> cases h
  | ok b => simp [Except.mapError]

theorem q4_expand_init_once (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (p r : Params) (h : expand_init.once rec' p = .ok r)
    (key : String) (hk : key ≠ "init") (i : Item) (hi : p.lookup (α := α) key = some i) : r.lookup (α := α) key = some i := by
  unfold expand_init.once at h
  cases hs : p.text (α := α) "init" with
  | none => simp only [hs, Option.map_none] at h; cases h; exact hi
  | some spec =>
    simp only [hs, Option.map_some] at h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨extra, -, h⟩ := bind_eq_ok h
    rw [TxCreate.expand_loop'] at h
    cases h
    unfold Params.lookup at hi ⊢
    rw [← Array.find?_toList] at hi ⊢
    have filt : ∀ l : List Item, (l.filter fun i => decide (i.key ≠ "init")).find? (fun i => i.visible && decide (i.key = key))
        = l.find? fun i => i.visible && decide (i.key = key) := by
      intro l
      rw [List.find?_filter]
      congr 1
      funext i
      by_cases h : i.key = key
      · simp [h, hk]
      · simp [h]
    simp only [Params.remove, id_run, id_pure, Array.toList_filter, Array.toList_append]
    rw [filt, List.find?_append, hi]; rfl

theorem q4_deep_expand (n : ℕ) : (Gen.crs.ignf_definition.deep (α := α) (n + 1) ()).part0.engine_expand_init =
    fun p => expand_init.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) p := by
  rw [Gen.crs.ignf_definition.deep]

/-- What the caller wrote reads the same after `+init=` and `+datum=` are expanded: neither ever replaces it. -/
theorem q4_prepare_params (p q : Params) (h : prepare_params (α := α) p = .ok q) (key : String) (hk : key ≠ "init") (i : Item)
    (hi : p.lookup (α := α) key = some i) : q.lookup (α := α) key = some i := by
  unfold prepare_params at h
  rw [show Rs.loopFuel = 999999 + 1 from rfl] at h
  generalize 999999 = n at h
  unfold prepare_params.once at h
  rw [q4_deep_expand] at h
  obtain ⟨p', h1, h⟩ := bind_eq_ok h
  obtain ⟨q', h2, h⟩ := bind_eq_ok h
  cases h
  exact TxParams.tx_datum_caller_wins p' _ h2 key i (q4_expand_init_once _ p p' h1 key hk i hi)

/-- The vectors of a step are used only when its longitudes are wrapped: `+over` leaves the step without them, and nothing else changes. -/
theorem q4_with_batch (c : Classic α) (b : ProjectedBatch α) : (c.with_batch b).frame = c.frame ∧ (c.with_batch b).kernel = c.kernel ∧
    (c.frame.over = true → c.with_batch b = c) ∧
    (c.frame.over = false → ∃ v, (c.with_batch b).vectorized = some v ∧ v.batch = b ∧ v.frame = c.frame) := by
  unfold Classic.with_batch
  cases h : c.frame.over
  · simp [h]; exact ⟨_, rfl, rfl, rfl⟩
  · simp [h]

/-- One of the words asked is there, after its `+` signs; `inv` counts only as a whole word. -/
theorem q4_has_word (d : String) (l : Array String) : (has_word (α := α) d l = true ↔
    ∃ w ∈ Gen.proj_words.words (α := α) d, Rs.trimStartMatches w (Rs.pChar '+') ∈ l) ∧
      (has_inv (α := α) d = true ↔ ∃ w ∈ Gen.proj_words.words (α := α) d, Rs.trimStartMatches w (Rs.pChar '+') = "inv") := by
  have k : ∀ l, has_word (α := α) d l = true ↔ ∃ w ∈ Gen.proj_words.words (α := α) d, Rs.trimStartMatches w (Rs.pChar '+') ∈ l := by
    intro l; unfold has_word; rw [Array.any_eq_true']; simp only [Array.contains_iff_mem]
  refine ⟨k l, ?_⟩
  unfold has_inv; rw [k]; simp

end any

/-! ## Which transverse Mercator -/

/-- `+algo=auto` takes the exact series for a very flat ellipsoid, an origin off the equator or a scale far from 1, and only then. -/
theorem q4_auto_is_exact_only (es phi0 k0 : ℝ) : auto_is_exact_only es phi0 k0 = true ↔ 0.1 < es ∨ phi0 ≠ 0 ∨ 0.01 < |k0 - 1| := by
  unfold auto_is_exact_only
  simp only [Bool.or_eq_true, decide_eq_true_eq, num_gt, num_ofScientific, num_eq, num_abs, num_sub, or_assoc]
  norm_num

/-- Every answer of `+algo=auto` is the one of the exact series or of the approximate one, and which one is known: forward, the approximate one
up to 3° of the central meridian; inverse, under the curve `|x| = 0.053 - 0.022 y²`. -/
theorem q4_native_auto (frame : Frame ℝ) (e : Gen.tmerc.Tmerc ℝ) (a : Gen.tmerc_approx.ApproxTmerc ℝ) (lam0 x0 y0 ra : ℝ) (c : Coord ℝ) :
    ((|Gen.angle.adjlon (Gen.angle.adjlon (c.x - frame.from_greenwich) - lam0)| ≤ Real.pi / 60 →
        (native_auto frame e a lam0 x0 y0 ra).forward c = (NativeProjected.new frame a.forward a.inverse).forward c) ∧
      (Real.pi / 60 < |Gen.angle.adjlon (Gen.angle.adjlon (c.x - frame.from_greenwich) - lam0)| →
        (native_auto frame e a lam0 x0 y0 ra).forward c = (NativeProjected.new frame e.forward_rad e.inverse).forward c)) ∧
    ((|(frame.to_meter * c.x - x0) * ra| ≤ 0.053 - 0.022 * ((frame.to_meter * c.y - y0) * ra) ^ 2 →
        (native_auto frame e a lam0 x0 y0 ra).inverse c = (NativeProjected.new frame a.forward a.inverse).inverse c) ∧
      (0.053 - 0.022 * ((frame.to_meter * c.y - y0) * ra) ^ 2 < |(frame.to_meter * c.x - x0) * ra| →
        (native_auto frame e a lam0 x0 y0 ra).inverse c = (NativeProjected.new frame e.forward_rad e.inverse).inverse c)) := by
  have r3 : (Rs.toRadians (3.0 : ℝ)) = Real.pi / 60 := by
    show (3.0 : ℝ) * (Real.pi / 180.0) = Real.pi / 60
    norm_num; ring
  have sq2 : ∀ y : ℝ, (0.053 : ℝ) - 0.022 * y ^ 2 = 0.053 - 0.022 * y * y := fun y => by ring
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · show NativeProjected.forward _ c = NativeProjected.forward _ c
    unfold NativeProjected.forward NativeProjected.new
    simp only [num_refuse_infinite_then, r3, num_gt, num_abs, num_sub]
    simp only [not_lt.2 h, ite_false]
  · show NativeProjected.forward _ c = NativeProjected.forward _ c
    unfold NativeProjected.forward NativeProjected.new
    simp only [num_refuse_infinite_then, r3, num_gt, num_abs, num_sub]
    simp only [h, ite_true]
  · show NativeProjected.inverse _ c = NativeProjected.inverse _ c
    rw [sq2] at h
    unfold NativeProjected.inverse NativeProjected.new
    simp only [num_refuse_infinite_then, num_gt, num_abs, num_sub, num_mul, num_ofScientific]
    simp only [not_lt.2 h, ite_false]
  · show NativeProjected.inverse _ c = NativeProjected.inverse _ c
    rw [sq2] at h
    unfold NativeProjected.inverse NativeProjected.new
    simp only [num_refuse_infinite_then, num_gt, num_abs, num_sub, num_mul, num_ofScientific]
    simp only [h, ite_true]

/-- The exact transverse Mercator of a frame is refused only for a zero scale, the approximate one for a scale that is not positive. The detour by
degrees loses nothing: both are built on the origin of the frame, in radians. -/
theorem q4_tmerc_from_frame (f : Frame ℝ) (lon0 lat0 k0 x0 y0 : ℝ) :
    exact_from_frame f = (if f.k0 = 0 then .error (.IllegalValue "tmerc") else .ok (Gen.tmerc.Tmerc.from_radians f.earth f.lam0 f.phi0 f.k0 f.x0 f.y0)) ∧
      approx_from_degrees f lon0 lat0 k0 x0 y0 = (if k0 ≤ 0 then .error (.IllegalValue "tmerc") else
        .ok (Gen.tmerc_approx.ApproxTmerc.from_radians f.earth (Rs.toRadians lon0) (Rs.toRadians lat0) k0 x0 y0)) := by
  have z : (0.0 : ℝ) = 0 := by norm_num
  constructor
  · unfold exact_from_frame Gen.tmerc.Tmerc.try_new
    simp only [num_isFinite, not_true_eq_false, or_self, ite_false, false_or, num_eq, num_ofScientific, z, LemmasB.toRadians_toDegrees]
    by_cases h : f.k0 = 0
    · rw [ite_eq_left h, ite_eq_left h]; rfl
    · rw [ite_eq_right h, ite_eq_right h]; rfl
  · unfold approx_from_degrees Gen.tmerc_approx.ApproxTmerc.try_new
    simp only [num_isFinite, not_true_eq_false, or_self, ite_false, false_or, num_le, num_ofScientific, z]
    by_cases h : k0 ≤ 0
    · rw [ite_eq_left h, ite_eq_left h]; rfl
    · rw [ite_eq_right h, ite_eq_right h]; rfl

/-! ## The size of the Earth -/

/-- For a positive scale, the step of the approximate series is the one of the kernel made from angles in degrees, without the central meridian nor the false origin: the
frame already applies them. -/
theorem q4_classic_approx (f : Frame ℝ) (h : 0 < f.k0) :
    ∃ k, approx_from_degrees f 0 (Rs.toDegrees f.phi0) f.k0 0 0 = .ok k ∧ classic_approx f = (Classic.new f k.toKernel).toStep := by
  have z : (0.0 : ℝ) = 0 := by norm_num
  refine ⟨_, ((q4_tmerc_from_frame f 0 (Rs.toDegrees f.phi0) f.k0 0 0).2.trans (ite_eq_right (not_le.2 h))), ?_⟩
  have e : (Rs.toRadians 0 : ℝ) = 0 := by unfold Rs.toRadians; simp
  rw [e, LemmasB.toRadians_toDegrees]
  unfold classic_approx
  simp only [num_ofScientific, z]

/-- A definition says a size when `+R` is there and is a number other than 0; without `+R`, when `+ellps` is a name of the table or `+a` is a
number other than 0. A size that cannot be read is no size. -/
theorem q4_has_size (p : Params) :
    (p.flag (α := ℝ) "R" = true → (has_size (α := ℝ) p = true ↔ ∃ v : ℝ, p.number "R" = .ok (some v) ∧ v ≠ 0)) ∧
      (p.flag (α := ℝ) "R" = false → (has_size (α := ℝ) p = true ↔ (∃ n e, p.text (α := ℝ) "ellps" = some n ∧ named_ellipsoid (α := ℝ) n = .ok e) ∨
        ∃ v : ℝ, p.number "a" = .ok (some v) ∧ v ≠ 0)) := by
  have z : (0.0 : ℝ) = 0 := by norm_num
  constructor
  · intro h
    unfold has_size
    simp only [h, ite_true, id_run, id_pure]
    rcases p.number (α := ℝ) "R" with e | (_ | v)
    · simp
    · simp
    · by_cases h : v = 0 <;> simp [h, z]
  · intro h
    unfold has_size
    simp only [h, Bool.false_eq_true, ite_false, id_run, id_pure, Bool.or_eq_true]
    refine or_congr ?_ ?_
    · cases p.text (α := ℝ) "ellps" with
      | none => simp
      | some n => cases h : named_ellipsoid (α := ℝ) n <;> simp [h, Except.toOption]
    · rcases p.number (α := ℝ) "a" with e | (_ | v)
      · simp
      · simp
      · by_cases h : v = 0 <;> simp [h, z]

end ProjModel.Q4Engine
