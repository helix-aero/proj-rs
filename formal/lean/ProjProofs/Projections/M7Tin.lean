import ProjProofs.LemmasA
import ProjProofs.Reals
import ProjModel.Gen.projections.models.tinshift.s00
import ProjModel.Gen.projections.models.tinshift.s02

/-! # The triangulation file, seen from outside -/

namespace ProjModel.Gen.projections.models.tinshift

open ProjModel.LotA

variable {α : Type} [Num α]

/-- The distance squared: never negative, zero only for the same point, the same both ways. -/
theorem m7_squared (x1 y1 x2 y2 : ℝ) :
    0 ≤ squared x1 y1 x2 y2 ∧ (squared x1 y1 x2 y2 = 0 ↔ x1 = x2 ∧ y1 = y2) ∧
    squared x1 y1 x2 y2 = squared x2 y2 x1 y1 := by
  have e : ∀ a b c d : ℝ, squared a b c d = (a - c) * (a - c) + (b - d) * (b - d) := fun _ _ _ _ => rfl
  rw [e, e]
  refine ⟨add_nonneg (mul_self_nonneg _) (mul_self_nonneg _), ?_, by ring⟩
  constructor
  · intro h
    have h1 := mul_self_nonneg (x1 - x2)
    have h2 := mul_self_nonneg (y1 - y2)
    exact ⟨sub_eq_zero.mp (mul_self_eq_zero.mp (by linarith)), sub_eq_zero.mp (mul_self_eq_zero.mp (by linarith))⟩
  · rintro ⟨rfl, rfl⟩; ring

/-- The evaluator is the triangulation itself: it answers three numbers where the triangulation does. -/
theorem m7_evaluator (f : TinShiftFile α) (x y z : α) :
    (∀ a b c, Tin.apply f.tin x y z true = some (a, b, c) →
      TinShiftEvaluator.forward (TinShiftEvaluator.new f) x y z = some #[a, b, c]) ∧
    (∀ a b c, Tin.apply f.tin x y z false = some (a, b, c) →
      TinShiftEvaluator.inverse (TinShiftEvaluator.new f) x y z = some #[a, b, c]) ∧
    (Tin.apply f.tin x y z true = none ↔ TinShiftEvaluator.forward (TinShiftEvaluator.new f) x y z = none) ∧
    (Tin.apply f.tin x y z false = none ↔ TinShiftEvaluator.inverse (TinShiftEvaluator.new f) x y z = none) := by
  unfold TinShiftEvaluator.forward TinShiftEvaluator.inverse TinShiftEvaluator.new
  refine ⟨fun a b c h => ?_, fun a b c h => ?_, ?_, ?_⟩
  · simp [h]
  · simp [h]
  · simp
  · simp

/-- A file is opened exactly when its text is read, and it keeps the triangulation that was read. -/
theorem m7_file_parse (t : String) (f : TinShiftFile α) :
    TinShiftFile.parse t = .ok f ↔ parse_json t = some f.tin := by
  unfold TinShiftFile.parse
  cases parse_json (α := α) t with
  | none => simp [Rs.okOr]
  | some v =>
    cases f
    simp [Rs.okOr]

/-- The strategy shown is the one used: none exactly when a point outside every triangle is refused. -/
theorem m7_fallback_strategy (f : TinShiftFile α) :
    (TinShiftFile.fallback_strategy f = .None ↔ f.tin.fallback = .None) ∧
    (TinShiftFile.fallback_strategy f = .NearestSide ↔ f.tin.fallback = .NearestSide) ∧
    (TinShiftFile.fallback_strategy f = .NearestCentroid ↔ f.tin.fallback = .NearestCentroid) := by
  unfold TinShiftFile.fallback_strategy
  cases f.tin.fallback <;> simp

/-- The four texts of the header are shown as they were read. -/
theorem m7_header (f : TinShiftFile α) :
    f.tin.header = ⟨TinShiftFile.file_type f, TinShiftFile.format_version f, TinShiftFile.input_crs f,
      TinShiftFile.output_crs f⟩ := rfl

/-- A binary number written the other way round is the same number read with the other flag. -/
theorem m7_f64_bytes (b : Array Int) : f64_bytes (α := α) b.reverse false = f64_bytes b true := by
  unfold f64_bytes
  simp [Id.run, pure]

/-- What is asked of the table of vertices: the target only for a horizontal model, and for a vertical one the
offset when there is one, otherwise the two heights. The offset wins over the two heights. -/
theorem m7_vertex_sql (v s : Bool) :
    vertex_sql (α := α) true true s true =
      "SELECT fid, geom, target_x, target_y, offset_z FROM vertices ORDER BY fid" ∧
    vertex_sql (α := α) true true true false =
      "SELECT fid, geom, target_x, target_y, source_z, target_z FROM vertices ORDER BY fid" ∧
    vertex_sql (α := α) false true s true = "SELECT fid, geom, offset_z FROM vertices ORDER BY fid" ∧
    vertex_sql (α := α) v false s false =
      if v then "SELECT fid, geom, target_x, target_y FROM vertices ORDER BY fid"
      else "SELECT fid, geom FROM vertices ORDER BY fid" := by
  cases v <;> cases s <;> exact ⟨rfl, rfl, rfl, rfl⟩

end ProjModel.Gen.projections.models.tinshift
