import ProjProofs.Core.CartWhole
import ProjProofs.Core.BoundsBatch

/-! # The batch of `cart` is the batch every step has -/

namespace ProjModel.S7CartBatch

open Gen.engine LotC

/-- A point treated by a step has one outcome. -/
theorem s7_treated_once {step : Coord ℝ → Except TransformError (Coord ℝ)} {c c1 c2 : Coord ℝ} {f f1 f2 : Option TransformError}
    (h1 : Treated step c f c1 f1) (h2 : Treated step c f c2 f2) : c1 = c2 ∧ f1 = f2 := by
  unfold Treated at h1 h2
  split at h1 <;> simp_all

theorem s7_same {step : Coord ℝ → Except TransformError (Coord ℝ)} {cs : Array (Coord ℝ)} {fs : Array (Option TransformError)}
    {a b : Array (Coord ℝ) × Array (Option TransformError)} (hl : cs.size = fs.size) (ha : PointByPoint step cs fs a)
    (hb : PointByPoint step cs fs b) : a = b := by
  obtain ⟨a1, a2, a3⟩ := ha
  obtain ⟨b1, b2, b3⟩ := hb
  have key : ∀ i : ℕ, i < cs.size → Rs.idx a.1 i = Rs.idx b.1 i ∧ Rs.idx a.2 i = Rs.idx b.2 i := fun i hi =>
    s7_treated_once (a3 i (by omega) (by omega)) (b3 i (by omega) (by omega))
  refine Prod.ext (Array.ext (by omega) fun i h1 h2 => ?_) (Array.ext (by omega) fun i h1 h2 => ?_)
  · have := (key i (by omega)).1
    rwa [idx_eq _ _ (by simpa using h1), idx_eq _ _ (by simpa using h2)] at this
  · have := (key i (by omega)).2
    rwa [idx_eq _ _ (by simpa using h1), idx_eq _ _ (by simpa using h2)] at this

/-- The batch of `cart`, with its columns and its vector lanes, gives the two arrays that the loop of any step gives: the points one by one, both ways, a refused point keeping its
coordinates and taking its failure, a point that failed before not touched. -/
theorem s7_cart_batch (self : CartStep ℝ) (cs : Array (Coord ℝ)) (fs : Array (Option TransformError)) (hl : cs.size = fs.size) :
    CartStep.forward_batch self cs fs = (CartStep.toStep self).forward_batch cs fs ∧
      CartStep.inverse_batch self cs fs = (CartStep.toStep self).inverse_batch cs fs ∧
      PointByPoint (CartStep.toStep self).forward cs fs (CartStep.forward_batch self cs fs) ∧
      PointByPoint (CartStep.toStep self).inverse cs fs (CartStep.inverse_batch self cs fs) := by
  have f1 : PointByPoint (CartStep.toStep self).forward cs fs (CartStep.forward_batch self cs fs) := CartWhole.cart_forward_whole self cs fs hl
  have f2 : PointByPoint (CartStep.toStep self).inverse cs fs (CartStep.inverse_batch self cs fs) := CartWhole.cart_inverse_whole self cs fs hl
  exact ⟨s7_same hl f1 (BoundsB.step_forward_batch (CartStep.toStep self) cs fs hl),
    s7_same hl f2 (BoundsB.step_inverse_batch (CartStep.toStep self) cs fs hl), f1, f2⟩

end ProjModel.S7CartBatch
