import ProjProofs.Core.BatchLoops
import ProjProofs.Core.ParamChunk
import ProjProofs.Core.BoundsWebmerc
import ProjModel.Gen.projections.webmerc_batch.s03

/-! # The vector paths on any number of points -/

set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

namespace ProjModel.BatchWhole

open LotC BatchLoops Gen.engine Gen.engine.ParamG5

/-- For a classic step, the batch forward of **any number of points** is `Classic::forward` point by point: cut in
blocks of 256, it neither loses nor mixes nor shifts a point. What it asks of the vector kernel (`a gx`, `a gy` where the
scalar one gives `gx`, `gy`) is asked of blocks of at most 256. -/
theorem classic_whole (self : Classic ℝ) (b : ProjectedBatch ℝ) (coords : Array (Coord ℝ))
    (failed : Array (Option TransformError)) (hl : coords.size = failed.size) (gx gy : ℝ → ℝ → ℝ)
    (hbatch : ∀ lam phi e n : Array ℝ, lam.size ≤ 256 → phi.size = lam.size → e.size = lam.size → n.size = lam.size →
      (b.forward lam phi e n).1.size = lam.size ∧ (b.forward lam phi e n).2.size = lam.size ∧
      ∀ j : Int, 0 ≤ j → j < lam.size →
        Rs.idx (b.forward lam phi e n).1 j = self.frame.earth.a * gx (Rs.idx lam j) (Rs.idx phi j) ∧
        Rs.idx (b.forward lam phi e n).2 j = self.frame.earth.a * gy (Rs.idx lam j) (Rs.idx phi j))
    (hk : ∀ j : Int, 0 ≤ j → j < coords.size → ∀ l p,
      prepare_forward self.frame (Rs.idx coords j).x (Rs.idx coords j).y = .ok (l, p) →
      self.kernel.forward l p = .ok (gx l p, gy l p)) :
    let out := classic_batch.forward ⟨self.frame, Classic.toStep self, b⟩ coords failed
    out.1.size = coords.size ∧ out.2.size = failed.size ∧ ∀ j : Int, 0 ≤ j → j < coords.size →
      Treated (Classic.forward self) (Rs.idx coords j) (Rs.idx failed j) (Rs.idx out.1 j) (Rs.idx out.2 j) := by
  refine blocks 256 (by norm_num) (classic_batch.forward_chunk ⟨self.frame, Classic.toStep self, b⟩)
    (Treated (Classic.forward self)) coords failed hl ?_
  intro u v huv hu hin
  refine classic_chunk self b u v huv (by omega) gx gy ?_ ?_
  · intro lam phi e n h1 h2 h3 h4
    have := hbatch lam phi e n (by omega) (by omega) (by omega) (by omega)
    rwa [h1] at this
  · intro j j0 j1 l p hp
    obtain ⟨i, i0, i1, e⟩ := hin j j0 j1
    rw [e] at hp
    exact hk i i0 i1 l p hp

open Gen.projections.webmerc_batch in
/-- The web Mercator batch forward of any number of points keeps the lengths, and a point already failed, or refused by
`prepare_forward`, keeps its coordinates and ends with that failure. -/
theorem webmerc_forward_whole (w : WebMercStep ℝ) (cs : Array (Coord ℝ)) (fs : Array (Option TransformError))
    (hl : cs.size = fs.size) :
    let out := WebMercStep.forward_batch w cs fs
    out.1.size = cs.size ∧ out.2.size = fs.size ∧ ∀ j : Int, 0 ≤ j → j < cs.size →
      (BoundsWM.prepared w (Rs.idx cs j) (Rs.idx fs j)).isSome = true →
        Rs.idx out.1 j = Rs.idx cs j ∧ Rs.idx out.2 j = BoundsWM.prepared w (Rs.idx cs j) (Rs.idx fs j) :=
  blocks (CHUNK (α := ℝ)) (by unfold CHUNK; norm_num) (WebMercStep.forward_chunk w)
    (fun c f c' f' => (BoundsWM.prepared w c f).isSome = true → c' = c ∧ f' = BoundsWM.prepared w c f) cs fs hl
    fun u v huv _ _ => BoundsWM.forward_chunk_failures w u v huv

open Gen.projections.webmerc_batch in
/-- The web Mercator batch inverse of any number of points keeps the lengths, and a point already failed keeps its
coordinates and its failure. -/
theorem webmerc_inverse_whole (w : WebMercStep ℝ) (cs : Array (Coord ℝ)) (fs : Array (Option TransformError))
    (hl : cs.size = fs.size) :
    let out := WebMercStep.inverse_batch w cs fs
    out.1.size = cs.size ∧ out.2.size = fs.size ∧ ∀ j : Int, 0 ≤ j → j < cs.size →
      (Rs.idx fs j).isSome = true → Rs.idx out.1 j = Rs.idx cs j ∧ Rs.idx out.2 j = Rs.idx fs j :=
  blocks (CHUNK (α := ℝ)) (by unfold CHUNK; norm_num) (WebMercStep.inverse_chunk w)
    (fun c f c' f' => f.isSome = true → c' = c ∧ f' = f) cs fs hl
    fun u v huv _ _ => BoundsWM.inverse_chunk_failures w u v huv

end ProjModel.BatchWhole
