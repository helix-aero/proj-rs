import ProjProofs.LemmasC
import ProjModel.Gen.engine.legacy.s01
import ProjModel.Gen.engine.nkg.s01

/-! # `legacy.rs` `one_by_one`, and the units of an `nkg` Helmert -/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.all false

namespace ProjModel.Gen.engine

open LotC

/-- What point `j` and its failure slot hold once treated. -/
def Treated (step : Coord ℝ → Except TransformError (Coord ℝ)) (c : Coord ℝ) (f : Option TransformError)
    (c' : Coord ℝ) (f' : Option TransformError) : Prop :=
  match f, step c with
  | none, .ok d => c' = d ∧ f' = none
  | none, .error e => c' = c ∧ f' = some e
  | some e, _ => c' = c ∧ f' = some e

/-- The batch of a step that holds the pipeline stack: every point is run alone, a failure is recorded in its
slot and leaves its coordinates, and points that had failed are not touched. -/
theorem legacy.one_by_one_pointwise (coords : Array (Coord ℝ)) (failed : Array (Option TransformError))
    (step : Coord ℝ → Except TransformError (Coord ℝ)) (hl : coords.size = failed.size) :
    let out := legacy.one_by_one coords failed step
    out.1.size = coords.size ∧ out.2.size = failed.size ∧ ∀ j : Int, 0 ≤ j → j < coords.size →
      Treated step (Rs.idx coords j) (Rs.idx failed j) (Rs.idx out.1 j) (Rs.idx out.2 j) := by
  have m : Rs.imin (Int.ofNat coords.size) (Int.ofNat failed.size) = coords.size := by
    rw [← hl]; simp [Rs.imin]
  unfold legacy.one_by_one
  simp only [m, id_run, Prod.mk.eta, bind_pure]
  refine range_inv 0 coords.size (Int.natCast_nonneg _) _ _
    (fun k (s : Array (Coord ℝ) × Array (Option TransformError)) => s.1.size = coords.size ∧ s.2.size = failed.size ∧ ∀ j : Int, 0 ≤ j → j < coords.size →
      (j < k → Treated step (Rs.idx coords j) (Rs.idx failed j) (Rs.idx s.1 j) (Rs.idx s.2 j)) ∧
      (k ≤ j → Rs.idx s.1 j = Rs.idx coords j ∧ Rs.idx s.2 j = Rs.idx failed j))
    (fun (s : Array (Coord ℝ) × Array (Option TransformError)) => s.1.size = coords.size ∧ s.2.size = failed.size ∧ ∀ j : Int, 0 ≤ j → j < coords.size →
      Treated step (Rs.idx coords j) (Rs.idx failed j) (Rs.idx s.1 j) (Rs.idx s.2 j))
    ?_ ?_ ?_
  · exact ⟨rfl, rfl, fun j h0 _ => ⟨fun h => by omega, fun _ => ⟨rfl, rfl⟩⟩⟩
  · rintro s ⟨h1, h2, h⟩
    exact ⟨h1, h2, fun j j0 j1 => (h j j0 j1).1 j1⟩
  · rintro i ⟨cs, fs⟩ i0 i1 ⟨h1, h2, h⟩
    dsimp only at h1 h2 h
    have ci : i.toNat < cs.size := by omega
    have fi : i.toNat < fs.size := by omega
    obtain ⟨ei, ef⟩ := (h i i0 i1).2 le_rfl
    refine Or.inr ?_
    have other : ∀ j : Int, 0 ≤ j → j < coords.size → j ≠ i → ∀ c f, Rs.idx c j = Rs.idx cs j →
        Rs.idx f j = Rs.idx fs j →
        (j < i + 1 → Treated step (Rs.idx coords j) (Rs.idx failed j) (Rs.idx c j) (Rs.idx f j)) ∧
        (i + 1 ≤ j → Rs.idx c j = Rs.idx coords j ∧ Rs.idx f j = Rs.idx failed j) := by
      intro j j0 j1 ne c f hc hf
      rw [hc, hf]
      exact ⟨fun hj => (h j j0 j1).1 (by omega), fun hj => (h j j0 j1).2 (by omega)⟩
    by_cases hf : (Rs.idx fs i).isNone = true
    · have fn : Rs.idx failed i = none := by rw [← ef]; simpa using hf
      cases hs : step (Rs.idx cs i) with
      | ok d =>
        refine ⟨(Rs.setIdx cs i d, fs), by simp only [hf, hs, if_true]; rfl, by simpa using h1, h2,
          fun j j0 j1 => ?_⟩
        by_cases e : j = i
        · subst e
          refine ⟨fun _ => ?_, fun c => by omega⟩
          rw [idx_setIdx cs j j _ j0 j0 ci, if_pos rfl]
          unfold Treated
          rw [← ei, fn, hs]
          exact ⟨rfl, by simpa using hf⟩
        · exact other j j0 j1 e _ _ (by rw [idx_setIdx cs i j _ i0 j0 ci, if_neg (Ne.symm e)]) rfl
      | error er =>
        refine ⟨(cs, Rs.setIdx fs i (some er)), by simp only [hf, hs, if_true]; rfl, h1, by simpa using h2,
          fun j j0 j1 => ?_⟩
        by_cases e : j = i
        · subst e
          refine ⟨fun _ => ?_, fun c => by omega⟩
          rw [idx_setIdx fs j j _ j0 j0 fi, if_pos rfl]
          unfold Treated
          rw [← ei, fn, hs]
          exact ⟨rfl, rfl⟩
        · exact other j j0 j1 e _ _ rfl (by rw [idx_setIdx fs i j _ i0 j0 fi, if_neg (Ne.symm e)])
    · refine ⟨(cs, fs), by simp only [hf]; rfl, h1, h2, fun j j0 j1 => ?_⟩
      by_cases e : j = i
      · subst e
        refine ⟨fun _ => ?_, fun c => by omega⟩
        cases hv : Rs.idx fs j with
        | none => simp [hv] at hf
        | some er =>
          unfold Treated
          rw [← ef, hv, ei]
          exact ⟨rfl, rfl⟩
      · exact other j j0 j1 e _ _ rfl rfl

/-- A record with only zeros needs no unit at all: it gives the zero shift. -/
theorem nkg.scaled_shift_zero (parts : nkg.ShiftParts ℝ)
    (h : parts.tx = 0 ∧ parts.ty = 0 ∧ parts.tz = 0 ∧ parts.rx = 0 ∧ parts.ry = 0 ∧ parts.rz = 0 ∧ parts.scale = 0 ∧
      parts.dx = 0 ∧ parts.dy = 0 ∧ parts.dz = 0 ∧ parts.drx = 0 ∧ parts.dry = 0 ∧ parts.drz = 0 ∧ parts.ds = 0 ∧
      parts.epoch = 0) :
    nkg.scaled_shift parts = .ok ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, parts.convention⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  have z : ∀ s t, nkg.scale_to (α := ℝ) 0 s t = .ok 0 := by
    intro s t; unfold nkg.scale_to; simp [zero_lit, pure, Except.pure]
  unfold nkg.scaled_shift
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, z, except_bind_ok, except_pure]

end ProjModel.Gen.engine
