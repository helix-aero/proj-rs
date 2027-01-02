import ProjProofs.Core.Infinite
import ProjProofs.Core.DatumOneByOne
import ProjModel.Gen.engine.classic_batch.s02
import ProjModel.Gen.engine.s03

/-! # The vector path of a classic step, one chunk: the frame arithmetic is that of the single call -/

set_option linter.all false
set_option linter.deprecated false
set_option maxRecDepth 100000

namespace ProjModel.Gen.engine.ParamG5

open LotC

private theorem idx_slice (a : Array ℝ) (n : ℕ) (j : Int) (j0 : 0 ≤ j) (j1 : j < n) (h : n ≤ a.size) :
    Rs.idx (Rs.slice a 0 (Int.ofNat n)) j = Rs.idx a j := by
  have : j.toNat < n := by omega
  simp [Rs.idx, Rs.slice, Array.getD, this, lt_of_lt_of_le this h, h]

private theorem size_slice (a : Array ℝ) (n : ℕ) (h : n ≤ a.size) : (Rs.slice a 0 (Int.ofNat n)).size = n := by
  simp [Rs.slice, h]

private theorem idx_blit (a b : Array ℝ) (j : Int) (j0 : 0 ≤ j) (j1 : j < b.size) :
    Rs.idx (Rs.blit a 0 b) j = Rs.idx b j := by
  have h : j.toNat < b.size := by omega
  unfold Rs.idx Rs.blit
  simp only [Int.toNat_zero, Array.extract_zero, Nat.zero_add, Array.empty_append, Array.getD_eq_getD_getElem?]
  rw [Array.getElem?_append_left h]

/-- What the first loop leaves in place `j`. -/
private def Prepared (f : Frame ℝ) (c : Coord ℝ) (before after : Option TransformError) (l p : ℝ) : Prop :=
  match before with
  | some e => after = some e
  | none =>
    match prepare_forward f c.x c.y with
    | .ok q => after = none ∧ l = q.1 ∧ p = q.2
    | .error e => after = some e

/-- One chunk (at most 256 points) of the vector path gives, point by point, what the single forward of the step
gives, provided (1) the vector kernel computes `fx`, `fy` on every slot and (2) the single forward is the frame
around those same `fx`, `fy` (and fails exactly with the errors of `prepare_forward`) on the points given. -/
theorem forward_chunk_pointwise (step : classic_batch.Vectorized ℝ) (coords : Array (Coord ℝ))
    (failed : Array (Option TransformError)) (hl : coords.size = failed.size) (hn : coords.size ≤ 256)
    (fx fy : ℝ → ℝ → ℝ)
    (hbatch : ∀ lam phi e n : Array ℝ, lam.size = coords.size → phi.size = coords.size →
      e.size = coords.size → n.size = coords.size →
      (step.batch.forward lam phi e n).1.size = coords.size ∧ (step.batch.forward lam phi e n).2.size = coords.size ∧
      ∀ j : Int, 0 ≤ j → j < coords.size →
        Rs.idx (step.batch.forward lam phi e n).1 j = fx (Rs.idx lam j) (Rs.idx phi j) ∧
        Rs.idx (step.batch.forward lam phi e n).2 j = fy (Rs.idx lam j) (Rs.idx phi j))
    (hok : ∀ j : Int, 0 ≤ j → j < coords.size → ∀ l p,
      prepare_forward step.frame (Rs.idx coords j).x (Rs.idx coords j).y = .ok (l, p) →
      step.scalar.forward (Rs.idx coords j) =
        .ok ⟨step.frame.fr_meter * (fx l p + step.frame.x0), step.frame.fr_meter * (fy l p + step.frame.y0),
          step.frame.vfr_meter * ((Rs.idx coords j).z + step.frame.z0), (Rs.idx coords j).t⟩)
    (herr : ∀ j : Int, 0 ≤ j → j < coords.size → ∀ e,
      prepare_forward step.frame (Rs.idx coords j).x (Rs.idx coords j).y = .error e →
      step.scalar.forward (Rs.idx coords j) = .error e) :
    let out := classic_batch.forward_chunk step coords failed
    out.1.size = coords.size ∧ out.2.size = failed.size ∧ ∀ j : Int, 0 ≤ j → j < coords.size →
      Treated step.scalar.forward (Rs.idx coords j) (Rs.idx failed j) (Rs.idx out.1 j) (Rs.idx out.2 j) := by
  have m : Rs.imin (Int.ofNat coords.size) (Int.ofNat failed.size) = coords.size := by
    rw [← hl]; simp [Rs.imin]
  have chunk : (BATCH_CHUNK (α := ℝ) : Int).toNat = 256 := by
    simp [BATCH_CHUNK]
  unfold classic_batch.forward_chunk
  simp only [m, id_run, Prod.mk.eta, bind_pure, num_isNan, Bool.false_eq_true, or_self, if_false, num_isFinite,
    not_true_eq_false, or_false, chunk]
  simp only [id_bind, id_run]
  generalize hS : forIn (m := Id) (Rs.rangeI 0 ↑coords.size)
    (failed, Array.replicate 256 (0.0 : ℝ), Array.replicate 256 (0.0 : ℝ), Array.replicate 256 false) _ = S
  -- the first loop: prepare
  have first : S.1.size = coords.size ∧ S.2.1.size = 256 ∧ S.2.2.1.size = 256 ∧
      S.2.2.2 = Array.replicate 256 false ∧ ∀ j : Int, 0 ≤ j → j < coords.size →
        Prepared step.frame (Rs.idx coords j) (Rs.idx failed j) (Rs.idx S.1 j) (Rs.idx S.2.1 j) (Rs.idx S.2.2.1 j) := by
    rw [← hS]
    refine range_inv 0 coords.size (Int.natCast_nonneg _) _ _
      (fun k (s : Array (Option TransformError) × Array ℝ × Array ℝ × Array Bool) =>
        s.1.size = coords.size ∧ s.2.1.size = 256 ∧ s.2.2.1.size = 256 ∧ s.2.2.2 = Array.replicate 256 false ∧
        ∀ j : Int, 0 ≤ j → j < coords.size →
          (j < k → Prepared step.frame (Rs.idx coords j) (Rs.idx failed j) (Rs.idx s.1 j) (Rs.idx s.2.1 j)
            (Rs.idx s.2.2.1 j)) ∧ (k ≤ j → Rs.idx s.1 j = Rs.idx failed j))
      (fun (s : Array (Option TransformError) × Array ℝ × Array ℝ × Array Bool) =>
        s.1.size = coords.size ∧ s.2.1.size = 256 ∧ s.2.2.1.size = 256 ∧ s.2.2.2 = Array.replicate 256 false ∧
        ∀ j : Int, 0 ≤ j → j < coords.size →
          Prepared step.frame (Rs.idx coords j) (Rs.idx failed j) (Rs.idx s.1 j) (Rs.idx s.2.1 j) (Rs.idx s.2.2.1 j))
      ?_ ?_ ?_
    · exact ⟨hl.symm, by simp, by simp, rfl, fun j h0 _ => ⟨fun h => by omega, fun _ => rfl⟩⟩
    · rintro s ⟨h1, h2, h3, h4, h⟩
      exact ⟨h1, h2, h3, h4, fun j j0 j1 => (h j j0 j1).1 j1⟩
    · rintro i ⟨fs, ls, ps, sc⟩ i0 i1 ⟨h1, h2, h3, h4, h⟩
      dsimp only at h1 h2 h3 h4 h
      have fi : i.toNat < fs.size := by omega
      have li : i.toNat < ls.size := by omega
      have pi' : i.toNat < ps.size := by omega
      have ef := (h i i0 i1).2 le_rfl
      refine Or.inr ?_
      have other : ∀ j : Int, 0 ≤ j → j < coords.size → j ≠ i → ∀ (f : Array (Option TransformError))
          (l p : Array ℝ), Rs.idx f j = Rs.idx fs j → Rs.idx l j = Rs.idx ls j → Rs.idx p j = Rs.idx ps j →
          (j < i + 1 → Prepared step.frame (Rs.idx coords j) (Rs.idx failed j) (Rs.idx f j) (Rs.idx l j)
            (Rs.idx p j)) ∧ (i + 1 ≤ j → Rs.idx f j = Rs.idx failed j) := by
        intro j j0 j1 ne f l p hf hl' hp
        rw [hf, hl', hp]
        exact ⟨fun hj => (h j j0 j1).1 (by omega), fun hj => (h j j0 j1).2 (by omega)⟩
      by_cases hf : (Rs.idx fs i).isSome = true
      · refine ⟨(fs, ls, ps, sc), by simp only [hf, if_true]; rfl, h1, h2, h3, h4, fun j j0 j1 => ?_⟩
        by_cases e : j = i
        · subst e
          refine ⟨fun _ => ?_, fun c => by omega⟩
          cases hv : Rs.idx fs j with
          | none => simp [hv] at hf
          | some er =>
            unfold Prepared
            rw [← ef, hv]
        · exact other j j0 j1 e _ _ _ rfl rfl rfl
      · have fn : Rs.idx failed i = none := by rw [← ef]; simpa using hf
        cases hp : prepare_forward step.frame (Rs.idx coords i).x (Rs.idx coords i).y with
        | ok q =>
          obtain ⟨l, p⟩ := q
          refine ⟨(fs, Rs.setIdx ls i l, Rs.setIdx ps i p, sc), by simp only [hf, hp]; rfl, h1, by simpa using h2,
            by simpa using h3, h4, fun j j0 j1 => ?_⟩
          by_cases e : j = i
          · subst e
            refine ⟨fun _ => ?_, fun c => by omega⟩
            unfold Prepared
            dsimp only
            rw [fn, hp, idx_setIdx ls j j _ j0 j0 li, idx_setIdx ps j j _ j0 j0 pi', if_pos rfl, if_pos rfl]
            exact ⟨by simpa using hf, rfl, rfl⟩
          · exact other j j0 j1 e _ _ _ rfl (by rw [idx_setIdx ls i j _ i0 j0 li, if_neg (Ne.symm e)])
              (by rw [idx_setIdx ps i j _ i0 j0 pi', if_neg (Ne.symm e)])
        | error er =>
          refine ⟨(Rs.setIdx fs i (some er), ls, ps, sc), by simp only [hf, hp]; rfl, by simpa using h1, h2, h3,
            h4, fun j j0 j1 => ?_⟩
          by_cases e : j = i
          · subst e
            refine ⟨fun _ => ?_, fun c => by omega⟩
            unfold Prepared
            dsimp only
            rw [fn, hp, idx_setIdx fs j j _ j0 j0 fi, if_pos rfl]
          · exact other j j0 j1 e _ _ _ (by rw [idx_setIdx fs i j _ i0 j0 fi, if_neg (Ne.symm e)]) rfl rfl
  obtain ⟨s1, s2, s3, s4, prep⟩ := first
  have m2 : Rs.imin (Int.ofNat coords.size) (Int.ofNat S.1.size) = coords.size := by
    rw [s1]; simp [Rs.imin]
  rw [m2, s4]
  have ls : coords.size ≤ S.2.1.size := by omega
  have ps : coords.size ≤ S.2.2.1.size := by omega
  set B := step.batch.1 (Rs.slice S.2.1 0 (Int.ofNat coords.size)) (Rs.slice S.2.2.1 0 (Int.ofNat coords.size))
    (Rs.slice (Array.replicate 256 (0.0 : ℝ)) 0 (Int.ofNat coords.size))
    (Rs.slice (Array.replicate 256 (0.0 : ℝ)) 0 (Int.ofNat coords.size)) with hB
  have hb := hbatch (Rs.slice S.2.1 0 (Int.ofNat coords.size)) (Rs.slice S.2.2.1 0 (Int.ofNat coords.size))
    (Rs.slice (Array.replicate 256 (0.0 : ℝ)) 0 (Int.ofNat coords.size))
    (Rs.slice (Array.replicate 256 (0.0 : ℝ)) 0 (Int.ofNat coords.size))
    (size_slice _ _ ls) (size_slice _ _ ps)
    (size_slice _ _ (by simp; omega)) (size_slice _ _ (by simp; omega))
  obtain ⟨b1, b2, bv⟩ := hb
  change B.1.size = coords.size at b1
  change B.2.size = coords.size at b2
  have val : ∀ j : Int, 0 ≤ j → j < coords.size →
      Rs.idx (Rs.blit (Array.replicate 256 (0.0 : ℝ)) 0 B.1) j = fx (Rs.idx S.2.1 j) (Rs.idx S.2.2.1 j) ∧
      Rs.idx (Rs.blit (Array.replicate 256 (0.0 : ℝ)) 0 B.2) j = fy (Rs.idx S.2.1 j) (Rs.idx S.2.2.1 j) := by
    intro j j0 j1
    obtain ⟨v1, v2⟩ := bv j j0 j1
    rw [idx_blit _ _ j j0 (by omega), idx_blit _ _ j j0 (by omega)]
    rw [idx_slice _ _ j j0 j1 ls, idx_slice _ _ j j0 j1 ps] at v1 v2
    exact ⟨v1, v2⟩
  refine range_inv 0 coords.size (Int.natCast_nonneg _) _ _
    (fun k (s : Array (Coord ℝ) × Array (Option TransformError)) => s.1.size = coords.size ∧ s.2.size = failed.size ∧
      ∀ j : Int, 0 ≤ j → j < coords.size →
        (j < k → Treated step.scalar.forward (Rs.idx coords j) (Rs.idx failed j) (Rs.idx s.1 j) (Rs.idx s.2 j)) ∧
        (k ≤ j → Rs.idx s.1 j = Rs.idx coords j ∧ Rs.idx s.2 j = Rs.idx S.1 j))
    (fun (s : Array (Coord ℝ) × Array (Option TransformError)) => s.1.size = coords.size ∧ s.2.size = failed.size ∧
      ∀ j : Int, 0 ≤ j → j < coords.size →
        Treated step.scalar.forward (Rs.idx coords j) (Rs.idx failed j) (Rs.idx s.1 j) (Rs.idx s.2 j))
    ?_ ?_ ?_
  · exact ⟨rfl, s1.trans hl, fun j h0 _ => ⟨fun h => by omega, fun _ => ⟨rfl, rfl⟩⟩⟩
  · rintro s ⟨h1, h2, h⟩
    exact ⟨h1, h2, fun j j0 j1 => (h j j0 j1).1 j1⟩
  · rintro i ⟨cs, fs⟩ i0 i1 ⟨h1, h2, h⟩
    dsimp only at h1 h2 h
    have ci : i.toNat < cs.size := by omega
    have fi : i.toNat < fs.size := by omega
    obtain ⟨ei, ef⟩ := (h i i0 i1).2 le_rfl
    have pr := prep i i0 i1
    unfold Prepared at pr
    have nsc : Rs.idx (Array.replicate 256 false) i = false := by
      have : i.toNat < 256 := by omega
      simp [Rs.idx, Array.getD, this]
    refine Or.inr ?_
    have other : ∀ j : Int, 0 ≤ j → j < coords.size → j ≠ i → ∀ c f, Rs.idx c j = Rs.idx cs j →
        Rs.idx f j = Rs.idx fs j →
        (j < i + 1 → Treated step.scalar.forward (Rs.idx coords j) (Rs.idx failed j) (Rs.idx c j) (Rs.idx f j)) ∧
        (i + 1 ≤ j → Rs.idx c j = Rs.idx coords j ∧ Rs.idx f j = Rs.idx S.1 j) := by
      intro j j0 j1 ne c f hc hf
      rw [hc, hf]
      exact ⟨fun hj => (h j j0 j1).1 (by omega), fun hj => (h j j0 j1).2 (by omega)⟩
    by_cases hf : (Rs.idx fs i).isSome = true
    · refine ⟨(cs, fs), by simp only [hf, if_true]; rfl, h1, h2, fun j j0 j1 => ?_⟩
      by_cases e : j = i
      · subst e
        refine ⟨fun _ => ?_, fun c => by omega⟩
        unfold Treated
        cases hv : Rs.idx failed j with
        | some er =>
          rw [hv] at pr
          exact ⟨ei, by rw [ef]; exact pr⟩
        | none =>
          rw [hv] at pr
          dsimp only at pr
          cases hp : prepare_forward step.frame (Rs.idx coords j).x (Rs.idx coords j).y with
          | ok q =>
            rw [hp] at pr
            rw [ef, pr.1] at hf
            simp at hf
          | error er =>
            rw [hp] at pr
            rw [herr j j0 j1 er hp]
            exact ⟨ei, by rw [ef]; exact pr⟩
      · exact other j j0 j1 e _ _ rfl rfl
    · have sn : Rs.idx S.1 i = none := by rw [← ef]; simpa using hf
      cases hv : Rs.idx failed i with
      | some er =>
        rw [hv] at pr
        dsimp only at pr
        rw [pr] at sn
        simp at sn
      | none =>
        rw [hv] at pr
        dsimp only at pr
        cases hp : prepare_forward step.frame (Rs.idx coords i).x (Rs.idx coords i).y with
        | error er =>
          rw [hp] at pr
          dsimp only at pr
          rw [pr] at sn
          simp at sn
        | ok q =>
          obtain ⟨l, p⟩ := q
          rw [hp] at pr
          dsimp only at pr
          obtain ⟨-, el, ep⟩ := pr
          obtain ⟨vx, vy⟩ := val i i0 i1
          rw [el, ep] at vx vy
          refine ⟨(Rs.setIdx cs i ⟨step.frame.fr_meter * (fx l p + step.frame.x0),
              step.frame.fr_meter * (fy l p + step.frame.y0),
              step.frame.vfr_meter * ((Rs.idx cs i).z + step.frame.z0), (Rs.idx cs i).t⟩, fs),
            by simp only [hf, nsc, Bool.false_eq_true, if_false]; rw [← vx, ← vy]; rfl, by simpa using h1, h2,
            fun j j0 j1 => ?_⟩
          by_cases e : j = i
          · subst e
            refine ⟨fun _ => ?_, fun c => by omega⟩
            rw [idx_setIdx cs j j _ j0 j0 ci, if_pos rfl]
            unfold Treated
            rw [hv, hok j j0 j1 l p hp, ei]
            exact ⟨rfl, by simpa using hf⟩
          · exact other j j0 j1 e _ _ (by rw [idx_setIdx cs i j _ i0 j0 ci, if_neg (Ne.symm e)]) rfl

/-- For a classic step: if the vector kernel gives `a gx`, `a gy` and the scalar kernel gives `(gx, gy)` on every
prepared point, then a chunk of the vector path is `Classic::forward` point by point. -/
theorem classic_chunk (self : Classic ℝ) (b : ProjectedBatch ℝ) (coords : Array (Coord ℝ))
    (failed : Array (Option TransformError)) (hl : coords.size = failed.size) (hn : coords.size ≤ 256)
    (gx gy : ℝ → ℝ → ℝ)
    (hbatch : ∀ lam phi e n : Array ℝ, lam.size = coords.size → phi.size = coords.size →
      e.size = coords.size → n.size = coords.size →
      (b.forward lam phi e n).1.size = coords.size ∧ (b.forward lam phi e n).2.size = coords.size ∧
      ∀ j : Int, 0 ≤ j → j < coords.size →
        Rs.idx (b.forward lam phi e n).1 j = self.frame.earth.a * gx (Rs.idx lam j) (Rs.idx phi j) ∧
        Rs.idx (b.forward lam phi e n).2 j = self.frame.earth.a * gy (Rs.idx lam j) (Rs.idx phi j))
    (hk : ∀ j : Int, 0 ≤ j → j < coords.size → ∀ l p,
      prepare_forward self.frame (Rs.idx coords j).x (Rs.idx coords j).y = .ok (l, p) →
      self.kernel.forward l p = .ok (gx l p, gy l p)) :
    let out := classic_batch.forward_chunk ⟨self.frame, Classic.toStep self, b⟩ coords failed
    out.1.size = coords.size ∧ out.2.size = failed.size ∧ ∀ j : Int, 0 ≤ j → j < coords.size →
      Treated (Classic.forward self) (Rs.idx coords j) (Rs.idx failed j) (Rs.idx out.1 j) (Rs.idx out.2 j) := by
  refine forward_chunk_pointwise ⟨self.frame, Classic.toStep self, b⟩ coords failed hl hn
    (fun l p => self.frame.earth.a * gx l p) (fun l p => self.frame.earth.a * gy l p) hbatch ?_ ?_
  · intro j j0 j1 l p hp
    show Classic.forward self _ = _
    dsimp only at hp
    unfold Classic.forward
    simp only [num_isNan, num_refuse_infinite, Bool.false_eq_true, or_self, if_false, bind, Except.bind, pure, Except.pure, hp,
      hk j j0 j1 l p hp, ellipsoid.Ellipsoid.a', num_mul, num_add]
  · intro j j0 j1 e hp
    show Classic.forward self _ = _
    dsimp only at hp
    unfold Classic.forward
    simp only [num_isNan, num_refuse_infinite, Bool.false_eq_true, or_self, if_false, bind, Except.bind, pure, Except.pure, hp]

end ProjModel.Gen.engine.ParamG5
