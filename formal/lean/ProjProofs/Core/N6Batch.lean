import ProjProofs.LemmasC
import ProjProofs.Core.BatchLoops
import ProjModel.Gen.engine.s03

/-! # `engine`: the columns given to Mercator, Lambert and transverse Mercator

Over any `Num`: the arithmetic is the one of the kernel for one point. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace ProjModel.N6Batch

open Gen.engine LotC BatchLoops

variable {α : Type} [Num α]

/-- A column turned into degrees keeps its length; each row that has an angle holds it in degrees. -/
theorem degrees_chunk (r d : Array α) (h : r.size ≤ d.size) :
    (to_degrees_chunk r d).size = d.size ∧ ∀ k : Nat, k < r.size → Rs.idx (to_degrees_chunk r d) k = Rs.toDegrees (Rs.idx r k) := by
  unfold to_degrees_chunk
  simp only [id_run, id_pure, id_bind]
  have hm : Rs.imin (Int.ofNat d.size) (Int.ofNat r.size) = r.size := by
    unfold Rs.imin; simp only [Int.ofNat_eq_natCast]; omega
  rw [hm]
  refine range_inv 0 r.size (Int.natCast_nonneg _) d _ (fun i (s : Array α) => s.size = d.size ∧ ∀ k : Nat, (k : Int) < i → Rs.idx s k = Rs.toDegrees (Rs.idx r k))
    (fun (s : Array α) => s.size = d.size ∧ ∀ k : Nat, k < r.size → Rs.idx s k = Rs.toDegrees (Rs.idx r k)) ⟨rfl, fun k hk => by omega⟩
    (fun s hs => ⟨hs.1, fun k hk => hs.2 k (by omega)⟩) ?_
  rintro i s h0 h1 ⟨a1, a2⟩
  right
  refine ⟨_, rfl, by rw [setIdx_size]; exact a1, fun k hk => ?_⟩
  rw [idx_setIdx _ _ _ _ h0 (Int.natCast_nonneg _) (by omega)]
  by_cases e : i = (k : Int)
  · rw [if_pos e, e]
  · rw [if_neg e]; exact a2 k (by omega)

theorem degrees_slice (r : Array α) (h : r.size ≤ 256) :
    (Rs.slice (to_degrees_chunk r (Array.replicate (Int.toNat (BATCH_CHUNK (α := α))) 0.0)) 0 (Int.ofNat r.size)).size = r.size ∧
      ∀ k : Nat, k < r.size → Rs.idx (Rs.slice (to_degrees_chunk r (Array.replicate (Int.toNat (BATCH_CHUNK (α := α))) 0.0)) 0 (Int.ofNat r.size)) k = Rs.toDegrees (Rs.idx r k) := by
  have hs : (Array.replicate (Int.toNat (BATCH_CHUNK (α := α))) (0.0 : α)).size = 256 := by simp [BATCH_CHUNK]
  obtain ⟨h1, h2⟩ := degrees_chunk r (Array.replicate (Int.toNat (BATCH_CHUNK (α := α))) 0.0) (by omega)
  rw [hs] at h1
  refine ⟨by simp [Rs.slice, h1]; omega, fun k hk => ?_⟩
  rw [← h2 k hk]
  unfold Rs.slice Rs.idx
  simp only [Int.toNat_natCast, Array.getD]
  rw [dif_pos (by simp [h1]; omega), dif_pos (by omega)]
  simp

/-- Mercator, columns in radians of one length, up to 256 rows: the lengths are kept and each row holds the point the
kernel gives for its two angles in degrees. -/
theorem n6_merc_forward (m : MercBatch α) (u v a b : Array α) (hv : v.size = u.size) (ha : a.size = u.size) (hb : b.size = u.size) (h : u.size ≤ 256) :
    RowByRow (fun lon lat => Gen.merc.batch.Forward.point ⟨m.f0⟩ (Rs.toDegrees lon) (Rs.toDegrees lat)) u v (m.forward u v a b) := by
  obtain ⟨s1, e1⟩ := degrees_slice u h
  obtain ⟨s2, e2⟩ := degrees_slice v (by omega)
  rw [hv] at s2 e2
  have hf : m.forward u v a b = m.f0.forward_batch (Rs.slice (to_degrees_chunk u (Array.replicate (Int.toNat (BATCH_CHUNK (α := α))) 0.0)) 0 (Int.ofNat u.size))
      (Rs.slice (to_degrees_chunk v (Array.replicate (Int.toNat (BATCH_CHUNK (α := α))) 0.0)) 0 (Int.ofNat u.size)) a b := rfl
  rw [hf]
  have R := merc_forward _ (Rs.slice (to_degrees_chunk v (Array.replicate (Int.toNat (BATCH_CHUNK (α := α))) 0.0)) 0 (Int.ofNat u.size)) a b
    (ha.trans s1.symm) (hb.trans s1.symm) m.f0
  refine ⟨R.1.trans s1, R.2.1.trans s1, fun j h0 h1 => ?_⟩
  refine (R.2.2 j h0 (by rw [s1]; exact h1)).trans ?_
  have hj : ((j.toNat : Nat) : Int) = j := Int.toNat_of_nonneg h0
  have k1 := e1 j.toNat (by omega)
  have k2 := e2 j.toNat (by omega)
  rw [hj] at k1 k2
  rw [k1, k2]

/-- The same for Lambert. -/
theorem n6_lcc_forward (m : LccBatch α) (u v a b : Array α) (hv : v.size = u.size) (ha : a.size = u.size) (hb : b.size = u.size) (h : u.size ≤ 256) :
    RowByRow (fun lon lat => Gen.lcc.batch.Forward.point ⟨m.f0⟩ (Rs.toDegrees lon) (Rs.toDegrees lat)) u v (m.forward u v a b) := by
  obtain ⟨s1, e1⟩ := degrees_slice u h
  obtain ⟨s2, e2⟩ := degrees_slice v (by omega)
  rw [hv] at s2 e2
  have hf : m.forward u v a b = m.f0.forward_batch (Rs.slice (to_degrees_chunk u (Array.replicate (Int.toNat (BATCH_CHUNK (α := α))) 0.0)) 0 (Int.ofNat u.size))
      (Rs.slice (to_degrees_chunk v (Array.replicate (Int.toNat (BATCH_CHUNK (α := α))) 0.0)) 0 (Int.ofNat u.size)) a b := rfl
  rw [hf]
  have R := lcc_forward _ (Rs.slice (to_degrees_chunk v (Array.replicate (Int.toNat (BATCH_CHUNK (α := α))) 0.0)) 0 (Int.ofNat u.size)) a b
    (ha.trans s1.symm) (hb.trans s1.symm) m.f0
  refine ⟨R.1.trans s1, R.2.1.trans s1, fun j h0 h1 => ?_⟩
  refine (R.2.2 j h0 (by rw [s1]; exact h1)).trans ?_
  have hj : ((j.toNat : Nat) : Int) = j := Int.toNat_of_nonneg h0
  have k1 := e1 j.toNat (by omega)
  have k2 := e2 j.toNat (by omega)
  rw [hj] at k1 k2
  rw [k1, k2]

/-- Columns of lengths turned back into angles, any number of rows of one length: the lengths are kept and each row holds
the point the kernel gives for this row alone. The same for transverse Mercator, both ways. -/
theorem n6_batches (p : MercBatch α) (l : LccBatch α) (t : TmercBatch α) (u v a b : Array α) (ha : a.size = u.size) (hb : b.size = u.size) :
    RowByRow (Gen.merc.batch.Inverse.point ⟨p.f0⟩) u v (p.inverse u v a b) ∧ RowByRow (Gen.lcc.batch.Inverse.point ⟨l.f0⟩) u v (l.inverse u v a b) ∧
      RowByRow (Gen.tmerc.batch.ForwardRad.point ⟨t.f0⟩) u v (t.forward u v a b) ∧ RowByRow (Gen.tmerc.batch.Inverse.point ⟨t.f0⟩) u v (t.inverse u v a b) :=
  ⟨merc_inverse u v a b ha hb p.f0, lcc_inverse u v a b ha hb l.f0, tmerc_forward_rad u v a b ha hb t.f0, tmerc_inverse u v a b ha hb t.f0⟩

end ProjModel.N6Batch
