import ProjProofs.Core.T2Drive3

/-! # `simd`: when there are lanes, and what the two drivers write -/

namespace ProjModel.U8Simd

open ProjModel ProjModel.T2Drive Gen.simd Gen.simd.drive Gen.outside

variable {α : Type} [Num α]

/-- The way a batch is run has four names. It is `scalar` exactly when the processor has none of the three units, `avx512` exactly when it has that
unit, `avx2` exactly when it has this one and not the bigger one, `neon` exactly when it has this one alone; and there are lanes exactly when it has
one of the three. -/
theorem u8_batch_path :
    (batch_path (α := α) = "scalar" ↔ Rs.World.hasUnit "avx512" = false ∧ Rs.World.hasUnit "avx2" = false ∧ Rs.World.hasUnit "neon" = false) ∧
    (batch_path (α := α) = "avx512" ↔ Rs.World.hasUnit "avx512" = true) ∧
    (batch_path (α := α) = "avx2" ↔ Rs.World.hasUnit "avx512" = false ∧ Rs.World.hasUnit "avx2" = true) ∧
    (batch_path (α := α) = "neon" ↔ Rs.World.hasUnit "avx512" = false ∧ Rs.World.hasUnit "avx2" = false ∧ Rs.World.hasUnit "neon" = true) ∧
    (has_lanes (α := α) = true ↔ Rs.World.hasUnit "avx512" = true ∨ Rs.World.hasUnit "avx2" = true ∨ Rs.World.hasUnit "neon" = true) := by
  unfold has_lanes
  rw [t2_batch_path]
  cases Rs.World.hasUnit "avx512" <;> cases Rs.World.hasUnit "avx2" <;> cases Rs.World.hasUnit "neon" <;> simp

/-- Without lanes `run` is the scalar loop, and with lanes it is the driver of the packets, at the width of the unit found: 8 for `avx512`, else 4. -/
theorem u8_run_lanes (kernel : Lanes α) (a b oa ob : Array α) :
    (has_lanes (α := α) = false → Gen.simd.run kernel a b oa ob = Gen.simd.scalar kernel a b oa ob) ∧
    (has_lanes (α := α) = true → Gen.simd.run kernel a b oa ob =
      run_simd ⟨if batch_path (α := α) = "avx512" then 8 else 4⟩ kernel a b oa ob) := by
  rw [t2_run_way]
  unfold has_lanes
  simp only [t2_batch_path (α := α), (t2_run_simd _ _ _ _ _ _).1]
  cases Rs.World.hasUnit "avx512" <;> cases Rs.World.hasUnit "avx2" <;> cases Rs.World.hasUnit "neon" <;> simp

/-- The driver of two outputs, on inputs of one length and for a kernel whose lanes are its points: every slot of the outputs below that length is the
point of the inputs at this slot, and every slot past it is as before. The width, 4 or 8, does not change the answer. -/
theorem u8_run_simd (k : ℕ) (hk : k ≤ 63) (kernel : Lanes α) (a b oa ob : Array α) (hn : a.size < 2 ^ 64) (hb : b.size = a.size)
    (h : t2_agrees kernel (2 ^ k : ℕ)) :
    run_simd ⟨(2 ^ k : ℕ)⟩ kernel a b oa ob = (t2_put oa 0 a.size fun i => (kernel.point (Rs.idx a i) (Rs.idx b i)).1,
      t2_put ob 0 a.size fun i => (kernel.point (Rs.idx a i) (Rs.idx b i)).2) := by
  rw [(t2_run_simd _ _ _ _ _ _).1, t2_groups_scalar k hk kernel a b oa ob hn hb h, t2_scalar]

/-- The driver of three outputs, on three inputs of one length and for a kernel whose lanes are its points: the three outputs get, in every slot below
that length, the point of the three inputs at this slot, and keep every other slot, whatever the width. -/
theorem u8_run3_simd (k : ℕ) (hk : k ≤ 63) (kernel : Lanes3 α) (ia ib ic oa ob oc : Array α) (hn : ia.size < 2 ^ 64) (hb : ib.size = ia.size)
    (hc : ic.size = ia.size) (h : t2_agrees3 kernel (2 ^ k : ℕ)) :
    run3_simd ⟨(2 ^ k : ℕ)⟩ kernel #[ia, ib, ic] #[oa, ob, oc] =
      #[t2_put oa 0 ia.size fun i => (kernel.point (Rs.idx ia i) (Rs.idx ib i) (Rs.idx ic i)).1,
        t2_put ob 0 ia.size fun i => (kernel.point (Rs.idx ia i) (Rs.idx ib i) (Rs.idx ic i)).2.1,
        t2_put oc 0 ia.size fun i => (kernel.point (Rs.idx ia i) (Rs.idx ib i) (Rs.idx ic i)).2.2] := by
  rw [(t2_run3_simd _ _ _ _).1, t2_groups3_scalar k hk kernel ia ib ic oa ob oc hn hb hc h, t2_scalar3]
  simp [t2_puts, t2_point3, Rs.idx]

end ProjModel.U8Simd
