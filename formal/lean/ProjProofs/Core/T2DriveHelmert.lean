import ProjProofs.Core.T2Drive3
import ProjProofs.Reals
import ProjModel.Gen.engine.datum_ops.helmert_batch.s01

/-!
# A kernel whose lanes are its points

The seven parameters of Helmert, over the reals: the hypothesis of the driver's theorems holds of it at each width.
-/

namespace ProjModel.T2Drive
open Gen.outside Gen.simd Gen.engine.datum_ops

theorem t2_read {ι : Type} (l : Array ι) (f : ι → ℝ) (i : ℕ) (h : i < l.size) : Rs.idx (l.map f) (i : Int) = f l[i] := by
  simp [Rs.idx, h]

theorem t2_triple (a b c : Array ℝ) (hb : b.size = a.size) (hc : c.size = a.size) :
    ∃ l : Array (ℝ × ℝ × ℝ), l.size = a.size ∧ a = l.map (·.1) ∧ b = l.map (·.2.1) ∧ c = l.map (·.2.2) := by
  refine ⟨a.zip (b.zip c), by simp [hb, hc], ?_, ?_, ?_⟩ <;> apply Array.ext <;> simp [hb, hc]

theorem t2_with3 {ι : Type} (l : Array ι) (f g : ι → ℝ) (F : ℝ → ℝ → ℝ) :
    Packet.with' (⟨l.map f⟩ : Packet ℝ) ⟨l.map g⟩ F = ⟨l.map fun x => F (f x) (g x)⟩ := by
  simp only [Packet.with']
  congr 1
  apply Array.ext <;> simp

theorem t2_fma3 {ι : Type} (l : Array ι) (f g h : ι → ℝ) :
    Packet.mul_add (⟨l.map f⟩ : Packet ℝ) ⟨l.map g⟩ ⟨l.map h⟩ = ⟨l.map fun x => f x * g x + h x⟩ := by
  simp only [Packet.mul_add]
  congr 1
  apply Array.ext <;> simp

theorem t2_splat3 {ι : Type} (l : Array ι) (w : Int) (h : (l.size : Int) = w) (v : ℝ) :
    (Packet.splat ⟨w⟩ v : Packet ℝ) = ⟨l.map fun _ => v⟩ := by
  simp only [Packet.splat]
  congr 1
  apply Array.ext
  · simp; omega
  · intro i h1 h2; simp

theorem t2_helmert_forward (fixed : helmert_batch.Fixed ℝ) (w : Int) :
    t2_agrees3 (⟨helmert_batch.Forward.point ⟨fixed⟩, helmert_batch.Forward.lanes ⟨fixed⟩⟩ : Lanes3 ℝ) w := by
  intro a b c ha hb hc x y z hl i h0 h1
  obtain ⟨l, hs, rfl, rfl, rfl⟩ := t2_triple a b c (by omega) (by omega)
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have hw : (l.size : Int) = w := by omega
  have hn : n < l.size := by omega
  simp only [helmert_batch.Forward.lanes, t2_splat3 l w hw, Packet.sub, Packet.mul, t2_with3, t2_fma3,
    Option.some.injEq, Prod.mk.injEq] at hl
  obtain ⟨rfl, rfl, rfl⟩ := hl
  simp only [t2_read _ _ n hn, helmert_batch.Forward.point, helmert_batch.Fixed.forward]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring

theorem t2_helmert_inverse (fixed : helmert_batch.Fixed ℝ) (w : Int) :
    t2_agrees3 (⟨helmert_batch.Inverse.point ⟨fixed⟩, helmert_batch.Inverse.lanes ⟨fixed⟩⟩ : Lanes3 ℝ) w := by
  intro a b c ha hb hc x y z hl i h0 h1
  obtain ⟨l, hs, rfl, rfl, rfl⟩ := t2_triple a b c (by omega) (by omega)
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have hw : (l.size : Int) = w := by omega
  have hn : n < l.size := by omega
  simp only [helmert_batch.Inverse.lanes, t2_splat3 l w hw, Packet.sub, Packet.mul, Packet.add, Packet.div, t2_with3, t2_fma3,
    Option.some.injEq, Prod.mk.injEq] at hl
  obtain ⟨rfl, rfl, rfl⟩ := hl
  simp only [t2_read _ _ n hn, helmert_batch.Inverse.point, helmert_batch.Fixed.inverse]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring

/-- **`run3` on the Helmert kernels**, whatever the processor: slot `i` of the outputs is the scalar transformation of
slot `i` of the inputs, over the reals. -/
theorem t2_run3_helmert (fixed : helmert_batch.Fixed ℝ) (ia ib ic oa ob oc : Array ℝ) (hn : ia.size < 2 ^ 64)
    (hb : ib.size = ia.size) (hc : ic.size = ia.size) :
    Gen.simd.run3 (⟨helmert_batch.Forward.point ⟨fixed⟩, helmert_batch.Forward.lanes ⟨fixed⟩⟩ : Lanes3 ℝ) #[ia, ib, ic]
        #[oa, ob, oc] =
      t2_puts oa ob oc 0 ia.size (fun i => fixed.forward (Rs.idx ia i) (Rs.idx ib i) (Rs.idx ic i)) ∧
    Gen.simd.run3 (⟨helmert_batch.Inverse.point ⟨fixed⟩, helmert_batch.Inverse.lanes ⟨fixed⟩⟩ : Lanes3 ℝ) #[ia, ib, ic]
        #[oa, ob, oc] =
      t2_puts oa ob oc 0 ia.size (fun i => fixed.inverse (Rs.idx ia i) (Rs.idx ib i) (Rs.idx ic i)) :=
  ⟨t2_run3_points _ ia ib ic oa ob oc hn hb hc (t2_helmert_forward fixed 4) (t2_helmert_forward fixed 8),
    t2_run3_points _ ia ib ic oa ob oc hn hb hc (t2_helmert_inverse fixed 4) (t2_helmert_inverse fixed 8)⟩

end ProjModel.T2Drive
