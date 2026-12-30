import ProjProofs.Core.T2Drive

/-!
# The batch driver of three inputs and three outputs

`t2_puts out lo hi f`: the three outputs with the three numbers of `f i` in each slot `i` of `lo ≤ i < hi`.
-/

namespace ProjModel.T2Drive
open Gen.outside Gen.simd Gen.simd.drive

variable {α : Type} [Num α]

def t2_puts (x y z : Array α) (lo hi : Int) (f : Int → α × α × α) : Array (Array α) :=
  #[t2_put x lo hi fun i => (f i).1, t2_put y lo hi fun i => (f i).2.1, t2_put z lo hi fun i => (f i).2.2]

/-- What one round of a loop of the driver does to the outputs. -/
def t2_write (out : Array (Array α)) (s : Int) (v : α × α × α) : Array (Array α) :=
  let one := Rs.setIdx out 0 (Rs.setIdx (Rs.idx out 0) s v.1)
  let two := Rs.setIdx one 1 (Rs.setIdx (Rs.idx one 1) s v.2.1)
  Rs.setIdx two 2 (Rs.setIdx (Rs.idx two 2) s v.2.2)

omit [Num α] in
theorem t2_puts_nil (x y z : Array α) (lo : Int) (f : Int → α × α × α) : t2_puts x y z lo lo f = #[x, y, z] := by
  simp only [t2_puts, t2_put_nil]

omit [Num α] in
theorem t2_puts_step (x y z : Array α) (s : Int) (f : Int → α × α × α) (h : 0 ≤ s) :
    t2_write (t2_puts x y z 0 s f) s (f s) = t2_puts x y z 0 (s + 1) f := by
  have h1 := t2_put_step x 0 s (fun i => (f i).1) le_rfl h
  have h2 := t2_put_step y 0 s (fun i => (f i).2.1) le_rfl h
  have h3 := t2_put_step z 0 s (fun i => (f i).2.2) le_rfl h
  have e : ∀ (u v w u' v' w' : Array α), Rs.setIdx u s (f s).1 = u' → Rs.setIdx v s (f s).2.1 = v' →
      Rs.setIdx w s (f s).2.2 = w' → t2_write #[u, v, w] s (f s) = #[u', v', w'] := by
    rintro u v w u' v' w' rfl rfl rfl
    simp [t2_write, Rs.setIdx, Rs.idx]
  exact e _ _ _ _ _ _ h1 h2 h3

/-- The point of the kernel on slot `i` of the three inputs. -/
def t2_point3 (kernel : Lanes3 α) (input : Array (Array α)) (i : Int) : α × α × α :=
  kernel.point (Rs.idx (Rs.idx input 0) i) (Rs.idx (Rs.idx input 1) i) (Rs.idx (Rs.idx input 2) i)

/-- What the driver writes in slot `i`: in the head, the lane of its group when the kernel gives one; else the point. -/
def t2_value3 (tok : PacketToken) (kernel : Lanes3 α) (input : Array (Array α)) (i : Int) : α × α × α :=
  if i < ((Rs.idx input 0).size : Int) / tok.width * tok.width then
    match kernel.lanes tok ⟨Rs.slice (Rs.idx input 0) (i / tok.width * tok.width) (i / tok.width * tok.width + tok.width)⟩
        ⟨Rs.slice (Rs.idx input 1) (i / tok.width * tok.width) (i / tok.width * tok.width + tok.width)⟩
        ⟨Rs.slice (Rs.idx input 2) (i / tok.width * tok.width) (i / tok.width * tok.width + tok.width)⟩ with
    | some (x, y, z) => (Rs.idx x.lanes (i % tok.width), Rs.idx y.lanes (i % tok.width), Rs.idx z.lanes (i % tok.width))
    | none => t2_point3 kernel input i
  else t2_point3 kernel input i

/-- `scalar3` writes the kernel's point in each slot of the first input's length, and nothing else. -/
theorem t2_scalar3 (kernel : Lanes3 α) (input : Array (Array α)) (oa ob oc : Array α) :
    Gen.simd.scalar3 kernel input #[oa, ob, oc] =
      t2_puts oa ob oc 0 (Rs.idx input 0).size (t2_point3 kernel input) := by
  have h := t2_run 0 (Int.ofNat (Rs.idx input 0).size) (Int.natCast_nonneg _)
    (fun s => t2_puts oa ob oc 0 s (t2_point3 kernel input))
    (fun slot st => pure (ForInStep.yield (t2_write st slot (t2_point3 kernel input slot))))
    (fun s h0 _ => by rw [t2_puts_step _ _ _ _ _ h0])
  simp only [t2_puts_nil] at h
  exact h

/-- **The driver of three, slot by slot, for any kernel.** -/
theorem t2_groups3 (k : ℕ) (hk : k ≤ 63) (kernel : Lanes3 α) (input : Array (Array α)) (oa ob oc : Array α)
    (hn : (Rs.idx input 0).size < 2 ^ 64) :
    groups3 ⟨(2 ^ k : ℕ)⟩ kernel input #[oa, ob, oc] =
      t2_puts oa ob oc 0 (Rs.idx input 0).size (t2_value3 ⟨(2 ^ k : ℕ)⟩ kernel input) := by
  have hw : (0 : Int) < (2 ^ k : ℕ) := by positivity
  have hh := t2_head (Rs.idx input 0).size k hk hn
  have hd : ((((Rs.idx input 0).size / 2 ^ k * 2 ^ k : ℕ) : Int)).tdiv ((2 ^ k : ℕ) : Int) =
      (((Rs.idx input 0).size / 2 ^ k : ℕ) : Int) := by
    rw [Nat.cast_mul]; exact Int.mul_tdiv_cancel _ hw.ne'
  have hle : (Rs.idx input 0).size / 2 ^ k * 2 ^ k ≤ (Rs.idx input 0).size := Nat.div_mul_le_self _ _
  have hv : ((Rs.idx input 0).size : Int) / ((2 ^ k : ℕ) : Int) * ((2 ^ k : ℕ) : Int) =
      (((Rs.idx input 0).size / 2 ^ k * 2 ^ k : ℕ) : Int) := by
    push_cast; rfl
  generalize hW : ((2 ^ k : ℕ) : Int) = w at *
  generalize hG : (Rs.idx input 0).size / 2 ^ k = g at *
  generalize hH : g * 2 ^ k = head at *
  have hgw : (g : Int) * w = head := by rw [← hW, ← hH]; push_cast; rfl
  let v := t2_value3 ⟨w⟩ kernel input
  let build : Int → Array (Array α) := fun s => t2_puts oa ob oc 0 s v
  have lane_step : ∀ (gr : Int), 0 ≤ gr → ∀ lane, 0 ≤ lane →
      t2_write (build (gr * w + lane)) (gr * w + lane) (v (gr * w + lane)) = build (gr * w + (lane + 1)) := by
    intro gr h0 lane h1
    have h2 : 0 ≤ gr * w := mul_nonneg h0 hw.le
    simp only [build]
    rw [t2_puts_step _ _ _ _ _ (by omega), add_assoc]
  let part : Array α → Int → Array α := fun a gr => Rs.slice a (gr * w) (gr * w + w)
  have value : ∀ gr : Int, 0 ≤ gr → gr < g → ∀ lane, 0 ≤ lane → lane < w → v (gr * w + lane) =
      match kernel.lanes ⟨w⟩ (Packet.load ⟨w⟩ (part (Rs.idx input 0) gr)) (Packet.load ⟨w⟩ (part (Rs.idx input 1) gr))
          (Packet.load ⟨w⟩ (part (Rs.idx input 2) gr)) with
      | some (x, y, z) => (Rs.idx x.to_array lane, Rs.idx y.to_array lane, Rs.idx z.to_array lane)
      | none => kernel.point (Rs.idx (part (Rs.idx input 0) gr) lane) (Rs.idx (part (Rs.idx input 1) gr) lane)
          (Rs.idx (part (Rs.idx input 2) gr) lane) := by
    intro gr h0 h1 lane h2 h3
    have h4 : 0 ≤ gr * w := mul_nonneg h0 hw.le
    have h5 : (gr * w + lane) / w = gr := by
      rw [add_comm, Int.add_mul_ediv_right _ _ hw.ne', Int.ediv_eq_zero_of_lt h2 h3, zero_add]
    have h6 : (gr * w + lane) % w = lane := by
      rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt h2 h3]
    have h7 : gr * w + lane < head := by
      have : (gr + 1) * w ≤ g * w := mul_le_mul_of_nonneg_right (by omega) hw.le
      rw [hgw] at this
      linarith [add_mul gr 1 w, one_mul w]
    simp only [v, t2_value3, part]
    rw [hv, ite_eq_left h7, h5, h6, t2_slice _ _ w lane h4 h2 h3, t2_slice _ _ w lane h4 h2 h3,
      t2_slice _ _ w lane h4 h2 h3]
    rfl
  have outer := t2_run 0 (g : Int) (Int.natCast_nonneg _) (fun s => build (s * w))
    (fun group st => match kernel.lanes ⟨w⟩ (Packet.load ⟨w⟩ (part (Rs.idx input 0) group))
          (Packet.load ⟨w⟩ (part (Rs.idx input 1) group)) (Packet.load ⟨w⟩ (part (Rs.idx input 2) group)) with
      | some (x, y, z) => do
        let st ← forIn (Rs.rangeI 0 w) st fun lane st => pure (ForInStep.yield (t2_write st (group * w + lane)
          (Rs.idx x.to_array lane, Rs.idx y.to_array lane, Rs.idx z.to_array lane)))
        pure (ForInStep.yield st)
      | _ => do
        let st ← forIn (Rs.rangeI 0 w) st fun lane st => pure (ForInStep.yield (t2_write st (group * w + lane)
          (kernel.point (Rs.idx (part (Rs.idx input 0) group) lane) (Rs.idx (part (Rs.idx input 1) group) lane)
            (Rs.idx (part (Rs.idx input 2) group) lane))))
        pure (ForInStep.yield st))
    (by
      intro gr h0 h1
      have hval := value gr h0 h1
      have hstep := lane_step gr h0
      have fin : build ((gr + 1) * w) = build (gr * w + w) := by rw [add_mul, one_mul]
      have ini : build (gr * w) = build (gr * w + 0) := by rw [add_zero]
      rw [fin]
      split at hval
      · rename_i x y z hl
        rw [hl]
        have := t2_run 0 w hw.le (fun s => build (gr * w + s)) (fun lane st => pure (ForInStep.yield
          (t2_write st (gr * w + lane) (Rs.idx x.to_array lane, Rs.idx y.to_array lane, Rs.idx z.to_array lane))))
          (fun s h2 h3 => by rw [← hstep s h2, hval s h2 h3])
        rw [← ini] at this
        dsimp only
        rw [this]
        rfl
      · rename_i hl
        rw [hl]
        have := t2_run 0 w hw.le (fun s => build (gr * w + s)) (fun lane st => pure (ForInStep.yield
          (t2_write st (gr * w + lane) (kernel.point (Rs.idx (part (Rs.idx input 0) gr) lane)
            (Rs.idx (part (Rs.idx input 1) gr) lane) (Rs.idx (part (Rs.idx input 2) gr) lane)))))
          (fun s h2 h3 => by rw [← hstep s h2, hval s h2 h3])
        rw [← ini] at this
        dsimp only
        rw [this]
        rfl)
  have tail := t2_run (head : Int) (Int.ofNat (Rs.idx input 0).size) (by simpa using hle) build
    (fun slot st => pure (ForInStep.yield (t2_write st slot (t2_point3 kernel input slot))))
    (by
      intro s h0 h1
      have hvs : v s = t2_point3 kernel input s := by
        simp only [v, t2_value3]
        rw [hv, ite_eq_right (by omega)]
      rw [← hvs]
      simp only [build]
      rw [t2_puts_step _ _ _ _ _ (by omega)])
  have start : build (0 * w) = #[oa, ob, oc] := by simp only [build, zero_mul, t2_puts_nil]
  rw [start, hgw] at outer
  simp only [groups3]
  rw [show Rs.bitAnd (Int.ofNat (Rs.idx input 0).size) (2 ^ 64 - 1 - (w - 1)) = head from hh, hd]
  erw [outer]
  exact tail

/-- Each lane a group of the kernel gives is the kernel's point on the same lane of the three inputs. -/
def t2_agrees3 (kernel : Lanes3 α) (w : Int) : Prop := ∀ a b c : Array α, (a.size : Int) = w → (b.size : Int) = w →
  (c.size : Int) = w → ∀ x y z, kernel.lanes ⟨w⟩ ⟨a⟩ ⟨b⟩ ⟨c⟩ = some (x, y, z) → ∀ i : Int, 0 ≤ i → i < w →
    (Rs.idx x.lanes i, Rs.idx y.lanes i, Rs.idx z.lanes i) = kernel.point (Rs.idx a i) (Rs.idx b i) (Rs.idx c i)

/-- **By groups or one by one, the same three outputs**, when the kernel's lanes are its points. -/
theorem t2_groups3_scalar (k : ℕ) (hk : k ≤ 63) (kernel : Lanes3 α) (ia ib ic oa ob oc : Array α) (hn : ia.size < 2 ^ 64)
    (hb : ib.size = ia.size) (hc : ic.size = ia.size) (h : t2_agrees3 kernel (2 ^ k : ℕ)) :
    groups3 ⟨(2 ^ k : ℕ)⟩ kernel #[ia, ib, ic] #[oa, ob, oc] = Gen.simd.scalar3 kernel #[ia, ib, ic] #[oa, ob, oc] := by
  have hw : (0 : Int) < (2 ^ k : ℕ) := by positivity
  have i0 : Rs.idx #[ia, ib, ic] 0 = ia := by simp [Rs.idx]
  have i1 : Rs.idx #[ia, ib, ic] 1 = ib := by simp [Rs.idx]
  have i2 : Rs.idx #[ia, ib, ic] 2 = ic := by simp [Rs.idx]
  have key : ∀ i : Int, 0 ≤ i → i < ia.size → t2_value3 ⟨(2 ^ k : ℕ)⟩ kernel #[ia, ib, ic] i =
      t2_point3 kernel #[ia, ib, ic] i := by
    intro i h0 h1
    generalize hW : ((2 ^ k : ℕ) : Int) = w at *
    simp only [t2_value3, t2_point3, i0, i1, i2]
    split
    · rename_i h2
      have e1 := Int.emod_nonneg i hw.ne'
      have e2 := Int.emod_lt_of_pos i hw
      have e3 : i / w * w + i % w = i := by rw [mul_comm]; exact Int.mul_ediv_add_emod i w
      have e4 : 0 ≤ i / w * w := mul_nonneg (Int.ediv_nonneg h0 hw.le) hw.le
      have e5 : i / w * w + w ≤ ia.size := by
        have h3 : i / w < (ia.size : Int) / w := by
          by_contra hc
          have := mul_le_mul_of_nonneg_right (not_lt.mp hc) hw.le
          linarith
        have h4 := mul_le_mul_of_nonneg_right (show i / w + 1 ≤ (ia.size : Int) / w by omega) hw.le
        have h5 := Int.ediv_mul_le (ia.size : Int) hw.ne'
        rw [add_mul, one_mul] at h4
        linarith
      have size : ∀ c : Array α, c.size = ia.size → ((Rs.slice c (i / w * w) (i / w * w + w)).size : Int) = w := by
        intro c hc
        simp only [Rs.slice, Array.size_extract, hc]
        omega
      split
      · rename_i x y z hl
        have := h _ _ _ (size ia rfl) (size ib hb) (size ic hc) x y z hl (i % w) e1 e2
        rw [this, t2_slice ia _ w _ e4 e1 e2, t2_slice ib _ w _ e4 e1 e2, t2_slice ic _ w _ e4 e1 e2, e3]
      · rfl
    · rfl
  rw [t2_groups3 k hk kernel _ oa ob oc (by rw [i0]; exact hn), t2_scalar3, i0]
  simp only [t2_puts]
  rw [t2_put_congr oa _ _ _ _ fun i h0 h1 => congrArg (·.1) (key i h0 h1),
    t2_put_congr ob _ _ _ _ fun i h0 h1 => congrArg (·.2.1) (key i h0 h1),
    t2_put_congr oc _ _ _ _ fun i h0 h1 => congrArg (·.2.2) (key i h0 h1)]

/-- The wrappers of `groups3` give what it gives. -/
theorem t2_run3_simd (tok : PacketToken) (kernel : Lanes3 α) (input output : Array (Array α)) :
    run3_simd tok kernel input output = groups3 tok kernel input output ∧
    Groups3.call (⟨tok, kernel, input, output⟩ : Groups3 α) = groups3 tok kernel input output := ⟨rfl, rfl⟩

/-- The way `run3` takes: eight lanes with AVX-512, else four with AVX2 or NEON, else none. -/
theorem t2_run3_way (kernel : Lanes3 α) (input output : Array (Array α)) :
    Gen.simd.run3 kernel input output =
      if Rs.World.hasUnit "avx512" = true then groups3 ⟨8⟩ kernel input output
      else if Rs.World.hasUnit "avx2" = true ∨ Rs.World.hasUnit "neon" = true then groups3 ⟨4⟩ kernel input output
      else Gen.simd.scalar3 kernel input output := by
  unfold Gen.simd.run3 Gen.simd.v8.Avx512.detect Gen.simd.v4.Avx2.detect Gen.simd.neon.Neon.detect Gen.outside.V4.try_new
    Gen.outside.V3.try_new Gen.outside.Neon.try_new has_unit
  cases Rs.World.hasUnit "avx512" <;> cases Rs.World.hasUnit "avx2" <;> cases Rs.World.hasUnit "neon" <;> rfl

/-- **`run3` does not depend on the processor**: whatever its units, slot `i` of the three outputs is the kernel's point
on slot `i` of the three inputs, when the lanes of the kernel are its points for the widths 4 and 8. -/
theorem t2_run3_points (kernel : Lanes3 α) (ia ib ic oa ob oc : Array α) (hn : ia.size < 2 ^ 64)
    (hb : ib.size = ia.size) (hc : ic.size = ia.size) (h4 : t2_agrees3 kernel 4) (h8 : t2_agrees3 kernel 8) :
    Gen.simd.run3 kernel #[ia, ib, ic] #[oa, ob, oc] =
      t2_puts oa ob oc 0 ia.size fun i => kernel.point (Rs.idx ia i) (Rs.idx ib i) (Rs.idx ic i) := by
  have e4 := t2_groups3_scalar 2 (by norm_num) kernel ia ib ic oa ob oc hn hb hc (by simpa using h4)
  have e8 := t2_groups3_scalar 3 (by norm_num) kernel ia ib ic oa ob oc hn hb hc (by simpa using h8)
  have e := t2_scalar3 kernel #[ia, ib, ic] oa ob oc
  have p : t2_point3 kernel #[ia, ib, ic] = fun i => kernel.point (Rs.idx ia i) (Rs.idx ib i) (Rs.idx ic i) := by
    funext i
    simp only [t2_point3, show Rs.idx #[ia, ib, ic] 0 = ia by simp [Rs.idx],
      show Rs.idx #[ia, ib, ic] 1 = ib by simp [Rs.idx], show Rs.idx #[ia, ib, ic] 2 = ic by simp [Rs.idx]]
  rw [p, show Rs.idx #[ia, ib, ic] 0 = ia by simp [Rs.idx]] at e
  rw [t2_run3_way, ← e]
  split
  · exact e8
  · split
    · exact e4
    · rfl

end ProjModel.T2Drive
