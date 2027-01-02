import ProjProofs.LemmasC
import ProjModel.Gen.simd.drive.s02
import ProjModel.Gen.simd.s02
import ProjModel.Gen.simd.s03

/-!
# The batch driver

`t2_put o lo hi f`: the array `o` with `f i` in each slot `i` of `lo ≤ i < hi`. A width is a power of two and a slice
has fewer than `2 ^ 64` values, as in the program.
-/

namespace ProjModel.T2Drive
open Gen.outside Gen.simd Gen.simd.drive

variable {α : Type}

def t2_put (o : Array α) (lo hi : Int) (f : Int → α) : Array α :=
  o.mapIdx fun i x => if lo ≤ (i : Int) ∧ (i : Int) < hi then f i else x

theorem t2_put_nil (o : Array α) (lo : Int) (f : Int → α) : t2_put o lo lo f = o := by
  apply Array.ext
  · simp [t2_put]
  · intro i h1 h2
    simp only [t2_put, Array.getElem_mapIdx]
    rw [ite_eq_right (by omega)]

theorem t2_put_step (o : Array α) (lo s : Int) (f : Int → α) (h0 : 0 ≤ lo) (h1 : lo ≤ s) :
    Rs.setIdx (t2_put o lo s f) s (f s) = t2_put o lo (s + 1) f := by
  unfold t2_put Rs.setIdx
  apply Array.ext
  · simp
  · intro i h2 h3
    rw [Array.getElem_setIfInBounds (by simpa using h2)]
    simp only [Array.getElem_mapIdx]
    by_cases h : s.toNat = i
    · have e : (i : Int) = s := by omega
      rw [ite_eq_left h, ite_eq_left (by omega), e]
    · rw [ite_eq_right h]
      by_cases h4 : lo ≤ (i : Int) ∧ (i : Int) < s
      · rw [ite_eq_left h4, ite_eq_left (by omega)]
      · rw [ite_eq_right h4, ite_eq_right (by omega)]

theorem t2_put_join (o : Array α) (a b c : Int) (f : Int → α) (h1 : a ≤ b) (h2 : b ≤ c) :
    t2_put (t2_put o a b f) b c f = t2_put o a c f := by
  apply Array.ext
  · simp [t2_put]
  · intro i h3 h4
    simp only [t2_put, Array.getElem_mapIdx]
    split <;> (try split) <;> (try split) <;> first | rfl | (exfalso; omega)

theorem t2_put_congr (o : Array α) (lo hi : Int) (f g : Int → α) (h : ∀ i, lo ≤ i → i < hi → f i = g i) :
    t2_put o lo hi f = t2_put o lo hi g := by
  apply Array.ext
  · simp [t2_put]
  · intro i h3 h4
    simp only [t2_put, Array.getElem_mapIdx]
    split
    · exact h _ (by omega) (by omega)
    · rfl

theorem t2_run {σ : Type} (lo hi : Int) (h : lo ≤ hi) (build : Int → σ) (body : Int → σ → Id (ForInStep σ))
    (step : ∀ s, lo ≤ s → s < hi → body s (build s) = pure (ForInStep.yield (build (s + 1)))) :
    (forIn (Rs.rangeI lo hi) (build lo) body : Id σ) = pure (build hi) :=
  LotC.range_inv lo hi h (build lo) body (fun k s => s = build k) (fun s => s = build hi) rfl (fun _ h => h)
    (fun i s h0 h1 h2 => Or.inr ⟨build (i + 1), by rw [h2]; exact step i h0 h1, rfl⟩)

theorem t2_slice [Inhabited α] (a : Array α) (at' w lane : Int) (h0 : 0 ≤ at') (h1 : 0 ≤ lane) (h2 : lane < w) :
    Rs.idx (Rs.slice a at' (at' + w)) lane = Rs.idx a (at' + lane) := by
  simp only [Rs.idx, Rs.slice, Array.getD_eq_getD_getElem?, Array.getElem?_extract]
  by_cases h : at'.toNat + lane.toNat < a.size
  · rw [ite_eq_left (by omega), show (at' + lane).toNat = at'.toNat + lane.toNat by omega]
  · rw [ite_eq_right (by omega), Array.getElem?_eq_none (by omega)]

theorem t2_head (n k : ℕ) (hk : k ≤ 63) (hn : n < 2 ^ 64) :
    Rs.bitAnd (n : Int) (2 ^ 64 - 1 - ((2 ^ k : ℕ) - 1 : Int)) = ((n / 2 ^ k * 2 ^ k : ℕ) : Int) := by
  have hp : 2 ^ k ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) hk
  have e : ((2 : Int) ^ 64 - 1 - ((2 ^ k : ℕ) - 1 : Int)).toNat = 2 ^ k * (2 ^ (64 - k) - 1) := by
    have h1 : 2 ^ k * (2 ^ (64 - k) - 1) = 2 ^ 64 - 2 ^ k := by
      rw [Nat.mul_sub, ← pow_add, show k + (64 - k) = 64 by omega, mul_one]
    rw [h1]
    omega
  simp only [Rs.bitAnd, e, Int.toNat_natCast, Int.ofNat_eq_natCast]
  congr 1
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one, mul_comm, Nat.testBit_two_pow_mul,
    Nat.testBit_div_two_pow]
  by_cases h : k ≤ i
  · rw [show i - k + k = i by omega]
    by_cases h2 : i < 64
    · simp [h]; omega
    · have : n.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp [this]
  · simp [h]

/-! ## Two inputs, two outputs -/

variable [Num α]

/-- What the driver writes in slot `i`: in the head, the lane of its group when the kernel gives one; else the point. -/
def t2_value (tok : PacketToken) (kernel : Lanes α) (a b : Array α) (i : Int) : α × α :=
  if i < (a.size : Int) / tok.width * tok.width then
    match kernel.lanes tok ⟨Rs.slice a (i / tok.width * tok.width) (i / tok.width * tok.width + tok.width)⟩
        ⟨Rs.slice b (i / tok.width * tok.width) (i / tok.width * tok.width + tok.width)⟩ with
    | some (x, y) => (Rs.idx x.lanes (i % tok.width), Rs.idx y.lanes (i % tok.width))
    | none => kernel.point (Rs.idx a i) (Rs.idx b i)
  else kernel.point (Rs.idx a i) (Rs.idx b i)

/-- `scalar` writes the kernel's point in each slot of the first input's length, and nothing else. -/
theorem t2_scalar (kernel : Lanes α) (a b oa ob : Array α) :
    Gen.simd.scalar kernel a b oa ob = (t2_put oa 0 a.size fun i => (kernel.point (Rs.idx a i) (Rs.idx b i)).1,
      t2_put ob 0 a.size fun i => (kernel.point (Rs.idx a i) (Rs.idx b i)).2) := by
  have h := t2_run 0 (Int.ofNat a.size) (Int.natCast_nonneg _)
    (fun s => (t2_put oa 0 s fun i => (kernel.point (Rs.idx a i) (Rs.idx b i)).1,
      t2_put ob 0 s fun i => (kernel.point (Rs.idx a i) (Rs.idx b i)).2))
    (fun slot st => pure (ForInStep.yield
      (Rs.setIdx st.1 slot (kernel.point (Rs.idx a slot) (Rs.idx b slot)).1,
        Rs.setIdx st.2 slot (kernel.point (Rs.idx a slot) (Rs.idx b slot)).2)))
    (fun s h0 _ => by
      dsimp only
      rw [t2_put_step oa 0 s (fun i => (kernel.point (Rs.idx a i) (Rs.idx b i)).1) le_rfl h0,
        t2_put_step ob 0 s (fun i => (kernel.point (Rs.idx a i) (Rs.idx b i)).2) le_rfl h0])
  simp only [t2_put_nil] at h
  simp only [Gen.simd.scalar]
  rw [h]
  rfl

/-- **The driver, slot by slot, for any kernel.** -/
theorem t2_groups (k : ℕ) (hk : k ≤ 63) (kernel : Lanes α) (a b oa ob : Array α) (hn : a.size < 2 ^ 64) :
    groups ⟨(2 ^ k : ℕ)⟩ kernel a b oa ob = (t2_put oa 0 a.size fun i => (t2_value ⟨(2 ^ k : ℕ)⟩ kernel a b i).1,
      t2_put ob 0 a.size fun i => (t2_value ⟨(2 ^ k : ℕ)⟩ kernel a b i).2) := by
  have hw : (0 : Int) < (2 ^ k : ℕ) := by positivity
  have hh := t2_head a.size k hk hn
  have hd : (((a.size / 2 ^ k * 2 ^ k : ℕ) : Int)).tdiv ((2 ^ k : ℕ) : Int) = ((a.size / 2 ^ k : ℕ) : Int) := by
    rw [Nat.cast_mul]; exact Int.mul_tdiv_cancel _ hw.ne'
  have hle : a.size / 2 ^ k * 2 ^ k ≤ a.size := Nat.div_mul_le_self _ _
  have hv : (a.size : Int) / ((2 ^ k : ℕ) : Int) * ((2 ^ k : ℕ) : Int) = ((a.size / 2 ^ k * 2 ^ k : ℕ) : Int) := by
    push_cast; rfl
  generalize hW : ((2 ^ k : ℕ) : Int) = w at *
  generalize hG : a.size / 2 ^ k = g at *
  generalize hH : g * 2 ^ k = head at *
  have hgw : (g : Int) * w = head := by rw [← hW, ← hH]; push_cast; rfl
  let v := t2_value ⟨w⟩ kernel a b
  let build : Int → Array α × Array α := fun s => (t2_put oa 0 s fun i => (v i).1, t2_put ob 0 s fun i => (v i).2)
  have lane_step : ∀ (gr : Int), 0 ≤ gr → ∀ lane, 0 ≤ lane →
      (Rs.setIdx (build (gr * w + lane)).1 (gr * w + lane) (v (gr * w + lane)).1,
        Rs.setIdx (build (gr * w + lane)).2 (gr * w + lane) (v (gr * w + lane)).2) = build (gr * w + (lane + 1)) := by
    intro gr h0 lane h1
    have h2 : 0 ≤ gr * w := mul_nonneg h0 hw.le
    have h3 := t2_put_step oa 0 (gr * w + lane) (fun i => (v i).1) le_rfl (by omega)
    have h4 := t2_put_step ob 0 (gr * w + lane) (fun i => (v i).2) le_rfl (by omega)
    simp only [build]
    rw [h3, h4, add_assoc]
  have value : ∀ gr : Int, 0 ≤ gr → gr < g → ∀ lane, 0 ≤ lane → lane < w → v (gr * w + lane) =
      match kernel.lanes ⟨w⟩ (Packet.load ⟨w⟩ (Rs.slice a (gr * w) (gr * w + w)))
          (Packet.load ⟨w⟩ (Rs.slice b (gr * w) (gr * w + w))) with
      | some (x, y) => (Rs.idx x.to_array lane, Rs.idx y.to_array lane)
      | none => kernel.point (Rs.idx (Rs.slice a (gr * w) (gr * w + w)) lane)
          (Rs.idx (Rs.slice b (gr * w) (gr * w + w)) lane) := by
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
    simp only [v, t2_value]
    rw [hv, ite_eq_left h7, h5, h6, t2_slice a _ w lane h4 h2 h3, t2_slice b _ w lane h4 h2 h3]
    rfl
  have outer := t2_run 0 (g : Int) (Int.natCast_nonneg _) (fun s => build (s * w))
    (fun group st => match
        kernel.lanes ⟨w⟩ (Packet.load ⟨w⟩ (Rs.slice a (group * w) (group * w + w)))
          (Packet.load ⟨w⟩ (Rs.slice b (group * w) (group * w + w))) with
      | some (x, y) => do
        let st ← forIn (Rs.rangeI 0 w) (st.1, st.2) fun lane st => pure (ForInStep.yield
          (Rs.setIdx st.1 (group * w + lane) (Rs.idx x.to_array lane),
            Rs.setIdx st.2 (group * w + lane) (Rs.idx y.to_array lane)))
        pure (ForInStep.yield (st.1, st.2))
      | _ => do
        let st ← forIn (Rs.rangeI 0 w) (st.1, st.2) fun lane st => pure (ForInStep.yield
          (Rs.setIdx st.1 (group * w + lane) (kernel.point (Rs.idx (Rs.slice a (group * w) (group * w + w)) lane)
              (Rs.idx (Rs.slice b (group * w) (group * w + w)) lane)).1,
            Rs.setIdx st.2 (group * w + lane) (kernel.point (Rs.idx (Rs.slice a (group * w) (group * w + w)) lane)
              (Rs.idx (Rs.slice b (group * w) (group * w + w)) lane)).2))
        pure (ForInStep.yield (st.1, st.2)))
    (by
      intro gr h0 h1
      have hval := value gr h0 h1
      have hstep := lane_step gr h0
      have fin : build ((gr + 1) * w) = build (gr * w + w) := by rw [add_mul, one_mul]
      have ini : build (gr * w) = build (gr * w + 0) := by rw [add_zero]
      rw [fin]
      split at hval
      · rename_i x y hl
        rw [hl]
        have := t2_run 0 w hw.le (fun s => build (gr * w + s)) (fun lane st => pure (ForInStep.yield
          (Rs.setIdx st.1 (gr * w + lane) (Rs.idx x.to_array lane),
            Rs.setIdx st.2 (gr * w + lane) (Rs.idx y.to_array lane))))
          (fun s h2 h3 => by rw [← hstep s h2, hval s h2 h3])
        rw [← ini] at this
        dsimp only
        rw [Prod.mk.eta, this]
        rfl
      · rename_i hl
        rw [hl]
        have := t2_run 0 w hw.le (fun s => build (gr * w + s)) (fun lane st => pure (ForInStep.yield
          (Rs.setIdx st.1 (gr * w + lane) (kernel.point (Rs.idx (Rs.slice a (gr * w) (gr * w + w)) lane)
              (Rs.idx (Rs.slice b (gr * w) (gr * w + w)) lane)).1,
            Rs.setIdx st.2 (gr * w + lane) (kernel.point (Rs.idx (Rs.slice a (gr * w) (gr * w + w)) lane)
              (Rs.idx (Rs.slice b (gr * w) (gr * w + w)) lane)).2)))
          (fun s h2 h3 => by rw [← hstep s h2, hval s h2 h3])
        rw [← ini] at this
        dsimp only
        rw [Prod.mk.eta, this]
        rfl)
  have tail := t2_run (head : Int) (Int.ofNat a.size) (by simpa using hle) build
    (fun slot st => pure (ForInStep.yield
      (Rs.setIdx st.1 slot (kernel.point (Rs.idx a slot) (Rs.idx b slot)).1,
        Rs.setIdx st.2 slot (kernel.point (Rs.idx a slot) (Rs.idx b slot)).2)))
    (by
      intro s h0 h1
      have hvs : v s = kernel.point (Rs.idx a s) (Rs.idx b s) := by
        simp only [v, t2_value]
        rw [hv, ite_eq_right (by omega)]
      have h3 := t2_put_step oa 0 s (fun i => (v i).1) le_rfl (by omega)
      have h4 := t2_put_step ob 0 s (fun i => (v i).2) le_rfl (by omega)
      rw [← hvs]
      simp only [build]
      rw [h3, h4])
  have start : build (0 * w) = (oa, ob) := by simp only [build, zero_mul, t2_put_nil]
  rw [start, hgw] at outer
  simp only [groups]
  rw [show Rs.bitAnd (Int.ofNat a.size) (2 ^ 64 - 1 - (w - 1)) = head from hh, hd]
  erw [outer]
  exact tail

/-- Each lane a group of the kernel gives is the kernel's point on the same lane of the two inputs. -/
def t2_agrees (kernel : Lanes α) (w : Int) : Prop := ∀ a b : Array α, (a.size : Int) = w → (b.size : Int) = w →
  ∀ x y, kernel.lanes ⟨w⟩ ⟨a⟩ ⟨b⟩ = some (x, y) → ∀ i : Int, 0 ≤ i → i < w →
    (Rs.idx x.lanes i, Rs.idx y.lanes i) = kernel.point (Rs.idx a i) (Rs.idx b i)

/-- **By groups or one by one, the same outputs**, when the kernel's lanes are its points. -/
theorem t2_groups_scalar (k : ℕ) (hk : k ≤ 63) (kernel : Lanes α) (a b oa ob : Array α) (hn : a.size < 2 ^ 64)
    (hb : b.size = a.size) (h : t2_agrees kernel (2 ^ k : ℕ)) :
    groups ⟨(2 ^ k : ℕ)⟩ kernel a b oa ob = Gen.simd.scalar kernel a b oa ob := by
  have hw : (0 : Int) < (2 ^ k : ℕ) := by positivity
  have key : ∀ i : Int, 0 ≤ i → i < a.size → t2_value ⟨(2 ^ k : ℕ)⟩ kernel a b i = kernel.point (Rs.idx a i) (Rs.idx b i) := by
    intro i h0 h1
    generalize hW : ((2 ^ k : ℕ) : Int) = w at *
    simp only [t2_value]
    split
    · rename_i h2
      have e1 := Int.emod_nonneg i hw.ne'
      have e2 := Int.emod_lt_of_pos i hw
      have e3 : i / w * w + i % w = i := by rw [mul_comm]; exact Int.mul_ediv_add_emod i w
      have e4 : 0 ≤ i / w * w := mul_nonneg (Int.ediv_nonneg h0 hw.le) hw.le
      have e5 : i / w * w + w ≤ a.size := by
        have h3 : i / w < (a.size : Int) / w := by
          by_contra hc
          have := mul_le_mul_of_nonneg_right (not_lt.mp hc) hw.le
          linarith
        have h4 := mul_le_mul_of_nonneg_right (show i / w + 1 ≤ (a.size : Int) / w by omega) hw.le
        have h5 := Int.ediv_mul_le (a.size : Int) hw.ne'
        rw [add_mul, one_mul] at h4
        linarith
      have size : ∀ c : Array α, c.size = a.size → ((Rs.slice c (i / w * w) (i / w * w + w)).size : Int) = w := by
        intro c hc
        simp only [Rs.slice, Array.size_extract, hc]
        omega
      split
      · rename_i x y hl
        have := h _ _ (size a rfl) (size b hb) x y hl (i % w) e1 e2
        rw [this, t2_slice a _ w _ e4 e1 e2, t2_slice b _ w _ e4 e1 e2, e3]
      · rfl
    · rfl
  rw [t2_groups k hk kernel a b oa ob hn, t2_scalar]
  congr 1 <;> exact t2_put_congr _ _ _ _ _ fun i h0 h1 => by rw [key i h0 h1]

/-- The wrappers of `groups` give what it gives. -/
theorem t2_run_simd (tok : PacketToken) (kernel : Lanes α) (a b oa ob : Array α) :
    run_simd tok kernel a b oa ob = groups tok kernel a b oa ob ∧
    Groups.call (⟨tok, kernel, a, b, (oa, ob)⟩ : Groups α) = groups tok kernel a b oa ob := ⟨rfl, rfl⟩

/-- The way `run` takes: eight lanes with AVX-512, else four with AVX2 or NEON, else none. -/
theorem t2_run_way (kernel : Lanes α) (a b oa ob : Array α) :
    Gen.simd.run kernel a b oa ob =
      if Rs.World.hasUnit "avx512" = true then groups ⟨8⟩ kernel a b oa ob
      else if Rs.World.hasUnit "avx2" = true ∨ Rs.World.hasUnit "neon" = true then groups ⟨4⟩ kernel a b oa ob
      else Gen.simd.scalar kernel a b oa ob := by
  unfold Gen.simd.run Gen.simd.v8.Avx512.detect Gen.simd.v4.Avx2.detect Gen.simd.neon.Neon.detect Gen.outside.V4.try_new
    Gen.outside.V3.try_new Gen.outside.Neon.try_new has_unit
  cases Rs.World.hasUnit "avx512" <;> cases Rs.World.hasUnit "avx2" <;> cases Rs.World.hasUnit "neon" <;> rfl

/-- **`run` does not depend on the processor**: whatever its units, slot `i` of the outputs is the kernel's point on
slot `i` of the inputs, when the lanes of the kernel are its points for the widths 4 and 8. -/
theorem t2_run_points (kernel : Lanes α) (a b oa ob : Array α) (hn : a.size < 2 ^ 64) (hb : b.size = a.size)
    (h4 : t2_agrees kernel 4) (h8 : t2_agrees kernel 8) :
    Gen.simd.run kernel a b oa ob = (t2_put oa 0 a.size fun i => (kernel.point (Rs.idx a i) (Rs.idx b i)).1,
      t2_put ob 0 a.size fun i => (kernel.point (Rs.idx a i) (Rs.idx b i)).2) := by
  have e4 := t2_groups_scalar 2 (by norm_num) kernel a b oa ob hn hb (by simpa using h4)
  have e8 := t2_groups_scalar 3 (by norm_num) kernel a b oa ob hn hb (by simpa using h8)
  rw [t2_run_way, ← t2_scalar]
  split
  · exact e8
  · split
    · exact e4
    · rfl

/-- The name of the way `run` takes. -/
theorem t2_batch_path : Gen.simd.batch_path (α := α) =
      if Rs.World.hasUnit "avx512" = true then "avx512" else if Rs.World.hasUnit "avx2" = true then "avx2"
      else if Rs.World.hasUnit "neon" = true then "neon" else "scalar" := by
  unfold Gen.simd.batch_path Gen.simd.v8.Avx512.detect Gen.simd.v4.Avx2.detect Gen.simd.neon.Neon.detect
    Gen.outside.V4.try_new Gen.outside.V3.try_new Gen.outside.Neon.try_new has_unit
  cases Rs.World.hasUnit "avx512" <;> cases Rs.World.hasUnit "avx2" <;> cases Rs.World.hasUnit "neon" <;> rfl

end ProjModel.T2Drive
