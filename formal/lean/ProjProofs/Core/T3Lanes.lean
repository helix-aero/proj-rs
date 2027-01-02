import ProjProofs.Reals
import ProjModel.Gen.simd.math.s03
import ProjModel.Gen.simd.kernels.s05

namespace ProjModel

open Gen.outside

/-! ## A window of the lanes of a packet -/

/-- The `n` lanes of a packet from lane `i` on, as a packet. -/
def t3Cut {α : Type} (i n : Nat) (p : Packet α) : Packet α := ⟨p.lanes.extract i (i + n)⟩

/-- The `n` lanes of a mask from lane `i` on. -/
def t3CutM (i n : Nat) (m : PacketMask) : PacketMask := ⟨m.lanes.extract i (i + n)⟩

section ops
variable {α : Type} [Num α] (i n : Nat)

theorem t3_map_extract {β γ : Type} (f : β → γ) (a : Array β) (s e : Nat) :
    (a.map f).extract s e = (a.extract s e).map f := by
  simp [Array.map_extract]

theorem t3_zip_extract {β γ : Type} (a : Array β) (b : Array γ) (s e : Nat) :
    (a.zip b).extract s e = (a.extract s e).zip (b.extract s e) := by
  apply Array.ext
  · simp only [Array.size_extract, Array.size_zip]; omega
  · intro k h1 h2; simp [Array.getElem_zip]

theorem t3_cut_with (p q : Packet α) (f : α → α → α) :
    t3Cut i n (Packet.with' p q f) = Packet.with' (t3Cut i n p) (t3Cut i n q) f := by
  simp only [t3Cut, Packet.with', t3_map_extract, t3_zip_extract]

theorem t3_cut_each (p : Packet α) (f : α → α) :
    t3Cut i n (Packet.each p f) = Packet.each (t3Cut i n p) f := by
  simp only [t3Cut, Packet.each, t3_map_extract]

theorem t3_cut_test (p q : Packet α) (f : α → α → Bool) :
    t3CutM i n (Packet.test p q f) = Packet.test (t3Cut i n p) (t3Cut i n q) f := by
  simp only [t3Cut, t3CutM, Packet.test, t3_map_extract, t3_zip_extract]

theorem t3_cut_add (p q : Packet α) : t3Cut i n (p.add q) = (t3Cut i n p).add (t3Cut i n q) := t3_cut_with ..
theorem t3_cut_sub (p q : Packet α) : t3Cut i n (p.sub q) = (t3Cut i n p).sub (t3Cut i n q) := t3_cut_with ..
theorem t3_cut_mul (p q : Packet α) : t3Cut i n (p.mul q) = (t3Cut i n p).mul (t3Cut i n q) := t3_cut_with ..
theorem t3_cut_div (p q : Packet α) : t3Cut i n (p.div q) = (t3Cut i n p).div (t3Cut i n q) := t3_cut_with ..
theorem t3_cut_max (p q : Packet α) : t3Cut i n (p.max' q) = (t3Cut i n p).max' (t3Cut i n q) := t3_cut_with ..
theorem t3_cut_min (p q : Packet α) : t3Cut i n (p.min' q) = (t3Cut i n p).min' (t3Cut i n q) := t3_cut_with ..
theorem t3_cut_copysign (p q : Packet α) :
    t3Cut i n (p.copysign q) = (t3Cut i n p).copysign (t3Cut i n q) := t3_cut_with ..
theorem t3_cut_scale (p q : Packet α) :
    t3Cut i n (p.scale_pow2 q) = (t3Cut i n p).scale_pow2 (t3Cut i n q) := t3_cut_with ..
theorem t3_cut_neg (p : Packet α) : t3Cut i n p.neg = (t3Cut i n p).neg := t3_cut_each ..
theorem t3_cut_abs (p : Packet α) : t3Cut i n p.abs = (t3Cut i n p).abs := t3_cut_each ..
theorem t3_cut_sqrt (p : Packet α) : t3Cut i n p.sqrt = (t3Cut i n p).sqrt := t3_cut_each ..
theorem t3_cut_floor (p : Packet α) : t3Cut i n p.floor = (t3Cut i n p).floor := t3_cut_each ..
theorem t3_cut_round (p : Packet α) : t3Cut i n p.round = (t3Cut i n p).round := t3_cut_each ..

theorem t3_cut_fma (p q r : Packet α) :
    t3Cut i n (p.mul_add q r) = (t3Cut i n p).mul_add (t3Cut i n q) (t3Cut i n r) := by
  simp only [t3Cut, Packet.mul_add, t3_map_extract, t3_zip_extract]

theorem t3_cut_select (m : PacketMask) (p q : Packet α) :
    t3Cut i n (Packet.select m p q) = Packet.select (t3CutM i n m) (t3Cut i n p) (t3Cut i n q) := by
  simp only [t3Cut, t3CutM, Packet.select, t3_map_extract, t3_zip_extract]

theorem t3_cut_splat_like (p : Packet α) (v : α) :
    t3Cut i n (p.splat_like v) = (t3Cut i n p).splat_like v := by
  simp only [t3Cut, Packet.splat_like, Array.extract_replicate, Array.size_extract, Int.ofNat_eq_natCast, Int.toNat_natCast]

theorem t3_cut_splat {w : Nat} (h : i + n ≤ w) (v : α) :
    t3Cut i n (Packet.splat ⟨(w : Int)⟩ v) = Packet.splat ⟨(n : Int)⟩ v := by
  simp only [t3Cut, Packet.splat, Array.extract_replicate, Int.toNat_natCast]
  congr 2; omega

theorem t3_cut_zero {w : Nat} (h : i + n ≤ w) :
    t3Cut i n (Packet.zero (α := α) ⟨(w : Int)⟩) = Packet.zero ⟨(n : Int)⟩ := t3_cut_splat i n h _

theorem t3_cut_split1 (p : Packet α) : t3Cut i n p.split_exponent.1 = (t3Cut i n p).split_exponent.1 := t3_cut_each ..
theorem t3_cut_split2 (p : Packet α) : t3Cut i n p.split_exponent.2 = (t3Cut i n p).split_exponent.2 := t3_cut_each ..

theorem t3_cut_lt (p q : Packet α) : t3CutM i n (p.lt q) = (t3Cut i n p).lt (t3Cut i n q) := t3_cut_test ..
theorem t3_cut_le (p q : Packet α) : t3CutM i n (p.le q) = (t3Cut i n p).le (t3Cut i n q) := t3_cut_test ..
theorem t3_cut_gt (p q : Packet α) : t3CutM i n (p.gt q) = (t3Cut i n p).gt (t3Cut i n q) := t3_cut_test ..
theorem t3_cut_ge (p q : Packet α) : t3CutM i n (p.ge q) = (t3Cut i n p).ge (t3Cut i n q) := t3_cut_test ..
theorem t3_cut_eq (p q : Packet α) : t3CutM i n (p.eq q) = (t3Cut i n p).eq (t3Cut i n q) := t3_cut_test ..
theorem t3_cut_finite (p : Packet α) : t3CutM i n p.is_finite = (t3Cut i n p).is_finite := by
  simp only [t3Cut, t3CutM, Packet.is_finite, t3_map_extract]
theorem t3_cut_sign (p : Packet α) : t3CutM i n p.sign_mask = (t3Cut i n p).sign_mask := by
  simp only [t3Cut, t3CutM, Packet.sign_mask, t3_map_extract]
theorem t3_cut_bit (p : Packet α) (s : Int) :
    t3CutM i n (p.integer_bit_mask s) = (t3Cut i n p).integer_bit_mask s := by
  simp only [t3Cut, t3CutM, Packet.integer_bit_mask, t3_map_extract]
theorem t3_cut_not (m : PacketMask) :
    t3CutM i n (PacketMask.not (α := α) m) = PacketMask.not (α := α) (t3CutM i n m) := by
  simp only [t3CutM, PacketMask.not, t3_map_extract]
theorem t3_cut_and (m k : PacketMask) :
    t3CutM i n (PacketMask.and (α := α) m k) = PacketMask.and (α := α) (t3CutM i n m) (t3CutM i n k) := by
  simp only [t3CutM, PacketMask.and, t3_map_extract, t3_zip_extract]
theorem t3_cut_or (m k : PacketMask) :
    t3CutM i n (PacketMask.or (α := α) m k) = PacketMask.or (α := α) (t3CutM i n m) (t3CutM i n k) := by
  simp only [t3CutM, PacketMask.or, t3_map_extract, t3_zip_extract]

omit [Num α] in
theorem t3_cut_ite {β : Prop} [Decidable β] (p q : Packet α) :
    t3Cut i n (if β then p else q) = if β then t3Cut i n p else t3Cut i n q := by split <;> rfl

omit [Num α] in
/-- Lane `i` of a packet, for `i` below its width, is the packet of that one number. -/
theorem t3_cut_one (p : Packet α) (h : i < p.lanes.size) : t3Cut i 1 p = ⟨#[p.lanes[i]]⟩ := by
  unfold t3Cut; congr 1
  apply Array.ext
  · simp; omega
  · intro k h1 h2; simp at h2; subst h2; simp

end ops

/-! ## Loops -/

section loops

theorem t3_foldl_map {β γ δ : Type} (h : β → γ) (f : β → δ → β) (g : γ → δ → γ)
    (hs : ∀ s x, h (f s x) = g (h s) x) (l : List δ) : ∀ s, h (l.foldl f s) = l.foldl g (h s) := by
  induction l with
  | nil => intro s; rfl
  | cons a l ih => intro s; rw [List.foldl_cons, List.foldl_cons, ih, hs]

/-- A `for` that never leaves early is a fold. -/
theorem t3_for_fold {β δ : Type} (l : Array δ) (s : β) (f : δ → β → β) :
    (forIn (m := Id) l s fun x r => ForInStep.yield (f x r)) = l.toList.foldl (fun r x => f x r) s := by
  rw [← Array.forIn_toList]
  generalize l.toList = l
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => rw [List.forIn_cons]; exact ih _

end loops

/-! ## The lanes that the scalar function patches -/

section patches
variable {α : Type} [Num α]

theorem t3_bits_list (l : List Bool) : ∀ (o w : Int) ,
    (l.foldl (fun (r : Int × Int) t => (if t = true then r.1 + r.2 else r.1, r.2 * 2)) (o, w)).1
      = o + w * (Nat.ofBits (fun k : Fin l.length => l[k]) : Int) := by
  induction l with
  | nil => intro o w; simp [Nat.ofBits, Fin.foldr_zero]
  | cons a l ih =>
    intro o w
    rw [List.foldl_cons, ih]
    have : (Nat.ofBits (fun k : Fin (a :: l).length => (a :: l)[k]))
        = 2 * Nat.ofBits (fun k : Fin l.length => l[k]) + a.toNat := by
      exact Nat.ofBits_succ _
    rw [this]
    cases a <;> simp <;> ring

theorem t3_packed (a : Array Bool) :
    packed (α := α) a = (Nat.ofBits (fun k : Fin a.toList.length => a.toList[k]) : Int) := by
  have h := t3_bits_list a.toList 0 1
  rw [zero_add, one_mul] at h
  rw [← h]
  have e : packed (α := α) a = (forIn (m := Id) a ((0 : Int), (1 : Int)) fun t r =>
      ForInStep.yield (if t = true then r.1 + r.2 else r.1, r.2 * 2)).1 := by
    unfold packed
    simp only [Id.run, bind, pure]
    congr 2
    funext t r
    split <;> rfl
  rw [e, t3_for_fold]

/-- The bit that `patch_lanes` reads for lane `k` is the lane `k` of the mask. -/
theorem t3_bit (m : PacketMask) (k : Nat) :
    (Rs.bitAnd (Rs.shr (PacketMask.bits (α := α) m) (k : Int)) 1 = 1) ↔ m.lanes[k]? = some true := by
  rw [PacketMask.bits, t3_packed]
  generalize hb : Nat.ofBits (fun k : Fin m.lanes.toList.length => m.lanes.toList[k]) = b
  have h1 : Rs.shr (b : Int) (k : Int) = ((b >>> k : Nat) : Int) := by
    simp [Rs.shr, Nat.shiftRight_eq_div_pow]
  rw [h1]
  have h2 : Rs.bitAnd ((b >>> k : Nat) : Int) 1 = ((b >>> k &&& 1 : Nat) : Int) := rfl
  rw [h2]
  have h3 : (((b >>> k &&& 1 : Nat) : Int) = 1) ↔ b.testBit k = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
    rw [Nat.cast_eq_one, decide_eq_true_iff]
  rw [h3, ← hb, Nat.testBit_ofBits]
  by_cases hk : k < m.lanes.size
  · simp [hk]
  · simp [hk]

theorem t3_foldl_set {δ : Type} (n : Nat) (a : Array δ) (c : Nat → Prop) [DecidablePred c] (v : Nat → δ) :
    (List.range n).foldl (fun r k => if c k then r.setIfInBounds k (v k) else r) a
      = Array.ofFn (fun k : Fin a.size => if k.1 < n ∧ c k.1 then v k.1 else a[k]) := by
  induction n with
  | zero => apply Array.ext <;> simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil]
    apply Array.ext
    · split <;> simp
    · intro k h1 h2
      have hk : k < a.size := by simpa using h2
      split
      · rename_i hc
        rw [Array.getElem_setIfInBounds (by simpa using hk)]
        by_cases e : n = k
        · subst e; simp [hc]
        · simp only [e, ite_false, Array.getElem_ofFn]
          congr 1; ext; constructor <;> rintro ⟨x, y⟩ <;> exact ⟨by omega, y⟩
      · rename_i hc
        simp only [Array.getElem_ofFn]
        congr 1; ext; constructor
        · rintro ⟨x, y⟩; exact ⟨by omega, y⟩
        · rintro ⟨x, y⟩; refine ⟨?_, y⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp x with h | h
          · exact h
          · subst h; exact absurd y hc

/-- `patch2_lanes` writes, in each lane whose bit of the mask is set, the scalar function of the two inputs of that
lane, and leaves every other lane of the result as it was. -/
theorem t3_patch2_lanes_eq (p q r : Packet α) (m : PacketMask) (f : α → α → α) :
    Gen.simd.math.patch2_lanes p q r m f = ⟨Array.ofFn fun k : Fin r.lanes.size =>
      if m.lanes[k.1]? = some true then f (p.lanes.getD k default) (q.lanes.getD k default) else r.lanes[k]⟩ := by
  unfold Gen.simd.math.patch2_lanes
  simp only [Id.run, bind, pure, Packet.to_array, Packet.reload]
  congr 1
  have e : ∀ (k : Int) (o : Array α), (if Rs.bitAnd (Rs.shr (PacketMask.bits (α := α) m) k) 1 = 1 then
      (ForInStep.yield (Rs.setIdx o k (f (Rs.idx p.lanes k) (Rs.idx q.lanes k))) : ForInStep (Array α))
      else ForInStep.yield o) = ForInStep.yield (if Rs.bitAnd (Rs.shr (PacketMask.bits (α := α) m) k) 1 = 1 then
        Rs.setIdx o k (f (Rs.idx p.lanes k) (Rs.idx q.lanes k)) else o) := by
    intro k o; split <;> rfl
  simp only [e]
  rw [t3_for_fold]
  simp only [Rs.rangeI, Array.toList_map, Array.toList_range, List.foldl_map, zero_add, sub_zero,
    Int.ofNat_eq_natCast, Int.toNat_natCast, t3_bit, Rs.setIdx, Rs.idx]
  rw [t3_foldl_set]
  congr 1; funext k; simp

/-- `patch_lanes` writes the scalar function of the input in the lanes whose bit is set, and only there. -/
theorem t3_patch_lanes_eq (p r : Packet α) (m : PacketMask) (f : α → α) :
    Gen.simd.math.patch_lanes p r m f = ⟨Array.ofFn fun k : Fin r.lanes.size =>
      if m.lanes[k.1]? = some true then f (p.lanes.getD k default) else r.lanes[k]⟩ :=
  t3_patch2_lanes_eq p p r m (fun x _ => f x)

theorem t3_patch2_none (p q r : Packet α) (m : PacketMask) (f : α → α → α)
    (h : PacketMask.any (α := α) m ≠ true) : Gen.simd.math.patch2_lanes p q r m f = r := by
  rw [t3_patch2_lanes_eq]
  have : ∀ k : Nat, m.lanes[k]? ≠ some true := by
    intro k hk
    apply h
    unfold PacketMask.any
    rw [Array.any_eq_true]
    obtain ⟨h1, h2⟩ := Array.getElem?_eq_some_iff.mp hk
    exact ⟨k, h1, h2⟩
  simp [this]

/-- `patch2` is `patch2_lanes`: the test of the whole mask only saves the loop. -/
theorem t3_patch2_eq (p q r : Packet α) (m : PacketMask) (f : α → α → α) :
    Gen.simd.math.patch2 p q r m f = Gen.simd.math.patch2_lanes p q r m f := by
  unfold Gen.simd.math.patch2
  split
  · rfl
  · rename_i h; exact (t3_patch2_none p q r m f h).symm

/-- `patch` is `patch_lanes`: the test of the whole mask only saves the loop. -/
theorem t3_patch_eq (p r : Packet α) (m : PacketMask) (f : α → α) :
    Gen.simd.math.patch p r m f = Gen.simd.math.patch_lanes p r m f :=
  t3_patch2_eq p p r m (fun x _ => f x)

theorem t3_cut_patch2_lanes (i n : Nat) (p q r : Packet α) (m : PacketMask) (f : α → α → α) :
    t3Cut i n (Gen.simd.math.patch2_lanes p q r m f)
      = Gen.simd.math.patch2_lanes (t3Cut i n p) (t3Cut i n q) (t3Cut i n r) (t3CutM i n m) f := by
  rw [t3_patch2_lanes_eq, t3_patch2_lanes_eq]
  unfold t3Cut t3CutM
  congr 1
  apply Array.ext
  · simp
  · intro k h1 h2
    simp at h1 h2
    simp [Array.getElem?_extract, Array.getD_eq_getD_getElem?]
    have h3 : k < min (i + n) p.lanes.size - i ↔ i + k < p.lanes.size := by omega
    have h4 : k < min (i + n) q.lanes.size - i ↔ i + k < q.lanes.size := by omega
    have h5 : k < min (i + n) m.lanes.size - i ↔ i + k < m.lanes.size := by omega
    have h6 : ∀ {β : Type} (a : Array β), (if i + k < a.size then a[i + k]? else none) = a[i + k]? := by
      intro β a; split
      · rfl
      · rename_i h; simp at h; simp [h]
    have h7 : (i + k < m.lanes.size ∧ m.lanes[i + k]? = some true) ↔ m.lanes[i + k]? = some true :=
      ⟨And.right, fun h => ⟨(Array.getElem?_eq_some_iff.mp h).1, h⟩⟩
    simp only [h3, h4, h5, h6, h7]

theorem t3_cut_patch_lanes (i n : Nat) (p r : Packet α) (m : PacketMask) (f : α → α) :
    t3Cut i n (Gen.simd.math.patch_lanes p r m f)
      = Gen.simd.math.patch_lanes (t3Cut i n p) (t3Cut i n r) (t3CutM i n m) f :=
  t3_cut_patch2_lanes i n p p r m (fun x _ => f x)

theorem t3_cut_patch2 (i n : Nat) (p q r : Packet α) (m : PacketMask) (f : α → α → α) :
    t3Cut i n (Gen.simd.math.patch2 p q r m f)
      = Gen.simd.math.patch2 (t3Cut i n p) (t3Cut i n q) (t3Cut i n r) (t3CutM i n m) f := by
  simp only [t3_patch2_eq, t3_cut_patch2_lanes]

theorem t3_cut_patch (i n : Nat) (p r : Packet α) (m : PacketMask) (f : α → α) :
    t3Cut i n (Gen.simd.math.patch p r m f)
      = Gen.simd.math.patch (t3Cut i n p) (t3Cut i n r) (t3CutM i n m) f := by
  simp only [t3_patch_eq, t3_cut_patch_lanes]

end patches

/-! ## Widths -/

section widths
variable {α : Type} [Num α]

theorem t3_size_with (p q : Packet α) (f : α → α → α) :
    (Packet.with' p q f).lanes.size = min p.lanes.size q.lanes.size := by simp [Packet.with']
theorem t3_size_each (p : Packet α) (f : α → α) : (Packet.each p f).lanes.size = p.lanes.size := by simp [Packet.each]
theorem t3_size_test (p q : Packet α) (f : α → α → Bool) :
    (Packet.test p q f).lanes.size = min p.lanes.size q.lanes.size := by simp [Packet.test]
theorem t3_size_add (p q : Packet α) : (p.add q).lanes.size = min p.lanes.size q.lanes.size := t3_size_with ..
theorem t3_size_sub (p q : Packet α) : (p.sub q).lanes.size = min p.lanes.size q.lanes.size := t3_size_with ..
theorem t3_size_mul (p q : Packet α) : (p.mul q).lanes.size = min p.lanes.size q.lanes.size := t3_size_with ..
theorem t3_size_div (p q : Packet α) : (p.div q).lanes.size = min p.lanes.size q.lanes.size := t3_size_with ..
theorem t3_size_max (p q : Packet α) : (p.max' q).lanes.size = min p.lanes.size q.lanes.size := t3_size_with ..
theorem t3_size_min (p q : Packet α) : (p.min' q).lanes.size = min p.lanes.size q.lanes.size := t3_size_with ..
theorem t3_size_copysign (p q : Packet α) : (p.copysign q).lanes.size = min p.lanes.size q.lanes.size := t3_size_with ..
theorem t3_size_scale (p q : Packet α) : (p.scale_pow2 q).lanes.size = min p.lanes.size q.lanes.size := t3_size_with ..
theorem t3_size_neg (p : Packet α) : p.neg.lanes.size = p.lanes.size := t3_size_each ..
theorem t3_size_abs (p : Packet α) : p.abs.lanes.size = p.lanes.size := t3_size_each ..
theorem t3_size_sqrt (p : Packet α) : p.sqrt.lanes.size = p.lanes.size := t3_size_each ..
theorem t3_size_floor (p : Packet α) : p.floor.lanes.size = p.lanes.size := t3_size_each ..
theorem t3_size_round (p : Packet α) : p.round.lanes.size = p.lanes.size := t3_size_each ..
theorem t3_size_split1 (p : Packet α) : p.split_exponent.1.lanes.size = p.lanes.size := t3_size_each ..
theorem t3_size_split2 (p : Packet α) : p.split_exponent.2.lanes.size = p.lanes.size := t3_size_each ..
theorem t3_size_fma (p q r : Packet α) :
    (p.mul_add q r).lanes.size = min (min p.lanes.size q.lanes.size) r.lanes.size := by simp [Packet.mul_add]
theorem t3_size_select (m : PacketMask) (p q : Packet α) :
    (Packet.select m p q).lanes.size = min (min m.lanes.size p.lanes.size) q.lanes.size := by simp [Packet.select]
theorem t3_size_splat_like (p : Packet α) (v : α) : (p.splat_like v).lanes.size = p.lanes.size := by
  simp [Packet.splat_like]
theorem t3_size_splat (w : Nat) (v : α) : (Packet.splat ⟨(w : Int)⟩ v).lanes.size = w := by simp [Packet.splat]
theorem t3_size_zero (w : Nat) : (Packet.zero (α := α) ⟨(w : Int)⟩).lanes.size = w := by simp [Packet.zero]
theorem t3_size_lt (p q : Packet α) : (p.lt q).lanes.size = min p.lanes.size q.lanes.size := t3_size_test ..
theorem t3_size_le (p q : Packet α) : (p.le q).lanes.size = min p.lanes.size q.lanes.size := t3_size_test ..
theorem t3_size_gt (p q : Packet α) : (p.gt q).lanes.size = min p.lanes.size q.lanes.size := t3_size_test ..
theorem t3_size_ge (p q : Packet α) : (p.ge q).lanes.size = min p.lanes.size q.lanes.size := t3_size_test ..
theorem t3_size_eq (p q : Packet α) : (p.eq q).lanes.size = min p.lanes.size q.lanes.size := t3_size_test ..
theorem t3_size_finite (p : Packet α) : p.is_finite.lanes.size = p.lanes.size := by simp [Packet.is_finite]
theorem t3_size_sign (p : Packet α) : p.sign_mask.lanes.size = p.lanes.size := by simp [Packet.sign_mask]
theorem t3_size_bit (p : Packet α) (s : Int) : (p.integer_bit_mask s).lanes.size = p.lanes.size := by
  simp [Packet.integer_bit_mask]
theorem t3_size_not (m : PacketMask) : (PacketMask.not (α := α) m).lanes.size = m.lanes.size := by simp [PacketMask.not]
theorem t3_size_and (m k : PacketMask) :
    (PacketMask.and (α := α) m k).lanes.size = min m.lanes.size k.lanes.size := by simp [PacketMask.and]
theorem t3_size_or (m k : PacketMask) :
    (PacketMask.or (α := α) m k).lanes.size = min m.lanes.size k.lanes.size := by simp [PacketMask.or]
theorem t3_size_patch2 (p q r : Packet α) (m : PacketMask) (f : α → α → α) :
    (Gen.simd.math.patch2 p q r m f).lanes.size = r.lanes.size := by simp [t3_patch2_eq, t3_patch2_lanes_eq]
theorem t3_size_patch (p r : Packet α) (m : PacketMask) (f : α → α) :
    (Gen.simd.math.patch p r m f).lanes.size = r.lanes.size := t3_size_patch2 p p r m (fun x _ => f x)
omit [Num α] in
theorem t3_size_cut (i n : Nat) (p : Packet α) : (t3Cut i n p).lanes.size = min (i + n) p.lanes.size - i := by
  simp [t3Cut]

end widths

/-- Moves `t3Cut` through the instructions of a packet. -/
macro "t3_cuts" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp only [t3_cut_add, t3_cut_sub, t3_cut_mul,
  t3_cut_div, t3_cut_max, t3_cut_min, t3_cut_copysign, t3_cut_scale, t3_cut_neg, t3_cut_abs, t3_cut_sqrt, t3_cut_floor,
  t3_cut_round, t3_cut_fma, t3_cut_select, t3_cut_splat_like, t3_cut_split1, t3_cut_split2, t3_cut_lt, t3_cut_le, t3_cut_gt,
  t3_cut_ge, t3_cut_eq, t3_cut_finite, t3_cut_sign, t3_cut_bit, t3_cut_not, t3_cut_and, t3_cut_or, t3_cut_patch,
  t3_cut_patch2, t3_cut_ite, $ts,*])

/-- Computes the width of a packet made of instructions. -/
macro "t3_sizes" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp only [t3_size_add, t3_size_sub, t3_size_mul,
  t3_size_div, t3_size_max, t3_size_min, t3_size_copysign, t3_size_scale, t3_size_neg, t3_size_abs, t3_size_sqrt,
  t3_size_floor, t3_size_round, t3_size_fma, t3_size_select, t3_size_splat_like, t3_size_splat, t3_size_zero, t3_size_split1,
  t3_size_split2, t3_size_lt, t3_size_le, t3_size_gt, t3_size_ge, t3_size_eq, t3_size_finite, t3_size_sign, t3_size_bit,
  t3_size_not, t3_size_and, t3_size_or, t3_size_patch, t3_size_patch2, min_self, $ts,*])

end ProjModel
