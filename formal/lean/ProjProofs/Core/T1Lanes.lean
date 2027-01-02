import ProjProofs.Reals
import ProjModel.Gen.outside.s00
import ProjModel.Gen.simd.v4.s01
import ProjModel.Gen.simd.v8.s01

/-! # Registers and packets: the lanes of an AVX2 or AVX-512 register as the abstract vector of the kernels -/

set_option linter.unusedSectionVars false

namespace ProjModel.T1Lanes

variable {α : Type} [Num α]

def t1_v4 (s : Gen.outside.V3) (p : Gen.outside.Packet α) : Gen.simd.v4.V4 α :=
  ⟨Gen.outside.Register.of (α := α) p.lanes, s⟩

def t1_v8 (s : Gen.outside.V4) (p : Gen.outside.Packet α) : Gen.simd.v8.V8 α :=
  ⟨Gen.outside.Register.of (α := α) p.lanes, s⟩

def t1_m4 (α : Type) [Num α] (s : Gen.outside.V3) (p : Gen.outside.PacketMask) : Gen.simd.v4.Mask α :=
  ⟨⟨p.lanes.map (fun t => Gen.outside.Lane.of_test (α := α) t)⟩, s⟩

def t1_m8 (α : Type) [Num α] (s : Gen.outside.V4) (p : Gen.outside.PacketMask) : Gen.simd.v8.Mask :=
  ⟨Gen.outside.packed (α := α) p.lanes, s⟩

def t1_high (m : Gen.simd.v4.Mask α) : Gen.outside.PacketMask :=
  ⟨m.lanes.lanes.map (fun l => Gen.outside.Lane.high (α := α) l)⟩

def t1_pack : List Bool → Nat
  | [] => 0
  | b :: l => Nat.bit b (t1_pack l)

section arrays
variable {A B C A' B' C' D : Type}

theorem t1_zip2 (xs : Array A) (ys : Array B) (f : A → A') (g : B → B') (h : A' × B' → D) :
    ((xs.map f).zip (ys.map g)).map h = (xs.zip ys).map (fun p => h (f p.1, g p.2)) := by
  apply Array.ext <;> simp

theorem t1_zip3 (xs : Array A) (ys : Array B) (zs : Array C) (f : A → A') (g : B → B') (k : C → C') (h : (A' × B') × C' → D) :
    (((xs.map f).zip (ys.map g)).zip (zs.map k)).map h = ((xs.zip ys).zip zs).map (fun p => h ((f p.1.1, g p.1.2), k p.2)) := by
  apply Array.ext <;> simp

theorem t1_const_left (n : Nat) (c : A) (xs : Array B) (h : A × B → D) (e : xs.size = n) :
    ((Array.replicate n c).zip xs).map h = xs.map (fun x => h (c, x)) := by
  subst e; apply Array.ext <;> simp

theorem t1_const_right (n : Nat) (c : A) (xs : Array B) (h : B × A → D) (e : xs.size = n) :
    (xs.zip (Array.replicate n c)).map h = xs.map (fun x => h (x, c)) := by
  subst e; apply Array.ext <;> simp

theorem t1_map_congr (xs : Array A) (f g : A → B) (h : ∀ x ∈ xs, f x = g x) : xs.map f = xs.map g :=
  Array.map_congr_left h
end arrays

theorem t1_packed_loop (f : Bool → Int × Int → Id (ForInStep (Int × Int)))
    (hf : ∀ t r, f t r = pure (ForInStep.yield (if t = true then r.1 + r.2 else r.1, r.2 * 2))) (l : List Bool) (o w : Int) :
    (Id.run (forIn l (o, w) f)).1 = o + w * t1_pack l := by
  induction l generalizing o w with
  | nil => simp [t1_pack]
  | cons b l ih =>
    rw [List.forIn_cons, hf]
    refine (ih _ _).trans ?_
    rw [t1_pack]
    cases b <;> simp [Nat.bit] <;> ring

theorem t1_packed (a : Array Bool) : Gen.outside.packed (α := α) a = (t1_pack a.toList : Int) := by
  unfold Gen.outside.packed
  show (Id.run (forIn a ((0 : Int), (1 : Int)) _)).1 = _
  rw [← Array.forIn_toList, t1_packed_loop]
  · simp
  · intro t r; cases t <;> rfl

theorem t1_pack_lt (l : List Bool) : t1_pack l < 2 ^ l.length := by
  induction l with
  | nil => simp [t1_pack]
  | cons b l ih => simp only [t1_pack, List.length_cons, pow_succ]; cases b <;> simp [Nat.bit] <;> omega

theorem t1_pack_and (a b : List Bool) (h : a.length = b.length) :
    t1_pack a &&& t1_pack b = t1_pack ((a.zip b).map (fun p => p.1 && p.2)) := by
  induction a generalizing b with
  | nil => simp [t1_pack]
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b => simp only [t1_pack, List.zip_cons_cons, List.map_cons, Nat.land_bit, ih b (by simpa using h)]

theorem t1_pack_or (a b : List Bool) (h : a.length = b.length) :
    t1_pack a ||| t1_pack b = t1_pack ((a.zip b).map (fun p => p.1 || p.2)) := by
  induction a generalizing b with
  | nil => cases b with
    | nil => simp [t1_pack]
    | cons y b => simp at h
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b => simp only [t1_pack, List.zip_cons_cons, List.map_cons, Nat.lor_bit, ih b (by simpa using h)]

theorem t1_pack_not (a : List Bool) : t1_pack a + t1_pack (a.map (fun x => !x)) + 1 = 2 ^ a.length := by
  induction a with
  | nil => simp [t1_pack]
  | cons x a ih => simp only [t1_pack, List.map_cons, List.length_cons, pow_succ, ← ih]; cases x <;> simp [Nat.bit] <;> omega

theorem t1_pack_zero (a : List Bool) : t1_pack a = 0 ↔ a.any (fun x => x) = false := by
  induction a with
  | nil => simp [t1_pack]
  | cons x a ih => simp only [t1_pack, List.any_cons]; cases x <;> simp [Nat.bit, ih]

theorem t1_pack_full (a : List Bool) : t1_pack a + 1 = 2 ^ a.length ↔ a.all (fun x => x) = true := by
  induction a with
  | nil => simp [t1_pack]
  | cons x a ih =>
    simp only [t1_pack, List.all_cons, List.length_cons, pow_succ]
    cases x
    · simp only [Nat.bit, Bool.false_and]; simp; omega
    · simp only [Nat.bit, Bool.true_and, ← ih]; simp; omega

theorem t1_pack_bit (a : List Bool) (i : Nat) : t1_pack a / 2 ^ i % 2 = 1 ↔ a.getD i false = true := by
  induction a generalizing i with
  | nil => simp [t1_pack]
  | cons x a ih =>
    cases i with
    | zero => simp only [t1_pack]; cases x <;> simp [Nat.bit]
    | succ i =>
      have : t1_pack (x :: a) / 2 ^ (i + 1) = t1_pack a / 2 ^ i := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul]; congr 1
        simp only [t1_pack]; cases x <;> simp [Nat.bit]; omega
      rw [this, ih]; simp

theorem t1_high_test (t : Bool) : Gen.outside.Lane.high (α := α) (Gen.outside.Lane.of_test (α := α) t) = t := by
  cases t <;> simp [Gen.outside.Lane.high, Gen.outside.Lane.of_test, Gen.outside.ONES, Gen.outside.SIGN]

theorem t1_push_loop {A B C : Type} (l : Array A) (f : A → B) (g : Array B → C) :
    (Id.run (do let r ← forIn l (#[] : Array B) (fun x r => pure (ForInStep.yield (r.push (f x)))); pure (g r))) = g (l.map f) := by
  simp

/-- The mask of a comparison is read as the comparison. -/
theorem t1_high_m4 (s : Gen.outside.V3) (p : Gen.outside.PacketMask) : t1_high (t1_m4 α s p) = p := by
  cases p with
  | mk l => simp only [t1_high, t1_m4, Array.map_map]; congr 1; apply Array.ext <;> simp [t1_high_test]

/-- A register whose lanes are all numbers is the register of the packet of these numbers. -/
theorem t1_numbers (r : Gen.outside.Register α) (h : ∀ l ∈ r.lanes, ∃ x, l = Gen.outside.Lane.Number x) :
    r = Gen.outside.Register.of (α := α) (Gen.outside.Register.numbers (α := α) r) := by
  cases r with
  | mk l =>
    simp only [Gen.outside.Register.of, Gen.outside.Register.numbers, Array.map_map]
    congr 1
    apply Array.ext
    · simp
    · intro i h1 h2
      obtain ⟨x, hx⟩ := h l[i] (Array.getElem_mem h1)
      simp [hx, Gen.outside.Lane.number]

theorem t1_numbers_of (a : Array α) : Gen.outside.Register.numbers (α := α) (Gen.outside.Register.of (α := α) a) = a := by
  simp only [Gen.outside.Register.of, Gen.outside.Register.numbers, Array.map_map]
  apply Array.ext <;> simp [Gen.outside.Lane.number]

section instructions
variable (a b c : Array α)

theorem t1_with (f : Gen.outside.Lane α → Gen.outside.Lane α → Gen.outside.Lane α) (g : α → α → α)
    (h : ∀ x y, f (.Number x) (.Number y) = .Number (g x y)) :
    Gen.outside.Register.with' (α := α) (Gen.outside.Register.of (α := α) a) (Gen.outside.Register.of (α := α) b) f =
      Gen.outside.Register.of (α := α) (Gen.outside.Packet.with' (α := α) ⟨a⟩ ⟨b⟩ g).lanes := by
  simp only [Gen.outside.Register.with', Gen.outside.Register.of, Gen.outside.Packet.with', t1_zip2, h, Array.map_map]
  rfl

theorem t1_each (f : Gen.outside.Lane α → Gen.outside.Lane α) (g : α → α) (h : ∀ x, f (.Number x) = .Number (g x)) :
    Gen.outside.Register.each (α := α) (Gen.outside.Register.of (α := α) a) f =
      Gen.outside.Register.of (α := α) (Gen.outside.Packet.each (α := α) ⟨a⟩ g).lanes := by
  simp only [Gen.outside.Register.each, Gen.outside.Register.of, Gen.outside.Packet.each, Array.map_map, Function.comp_def, h]

theorem t1_const_with (n : Nat) (l : Gen.outside.Lane α) (f : Gen.outside.Lane α → Gen.outside.Lane α → Gen.outside.Lane α) (g : α → α)
    (e : a.size = n) (h : ∀ x, f l (.Number x) = .Number (g x)) :
    Gen.outside.Register.with' (α := α) (Gen.outside.Register.filled (α := α) (Int.ofNat n) l) (Gen.outside.Register.of (α := α) a) f =
      Gen.outside.Register.of (α := α) (Gen.outside.Packet.each (α := α) ⟨a⟩ g).lanes := by
  simp only [Gen.outside.Register.with', Gen.outside.Register.filled, Gen.outside.Register.of, Gen.outside.Packet.each]
  rw [show (Int.ofNat n).toNat = n from rfl, t1_const_left n _ _ _ (by simpa using e)]
  simp only [Array.map_map, Function.comp_def, h]

theorem t1_with_const (n : Nat) (l : Gen.outside.Lane α) (f : Gen.outside.Lane α → Gen.outside.Lane α → Gen.outside.Lane α) (g : α → α)
    (e : a.size = n) (h : ∀ x, f (.Number x) l = .Number (g x)) :
    Gen.outside.Register.with' (α := α) (Gen.outside.Register.of (α := α) a) (Gen.outside.Register.filled (α := α) (Int.ofNat n) l) f =
      Gen.outside.Register.of (α := α) (Gen.outside.Packet.each (α := α) ⟨a⟩ g).lanes := by
  simp only [Gen.outside.Register.with', Gen.outside.Register.filled, Gen.outside.Register.of, Gen.outside.Packet.each]
  rw [show (Int.ofNat n).toNat = n from rfl, t1_const_right n _ _ _ (by simpa using e)]
  simp only [Array.map_map, Function.comp_def, h]

theorem t1_fma : (((Gen.outside.Register.of (α := α) a).lanes.zip (Gen.outside.Register.of (α := α) b).lanes).zip
      (Gen.outside.Register.of (α := α) c).lanes).map
        (fun p => Gen.outside.Lane.Number (Num.fma (Gen.outside.Lane.number (α := α) p.1.1) (Gen.outside.Lane.number (α := α) p.1.2) (Gen.outside.Lane.number (α := α) p.2))) =
      (Gen.outside.Register.of (α := α) (Gen.outside.Packet.mul_add (α := α) ⟨a⟩ ⟨b⟩ ⟨c⟩).lanes).lanes := by
  simp only [Gen.outside.Register.of, Gen.outside.Packet.mul_add, t1_zip3, Array.map_map]
  rfl

theorem t1_compared (P : Int) : Gen.outside.Register.compared (α := α) (Gen.outside.Register.of (α := α) a) P (Gen.outside.Register.of (α := α) b) =
    (Gen.outside.Packet.test (α := α) ⟨a⟩ ⟨b⟩ (Gen.outside.compares (α := α) P)).lanes := by
  simp only [Gen.outside.Register.compared, Gen.outside.Register.of, Gen.outside.Packet.test, t1_zip2]
  rfl

theorem t1_wrapped_sign : Gen.outside.wrapped (α := α) (-(2 ^ 63)) = Gen.outside.SIGN (α := α) := by
  show (-(2 ^ 63) : Int) % 18446744073709551616 = 9223372036854775808
  norm_num

theorem t1_andnot_sign (x : α) : Gen.outside.Lane.andnot (α := α) (.Bits (Gen.outside.wrapped (α := α) (-(2 ^ 63)))) (.Number x) = .Number (Num.abs x) := by
  rw [t1_wrapped_sign]; simp [Gen.outside.Lane.andnot]

theorem t1_xor_sign (x : α) : Gen.outside.Lane.xor (α := α) (.Number x) (.Bits (Gen.outside.wrapped (α := α) (-(2 ^ 63)))) = .Number (-x) := by
  rw [t1_wrapped_sign]; simp [Gen.outside.Lane.xor, Gen.outside.Lane.flipped]

theorem t1_or_sign (x y : ℝ) : Gen.outside.Lane.or (α := ℝ) (.Number |x|) (Gen.outside.Lane.and (α := ℝ) (.Bits (Gen.outside.wrapped (α := ℝ) (-(2 ^ 63)))) (.Number y)) =
    .Number (Num.copysign x y) := by
  have h : (Num.isSignNegative y = true) = (y < 0) := by
    show (decide (y < 0) = true) = (y < 0); simp
  simp only [t1_wrapped_sign, Gen.outside.Lane.and, Gen.outside.Lane.masked, ite_true, num_copysign, h]
  split <;> simp [Gen.outside.Lane.or, Gen.outside.Lane.joined, Gen.outside.SIGN]

theorem t1_and_test (x y : Bool) : Gen.outside.Lane.and (α := α) (Gen.outside.Lane.of_test (α := α) x) (Gen.outside.Lane.of_test (α := α) y) =
    Gen.outside.Lane.of_test (α := α) (x && y) := by
  cases x <;> cases y <;> simp [Gen.outside.Lane.of_test, Gen.outside.Lane.and, Gen.outside.Lane.bits, Rs.bitAnd, Gen.outside.ONES]

theorem t1_or_test (x y : Bool) : Gen.outside.Lane.or (α := α) (Gen.outside.Lane.of_test (α := α) x) (Gen.outside.Lane.of_test (α := α) y) =
    Gen.outside.Lane.of_test (α := α) (x || y) := by
  cases x <;> cases y <;> simp [Gen.outside.Lane.of_test, Gen.outside.Lane.or, Gen.outside.Lane.bits, Rs.bitOr, Gen.outside.ONES]

theorem t1_not_test (x : Bool) : Gen.outside.Lane.xor (α := α) (Gen.outside.Lane.of_test (α := α) x) (.Bits (Gen.outside.ONES (α := α))) =
    Gen.outside.Lane.of_test (α := α) (!x) := by
  cases x <;> simp [Gen.outside.Lane.of_test, Gen.outside.Lane.xor, Gen.outside.Lane.bits, Rs.bitXor, Gen.outside.ONES]

theorem t1_predicates : Gen.outside.compares (α := α) 0 = (fun a b => decide (Num.eq a b)) ∧
    Gen.outside.compares (α := α) 17 = (fun a b => decide (a < b)) ∧ Gen.outside.compares (α := α) 18 = (fun a b => decide (a ≤ b)) ∧
    Gen.outside.compares (α := α) 29 = (fun a b => decide (a ≥ b)) ∧ Gen.outside.compares (α := α) 30 = (fun a b => decide (a > b)) ∧
    Gen.outside.compares (α := α) 15 = (fun _ _ => true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext a b <;> simp [Gen.outside.compares]

theorem t1_ones_lanes (n : Nat) (x : α) :
    (Gen.outside.Register.compared (α := α) ⟨Array.replicate n (.Number x)⟩ 15 ⟨Array.replicate n (.Number x)⟩).map (fun t => Gen.outside.Lane.of_test (α := α) t) =
      Array.replicate n (.Bits (Gen.outside.ONES (α := α))) := by
  unfold Gen.outside.Register.compared
  rw [t1_predicates.2.2.2.2.2]
  apply Array.ext <;> simp [Gen.outside.Lane.of_test]
end instructions

end ProjModel.T1Lanes
