import ProjProofs.Reals
import ProjModel.Gen.gpu.array.s00
import ProjModel.Gen.gpu.array.s19
import ProjModel.Gen.gpu.device.s01
import ProjModel.Gen.gpu.shader.s01

/-! # The host side of the GPU: options, reports, the program and the bytes of a point -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ProjModel.U6Gpu

open Gen.gpu.array Gen.gpu.device Gen.gpu.program Gen.gpu.shader Gen.proj

variable {α : Type} [Num α]

/-! ## Texts and options -/

/-- By definition: why the GPU was not used, in words, after what is written already; and the report gives that text exactly when there is a reason. -/
theorem u6_fallback (f why : String) (r : GpuReport) :
    Fallback.fmt (α := α) .TooFewPoints f = .ok (f ++ "too few points for the GPU, fallback on CPU") ∧
      Fallback.fmt (α := α) .Unsupported f = .ok (f ++ "CONVERSION NOT SUPPORTED ON GPU, FALLBACK ON CPU") ∧
      Fallback.fmt (α := α) .Flagged f = .ok (f ++ "point the GPU cannot decide, block fell back on CPU") ∧
      Fallback.fmt (α := α) (.Device why) f = .ok (f ++ ("GPU device failed (" ++ why ++ "), fallback on CPU")) ∧
      (GpuReport.warning (α := α) r = none ↔ r.fallback = none) ∧
      ∀ x, r.fallback = some x → ∃ text, Fallback.fmt (α := α) x "" = .ok text ∧ GpuReport.warning (α := α) r = some text := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, fun x hx => ?_⟩
  · simp [GpuReport.warning]
  · unfold GpuReport.warning
    rw [hx]
    cases x <;> exact ⟨_, rfl, rfl⟩

/-- By definition: the words of the four ways to have no GPU, after what is written already. -/
theorem u6_gpu_error (f why : String) :
    GpuError.fmt (α := α) (.NoAdapter why) f = .ok (f ++ ("no GPU adapter: " ++ why)) ∧
      GpuError.fmt (α := α) (.Device why) f = .ok (f ++ ("the GPU device was refused: " ++ why)) ∧
      GpuError.fmt (α := α) .Float64Unavailable f = .ok (f ++ "the adapter has no 64-bit float in shaders") ∧
      GpuError.fmt (α := α) (.Unusable why) f = .ok (f ++ ("no usable GPU precision: " ++ why)) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- By definition: the options at first, and each `with_` changes its own field and keeps the five others. -/
theorem u6_options (o : GpuOptions) (precision : Precision) (power : Power) (transfer : Transfer) (n : ℤ) :
    GpuOptions.default' (α := α) = ⟨none, .HighPerformance, 65536, 524288, none, 0⟩ ∧
      GpuOptions.with_precision (α := α) o precision = ⟨some precision, o.power, o.min_points, o.chunk_points, o.transfer, o.threads⟩ ∧
      GpuOptions.with_power (α := α) o power = ⟨o.precision, power, o.min_points, o.chunk_points, o.transfer, o.threads⟩ ∧
      GpuOptions.with_min_points (α := α) o n = ⟨o.precision, o.power, n, o.chunk_points, o.transfer, o.threads⟩ ∧
      GpuOptions.with_chunk_points (α := α) o n = ⟨o.precision, o.power, o.min_points, n, o.transfer, o.threads⟩ ∧
      GpuOptions.with_transfer (α := α) o transfer = ⟨o.precision, o.power, o.min_points, o.chunk_points, some transfer, o.threads⟩ ∧
      GpuOptions.with_threads (α := α) o n = ⟨o.precision, o.power, o.min_points, o.chunk_points, o.transfer, n⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The buffers kept from a call serve another one exactly when each of the three is as large; those made for a program hold its points, its constants of 8 bytes and its instructions of 16,
and are never under 4096 and 1024 bytes. A room holds what it was made for, and a larger one holds what a smaller one holds. -/
theorem u6_room (a b c : Room) (program : Encoded α) (points : ℤ) :
    (Room.holds (α := α) a b = true ↔ b.points ≤ a.points ∧ b.params ≤ a.params ∧ b.program ≤ a.program) ∧
      Room.of program points = ⟨points, max (program.constants.size * 8) 4096, max (program.instructions.size * 16) 1024⟩ ∧
      Room.holds (α := α) (Room.of program points) (Room.of program points) = true ∧
      (Room.holds (α := α) a b = true → Room.holds (α := α) b c = true → Room.holds (α := α) a c = true) := by
  have h : ∀ a b : Room, Room.holds (α := α) a b = true ↔ b.points ≤ a.points ∧ b.params ≤ a.params ∧ b.program ≤ a.program := by
    intro a b; simp [Room.holds, and_assoc]
  refine ⟨h a b, rfl, (h _ _).2 ⟨le_rfl, le_rfl, le_rfl⟩, fun x y => ?_⟩
  rw [h] at x y ⊢
  omega

/-! ## The parts of a block, one for each thread -/

/-- The share of a thread: at least one point; the block is cut into no more parts than there are threads, all its points being in them, and no part but the last is short.
A block is cut only when each part has 32768 points or more. -/
theorem u6_share (threads count : ℤ) (ht : 0 ≤ threads) (hc : 0 ≤ count) :
    let s := share (α := α) threads count
    let parts := (count + s - 1) / s
    1 ≤ s ∧ parts ≤ max threads 1 ∧ count ≤ s * parts ∧ (1 ≤ count → s * (parts - 1) < count) ∧ (s < count → 32768 ≤ s) ∧
      (threads ≤ 1 ∨ count < 65536 → s = max count 1) := by
  dsimp only
  have e : share (α := α) threads count =
      max ((count + max (min threads (count / 32768)) 1 - 1) / max (min threads (count / 32768)) 1) 1 := by
    unfold share Rs.imax Rs.imin THREAD_POINTS Rs.shl
    rw [show (1 : ℤ) * 2 ^ (15 : ℤ).toNat = 32768 from rfl]
    rw [Int.tdiv_eq_ediv_of_nonneg hc, Int.tdiv_eq_ediv_of_nonneg (by omega)]
  have bound : 32768 * (count / 32768) ≤ count := by omega
  have q0 : 0 ≤ count / 32768 := by omega
  rw [e]
  generalize hp : max (min threads (count / 32768)) 1 = p
  have p1 : 1 ≤ p := by omega
  have pt : p ≤ max threads 1 := by omega
  have pq : p = 1 ∨ p ≤ count / 32768 := by omega
  generalize hd : (count + p - 1) / p = d
  have d1 : p * d ≤ count + p - 1 := by rw [← hd]; exact Int.mul_ediv_self_le (by omega)
  have d2 : count + p - 1 < p * d + p := by rw [← hd]; have := Int.lt_mul_ediv_self_add (x := count + p - 1) (k := p) (by omega); exact this
  have d0 : 0 ≤ d := by rw [← hd]; exact Int.ediv_nonneg (by omega) (by omega)
  have s1 : 1 ≤ max d 1 := by omega
  generalize hs : max d 1 = s at *
  have sp : count ≤ p * s := by
    have : p * d ≤ p * s := mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  generalize hk : (count + s - 1) / s = k
  have k1 : s * k ≤ count + s - 1 := by rw [← hk]; exact Int.mul_ediv_self_le (by omega)
  have k2 : count + s - 1 < s * k + s := by rw [← hk]; have := Int.lt_mul_ediv_self_add (x := count + s - 1) (k := s) (by omega); exact this
  have kp : k ≤ p := by
    rw [← hk]
    refine Int.lt_add_one_iff.1 (Int.ediv_lt_of_lt_mul (by omega) ?_)
    rw [add_mul]
    omega
  refine ⟨s1, kp.trans pt, by omega, fun _ => by rw [mul_sub]; omega, fun h => ?_, fun h => ?_⟩
  · rcases pq with h1 | h1
    · subst h1; omega
    · have : p * 32768 ≤ count := by nlinarith
      by_contra c
      have : p * (d + 1) ≤ p * 32768 := mul_le_mul_of_nonneg_left (by omega) (by omega)
      rw [mul_add] at this
      omega
  · have : p = 1 := by omega
    subst this
    omega

/-! ## The program -/

/-- By definition: an operation carries its code and its constants, in order, and only the scaling of the two axes can also exchange them; `push` adds one at the end.
A program has a projection exactly when one of its operations is not such a scaling. -/
theorem u6_ops (code : Opcode) (constants : Array α) (swap : Swap) (mx my : α) (p : GpuProgram α) (op : GpuOp α) :
    GpuOp.new code constants = ⟨code, .No, constants⟩ ∧ GpuOp.affine swap mx my = ⟨.Affine, swap, #[mx, my]⟩ ∧ p.push op = ⟨p.ops.push op⟩ ∧
      (p.has_projection = true ↔ ∃ x ∈ p.ops, x.code ≠ .Affine) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  unfold GpuProgram.has_projection
  rw [Array.any_eq_true']
  simp

/-- The numbers of the operations are different, go from 0 to 10, and each is the place of its operation in the list that names them for the shader. -/
theorem u6_opcode (a b : Opcode) :
    (Opcode.code (α := α) a = Opcode.code (α := α) b ↔ a = b) ∧ 0 ≤ Opcode.code (α := α) a ∧ Opcode.code (α := α) a ≤ 10 ∧
      ((Opcode.ALL (α := α))[(Opcode.code (α := α) a).toNat]?.map Prod.fst) = some a ∧ (Opcode.ALL (α := α)).size = 11 := by
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · cases a <;> cases b <;> simp [Opcode.code]
  · cases a <;> simp [Opcode.code]
  · cases a <;> simp [Opcode.code]
  · cases a <;> rfl

def u6_line (base : ℤ) (op : GpuOp α) : Array Int := #[Opcode.code (α := α) op.code, base, if op.swap = .Yes then 1 else 0, 0]

def u6_lines (base : ℤ) : List (GpuOp α) → List (Array Int)
  | [] => []
  | op :: l => u6_line base op :: u6_lines (base + op.constants.size) l

theorem u6_encode_list (l : List (GpuOp α)) (constants : Array α) (instructions : Array (Array Int))
    (h : constants.size + (l.map fun op => op.constants.size).sum ≤ 2 ^ 32 - 1) (body : GpuOp α → Array (Array Int) × Array α → Id (ForInStep (Array (Array Int) × Array α)))
    (hb : ∀ op s, s.2.size ≤ 2 ^ 32 - 1 → body op s = .yield (s.1.push (u6_line s.2.size op), s.2 ++ op.constants)) :
    (forIn (m := Id) l (instructions, constants) body) = (instructions ++ (u6_lines constants.size l).toArray, constants ++ (l.map fun op => op.constants).toArray.flatten) := by
  induction l generalizing constants instructions with
  | nil => simp [u6_lines]; rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons] at h
    rw [List.forIn_cons, hb a _ (by dsimp only; omega)]
    refine (ih (constants ++ a.constants) (instructions.push (u6_line constants.size a)) (by rw [Array.size_append]; omega)).trans ?_
    simp only [Array.size_append, Nat.cast_add, u6_lines, List.map_cons]
    refine Prod.ext ?_ ?_
    · simp
    · apply Array.toList_inj.1
      simp

theorem u6_lines_get (l : List (GpuOp α)) (base : ℤ) (i : ℕ) :
    (u6_lines base l)[i]? = l[i]?.map fun op => u6_line (base + (((l.take i).map fun op => op.constants.size).sum : ℕ)) op := by
  induction l generalizing base i with
  | nil => simp [u6_lines]
  | cons a l ih =>
    cases i with
    | zero => simp [u6_lines]
    | succ i => simp [u6_lines, ih, add_assoc]

theorem u6_lines_length (l : List (GpuOp α)) (base : ℤ) : (u6_lines base l).length = l.length := by
  induction l generalizing base with
  | nil => rfl
  | cons a l ih => simp [u6_lines, ih]

theorem u6_segment {β : Type} (l : List (List β)) (i : ℕ) (a : List β) (h : l[i]? = some a) :
    (l.flatten.drop ((l.take i).map List.length).sum).take a.length = a := by
  induction l generalizing i with
  | nil => simp at h
  | cons b l ih =>
    cases i with
    | zero => have : b = a := by simpa using h
              subst this; simp
    | succ i =>
      have := ih i (by simpa using h)
      have z : List.drop (b.length + (List.take i (List.map List.length l)).sum) b = [] := List.drop_eq_nil_of_le (by omega)
      simpa [List.drop_append, z] using this

/-- The program for the device, when its constants are fewer than 2^32 (the program stops otherwise, the model does not): the constants of all the operations end to end, and one line for
each operation, in order, with its number, the place where its own constants start, and whether it exchanges the axes. -/
theorem u6_encode (p : GpuProgram α) (h : (p.ops.toList.map fun op => op.constants.size).sum ≤ 2 ^ 32 - 1) :
    p.encode.constants = (p.ops.map fun op => op.constants).flatten ∧ p.encode.instructions.size = p.ops.size ∧
      ∀ (i : ℕ) (op : GpuOp α), p.ops[i]? = some op → ∃ base : ℕ,
        p.encode.instructions[i]? = some #[Opcode.code (α := α) op.code, base, if op.swap = .Yes then 1 else 0, 0] ∧
          base = ((p.ops.toList.take i).map fun op => op.constants.size).sum ∧ p.encode.constants.extract base (base + op.constants.size) = op.constants := by
  have e : p.encode = ⟨(u6_lines 0 p.ops.toList).toArray, (p.ops.toList.map fun op => op.constants).toArray.flatten⟩ := by
    unfold GpuProgram.encode
    dsimp only
    rw [← Array.forIn_toList]
    refine (congrArg (fun r : Array (Array ℤ) × Array α => (⟨r.1, r.2⟩ : Encoded α)) (u6_encode_list p.ops.toList #[] #[] (by simpa using h) _ ?_)).trans ?_
    · intro op s hs
      have c : 0 ≤ Int.ofNat s.2.size ∧ Int.ofNat s.2.size ≤ 2 ^ 32 - 1 := by
        have : (Int.ofNat s.2.size) = (s.2.size : ℤ) := rfl
        rw [this]; constructor <;> omega
      simp only [c, and_self, ite_true, decide_eq_true_eq]
      rfl
    · simp
  rw [e]
  refine ⟨?_, by simp [u6_lines_length], fun i op hi => ⟨_, ?_, rfl, ?_⟩⟩
  · apply Array.toList_inj.1; simp
  · have : p.ops.toList[i]? = some op := by simpa using hi
    simp [u6_lines_get, u6_line, this]
  · have : p.ops.toList[i]? = some op := by simpa using hi
    have := u6_segment (p.ops.toList.map fun op => op.constants.toList) i op.constants.toList (by simp [hi])
    apply Array.toList_inj.1
    rw [← this]
    simp [List.map_take, Function.comp_def]

/-! ## The bytes of a point -/

theorem u6_leInt_leBytes (k : ℕ) (n : ℤ) : Rs.leInt (Rs.leBytes k n).toArray = n % 256 ^ k := by
  induction k generalizing n with
  | zero => simp [Rs.leBytes, Rs.leInt]
  | succ k ih =>
    have h : Rs.leInt (Rs.leBytes (k + 1) n).toArray = n % 256 + 256 * Rs.leInt (Rs.leBytes k (n / 256)).toArray := by
      simp [Rs.leBytes, Rs.leInt]
    rw [h, ih, pow_succ, mul_comm ((256 : ℤ) ^ k), Int.emod_def n, Int.emod_def (n / 256), Int.emod_def n (256 * 256 ^ k),
      Int.ediv_ediv_of_nonneg (by norm_num)]
    ring

theorem u6_leBytes_length (k : ℕ) (n : ℤ) : (Rs.leBytes k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [Rs.leBytes, ih]

theorem u6_bytes_loop (l : List ℤ) (n : ℤ) (out : Array ℤ) (h : 0 ≤ n) (body : ℤ → ℤ × Array ℤ → Id (ForInStep (ℤ × Array ℤ)))
    (hb : ∀ i s, body i s = .yield (Int.tdiv s.1 256, s.2.push (Rs.wrapU 8 (Int.tmod s.1 256)))) :
    (forIn (m := Id) l (n, out) body).2 = out ++ (Rs.leBytes l.length n).toArray := by
  induction l generalizing n out with
  | nil => simp [Rs.leBytes]; rfl
  | cons a l ih =>
    rw [List.forIn_cons, hb]
    refine (ih (Int.tdiv n 256) _ (Int.tdiv_nonneg h (by norm_num))).trans ?_
    rw [Int.tdiv_eq_ediv_of_nonneg h, Int.tmod_eq_emod_of_nonneg h]
    have : Rs.wrapU 8 (n % 256) = n % 256 := by unfold Rs.wrapU; norm_num
    simp [Rs.leBytes, this]

/-- The bits of the `f32` that holds the number of a `f64` whose bits are given. -/
def u6_single_bits (bits : ℤ) : ℤ :=
  let sign := Rs.shr bits 63
  let exponent := Int.tmod (Rs.shr bits 52) 2048
  let fraction := Int.tmod (Rs.shr bits 29) 8388608
  if exponent = 2047 then sign * 2147483648 + 2139095040 + (if Int.tmod bits 4503599627370496 = 0 then 0 else 4194304)
  else if exponent < 897 then sign * 2147483648 else sign * 2147483648 + (exponent - 896) * 8388608 + fraction

theorem u6_number_bytes (v : α) (h : 0 ≤ Num.toBits v) : Gen.outside.number_bytes v = (Rs.leBytes 8 (Num.toBits v)).toArray := by
  unfold Gen.outside.number_bytes
  dsimp only
  rw [← Array.forIn_toList]
  refine (u6_bytes_loop (Rs.rangeI 0 8).toList (Num.toBits v) #[] h _ (fun _ _ => rfl)).trans ?_
  simp [Rs.rangeI]

theorem u6_single_bytes (v : α) (h : 0 ≤ u6_single_bits (Num.toBits v)) : Gen.outside.single_bytes v = (Rs.leBytes 4 (u6_single_bits (Num.toBits v))).toArray := by
  unfold Gen.outside.single_bytes
  dsimp only
  rw [← Array.forIn_toList]
  refine (u6_bytes_loop (Rs.rangeI 0 4).toList (u6_single_bits (Num.toBits v)) #[] h _ (fun _ _ => rfl)).trans ?_
  simp [Rs.rangeI]

theorem u6_single_eq (bits : ℤ) (h0 : 0 ≤ bits) : u6_single_bits bits =
    if bits / 4503599627370496 % 2048 = 2047 then bits / 9223372036854775808 * 2147483648 + 2139095040 + (if Int.tmod bits 4503599627370496 = 0 then 0 else 4194304)
    else if bits / 4503599627370496 % 2048 < 897 then bits / 9223372036854775808 * 2147483648
      else bits / 9223372036854775808 * 2147483648 + (bits / 4503599627370496 % 2048 - 896) * 8388608 + bits / 536870912 % 8388608 := by
  have s1 : Rs.shr bits 63 = bits / 9223372036854775808 := by simp [Rs.shr]
  have s2 : Rs.shr bits 52 = bits / 4503599627370496 := by simp [Rs.shr]
  have s3 : Rs.shr bits 29 = bits / 536870912 := by simp [Rs.shr]
  unfold u6_single_bits
  dsimp only
  rw [s1, s2, s3, Int.tmod_eq_emod_of_nonneg (by omega : 0 ≤ bits / 4503599627370496), Int.tmod_eq_emod_of_nonneg (by omega : 0 ≤ bits / 536870912)]

/-- The exponent of the bits is one a number of 32 bits can have, zero, infinity and `NaN` included. -/
def U6Short (bits : ℤ) : Prop := 0 ≤ bits ∧ bits < 2 ^ 64 ∧ (bits / 2 ^ 52 % 2048 ≤ 1150 ∨ bits / 2 ^ 52 % 2048 = 2047)

theorem u6_single_range (bits : ℤ) (h : U6Short bits) : 0 ≤ u6_single_bits bits ∧ u6_single_bits bits < 2 ^ 32 := by
  obtain ⟨h0, h1, h2⟩ := h
  rw [u6_single_eq bits h0]
  norm_num only at h1 h2
  split
  · split <;> omega
  · split <;> omega

/-- A number that an `f32` holds exactly and whose size is between 2^-126 and 2^128 keeps its value when the model writes it on four bytes: the bits of the short form denote the same real number
as the bits of the long one. -/
theorem u6_single_value (bits : ℤ) (h0 : 0 ≤ bits) (h1 : bits < 2 ^ 64) (hl : 897 ≤ bits / 2 ^ 52 % 2048) (hh : bits / 2 ^ 52 % 2048 ≤ 1150) (hz : bits % 2 ^ 29 = 0) :
    (Num.ofBits32 (u6_single_bits bits) : ℝ) = Num.ofBits bits := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have e : u6_single_bits (n : ℤ) = ((n / 2 ^ 63 * 2 ^ 31 + (n / 2 ^ 52 % 2048 - 896) * 2 ^ 23 + n / 2 ^ 29 % 2 ^ 23 : ℕ) : ℤ) := by
    rw [u6_single_eq _ h0, ite_eq_right (by omega), ite_eq_right (by omega)]
    omega
  rw [e]
  show Real'.ofBits 23 127 _ = Real'.ofBits 52 1023 _
  unfold Real'.ofBits
  dsimp only
  simp only [Int.toNat_natCast]
  generalize hm : n / 2 ^ 63 * 2 ^ 31 + (n / 2 ^ 52 % 2048 - 896) * 2 ^ 23 + n / 2 ^ 29 % 2 ^ 23 = m
  have a1 : m % 2 ^ 23 = n / 2 ^ 29 % 2 ^ 23 := by omega
  have a2 : m / 2 ^ 23 % (2 * 127 + 2) = n / 2 ^ 52 % 2048 - 896 := by omega
  have a3 : m / 2 ^ 23 / (2 * 127 + 2) % 2 = n / 2 ^ 52 / (2 * 1023 + 2) % 2 := by omega
  have a4 : n % 2 ^ 52 = 2 ^ 29 * (n / 2 ^ 29 % 2 ^ 23) := by omega
  have a5 : n / 2 ^ 52 % (2 * 1023 + 2) = n / 2 ^ 52 % 2048 := rfl
  simp only [a1, a2, a3, a4, a5]
  have b1 : 897 ≤ n / 2 ^ 52 % 2048 := by omega
  generalize n / 2 ^ 52 % 2048 = x at *
  generalize n / 2 ^ 29 % 2 ^ 23 = y at *
  rw [ite_eq_right (show ¬ x - 896 = 0 by omega), ite_eq_right (show ¬ x = 0 by omega)]
  obtain ⟨x, rfl⟩ : ∃ z, x = z + 896 := ⟨x - 896, by omega⟩
  have p : (2 : ℝ) ^ (((x + 896 : ℕ) : ℤ) - (1023 : ℕ) - (52 : ℕ)) * 2 ^ 29 = 2 ^ (((x + 896 - 896 : ℕ) : ℤ) - (127 : ℕ) - (23 : ℕ)) := by
    rw [Nat.add_sub_cancel, show (2 : ℝ) ^ 29 = 2 ^ (29 : ℤ) from (zpow_ofNat _ _).symm, ← zpow_add₀ (by norm_num)]
    refine congrArg (fun k : ℤ => (2 : ℝ) ^ k) ?_
    push_cast
    ring
  rw [← p]
  push_cast
  ring

theorem u6_four {β : Type} (a b c d : Array β) (ha : a.size = 4) (hb : b.size = 4) (hc : c.size = 4) (hd : d.size = 4) :
    Rs.slice (a ++ b ++ c ++ d) 0 4 = a ∧ Rs.slice (a ++ b ++ c ++ d) 4 8 = b ∧ Rs.slice (a ++ b ++ c ++ d) 8 12 = c ∧ Rs.slice (a ++ b ++ c ++ d) 12 16 = d := by
  have e : ∀ (x : Array β) (i j : ℕ), j ≤ i → x.extract i j = #[] := fun x i j h => Array.eq_empty_of_size_eq_zero (by simp; omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Rs.slice, Array.extract_append, ha, hb, hc, Array.extract_eq_self_of_le]
  · simp [Rs.slice, Array.extract_append, ha, hb, hc, Array.extract_eq_self_of_le]
  · simp [Rs.slice, Array.extract_append, ha, hb, hc, Array.extract_eq_self_of_le]
  · simp [Rs.slice, Array.extract_append, ha, hb, hc, hd, Array.extract_eq_self_of_le, e]

theorem u6_two {β : Type} (a b : Array β) (ha : a.size = 8) (hb : b.size = 8) :
    Rs.slice (a ++ b) 0 8 = a ∧ Rs.slice (a ++ b) 8 16 = b := by
  refine ⟨?_, ?_⟩
  · simp [Rs.slice, Array.extract_append, ha, Array.extract_eq_self_of_le]
  · simp [Rs.slice, Array.extract_append, ha, hb, Array.extract_eq_self_of_le]

/-- The 16 bytes the device gets for a point are read back as two numbers: in 64 bits, those with the bits of the point; in double-float, for each axis, the sum of its two parts as they are
written on four bytes. `toBits` has no value in Lean: the bits are supposed to be 64, and those of a part to be of a number that 32 bits hold. -/
theorem u6_encode_decode (a b : α) (ha : 0 ≤ Num.toBits a ∧ Num.toBits a < 2 ^ 64) (hb : 0 ≤ Num.toBits b ∧ Num.toBits b < 2 ^ 64)
    (hp : ∀ v ∈ [(split a).1, (split a).2, (split b).1, (split b).2], U6Short (Num.toBits v)) :
    let word := fun v : α => (Num.ofBits32 (u6_single_bits (Num.toBits v)) : α)
    (encode .Float64 #[a, b]).size = 16 ∧ (encode .DoubleFloat #[a, b]).size = 16 ∧
      decode .Float64 (encode .Float64 #[a, b]) = #[(Num.ofBits (Num.toBits a) : α), Num.ofBits (Num.toBits b)] ∧
      decode .DoubleFloat (encode .DoubleFloat #[a, b]) = #[word (split a).1 + word (split a).2, word (split b).1 + word (split b).2] := by
  dsimp only
  have single : ∀ v ∈ [(split a).1, (split a).2, (split b).1, (split b).2], (Gen.outside.single_bytes v).size = 4 ∧ Rs.leInt (Gen.outside.single_bytes v) = u6_single_bits (Num.toBits v) := by
    intro v hv
    obtain ⟨r0, r1⟩ := u6_single_range _ (hp v hv)
    rw [u6_single_bytes v r0]
    refine ⟨u6_leBytes_length 4 _, ?_⟩
    rw [u6_leInt_leBytes, Int.emod_eq_of_lt r0 (by norm_num at r1 ⊢; exact r1)]
  have double : ∀ v : α, 0 ≤ Num.toBits v ∧ Num.toBits v < 2 ^ 64 → (Gen.outside.number_bytes v).size = 8 ∧ Rs.leInt (Gen.outside.number_bytes v) = Num.toBits v := by
    intro v hv
    rw [u6_number_bytes v hv.1]
    refine ⟨u6_leBytes_length 8 _, ?_⟩
    rw [u6_leInt_leBytes, Int.emod_eq_of_lt hv.1 (by have := hv.2; norm_num at this ⊢; exact this)]
  have e1 : encode .Float64 #[a, b] = Gen.outside.number_bytes a ++ Gen.outside.number_bytes b := rfl
  have e2 : encode .DoubleFloat #[a, b] = Gen.outside.single_bytes (split a).1 ++ Gen.outside.single_bytes (split a).2 ++ Gen.outside.single_bytes (split b).1 ++ Gen.outside.single_bytes (split b).2 := by
    unfold encode
    dsimp only
    rw [← Array.forIn_toList]
    simp only [List.forIn_cons, List.forIn_nil]
    show #[] ++ Gen.outside.single_bytes (split a).1 ++ Gen.outside.single_bytes (split a).2 ++ Gen.outside.single_bytes (split b).1 ++ Gen.outside.single_bytes (split b).2 = _
    rw [Array.empty_append]
  obtain ⟨p1, p2⟩ := single (split a).1 (by simp)
  obtain ⟨p3, p4⟩ := single (split a).2 (by simp)
  obtain ⟨p5, p6⟩ := single (split b).1 (by simp)
  obtain ⟨p7, p8⟩ := single (split b).2 (by simp)
  obtain ⟨q1, q2⟩ := double a ha
  obtain ⟨q3, q4⟩ := double b hb
  obtain ⟨t1, t2, t3, t4⟩ := u6_four _ _ _ _ p1 p3 p5 p7
  obtain ⟨t5, t6⟩ := u6_two _ _ q1 q3
  rw [e1, e2]
  refine ⟨by simp [q1, q3], by simp [p1, p3, p5, p7], ?_, ?_⟩
  · unfold decode
    simp only [t5, t6, q2, q4]
  · unfold decode
    simp only [mul_zero, mul_one, zero_add]
    norm_num only
    simp only [t1, t2, t3, t4, p2, p4, p6, p8]


/-! ## The numbers of the shader text -/

/-- By definition: a number is cut into the nearest number of 32 bits and what is left, itself rounded to 32 bits; a double-double into three such parts, the low half entering the last. -/
theorem u6_split (v high low : α) :
    split v = (Num.toF32 v, Num.toF32 (v - Num.toF32 v)) ∧
      split3 high low = (Num.toF32 high, Num.toF32 (high - Num.toF32 high), Num.toF32 (high - Num.toF32 high - Num.toF32 (high - Num.toF32 high) + low)) :=
  ⟨rfl, rfl⟩

/-- On real numbers, where rounding to 32 bits does nothing, the parts add back to the whole. -/
theorem u6_split_sum (v high low : ℝ) :
    (split v).1 + (split v).2 = v ∧ (split3 high low).1 + (split3 high low).2.1 + (split3 high low).2.2 = high + low := by
  constructor
  · show v + (v - v) = v; ring
  · show high + (high - high) + ((high - high) - (high - high) + low) = high + low; ring

/-- The product of the integers from 1 to `n` is `n!`, and 1 for zero. -/
theorem u6_factorial (n : ℕ) : (factorial (n : ℤ) : ℝ) = n.factorial := by
  unfold factorial Rs.rangeI
  have : ((n : ℤ) + 1 - 1).toNat = n := by omega
  rw [this]
  clear this
  induction n with
  | zero => rw [show Array.range 0 = #[] from rfl, Array.map_empty, Array.map_empty, Array.foldl_empty]; show (1.0 : ℝ) = ((Nat.factorial 0 : ℕ) : ℝ); norm_num
  | succ n ih =>
    rw [Array.range_succ, Array.map_append, Array.map_append, Array.foldl_append, ih, Nat.factorial_succ]
    simp only [num_ofInt, List.map_toArray, List.map_cons, List.map_nil, List.foldl_toArray, List.foldl_cons, List.foldl_nil]
    push_cast
    ring

/-- By definition: the three shader functions that read and write a point, for each way to hold a number: two `f32` of a `vec4`, or an `f64` at the places `2 i` and `2 i + 1`. -/
theorem u6_precision_io :
    precision_io (α := α) .DoubleFloat =
        "fn load_a(i: u32) -> R { let p = IN[i]; return DF(p.x, p.y); }\nfn load_b(i: u32) -> R { let p = IN[i]; return DF(p.z, p.w); }\nfn store(i: u32, v: PR) { OUT[i] = vec4<f32>(v.a.hi, v.a.lo, v.b.hi, v.b.lo); }\n" ∧
      precision_io (α := α) .Float64 =
        "fn load_a(i: u32) -> R { return IN[2u * i]; }\nfn load_b(i: u32) -> R { return IN[2u * i + 1u]; }\nfn store(i: u32, v: PR) { OUT[2u * i] = v.a; OUT[2u * i + 1u] = v.b; }\n" := by
  exact ⟨rfl, rfl⟩

/-! ## The processor does the work instead -/

/-- Every point on the processor: the answer of `fill_array`, its error included; the report then counts all the points as done there and keeps the first reason. -/
theorem u6_all_on_cpu (proj : Proj α) (points : Array (α × α)) (direction : Direction) (report : GpuReport) (why : Fallback) :
    all_on_cpu proj points direction report why = Except.map (fun r => ((r.1, ⟨report.gpu_points, report.cpu_points + points.size, some (report.fallback.getD why)⟩), r.2)) (proj.fill_array points direction) := by
  unfold all_on_cpu
  dsimp only
  cases proj.fill_array points direction with
  | error e => rfl
  | ok r => rcases report with ⟨a, b, _ | c⟩ <;> rfl

/-- One block on the processor. A number the caller's type cannot hold does not stop the work: the first such error is kept, and the model then shows the block as it was before.
The call fails exactly when `fill_array` fails with any other error, and with that error. -/
theorem u6_cpu_block (proj : Proj α) (window : Array (α × α)) (direction : Direction) (kept : Option ProjError) :
    (∀ a b, proj.fill_array window direction = .ok (a, b) → cpu_block proj window direction kept = .ok (b, kept)) ∧
      (proj.fill_array window direction = .error .FloatConversion → cpu_block proj window direction kept = .ok (window, some (kept.getD .FloatConversion))) ∧
      ∀ e, cpu_block proj window direction kept = .error e ↔ proj.fill_array window direction = .error e ∧ e ≠ .FloatConversion := by
  unfold cpu_block
  dsimp only
  cases h : proj.fill_array window direction with
  | ok r =>
    refine ⟨fun a b hr => ?_, fun hr => by simp at hr, fun e => ⟨fun hr => ?_, fun hr => by simp at hr⟩⟩
    · injection hr with hr; subst hr; rfl
    · cases hr
  | error x =>
    refine ⟨fun a b hr => by simp at hr, fun hr => ?_, fun e => ?_⟩
    · injection hr with hr; subst hr
      cases kept <;> rfl
    · cases x <;> simp [Except.map, throw, throwThe, MonadExceptOf.throw] <;> (first | (intro h; subst h; simp) | exact ⟨fun c => (by cases c), fun c => absurd c.1.symm c.2⟩)

end ProjModel.U6Gpu
