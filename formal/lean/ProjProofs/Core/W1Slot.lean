import ProjProofs.Core.U6Gpu
import ProjModel.Gen.gpu.device.s02

/-! # The buffers of a block on the device: what is written, what is sent, what is read back -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ProjModel.W1Slot

open Gen.gpu.device Gen.gpu.program Gen.gpu.shader Gen.outside

variable {α : Type} [Num α]

/-- `b` starts with `a`. -/
def Front (a b : Array ℤ) : Prop := b.extract 0 a.size = a

theorem w1_uploaded (buffer bytes : Array ℤ) (h : bytes.size ≤ buffer.size) :
    (uploaded (α := α) buffer bytes).size = buffer.size ∧ Front bytes (uploaded (α := α) buffer bytes) := by
  have e : uploaded (α := α) buffer bytes = bytes ++ buffer.extract bytes.size buffer.size := by
    unfold uploaded
    rw [if_neg (by simp; omega)]
    show bytes ++ Rs.slice buffer _ _ = _
    simp [Rs.slice]
  rw [e]
  refine ⟨by simp; omega, ?_⟩
  unfold Front
  simp [Array.extract_append]

theorem w1_sized (bytes : Array ℤ) (n : ℕ) : (sized (α := α) bytes n).size = n := by
  show (Rs.slice bytes 0 n ++ Array.replicate ((n : ℤ).toNat - bytes.size) 0).size = n
  simp [Rs.slice]
  omega

theorem w1_buffer (n : ℕ) : buffer (α := α) n = Array.replicate n 0 := by
  unfold buffer
  simp

/-- A loop that only adds at the end of a list. -/
theorem w1_append {β γ : Type} (l : List β) (g : β → Array γ) (init : Array γ) (body : β → Array γ → Id (ForInStep (Array γ)))
    (hb : ∀ w s, body w s = .yield (s ++ g w)) : forIn (m := Id) l init body = init ++ (l.toArray.map g).flatten := by
  induction l generalizing init with
  | nil => simp; rfl
  | cons a l ih =>
    rw [List.forIn_cons, hb]
    refine (ih _).trans ?_
    apply Array.toList_inj.1
    simp

/-- The four bytes of a word, lowest first. -/
def Word (w : ℤ) : Array ℤ := #[Rs.wrapU 8 (Int.tmod w 256), Rs.wrapU 8 (Int.tmod (Int.tdiv w 256) 256), Rs.wrapU 8 (Int.tmod (Int.tdiv (Int.tdiv w 256) 256) 256),
      Rs.wrapU 8 (Int.tmod (Int.tdiv (Int.tdiv (Int.tdiv w 256) 256) 256) 256)]

theorem w1_word_bytes (words : Array ℤ) : word_bytes (α := α) words = (words.map Word).flatten := by
  unfold word_bytes
  dsimp only
  rw [← Array.forIn_toList]
  have r : Rs.rangeI 0 4 = #[0, 1, 2, 3] := by apply Array.toList_inj.1; simp [Rs.rangeI, List.range_succ]
  refine (w1_append words.toList Word #[] _ (fun w s => ?_)).trans (by simp)
  rw [r]
  simp only [← Array.forIn_toList, List.forIn_cons, List.forIn_nil, pure_bind]
  show ForInStep.yield _ = _
  congr 1

theorem w1_word_size (words : Array ℤ) : (word_bytes (α := α) words).size = 4 * words.size := by
  rw [w1_word_bytes, Array.size_flatten]
  simp [Array.map_map, Function.comp_def, Array.map_const', Word]
  omega

/-! ## The bytes of a program and of points -/

/-- The bytes of a constant, in the format of the device. -/
def Constant (precision : Precision) (v : α) : Array ℤ :=
  match precision with
  | .Float64 => number_bytes v
  | .DoubleFloat => single_bytes (split v).1 ++ single_bytes (split v).2

/-- The bytes of the constants, end to end. -/
def Constants (precision : Precision) (l : Array α) : Array ℤ := (l.map (Constant precision)).flatten

/-- The bytes of words, end to end. -/
def Words (l : Array ℤ) : Array ℤ := (l.map Word).flatten

/-- The bytes of the instructions, end to end. -/
def Listing (l : Array (Array ℤ)) : Array ℤ := (l.map fun i => (i.map Word).flatten).flatten

/-- The bytes of the points `source 0`, …, `source (count - 1)`, end to end. -/
def Points (precision : Precision) (source : ℤ → Array α) (count : ℕ) : Array ℤ :=
  ((Array.range count).map fun (i : ℕ) => encode precision (source (i : ℤ))).flatten

theorem w1_push_size {β : Type} (n : ℕ) (init : β × Array ℤ) (body : ℤ → β × Array ℤ → Id (ForInStep (β × Array ℤ)))
    (hb : ∀ i s, ∃ b x, body i s = .yield (b, s.2.push x)) : (forIn (m := Id) (Rs.rangeI 0 n) init body).2.size = init.2.size + n := by
  rw [← Array.forIn_toList]
  have : ∀ (l : List ℤ) (init : β × Array ℤ), (forIn (m := Id) l init body).2.size = init.2.size + l.length := by
    intro l
    induction l with
    | nil => intro init; rfl
    | cons a l ih =>
      intro init
      obtain ⟨b, x, h⟩ := hb a init
      rw [List.forIn_cons, h]
      refine (ih _).trans ?_
      simp
      omega
  rw [this]
  simp [Rs.rangeI]

theorem w1_number_size (v : α) : (number_bytes v).size = 8 :=
  (w1_push_size 8 (Num.toBits v, #[]) _ (fun i s => ⟨_, _, rfl⟩)).trans (by simp)

theorem w1_single_size (v : α) : (single_bytes v).size = 4 := by
  unfold single_bytes
  dsimp only
  exact (w1_push_size 4 _ _ (fun i s => ⟨_, _, rfl⟩)).trans (by simp)

theorem w1_constant_size (precision : Precision) (v : α) : (Constant precision v).size = 8 := by
  cases precision <;> simp [Constant, w1_number_size, w1_single_size]

theorem w1_flatten_size {β γ : Type} (l : Array β) (g : β → Array γ) (n : ℕ) (h : ∀ x ∈ l, (g x).size = n) : (l.map g).flatten.size = n * l.size := by
  obtain ⟨l⟩ := l
  induction l with
  | nil => simp
  | cons a l ih =>
    have e1 := h a (by simp)
    have e2 := ih (fun x hx => h x (by simp at hx ⊢; exact Or.inr hx))
    simp only [List.map_toArray, List.map_cons, Array.size_flatten, List.size_toArray, List.length_cons, List.sum_toArray, List.sum_cons] at e2 ⊢
    rw [e1, e2, Nat.mul_succ]
    omega

theorem w1_constants_size (precision : Precision) (l : Array α) : (Constants precision l).size = 8 * l.size :=
  w1_flatten_size l _ 8 (fun x _ => w1_constant_size precision x)

theorem w1_instructions_size (l : Array (Array ℤ)) (h : ∀ i ∈ l, i.size = 4) : (Listing l).size = 16 * l.size :=
  w1_flatten_size l _ 16 (fun x hx => by rw [w1_flatten_size x Word 4 (fun _ _ => rfl), h x hx])

theorem w1_encode_size (precision : Precision) (p : Array α) : (encode precision p).size = 16 := by
  cases precision with
  | Float64 =>
    show (number_bytes _ ++ number_bytes _).size = 16
    simp [w1_number_size]
  | DoubleFloat =>
    unfold encode
    dsimp only
    simp only [← Array.forIn_toList, List.forIn_cons, List.forIn_nil, pure_bind]
    show (#[] ++ single_bytes _ ++ single_bytes _ ++ single_bytes _ ++ single_bytes _).size = 16
    simp [w1_single_size]

theorem w1_points_size (precision : Precision) (source : ℤ → Array α) (count : ℕ) : (Points precision source count).size = 16 * count := by
  unfold Points
  rw [w1_flatten_size _ _ 16 (fun x _ => w1_encode_size precision _)]
  simp

theorem w1_fill (link : Link) (bytes : Array ℤ) (source : ℤ → Array α) (count : ℕ) : fill link bytes source count = Points link.precision source count := by
  unfold fill
  dsimp only
  rw [← Array.forIn_toList]
  refine (w1_append (Rs.rangeI 0 count).toList (fun i => encode link.precision (source i)) #[] _ (fun w s => rfl)).trans ?_
  unfold Points Rs.rangeI
  apply Array.toList_inj.1
  simp [Function.comp_def]

end ProjModel.W1Slot
