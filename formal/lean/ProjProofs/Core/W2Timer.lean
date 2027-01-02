import ProjProofs.Core.U6Gpu
import ProjProofs.Core.W2Wire
import ProjModel.Gen.bin.bench_main.libproj_timer

/-! # The program that times the C library: what it is told, and how its answer is read -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ProjModel.W2Timer

open LotC W2Wire Gen.bin.bench_main.libproj_timer

variable {α : Type} [Num α]

/-- The points on the wire: x then y of each one, eight bytes each. -/
def w2_wire (points : Array (α × α)) : Array Int :=
  (points.toList.flatMap fun p => (Gen.outside.number_bytes (α := α) p.1).toList ++ (Gen.outside.number_bytes (α := α) p.2).toList).toArray

/-- What is written for a command: its line, then the points. -/
def w2_order (command : String) (points : Array (α × α)) : Array Int := Rs.bytes (command ++ "\n") ++ w2_wire (α := α) points

/-- The whole of `ask`: one write with the line of the command and the points, one line read back, and the numbers after `ok `. Rust panics where the write
or the read fails, where the line does not begin with `ok `, and where a word is no number; the model goes on there with nothing in their place. -/
theorem w2_ask (t : Timer) (command : String) (points : Array (α × α)) :
    Timer.ask (α := α) t command points =
      (let wire := w2_wrote t.child (w2_order (α := α) command points)
       match wire.read_line (α := α) "" with
       | .ok (_, after, line) => ((Rs.words ((Rs.stripPrefix line (Rs.pStr "ok ")).getD default)).map fun word => (Rs.parseF word : Except Unit α).toOption.getD default, ⟨after⟩)
       | .error _ => ((Rs.words ((Rs.stripPrefix "" (Rs.pStr "ok ")).getD default)).map fun word => (Rs.parseF word : Except Unit α).toOption.getD default, ⟨wire⟩)) := by
  have loop : ∀ (l : List (α × α)) (b : Array Int) (f : α × α → Array Int → Id (ForInStep (Array Int))),
      (∀ p b, f p b = .yield (b ++ Gen.outside.number_bytes (α := α) p.1 ++ Gen.outside.number_bytes (α := α) p.2)) →
      Id.run (forIn l b f) = b ++ w2_wire (α := α) l.toArray := by
    intro l
    induction l with
    | nil => intro b f hf; simp [w2_wire]
    | cons p l ih =>
      intro b f hf
      rw [List.forIn_cons, hf]
      show Id.run (forIn l _ f) = _
      rw [ih _ f hf, ← Array.toList_inj]
      simp [w2_wire]
  unfold Timer.ask
  dsimp only [id_pure, id_run]
  have e := loop points.toList (Rs.bytes (command ++ "\n")) _ (fun _ _ => rfl)
  rw [Array.forIn_toList] at e
  refine (w2_go e).trans ?_
  rw [w2_write]
  unfold w2_wrote w2_order
  by_cases h : w2_goes t.child (Rs.bytes (command ++ "\n") ++ w2_wire (α := α) points)
  · simp only [Array.toArray_toList, ite_eq_left h]
    cases (w2_put t.child (Rs.bytes (command ++ "\n") ++ w2_wire (α := α) points)).read_line (α := α) "" <;> rfl
  · simp only [Array.toArray_toList, ite_eq_right h]
    cases t.child.read_line (α := α) "" <;> rfl

/-- When the write goes through, the program has got all of the command and the points, in one piece and nothing else. -/
theorem w2_ask_sent (t : Timer) (command : String) (points : Array (α × α)) (h : w2_goes t.child (w2_order (α := α) command points)) :
    (Timer.ask (α := α) t command points).2.child.sent.bytes = t.child.sent.bytes ++ w2_order (α := α) command points := by
  rw [w2_ask]
  unfold w2_wrote
  rw [ite_eq_left h]
  dsimp only
  cases e : (w2_put t.child (w2_order (α := α) command points)).read_line (α := α) "" with
  | error _ => rfl
  | ok r =>
    obtain ⟨n, after, line⟩ := r
    exact congrArg Gen.outside.Sink.bytes (w2_line_same _ _ _ _ _ e).2.1

/-- Sixteen bytes for each point, and the point `k` begins at the byte 16 k: x is there and y eight bytes on. -/
theorem w2_wire_get (points : Array (α × α)) (wide : ∀ p ∈ points, (0 ≤ Num.toBits p.1 ∧ Num.toBits p.1 < 2 ^ 64) ∧ 0 ≤ Num.toBits p.2 ∧ Num.toBits p.2 < 2 ^ 64) :
    (w2_wire (α := α) points).size = 16 * points.size ∧ ∀ k (h : k < points.size),
      Rs.slice (w2_wire (α := α) points) (16 * k) (16 * k + 8) = Gen.outside.number_bytes points[k].1 ∧
      Rs.slice (w2_wire (α := α) points) (16 * k + 8) (16 * k + 8 + 8) = Gen.outside.number_bytes points[k].2 := by
  have double : ∀ v : α, 0 ≤ Num.toBits v ∧ Num.toBits v < 2 ^ 64 → (Gen.outside.number_bytes v).toList.length = 8 := by
    intro v hv
    rw [U6Gpu.u6_number_bytes v hv.1]
    simp [Rs.leBytes]
  obtain ⟨l⟩ := points
  unfold w2_wire
  simp only [List.mem_toArray] at wide
  have key : ∀ (l : List (α × α)), (∀ p ∈ l, (0 ≤ Num.toBits p.1 ∧ Num.toBits p.1 < 2 ^ 64) ∧ 0 ≤ Num.toBits p.2 ∧ Num.toBits p.2 < 2 ^ 64) →
      (l.flatMap fun p => (Gen.outside.number_bytes (α := α) p.1).toList ++ (Gen.outside.number_bytes (α := α) p.2).toList).length = 16 * l.length ∧
      ∀ k (h : k < l.length),
        ((l.flatMap fun p => (Gen.outside.number_bytes (α := α) p.1).toList ++ (Gen.outside.number_bytes (α := α) p.2).toList).drop (16 * k)).take 8 = (Gen.outside.number_bytes l[k].1).toList ∧
        ((l.flatMap fun p => (Gen.outside.number_bytes (α := α) p.1).toList ++ (Gen.outside.number_bytes (α := α) p.2).toList).drop (16 * k + 8)).take 8 = (Gen.outside.number_bytes l[k].2).toList := by
    intro l
    induction l with
    | nil => intro _; exact ⟨rfl, fun k h => by simp at h⟩
    | cons p l ih =>
      intro w
      obtain ⟨i1, i2⟩ := ih fun q hq => w q (by simp [hq])
      have a := double p.1 (w p (by simp)).1
      have b := double p.2 (w p (by simp)).2
      rw [List.flatMap_cons]
      refine ⟨by rw [List.length_append, List.length_append, i1, a, b, List.length_cons]; ring, ?_⟩
      intro k h
      cases k with
      | zero =>
        rw [List.append_assoc]
        refine ⟨by rw [Nat.mul_zero, List.drop_zero, ← a, List.take_left']; rfl; rfl, ?_⟩
        rw [Nat.mul_zero, Nat.zero_add, List.drop_append_of_le_length (by omega), ← a, List.drop_length, List.nil_append, a, ← b, List.take_left']
        rfl
        rfl
      | succ k =>
        have hk : k < l.length := by simpa using h
        have e : ∀ m, ((Gen.outside.number_bytes (α := α) p.1).toList ++ (Gen.outside.number_bytes (α := α) p.2).toList).length + m = 16 + m := by
          intro m; rw [List.length_append, a, b]
        have := i2 k hk
        rw [show 16 * (k + 1) = 16 + 16 * k by ring, show 16 + 16 * k + 8 = 16 + (16 * k + 8) by ring, ← e, ← e, List.drop_length_add_append, List.drop_length_add_append]
        exact this
  obtain ⟨k1, k2⟩ := key l wide
  refine ⟨by simpa using k1, fun k h => ?_⟩
  have := k2 k (by simpa using h)
  have cut : ∀ (a : List Int) (i : Nat), Rs.slice a.toArray (i : Int) ((i : Int) + 8) = ((a.drop i).take 8).toArray := by
    intro a i
    unfold Rs.slice
    rw [← Array.toList_inj]
    simp only [List.extract_toArray, List.extract_eq_take_drop]
    congr 2
    omega
  have c1 := cut (l.flatMap fun p => (Gen.outside.number_bytes (α := α) p.1).toList ++ (Gen.outside.number_bytes (α := α) p.2).toList) (16 * k)
  have c2 := cut (l.flatMap fun p => (Gen.outside.number_bytes (α := α) p.1).toList ++ (Gen.outside.number_bytes (α := α) p.2).toList) (16 * k + 8)
  push_cast at c1 c2
  exact ⟨by rw [c1, this.1]; simp, by rw [c2, this.2]; simp⟩

/-- `points` reads sixteen bytes for each point, no more, and the point `k` is written from the byte 16 k: x, then y eight bytes on, each with its low byte
first. Rust panics where so many bytes do not come. -/
theorem w2_points (t : Timer) (count : Nat) (got : Array Int) (after : Gen.outside.Stream)
    (h : t.child.read_exact_len (α := α) ((count : Int) * 16) = .ok (got, after)) :
    Timer.points (α := α) t count =
      ((Array.range count).map fun k : Nat => ((Num.ofBits (Rs.leInt (Rs.slice got (16 * k) (16 * k + 8))) : α), Num.ofBits (Rs.leInt (Rs.slice got (16 * k + 8) (16 * k + 8 + 8)))),
        ⟨after⟩) := by
  unfold Timer.points
  dsimp only [id_pure, id_run]
  rw [h]
  refine Prod.ext ?_ rfl
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [Array.getElem_map, rangeI_get, Array.getElem_range, zero_add]
    rfl

/-- What is written for some points and read back as `points` reads it is these points, each number made again from its own 64 bits. -/
theorem w2_points_back (t : Timer) (points : Array (α × α)) (after : Gen.outside.Stream)
    (wide : ∀ p ∈ points, (0 ≤ Num.toBits p.1 ∧ Num.toBits p.1 < 2 ^ 64) ∧ 0 ≤ Num.toBits p.2 ∧ Num.toBits p.2 < 2 ^ 64)
    (h : t.child.read_exact_len (α := α) ((points.size : Int) * 16) = .ok (w2_wire (α := α) points, after)) :
    (Timer.points (α := α) t points.size).1 = points.map fun p => ((Num.ofBits (Num.toBits p.1) : α), Num.ofBits (Num.toBits p.2)) := by
  have double : ∀ v : α, 0 ≤ Num.toBits v ∧ Num.toBits v < 2 ^ 64 → Rs.leInt (Gen.outside.number_bytes v) = Num.toBits v := by
    intro v hv
    rw [U6Gpu.u6_number_bytes v hv.1]
    rw [U6Gpu.u6_leInt_leBytes, Int.emod_eq_of_lt hv.1 (by have := hv.2; norm_num at this ⊢; exact this)]
  rw [w2_points t points.size _ after h]
  apply Array.ext
  · simp
  · intro k h1 h2
    have hk : k < points.size := by simpa using h2
    have w := wide points[k] (Array.getElem_mem hk)
    have g := (w2_wire_get points wide).2 k hk
    simp only [Array.getElem_map, Array.getElem_range]
    rw [g.1, g.2, double _ w.1, double _ w.2]

/-- By definition: what each question writes. `facade` and `billion` read two times then as many points as they sent, `pipeline` one time. -/
theorem w2_questions (t : Timer) (frm dst definition : String) (total : Int) (points : Array (α × α)) :
    Timer.facade (α := α) t frm dst points =
      (let told := Timer.ask (α := α) t ("facade " ++ toString (Int.ofNat points.size) ++ " " ++ frm ++ " " ++ dst) points
       let images := Timer.points (α := α) told.2 points.size
       ((Rs.idx told.1 0, Rs.idx told.1 1, images.1), images.2)) ∧
    Timer.billion (α := α) t frm dst total points =
      (let told := Timer.ask (α := α) t ("billion " ++ toString (Int.ofNat points.size) ++ " " ++ toString total ++ " " ++ frm ++ " " ++ dst) points
       let images := Timer.points (α := α) told.2 points.size
       ((Rs.idx told.1 0, Rs.idx told.1 1, images.1), images.2)) ∧
    Timer.pipeline (α := α) t definition .Check points =
      (let told := Timer.ask (α := α) t ("pipeline " ++ toString (Int.ofNat points.size) ++ " 1 " ++ definition) points
       (Rs.idx told.1 0, told.2)) ∧
    Timer.pipeline (α := α) t definition .Skip points =
      (let told := Timer.ask (α := α) t ("pipeline " ++ toString (Int.ofNat points.size) ++ " 0 " ++ definition) points
       (Rs.idx told.1 0, told.2)) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · unfold Timer.pipeline
    dsimp only [id_pure, id_run]
    rw [show "pipeline " ++ toString (Int.ofNat points.size) ++ " 1 " ++ definition = "pipeline " ++ toString (Int.ofNat points.size) ++ " " ++ toString (1 : Int) ++ " " ++ definition by
      rw [show " 1 " = " " ++ toString (1 : Int) ++ " " from rfl]; simp only [String.append_assoc]]
    rfl
  · unfold Timer.pipeline
    dsimp only [id_pure, id_run]
    rw [show "pipeline " ++ toString (Int.ofNat points.size) ++ " 0 " ++ definition = "pipeline " ++ toString (Int.ofNat points.size) ++ " " ++ toString (0 : Int) ++ " " ++ definition by
      rw [show " 0 " = " " ++ toString (0 : Int) ++ " " from rfl]; simp only [String.append_assoc]]
    rfl

/-- The program that starts is the one the build named, with no argument, and nothing is said to it yet; Rust panics where it does not start. -/
theorem w2_start (h : Rs.World.spawned ((Rs.World.builtWith "PROJ_RS_LIBPROJ_TIMER").getD "") #[] = true) :
    Timer.start (α := α) = ⟨w2_fresh ((Rs.World.builtWith "PROJ_RS_LIBPROJ_TIMER").getD "")⟩ := by
  unfold Timer.start Gen.outside.Stream.start Gen.outside.spawned
  rw [ite_eq_left h]
  rfl

/-- The end of the timer closes its input: nothing goes through any more, and what was sent stays. -/
theorem w2_drop (t : Timer) (b : Array Int) :
    ¬ w2_goes (Timer.drop (α := α) t).child b ∧ (Timer.drop (α := α) t).child.sent.bytes = t.child.sent.bytes :=
  ⟨fun h => absurd h.1 Bool.false_ne_true, rfl⟩

end ProjModel.W2Timer
