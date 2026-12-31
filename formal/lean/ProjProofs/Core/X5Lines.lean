import ProjProofs.LemmasC
import ProjModel.Gen.bin.cs2cs

/-! # `cs2cs`: a line is answered as if it were alone -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.X5Lines

open ProjModel Gen.bin.cs2cs Gen.outside

variable {α : Type} [Num α]

/-- What the engine gives for a point, or its refusal, without the messages. -/
private def x5_point (e : Engine α) (x y z t : α) (used : Bool) (err : Sink) : Except Unit (α × α × α) :=
  Except.map (fun r => r.1) (Except.mapError (fun r => r.1) (Engine.apply (α := α) e x y z t used err))

private theorem x5_point_alone (e : Engine α) (x y z t : α) (used used' : Bool) (err err' : Sink) : x5_point e x y z t used err = x5_point e x y z t used' err' := by
  unfold x5_point Engine.apply
  cases e with
  | Pair pair => dsimp only; cases SidePair.apply (α := α) pair x y z t <;> rfl
  | Pipe pipe => dsimp only; cases Gen.engine.Operation.forward (α := α) pipe.operation _ <;> rfl
  | Facade facade =>
    dsimp only
    cases facade.swap_in <;> cases facade.swap_out <;> (try simp only [Bool.false_eq_true, ite_false, ite_true]) <;>
      cases Gen.proj.Proj.convert_xyz (α := α) facade.proj _ _ z <;> rfl
  | Failing message => rfl
  | LoggedFailing failing =>
    dsimp only
    cases failing.log.first_use <;> cases used <;> cases used' <;> rfl
  | Logged logged =>
    dsimp only
    cases logged.log.first_use <;> cases used <;> cases used' <;> cases Gen.engine.Operation.forward (α := α) logged.pipe.operation _ <;> rfl
  | Alternatives alternatives =>
    dsimp only
    have loop : ∀ (l : Array Gen.iso19111.alternatives.LogLine) (e : Sink) (f : Gen.iso19111.alternatives.LogLine → Sink → Except (Unit × Bool × Sink) (ForInStep Sink)),
        (∀ a s, ∃ s', f a s = .ok (.yield s')) → ∃ r, forIn l e f = .ok r := by
      intro l e f hf
      obtain ⟨r, h, _⟩ := LotC.array_ok l e f (fun _ _ => True) trivial (fun i hi s _ => by obtain ⟨s', h⟩ := hf l[i] s; exact ⟨s', h, trivial⟩)
      exact ⟨r, h⟩
    cases Gen.iso19111.alternatives.Alternatives.forward_logged (α := α) alternatives _ _ with
    | ok r =>
      obtain ⟨c, lines⟩ := r
      dsimp only [Except.map]
      obtain ⟨r1, h1⟩ := loop lines err _ (fun a s => ⟨_, rfl⟩)
      obtain ⟨r2, h2⟩ := loop lines err' _ (fun a s => ⟨_, rfl⟩)
      erw [h1, h2]
      rfl
    | error q =>
      dsimp only [Except.map]
      cases q <;> rfl
  | Unavailable => rfl

/-- The bytes of a run of `emit_line` on one line and on nothing else. -/
def x5_answer (job : Job α) (slot : LineSlot) (line : String) : Array Int :=
  (emit_line (α := α) line slot job false ⟨#[], true⟩ ⟨#[], true⟩).2.1.bytes

/-- The text of a line that is no comment, once the engine has answered. -/
private def x5_text (job : Job α) (logical : String) : String :=
  let parsed := parse_point (α := α) logical (if job.degree_in = true then .Dms else .Decimal) (if job.reverse_in = true then .Reversed else .Forward)
  let drawn : Drawn α := if parsed.bad = true then .Failed parsed.z else
    match x5_point job.engine parsed.x parsed.y (Gen.height_axis.HeightAxis.apply (α := α) job.heights.1 parsed.z) (job.epoch.getD parsed.t) false ⟨#[], true⟩ with
    | .ok (x, y, z) => .Value (x * job.dst_to_degrees) (y * job.dst_to_degrees) (Gen.height_axis.HeightAxis.apply (α := α) job.heights.2 z)
    | .error _ => .Failed Num.infinity
  render_point (α := α) job drawn (Rs.sliceStr logical 0 parsed.tail) (Rs.sliceStr logical parsed.tail (Rs.slen logical))

private def x5_logical (line : String) (slot : LineSlot) : String :=
  match slot with | .First => (Rs.stripPrefix line (Rs.pChar '\uFEFF')).getD line | .Later => line

private theorem x5_emit (line : String) (slot : LineSlot) (job : Job α) (used : Bool) (b : Array Int) (err : Sink) :
    (emit_line (α := α) line slot job used ⟨b, true⟩ err).2.1 = ⟨b ++ Rs.bytes ((if Rs.startsWith (x5_logical line slot) (Rs.pChar job.tag) = true then line else x5_text job (x5_logical line slot)) ++ "\n"), true⟩ := by
  have hw : ∀ (b c : Array Int), Sink.write_all (α := α) ⟨b, true⟩ c = .ok ⟨b ++ c, true⟩ := fun b c => rfl
  have hl : ∀ {β : Type} (k : String → β), (if (match slot with | .First => true | _ => false) = true then
      (match Rs.stripPrefix line (Rs.pChar '\uFEFF') with | some rest => k rest | _ => k line) else k line) = k (x5_logical line slot) := by
    intro β k
    cases slot with
    | First =>
      unfold x5_logical
      cases hq : Rs.stripPrefix line (Rs.pChar '\uFEFF') <;> simp only [ite_true, hq] <;> rfl
    | Later => rfl
  unfold emit_line
  simp only [Id.run, hw]
  erw [hl]
  generalize x5_logical line slot = logical
  by_cases hc : Rs.startsWith logical (Rs.pChar job.tag) = true
  · rw [ite_eq_left hc, ite_eq_left hc]; rfl
  rw [ite_eq_right hc, ite_eq_right hc]
  unfold x5_text
  dsimp only
  generalize parse_point (α := α) logical (if job.degree_in = true then .Dms else .Decimal) (if job.reverse_in = true then .Reversed else .Forward) = p
  by_cases hb : p.bad = true
  · simp only [hb, ite_true]
    split
    · split <;> rfl
    · rfl
  · simp only [hb, ite_false]
    have last : ∀ e : Sink, x5_point job.engine p.x p.y (Gen.height_axis.HeightAxis.apply (α := α) job.heights.1 p.z) (job.epoch.getD p.t) used e =
        x5_point job.engine p.x p.y (Gen.height_axis.HeightAxis.apply (α := α) job.heights.1 p.z) (job.epoch.getD p.t) false ⟨#[], true⟩ := fun e => x5_point_alone _ _ _ _ _ _ _ _ _
    split
    · split
      · rw [← last _]
        unfold x5_point
        generalize Engine.apply (α := α) job.engine p.x p.y _ _ used _ = r
        rcases r with ⟨_, _, _⟩ | ⟨⟨_, _, _⟩, _, _⟩ <;> rfl
      · rw [← last _]
        unfold x5_point
        generalize Engine.apply (α := α) job.engine p.x p.y _ _ used _ = r
        rcases r with ⟨_, _, _⟩ | ⟨⟨_, _, _⟩, _, _⟩ <;> rfl
    · rw [← last err]
      unfold x5_point
      generalize Engine.apply (α := α) job.engine p.x p.y _ _ used _ = r
      rcases r with ⟨_, _, _⟩ | ⟨⟨_, _, _⟩, _, _⟩ <;> rfl

/-- A line is answered as if it were alone: what `cs2cs` adds for it to its output does not depend on the lines before it, on what was written, nor on the messages. -/
theorem x5_line_alone (line : String) (slot : LineSlot) (job : Job α) (used : Bool) (out err : Sink) (ho : out.open' = true) :
    (emit_line (α := α) line slot job used out err).2.1 = ⟨out.bytes ++ x5_answer job slot line, true⟩ := by
  obtain ⟨b, o⟩ := out
  subst ho
  unfold x5_answer
  rw [x5_emit, x5_emit]
  simp

/-- The answers of the lines, in order; only the first one can carry the mark of its encoding. -/
def x5_answers (job : Job α) : ℕ → List (Except IoError String) → Array Int
  | k, .ok line :: rest => x5_answer job (if k = 0 then .First else .Later) line ++ x5_answers job (k + 1) rest
  | _, _ => #[]

private theorem x5_answers_ok (job : Job α) (l : List (Except IoError String)) (line : String) : ∀ (k : ℕ), (∀ x ∈ l, ∃ s, x = .ok s) →
    ∀ r, x5_answers job k (l ++ .ok line :: r) = x5_answers job k l ++ x5_answers job (k + l.length) (.ok line :: r) := by
  induction l with
  | nil => intro k _ r; simp [x5_answers]
  | cons a l ih =>
    intro k h r
    obtain ⟨s, rfl⟩ := h a (List.mem_cons_self)
    rw [List.cons_append, x5_answers, ih (k + 1) (fun x hx => h x (List.mem_cons_of_mem _ hx)) r]
    conv_rhs => rw [x5_answers]
    rw [List.length_cons, Array.append_assoc, show k + (l.length + 1) = k + 1 + l.length by omega]

private theorem x5_answers_stop (job : Job α) (l : List (Except IoError String)) (e : IoError) : ∀ (k : ℕ), (∀ x ∈ l, ∃ s, x = .ok s) →
    ∀ r, x5_answers job k (l ++ .error e :: r) = x5_answers job k l := by
  induction l with
  | nil => intro k _ r; simp [x5_answers]
  | cons a l ih =>
    intro k h r
    obtain ⟨s, rfl⟩ := h a (List.mem_cons_self)
    rw [List.cons_append, x5_answers, ih (k + 1) (fun x hx => h x (List.mem_cons_of_mem _ hx)) r, x5_answers]

/-- What `cs2cs` writes for a file is the answers of its lines, one after the other in their order, up to the first line that cannot be read: none is lost, none is written twice, and each is the
one the line gets alone. -/
theorem x5_file_is_its_lines (reader : File) (job : Job α) (used : Bool) (out err : Sink) (ho : out.open' = true) :
    (read_buf (α := α) reader job used out err).2.2.2.1 = ⟨out.bytes ++ x5_answers job 0 (File.lines (α := α) reader).1.toList, true⟩ := by
  unfold read_buf
  dsimp only
  generalize hl : (File.lines (α := α) reader).1 = lines
  have via : ∀ {σ β : Type} (x : Id σ) (k : σ → Id β) (G : β → Prop) (Q : σ → Prop) (_ : Q (Id.run x)) (_ : ∀ s, Q s → G (Id.run (k s))), G (Id.run (x >>= k)) := fun _ _ _ _ h g => g _ h
  refine via _ _ (fun s : Int × File × Bool × Sink × Sink => s.2.2.2.1 = ⟨out.bytes ++ x5_answers job 0 lines.toList, true⟩)
    (fun s : Option (Int × File × Bool × Sink × Sink) × Bool × Sink × Sink => (match s.1 with | some r => r.2.2.2.1 | none => s.2.2.1) = ⟨out.bytes ++ x5_answers job 0 lines.toList, true⟩)
    (LotC.array_inv _ _ _ (fun k (s : Option (Int × File × Bool × Sink × Sink) × Bool × Sink × Sink) => s.1 = none ∧ (∀ x ∈ lines.toList.take k, ∃ s, x = .ok s) ∧
      s.2.2.1 = ⟨out.bytes ++ x5_answers job 0 (lines.toList.take k), true⟩)
      (fun s : Option (Int × File × Bool × Sink × Sink) × Bool × Sink × Sink => (match s.1 with | some r => r.2.2.2.1 | none => s.2.2.1) = ⟨out.bytes ++ x5_answers job 0 lines.toList, true⟩) ?_ ?_ ?_) ?_
  · refine ⟨rfl, by simp, ?_⟩
    obtain ⟨b, o⟩ := out
    subst ho
    simp [x5_answers]
  · rintro ⟨a, b, c, d⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h3 ⊢
    subst h1
    rw [h3, List.take_of_length_le (by simp)]
  · rintro k hk ⟨a, b, c, d⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h3
    subst h1 h3
    have hk' : k < lines.size := by simpa using hk
    have cut : lines.toList = lines.toList.take k ++ lines[k] :: lines.toList.drop (k + 1) := by
      conv_lhs => rw [← List.take_append_drop k lines.toList, List.drop_eq_getElem_cons (by simpa using hk')]
      simp
    have len : (lines.toList.take k).length = k := by simp; omega
    have tk : lines.toList.take (k + 1) = lines.toList.take k ++ [lines[k]] := by
      rw [List.take_succ_eq_append_getElem (by simpa using hk')]; simp
    rw [Array.getElem_mapIdx]
    dsimp only
    generalize lines[k] = x at cut tk
    cases x with
    | error e =>
      left
      refine ⟨_, rfl, ?_⟩
      dsimp only
      have same := congrArg (x5_answers job 0) cut
      rw [x5_answers_stop job _ e 0 h2] at same
      rw [same]
    | ok line =>
      right
      refine ⟨_, rfl, rfl, ?_, ?_⟩
      · rw [tk]
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact h2 x hx
        · exact ⟨line, List.mem_singleton.mp hx⟩
      · dsimp only
        rw [x5_line_alone _ _ _ _ _ _ rfl, tk, x5_answers_ok job _ line 0 h2 [], len]
        simp [x5_answers]
  · rintro ⟨a, b, c, d⟩ h
    dsimp only at h ⊢
    cases a <;> exact h

/-- A refused point keeps its line: when its numbers cannot be read or the operation refuses it, the line holds the text of the error (`*\t*` unless `-e` gives another) in place of the two
coordinates, then a height, then the rest of the line as it came, after the numbers as they were typed when `-E` asks for them. -/
theorem x5_refused_line (line : String) (job : Job α) (used : Bool) (err : Sink) (plain : Rs.startsWith line (Rs.pChar job.tag) = false)
    (p : Parsed α) (hp : parse_point (α := α) line (if job.degree_in = true then .Dms else .Decimal) (if job.reverse_in = true then .Reversed else .Forward) = p)
    (refused : p.bad = true ∨ ∃ e, Engine.apply (α := α) job.engine p.x p.y (Gen.height_axis.HeightAxis.apply (α := α) job.heights.1 p.z) (job.epoch.getD p.t) used err = .error e) :
    ∃ height : String, x5_answer job .Later line = Rs.bytes ((if job.echo = true then Rs.sliceStr line 0 p.tail ++ "\t" else "") ++ job.error_text ++ " " ++ height ++
      Rs.sliceStr line p.tail (Rs.slen line) ++ "\n") := by
  have failed : ∃ z, x5_text job line = render_point (α := α) job (.Failed z) (Rs.sliceStr line 0 p.tail) (Rs.sliceStr line p.tail (Rs.slen line)) := by
    unfold x5_text
    dsimp only
    rw [hp]
    by_cases hb : p.bad = true
    · exact ⟨p.z, by rw [ite_eq_left hb]⟩
    · obtain ⟨e, he⟩ := refused.resolve_left hb
      refine ⟨Num.infinity, ?_⟩
      rw [ite_eq_right hb, x5_point_alone job.engine p.x p.y _ _ false used ⟨#[], true⟩ err]
      unfold x5_point
      rw [he]
      rfl
  obtain ⟨z, hz⟩ := failed
  refine ⟨format_number (α := α) job.style.z z, ?_⟩
  unfold x5_answer
  rw [x5_emit]
  have none : ¬ Rs.startsWith (x5_logical line .Later) (Rs.pChar job.tag) = true := by
    change ¬ Rs.startsWith line (Rs.pChar job.tag) = true
    rw [plain]; exact Bool.false_ne_true
  rw [ite_eq_right none]
  change #[] ++ Rs.bytes (x5_text job line ++ "\n") = _
  rw [hz]
  have p1 : ∀ s : String, s.push ' ' = s ++ " " := fun s => by rw [String.push_eq_append]; rfl
  have p2 : ∀ s : String, s.push '\t' = s ++ "\t" := fun s => by rw [String.push_eq_append]; rfl
  unfold render_point
  simp only [Id.run, p1, p2]
  cases job.echo <;> simp only [Bool.false_eq_true, ite_true, ite_false, String.empty_append, String.append_assoc, Array.empty_append, LotC.id_pure]

end ProjModel.X5Lines
