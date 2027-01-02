import ProjProofs.Reals
import ProjModel.Gen.bin.cs2cs

/-! # cs2cs: one line out for each line in -/

namespace ProjModel.U2Lines

open ProjModel Gen.bin.cs2cs Gen.outside

variable {α : Type} [Num α]

/-! ## The line of a point -/

/-- The text of the two coordinates, or of the error in their place, and the height that follows. -/
def u2_body (job : Job α) : Drawn α → String × α
  | .Failed z => (job.error_text, z)
  | .Value x y z =>
    (match job.style.xy with
    | .Dms fract form =>
      let lat := fun v => rtodms (α := α) v 'N' 'S' fract form
      let lon := fun v => rtodms (α := α) v 'E' 'W' fract form
      match job.lat_first, job.reverse_out with
      | true, false => lat x ++ "\t" ++ lon y
      | true, true => lon y ++ "\t" ++ lat x
      | false, true => lat y ++ "\t" ++ lon x
      | false, false => lon x ++ "\t" ++ lat y
    | .Number fmt =>
      if job.reverse_out = true then format_number (α := α) fmt y ++ "\t" ++ format_number (α := α) fmt x
      else format_number (α := α) fmt x ++ "\t" ++ format_number (α := α) fmt y, z)

theorem u2_render_point (job : Job α) (drawn : Drawn α) (echo tail : String) :
    render_point (α := α) job drawn echo tail =
      (if job.echo = true then echo ++ "\t" else "") ++ (u2_body job drawn).1 ++ " " ++
        format_number (α := α) job.style.z (u2_body job drawn).2 ++ tail := by
  have p1 : ∀ s : String, s.push ' ' = s ++ " " := fun s => by rw [String.push_eq_append]; rfl
  have p2 : ∀ s : String, s.push '\t' = s ++ "\t" := fun s => by rw [String.push_eq_append]; rfl
  unfold render_point u2_body
  simp only [Id.run, p1, p2]
  cases drawn with
  | Failed z =>
    cases job.echo <;>
      simp only [Bool.false_eq_true, ite_true, ite_false, String.empty_append, String.append_assoc] <;> rfl
  | Value x y z =>
    simp only
    cases job.style.xy with
    | Dms fract form =>
      cases job.echo <;> cases job.lat_first <;> cases job.reverse_out <;>
        simp only [Bool.false_eq_true, ite_true, ite_false, String.empty_append, String.append_assoc] <;> rfl
    | Number fmt =>
      cases job.echo <;> cases job.reverse_out <;>
        simp only [Bool.false_eq_true, ite_true, ite_false, String.empty_append, String.append_assoc] <;> rfl

/-! ## The loop on the lines -/

/-- The lines one by one: what is written, up to the first line that cannot be read, which ends the program with 1. -/
def u2_run (job : Job α) : ℕ → List (Except IoError String) → Bool → Sink → Sink → Int × Bool × Sink × Sink
  | _, [], used, out, err => (0, used, out, err)
  | _, .error _ :: _, used, out, err => (1, used, out, Sink.print (α := α) err "cs2cs: could not read input\n")
  | k, .ok line :: rest, used, out, err =>
    let r := emit_line (α := α) line (if k = 0 then .First else .Later) job used out err
    u2_run job (k + 1) rest r.1 r.2.1 r.2.2

private abbrev E := Option (Int × File × Bool × Sink × Sink) × Bool × Sink × Sink

private theorem u2_loop (job : Job α) (reader : File) (f : Int × Except IoError String → E → Id (ForInStep E))
    (hf : ∀ (k : ℕ) line used out err, f ((k : Int), line) (none, used, out, err) = pure (match line with
      | .error _ => .done (some (1, reader, used, out, Sink.print (α := α) err "cs2cs: could not read input\n"), used, out,
          Sink.print (α := α) err "cs2cs: could not read input\n")
      | .ok line => let r := emit_line (α := α) line (if k = 0 then .First else .Later) job used out err
        .yield (none, r.1, r.2.1, r.2.2)))
    (g : E → Id (Int × File × Bool × Sink × Sink)) (hg : ∀ s, g s = pure (match s.1 with
      | some r => r | none => (0, reader, s.2.1, s.2.2.1, s.2.2.2))) (l : List (Except IoError String)) :
    ∀ (k : ℕ) (used : Bool) (out err : Sink),
      ((forIn (l.mapIdx fun i x => (((k + i : ℕ) : Int), x)) (none, used, out, err) f : Id E) >>= g) =
        pure ((u2_run job k l used out err).1, reader, (u2_run job k l used out err).2) := by
  induction l with
  | nil => intro k used out err; simp only [List.mapIdx_nil, List.forIn_nil, pure_bind, hg]; rfl
  | cons a l ih =>
    intro k used out err
    rw [List.mapIdx_cons, List.forIn_cons]
    simp only [Nat.add_zero]
    rw [hf]
    cases a with
    | error e => simp only [pure_bind, hg]; rfl
    | ok line =>
      simp only [pure_bind]
      have e : (fun i x => (((k + (i + 1) : ℕ) : Int), x) : ℕ → Except IoError String → Int × Except IoError String) =
          fun i x => (((k + 1 + i : ℕ) : Int), x) := by funext i x; congr 2; omega
      rw [e, ih]; rfl

private theorem u2_loop_first (job : Job α) (reader : File) (f : Int × Except IoError String → E → Id (ForInStep E))
    (g : E → Id (Int × File × Bool × Sink × Sink)) (l : List (Except IoError String)) (used : Bool) (out err : Sink)
    (hf : ∀ (k : ℕ) line used out err, f ((k : Int), line) (none, used, out, err) = pure (match line with
      | .error _ => .done (some (1, reader, used, out, Sink.print (α := α) err "cs2cs: could not read input\n"), used, out,
          Sink.print (α := α) err "cs2cs: could not read input\n")
      | .ok line => let r := emit_line (α := α) line (if k = 0 then .First else .Later) job used out err
        .yield (none, r.1, r.2.1, r.2.2)))
    (hg : ∀ s, g s = pure (match s.1 with | some r => r | none => (0, reader, s.2.1, s.2.2.1, s.2.2.2))) :
    ((forIn (l.mapIdx fun i x => ((i : Int), x)) (none, used, out, err) f : Id E) >>= g) =
      ((u2_run job 0 l used out err).1, reader, (u2_run job 0 l used out err).2) := by
  have h := u2_loop job reader f hf g hg l 0 used out err
  simp only [Nat.zero_add] at h
  exact h

theorem u2_read_buf (reader : File) (job : Job α) (used : Bool) (out err : Sink) :
    let r := u2_run job 0 (File.lines (α := α) reader).1.toList used out err
    read_buf (α := α) reader job used out err = (r.1, (File.lines (α := α) reader).2, r.2) := by
  intro r
  unfold read_buf
  simp only [Id.run]
  rw [← Array.forIn_toList, Array.toList_mapIdx]
  refine u2_loop_first job _ _ _ _ used out err ?_ ?_
  · intro k line used out err
    cases line with
    | error e => rfl
    | ok line => simp only [Int.natCast_eq_zero]
  · rintro ⟨o, u, a, b⟩
    cases o <;> rfl

/-- The line without the mark of its encoding, which only the first line can have. -/
def u2_logical (line : String) (slot : LineSlot) : String :=
  match slot with | .First => (Rs.stripPrefix line (Rs.pChar '\uFEFF')).getD line | .Later => line

/-- What a line gives: a line of the tag of comments as it is, any other line as `render_point` draws it, with what is after
the numbers copied from the line. -/
def u2_text_of (job : Job α) (logical line text : String) : Prop :=
  if Rs.startsWith logical (Rs.pChar job.tag) = true then text = line
  else
    let p := parse_point (α := α) logical (if job.degree_in = true then .Dms else .Decimal)
      (if job.reverse_in = true then .Reversed else .Forward)
    ∃ drawn, text = render_point (α := α) job drawn (Rs.sliceStr logical 0 p.tail) (Rs.sliceStr logical p.tail (Rs.slen logical))

private theorem u2_emit (line : String) (slot : LineSlot) (job : Job α) (used : Bool) (out err : Sink) (ho : out.open' = true) :
    ∃ text : String, (emit_line (α := α) line slot job used out err).2.1 =
        { bytes := out.bytes ++ Rs.bytes (text ++ "\n"), open' := true } ∧ u2_text_of job (u2_logical line slot) line text := by
  have hw : ∀ b, Sink.write_all (α := α) out b = .ok { bytes := out.bytes ++ b, open' := true } := by
    intro b
    unfold Sink.write_all
    obtain ⟨o, p⟩ := out
    subst ho
    rfl
  have hl : ∀ {β : Type} (k : String → β), (if (match slot with | .First => true | _ => false) = true then
      (match Rs.stripPrefix line (Rs.pChar '\uFEFF') with | some rest => k rest | _ => k line) else k line) = k (u2_logical line slot) := by
    intro β k
    cases slot with
    | First =>
      unfold u2_logical
      cases hq : Rs.stripPrefix line (Rs.pChar '\uFEFF') <;> simp only [ite_true, hq] <;> rfl
    | Later => rfl
  have he : emit_line (α := α) line slot job used out err = emit_line (α := α) line slot job used out err := rfl
  conv at he => rhs; unfold emit_line
  simp only [Id.run, hw] at he
  rw [he]
  clear he
  erw [hl]
  generalize u2_logical line slot = logical
  unfold u2_text_of
  by_cases hc : Rs.startsWith logical (Rs.pChar job.tag) = true
  · simp only [hc, ite_true]
    exact ⟨line, rfl, rfl⟩
  · simp only [hc, ite_false]
    generalize parse_point (α := α) logical (if job.degree_in = true then .Dms else .Decimal)
      (if job.reverse_in = true then .Reversed else .Forward) = p
    split_ifs <;> (repeat' split) <;> first | contradiction | exact ⟨_, rfl, _, rfl⟩

private theorem u2_join (o : Array Int) (a b : String) : o ++ Rs.bytes a ++ Rs.bytes b = o ++ Rs.bytes (a ++ b) := by
  simp [Rs.bytes]

private theorem u2_run_output (job : Job α) (l : List (Except IoError String)) : ∀ (k : ℕ) (used : Bool) (out err : Sink), out.open' = true →
    ∃ texts : List String, texts.length = (l.takeWhile fun x => x.toOption.isSome).length ∧
      (u2_run job k l used out err).2.2.1 =
        { bytes := out.bytes ++ Rs.bytes (String.join (texts.map (· ++ "\n"))), open' := true } ∧
      (u2_run job k l used out err).1 = (if ∀ x ∈ l, x.toOption.isSome = true then 0 else 1) ∧
      ∀ (i : ℕ) (line text : String), l[i]? = some (.ok line) → texts[i]? = some text →
        u2_text_of job (u2_logical line (if k + i = 0 then .First else .Later)) line text := by
  induction l with
  | nil =>
    intro k used out err ho
    refine ⟨[], rfl, ?_, by simp [u2_run], by simp⟩
    obtain ⟨b, o⟩ := out
    subst ho
    simp [u2_run, Rs.bytes]
  | cons a l ih =>
    intro k used out err ho
    cases a with
    | error e =>
      refine ⟨[], rfl, ?_, ?_, by simp⟩
      · obtain ⟨b, o⟩ := out
        subst ho
        simp [u2_run, Rs.bytes]
      · simp [u2_run, Except.toOption]
    | ok line =>
      obtain ⟨text, e1, e2⟩ := u2_emit line (if k = 0 then .First else .Later) job used out err ho
      obtain ⟨texts, h1, h2, h3, h4⟩ := ih (k + 1) (emit_line (α := α) line (if k = 0 then .First else .Later) job used out err).1
        (emit_line (α := α) line (if k = 0 then .First else .Later) job used out err).2.1
        (emit_line (α := α) line (if k = 0 then .First else .Later) job used out err).2.2 (by rw [e1])
      refine ⟨text :: texts, ?_, ?_, ?_, ?_⟩
      · simp [h1, Except.toOption]
      · unfold u2_run
        simp only
        rw [h2, e1]
        simp only [u2_join, List.map_cons, String.join_cons]
      · unfold u2_run
        simp only
        rw [h3]
        have e : (∀ x ∈ (Except.ok line :: l : List (Except IoError String)), x.toOption.isSome = true) ↔
            ∀ x ∈ l, x.toOption.isSome = true := by simp [Except.toOption]
        by_cases h : ∀ x ∈ l, x.toOption.isSome = true
        · rw [ite_eq_left h, ite_eq_left (e.mpr h)]
        · rw [ite_eq_right h, ite_eq_right (fun x => h (e.mp x))]
      · intro i line' text' hl ht
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Except.ok.injEq] at hl ht
          subst hl ht
          exact e2
        | succ i =>
          simp only [List.getElem?_cons_succ] at hl ht
          have := h4 i line' text' hl ht
          rwa [show k + 1 + i = k + (i + 1) by omega] at this

theorem u2_read_buf_lines (reader : File) (job : Job α) (used : Bool) (out err : Sink) (ho : out.open' = true) :
    let lines := (File.lines (α := α) reader).1.toList
    ∃ texts : List String, texts.length = (lines.takeWhile fun x => x.toOption.isSome).length ∧
      (read_buf (α := α) reader job used out err).2.2.2.1 =
        { bytes := out.bytes ++ Rs.bytes (String.join (texts.map (· ++ "\n"))), open' := true } ∧
      (read_buf (α := α) reader job used out err).1 = (if ∀ x ∈ lines, x.toOption.isSome = true then 0 else 1) ∧
      ∀ (i : ℕ) (line text : String), lines[i]? = some (.ok line) → texts[i]? = some text →
        u2_text_of job (u2_logical line (if i = 0 then .First else .Later)) line text := by
  intro lines
  rw [u2_read_buf]
  have h := u2_run_output job lines 0 used out err ho
  simpa only [Nat.zero_add] using h

end ProjModel.U2Lines
