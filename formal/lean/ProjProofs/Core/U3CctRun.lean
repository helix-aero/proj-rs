import ProjProofs.LemmasC
import ProjModel.Gen.bin.cct

/-! # `cct`: the lines of a file, the files, the command -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ProjModel.U3CctRun

open LotC

variable {α : Type} [Num α]

/-- The records of a file: each one goes to the end of its line, included; the last one may have none. -/
def u3_records : List Int → List (List Int)
  | [] => []
  | b :: rest => if b = 10 then [b] :: u3_records rest else match u3_records rest with
    | [] => [[b]]
    | r :: more => (b :: r) :: more

theorem u3_records_cons (b : Int) (l : List Int) : u3_records (b :: l) = if b = 10 then [b] :: u3_records l else match u3_records l with
    | [] => [[b]]
    | r :: more => (b :: r) :: more := rfl

/-- No byte of the file is lost, and none is added. -/
theorem u3_records_join (l : List Int) : (u3_records l).flatten = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [u3_records_cons]
    by_cases h : b = 10
    · rw [ite_eq_left h, List.flatten_cons, ih]; rfl
    · rw [ite_eq_right h]
      cases q : u3_records l with
      | nil => rw [q] at ih; rw [← ih]; rfl
      | cons r more => rw [q] at ih; dsimp only; rw [List.flatten_cons, List.cons_append, ← List.flatten_cons, ih]

theorem u3_records_first (l : List Int) (h : l ≠ []) : ∃ r rest, l = r ++ rest ∧ u3_records l = r :: u3_records rest ∧ r ≠ [] := by
  induction l with
  | nil => exact absurd rfl h
  | cons b l ih =>
    rw [u3_records_cons]
    by_cases g : b = 10
    · rw [ite_eq_left g]; exact ⟨[b], l, rfl, rfl, by simp⟩
    · rw [ite_eq_right g]
      by_cases q : l = []
      · subst q; exact ⟨[b], [], rfl, rfl, by simp⟩
      · obtain ⟨r, rest, e, f, -⟩ := ih q
        rw [f]; exact ⟨b :: r, rest, by rw [e]; rfl, rfl, by simp⟩

theorem u3_run_bind {σ τ : Type} {x : Id σ} {k : σ → Id τ} {Q : σ → Prop} {r : τ} (h : Q (Id.run x)) (hk : ∀ s, Q s → k s = r) : Id.run (x >>= k) = r := hk _ h

theorem u3_run_loop {ε : Type} (B : Array Int) (l : List ℕ) (a rest : List Int) (e : B.toList = a ++ rest) (r : List Int) (more : List (List Int)) (hr : u3_records rest = r :: more) (hl : r.length ≤ l.length)
    (f : ℕ → Int → Except ε (ForInStep Int)) (hf : ∀ x i, f x i = if ¬ i < Int.ofNat B.size then .ok (.done i) else if Rs.idx B (i + 1 - 1) = 10 then .ok (.done (i + 1)) else .ok (.yield (i + 1))) :
    forIn l (a.length : Int) f = .ok ((a.length + r.length : Nat) : Int) := by
  induction l generalizing a rest r more with
  | nil =>
    have : r = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    subst this; rfl
  | cons n l ih =>
    have sz : B.size = a.length + rest.length := by rw [← Array.length_toList, e, List.length_append]
    rw [List.forIn_cons, hf]
    cases rest with
    | nil => cases hr
    | cons b t =>
      rw [ite_eq_right (by rw [sz]; simp only [List.length_cons, Int.ofNat_eq_natCast]; push_cast; omega)]
      have hb : Rs.idx B ((a.length : Int) + 1 - 1) = b := by
        have : ((a.length : Int) + 1 - 1).toNat = a.length := by omega
        unfold Rs.idx
        rw [this, Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, e]
        simp
      rw [hb]
      rw [u3_records_cons] at hr
      by_cases g : b = 10
      · rw [ite_eq_left g] at hr ⊢
        rw [← (List.cons.inj hr).1]; rfl
      · rw [ite_eq_right g] at hr ⊢
        have e' : B.toList = (a ++ [b]) ++ t := by simp [e]
        cases q : u3_records t with
        | nil =>
          rw [q] at hr
          have ht : t = [] := by have := u3_records_join t; rw [q] at this; exact this.symm
          subst ht
          rw [← (List.cons.inj hr).1]
          cases l with
          | nil => rfl
          | cons n l =>
            show forIn (n :: l) ((a.length : Int) + 1) f = _
            rw [List.forIn_cons, hf, ite_eq_left (by rw [sz]; simp)]; rfl
        | cons r' more' =>
          rw [q] at hr
          rw [← (List.cons.inj hr).1] at hl ⊢
          have := ih (a ++ [b]) t e' r' more' q (by simp at hl; omega)
          rw [show ((a ++ [b]).length : Int) = (a.length : Int) + 1 by simp] at this
          show forIn l ((a.length : Int) + 1) f = _
          rw [this]; congr 2; simp; omega

/-- Reading one record gives its bytes and moves to its end; at the end of the file, nothing. -/
theorem u3_run_read (input : Gen.outside.File) (h0 : 0 ≤ input.at') (h1 : input.at' ≤ input.bytes.size) :
    (input.bytes.toList.drop input.at'.toNat = [] → Gen.outside.File.read_until (α := α) input 10 #[] = .ok (0, input, #[])) ∧
    ∀ r more, u3_records (input.bytes.toList.drop input.at'.toNat) = r :: more → r.length ≤ Rs.loopFuel →
      Gen.outside.File.read_until (α := α) input 10 #[] = .ok ((r.length : Int), { input with at' := input.at' + r.length }, r.toArray) := by
  obtain ⟨B, p⟩ := input
  dsimp only at h0 h1 ⊢
  obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  rw [Int.toNat_natCast]
  have hp : p ≤ B.toList.length := by rw [Array.length_toList]; exact_mod_cast h1
  have im : Rs.imin (p : Int) (Int.ofNat B.size) = p := min_eq_left h1
  unfold Gen.outside.File.read_until
  dsimp only [bind, Except.bind, pure, Except.pure]
  rw [im, Std.Legacy.Range.forIn_eq_forIn_range']
  constructor
  · intro e
    have hs : p = B.size := by
      have := congrArg List.length e
      rw [List.length_drop, Array.length_toList, List.length_nil] at this
      rw [Array.length_toList] at hp; omega
    have len : (List.range' [0:Rs.loopFuel].start [0:Rs.loopFuel].size [0:Rs.loopFuel].step).length = Rs.loopFuel := by simp [Std.Legacy.Range.size]
    cases q : List.range' [0:Rs.loopFuel].start [0:Rs.loopFuel].size [0:Rs.loopFuel].step with
    | nil => rw [q] at len; exact absurd len (by unfold Rs.loopFuel; decide)
    | cons n l =>
      rw [List.forIn_cons, ite_eq_left (by rw [hs]; simp)]
      dsimp only [bind, Except.bind, pure, Except.pure]
      rw [sub_self]
      have : Rs.slice B (p : Int) p = #[] := by unfold Rs.slice; simp
      rw [this]; rfl
  · intro r more hr hl
    have e : B.toList = B.toList.take p ++ B.toList.drop p := (List.take_append_drop p _).symm
    have la : (B.toList.take p).length = p := by rw [List.length_take]; omega
    have := u3_run_loop (ε := Gen.outside.IoError) B (List.range' [0:Rs.loopFuel].start [0:Rs.loopFuel].size [0:Rs.loopFuel].step) _ _ e r more hr (by simp [Std.Legacy.Range.size]; exact hl) _ (fun x i => rfl)
    rw [la] at this
    rw [this]
    dsimp only
    obtain ⟨r', rest, e1, e2, -⟩ := u3_records_first (B.toList.drop p) (fun h => by rw [h] at hr; cases hr)
    rw [hr] at e2
    have e2 := (List.cons.inj e2).1
    subst e2
    have sl : Rs.slice B (p : Int) ((p + r.length : Nat) : Int) = r.toArray := by
      unfold Rs.slice
      apply Array.toList_inj.mp
      rw [Array.toList_extract, List.extract_eq_take_drop, Int.toNat_natCast, Int.toNat_natCast, Nat.add_sub_cancel_left, e1, List.take_left]
    rw [sl]
    simp

/-! ## The answer to one line -/

/-- The text of the record number `index`: a mark of byte order goes at the front of the first one, and the end of the line goes. -/
def u3_bare (index : Int) (record : List Int) : String :=
  let text := Rs.fromUtf8Lossy record.toArray
  let line := match Rs.stripPrefix text (Rs.pChar '\uFEFF') with
    | some rest => if index = 0 then rest else text
    | none => text
  (Rs.stripSuffix line (Rs.pChar '\n')).getD line

/-- A line that is copied: nothing but blanks, or a first letter `#`. -/
def u3_copied (bare : String) : Prop :=
  (Gen.bin.cct.column (α := α) bare 1).isEmpty = true ∨ Rs.startsWith (Gen.bin.cct.column (α := α) bare 1) (Rs.pChar '#') = true

local instance (bare : String) : Decidable (u3_copied (α := α) bare) := by unfold u3_copied; infer_instance

/-- What the operation gives for a point read on a line: degrees become radians before an operation that takes angles, a coordinate that is no number makes the whole point so, and the way is the one asked. -/
def u3_moved (options : Gen.bin.cct.Options α) (operation : Gen.engine.Operation α) (c : Gen.engine.Coord α) : Except Gen.engine.TransformError (Gen.engine.Coord α) :=
  let c := if operation.angular_input options.inverse = true then { c with x := Rs.toRadians c.x, y := Rs.toRadians c.y } else c
  if Num.isNan c.x = true ∨ Num.isNan c.y = true ∨ Num.isNan c.z = true ∨ Num.isNan c.t = true then .ok ⟨Num.nan, Num.nan, Num.nan, Num.nan⟩
  else if options.inverse = true then operation.inverse c else operation.forward c

/-- The line of a point that is refused. -/
def u3_refused (index : Int) (bare : String) (code : Int) : String :=
  "# Record " ++ toString index ++ " TRANSFORMATION ERROR: " ++ bare ++ "\n (" ++ ((Gen.errno.error_string (α := α) code).getD "") ++ ")"

/-- The line of a result: the point, in degrees when the operation gives angles in radians, on the columns of its kind with the decimals asked, 10 for angles and 4 for distances by default, then a blank and the rest of the line, when there is one. -/
def u3_result (options : Gen.bin.cct.Options α) (operation : Gen.engine.Operation α) (bare : String) (got : Gen.engine.Coord α) : String :=
  let got := if operation.angular_output options.inverse = true then { got with x := Rs.toDegrees got.x, y := Rs.toDegrees got.y } else got
  let columns := if operation.angular_output options.inverse = true ∨ operation.degree_output options.inverse = true then Gen.bin.cct.Columns.Angle else Gen.bin.cct.Columns.Distance
  let line := Gen.bin.cct.format_point got columns (options.decimals.getD 10) (options.decimals.getD 4)
  let comment := Gen.bin.cct.column (α := α) bare options.comment
  if comment.isEmpty = true then line else line ++ " " ++ comment

/-- The line written for the line `bare`, the record number `index` of its file. -/
def u3_reply (options : Gen.bin.cct.Options α) (operation : Gen.engine.Operation α) (index : Int) (bare : String) : String :=
  if u3_copied (α := α) bare then bare
  else match Gen.bin.cct.parse_coord bare options with
    | none => "# Record " ++ toString index ++ " UNREADABLE: " ++ bare ++ "\n"
    | some c => match u3_moved options operation c with
      | .ok got => if Num.eq got.x Num.infinity then u3_refused (α := α) index bare (Gen.errno.PROJ_ERR_COORD_TRANSFM (α := α)) else u3_result options operation bare got
      | .error error => u3_refused (α := α) index bare (Gen.api.error.Error.code (α := α) (Gen.api.error.Error.from_TransformError (α := α) error))

/-- The error output after the line `bare`: a message for a line that gives no point, and for no other. -/
def u3_warned (options : Gen.bin.cct.Options α) (file : String) (index : Int) (bare : String) (err_stream : Gen.outside.Sink) : Gen.outside.Sink :=
  if u3_copied (α := α) bare then err_stream
  else match Gen.bin.cct.parse_coord bare options with
    | none => Gen.outside.Sink.print (α := α) err_stream ("cct: Could not parse file '" ++ file ++ "' line " ++ toString (index + 1) ++ "\n")
    | some _ => err_stream

/-- The text a sink receives. -/
def u3_put (output : Gen.outside.Sink) (line : String) : Gen.outside.Sink := { output with bytes := output.bytes ++ Rs.bytes (line ++ "\n") }

/-- What is left after the records of a file: the lines still to skip, the output and the error output. The record number `index` is skipped, or it gives its one line. -/
def u3_answers (options : Gen.bin.cct.Options α) (operation : Gen.engine.Operation α) (file : String) : List (List Int) → Int → Int × Gen.outside.Sink × Gen.outside.Sink → Int × Gen.outside.Sink × Gen.outside.Sink
  | [], _, state => state
  | record :: more, index, (skip, output, err_stream) =>
    if skip > 0 then u3_answers options operation file more (index + 1) (skip - 1, output, err_stream)
    else u3_answers options operation file more (index + 1)
      (skip, u3_put output (u3_reply options operation index (u3_bare index record)), u3_warned options file index (u3_bare index record) err_stream)

theorem u3_answers_cons (options : Gen.bin.cct.Options α) (operation : Gen.engine.Operation α) (file : String) (record : List Int) (more : List (List Int)) (index skip : Int) (output err_stream : Gen.outside.Sink) :
    u3_answers options operation file (record :: more) index (skip, output, err_stream) =
    if skip > 0 then u3_answers options operation file more (index + 1) (skip - 1, output, err_stream)
    else u3_answers options operation file more (index + 1)
      (skip, u3_put output (u3_reply options operation index (u3_bare index record)), u3_warned options file index (u3_bare index record) err_stream) := rfl

theorem u3_run_emit (output err_stream : Gen.outside.Sink) (line : String) (h : output.open' = true) :
    Gen.bin.cct.emit (α := α) output line err_stream = .ok (u3_put output line, err_stream) := by
  unfold Gen.bin.cct.emit
  have : Gen.outside.Sink.write_all (α := α) output (Rs.bytes (line ++ "\n")) = .ok (u3_put output line) := by
    unfold Gen.outside.Sink.write_all
    rw [ite_eq_right (by rw [h]; decide)]; rfl
  dsimp only
  simp only [this]; rfl

/-- One turn of the loop: the state after the record `r`, number `index`. -/
def u3_turn (options : Gen.bin.cct.Options α) (operation : Gen.engine.Operation α) (progress : Gen.bin.cct.Progress) (output err_stream : Gen.outside.Sink) (index : Int) (r : List Int) :
    Gen.bin.cct.Progress × Gen.outside.Sink × Gen.outside.Sink :=
  if progress.skip_lines > 0 then ({ progress with skip_lines := progress.skip_lines - 1 }, output, err_stream)
  else (progress, u3_put output (u3_reply options operation index (u3_bare index r)), u3_warned options progress.file index (u3_bare index r) err_stream)

theorem u3_run_turns (options : Gen.bin.cct.Options α) (operation : Gen.engine.Operation α) (B : Array Int)
    (f : ℕ → Option (Int × Gen.bin.cct.Progress × Gen.outside.File × Gen.outside.Sink × Gen.outside.Sink) × Gen.bin.cct.Progress × Gen.outside.File × Gen.outside.Sink × Gen.outside.Sink × Array Int × Int →
      Id (ForInStep (Option (Int × Gen.bin.cct.Progress × Gen.outside.File × Gen.outside.Sink × Gen.outside.Sink) × Gen.bin.cct.Progress × Gen.outside.File × Gen.outside.Sink × Gen.outside.Sink × Array Int × Int)))
    (hend : ∀ x p out err buf i, ∃ b, f x (none, p, ⟨B, B.size⟩, out, err, buf, i) = .done (none, p, ⟨B, B.size⟩, out, err, b, i))
    (hstep : ∀ x p (at' : ℕ) out err buf i r more, at' ≤ B.size → u3_records (B.toList.drop at') = r :: more → r.length ≤ Rs.loopFuel → out.open' = true →
      ∃ b, f x (none, p, ⟨B, at'⟩, out, err, buf, i) = .yield (none, (u3_turn options operation p out err i r).1, ⟨B, ((at' + r.length : ℕ) : Int)⟩, (u3_turn options operation p out err i r).2.1, (u3_turn options operation p out err i r).2.2, b, i + 1))
    (l : List ℕ) (records : List (List Int)) (p : Gen.bin.cct.Progress) (at' : ℕ) (out err : Gen.outside.Sink) (buf : Array Int) (i : Int) (ha : at' ≤ B.size) (hr : u3_records (B.toList.drop at') = records)
    (few : records.length < l.length) (short : ∀ r ∈ records, r.length ≤ Rs.loopFuel) (ho : out.open' = true) :
    ∃ b j, Id.run (forIn l (none, p, ⟨B, at'⟩, out, err, buf, i) f) = (none, { p with skip_lines := (u3_answers options operation p.file records i (p.skip_lines, out, err)).1 }, ⟨B, B.size⟩,
      (u3_answers options operation p.file records i (p.skip_lines, out, err)).2.1, (u3_answers options operation p.file records i (p.skip_lines, out, err)).2.2, b, j) := by
  induction records generalizing l p at' out err buf i with
  | nil =>
    cases l with
    | nil => simp at few
    | cons n l =>
      have hd : B.toList.drop at' = [] := by have := u3_records_join (B.toList.drop at'); rw [hr] at this; exact this.symm
      have hs : at' = B.size := by
        have := congrArg List.length hd
        rw [List.length_drop, Array.length_toList, List.length_nil] at this; omega
      subst hs
      obtain ⟨b, h⟩ := hend n p out err buf i
      rw [List.forIn_cons, h]
      exact ⟨b, i, rfl⟩
  | cons r more ih =>
    cases l with
    | nil => simp at few
    | cons n l =>
      obtain ⟨b, h⟩ := hstep n p at' out err buf i r more ha hr (short r (by simp)) ho
      rw [List.forIn_cons, h]
      obtain ⟨r', rest, e1, e2, -⟩ := u3_records_first (B.toList.drop at') (fun h => by rw [h] at hr; cases hr)
      rw [hr] at e2
      obtain ⟨rfl, e3⟩ := List.cons.inj e2
      have le : at' + r.length ≤ B.size := by
        have := congrArg List.length e1
        rw [List.length_drop, Array.length_toList, List.length_append] at this; omega
      have dr : B.toList.drop (at' + r.length) = rest := by rw [← List.drop_drop, e1, List.drop_left]
      have ho' : (u3_turn options operation p out err i r).2.1.open' = true := by unfold u3_turn; split_ifs <;> exact ho
      obtain ⟨b', j, k⟩ := ih l (u3_turn options operation p out err i r).1 (at' + r.length) (u3_turn options operation p out err i r).2.1 (u3_turn options operation p out err i r).2.2 b (i + 1) le (by rw [dr, e3])
        (by simp at few; omega) (fun r h => short r (by simp [h])) ho'
      refine ⟨b', j, Eq.trans k ?_⟩
      rw [u3_answers_cons]
      by_cases c : p.skip_lines > 0
      · unfold u3_turn; simp only [ite_eq_left c]
      · unfold u3_turn; simp only [ite_eq_right c]

/-- A file, or the standard input, on an open output: every record in order gives one answer, the program reads to the end and gives 0. Under a million records of under a million bytes. -/
theorem u3_transcribe (options : Gen.bin.cct.Options α) (operation : Gen.engine.Operation α) (progress : Gen.bin.cct.Progress) (input : Gen.outside.File) (output err_stream : Gen.outside.Sink)
    (h0 : 0 ≤ input.at') (h1 : input.at' ≤ input.bytes.size) (ho : output.open' = true)
    (few : (u3_records (input.bytes.toList.drop input.at'.toNat)).length < Rs.loopFuel) (short : ∀ r ∈ u3_records (input.bytes.toList.drop input.at'.toNat), r.length ≤ Rs.loopFuel) :
    Gen.bin.cct.transcribe options operation progress input output err_stream =
      (let s := u3_answers options operation progress.file (u3_records (input.bytes.toList.drop input.at'.toNat)) 0 (progress.skip_lines, output, err_stream)
       (0, { progress with skip_lines := s.1 }, { input with at' := input.bytes.size }, s.2.1, s.2.2)) := by
  obtain ⟨B, at0⟩ := input
  obtain ⟨at', rfl⟩ := Int.eq_ofNat_of_zero_le h0
  dsimp only at h1 few short ⊢
  rw [Int.toNat_natCast] at few short ⊢
  have ha : at' ≤ B.size := by exact_mod_cast h1
  unfold Gen.bin.cct.transcribe
  extract_lets progress' input' output' err' angles distances columns buffer record got0
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine u3_run_bind (Q := fun s => ∃ b j, s = (none, { progress with skip_lines := (u3_answers options operation progress.file (u3_records (B.toList.drop at')) 0 (progress.skip_lines, output, err_stream)).1 }, ⟨B, B.size⟩,
      (u3_answers options operation progress.file (u3_records (B.toList.drop at')) 0 (progress.skip_lines, output, err_stream)).2.1, (u3_answers options operation progress.file (u3_records (B.toList.drop at')) 0 (progress.skip_lines, output, err_stream)).2.2, b, j)) (u3_run_turns options operation B _ ?_ ?_ (List.range' [0:Rs.loopFuel].start [0:Rs.loopFuel].size [0:Rs.loopFuel].step) _ progress at' output err_stream #[] 0 ha rfl (by simpa [Std.Legacy.Range.size] using few) short ho) ?_
  rotate_left 2
  · rintro s ⟨b, j, rfl⟩
    rfl
  · intro x p out err buf i
    refine ⟨#[], ?_⟩
    have rd := (u3_run_read (α := α) ⟨B, B.size⟩ (by simp) (le_refl _)).1 (by simp)
    extract_lets s1 pr s2 inp s3 ou s4 er s5 rec t4 index rec1 prog1 t13 er13 t6 er6 jp
    have h4 : t4 = .ok (0, ⟨B, B.size⟩, #[]) := rd
    rw [h4]
    dsimp -zeta only [jp]
    rw [h4]
    rfl
  · intro x p at' out err buf i r more ha hr hl ho
    refine ⟨r.toArray, ?_⟩
    have rd := (u3_run_read (α := α) ⟨B, at'⟩ (by simp) (by simpa using ha)).2 r more (by simpa using hr) hl
    extract_lets s1 pr s2 inp s3 ou s4 er s5 rec t4 index rec1 prog1 t13 er13 t6 er6 jp
    have h4 : t4 = .ok ((r.length : Int), ⟨B, at' + r.length⟩, r.toArray) := rd
    have hr0 : ¬ (r.length : Int) = 0 := by
      obtain ⟨r', rest, e1, e2, e3⟩ := u3_records_first (B.toList.drop at') (fun h => by rw [h] at hr; cases hr)
      rw [hr] at e2
      rw [(List.cons.inj e2).1]
      have := List.length_pos_iff.mpr e3; omega
    rw [h4]
    dsimp -zeta only [jp]
    rw [h4]
    dsimp -zeta only [Except.map]
    rw [ite_eq_right hr0]
    extract_lets text strip line bare first t11 jp11 comment jpR jpC text14 t18 jp18
    have hb : bare = u3_bare i r := by
      dsimp only [bare, line, strip, text, rec, s5, s4, s3, s2, s1, u3_bare]
      cases Rs.stripPrefix (Rs.fromUtf8Lossy r.toArray) (Rs.pChar '\uFEFF') <;> rfl
    have at1 : ((at' + r.length : ℕ) : Int) = (at' : Int) + r.length := by push_cast; rfl
    rw [at1]
    clear_value bare
    subst hb
    unfold u3_turn
    by_cases c0 : p.skip_lines > 0
    · rw [ite_eq_left c0, ite_eq_left c0]
      rfl
    rw [ite_eq_right c0, ite_eq_right c0]
    unfold u3_reply u3_warned
    by_cases c1 : u3_copied (α := α) (u3_bare i r)
    · rw [ite_eq_left c1, ite_eq_left c1]
      refine (ite_eq_left c1).trans ?_
      have h11 : t11 = .ok (u3_put out (u3_bare i r), err) := u3_run_emit _ _ _ ho
      rw [h11]
      dsimp -zeta only [jp11]
      rw [h11]
      rfl
    rw [ite_eq_right c1, ite_eq_right c1]
    refine (ite_eq_right c1).trans ?_
    cases hc : Gen.bin.cct.parse_coord (u3_bare i r) options with
    | none =>
      dsimp only
      have h18 : t18 = .ok (u3_put out text14, er13) := u3_run_emit _ _ _ ho
      rw [h18]
      dsimp -zeta only [jp18]
      rw [h18]
      rfl
    | some c =>
      dsimp only
      have hR : ∀ got, jpR () ou er got = .yield (none, p, ⟨B, at' + r.length⟩, u3_put out (u3_result options operation (u3_bare i r) got), err, r.toArray, i + 1) := by
        intro got
        dsimp -zeta only [jpR]
        extract_lets got0 jpE jpT got1 got2
        have hE : ∀ line, jpE () line = .yield (none, p, ⟨B, at' + r.length⟩, u3_put out line, err, r.toArray, i + 1) := by
          intro line
          dsimp -zeta only [jpE]
          extract_lets t38 jp38
          have h38 : t38 = .ok (u3_put out line, err) := u3_run_emit _ _ _ ho
          rw [h38]
          dsimp -zeta only [jp38]
          rw [h38]
          rfl
        clear_value jpE
        have hT : ∀ got, jpT () got = .yield (none, p, ⟨B, at' + r.length⟩, u3_put out (let line := Gen.bin.cct.format_point got columns angles distances
            if comment.isEmpty = true then line else line ++ " " ++ comment), err, r.toArray, i + 1) := by
          intro got
          dsimp -zeta only [jpT]
          extract_lets line line1 line2
          by_cases g : comment.isEmpty = true
          · rw [ite_eq_right (not_not.mpr g), hE, ite_eq_left g]
          · rw [ite_eq_left g, hE, ite_eq_right g]
            have : line2 = line ++ " " ++ comment := by
              dsimp only [line2, line1]
              apply String.toList_inj.mp; simp
            rw [this]
        clear_value jpT
        unfold u3_result
        by_cases g : operation.angular_output options.inverse = true
        · rw [ite_eq_left g, hT, ite_eq_left g]; rfl
        · rw [ite_eq_right g, hT, ite_eq_right g]; rfl
      clear_value jpR
      have hC : ∀ c, jpC () c = .yield (none, p, ⟨B, at' + r.length⟩, u3_put out (match (if Num.isNan c.x = true ∨ Num.isNan c.y = true ∨ Num.isNan c.z = true ∨ Num.isNan c.t = true then .ok ⟨Num.nan, Num.nan, Num.nan, Num.nan⟩
            else if options.inverse = true then operation.inverse c else operation.forward c : Except Gen.engine.TransformError (Gen.engine.Coord α)) with
          | .ok got => if Num.eq got.x Num.infinity then u3_refused (α := α) i (u3_bare i r) (Gen.errno.PROJ_ERR_COORD_TRANSFM (α := α)) else u3_result options operation (u3_bare i r) got
          | .error error => u3_refused (α := α) i (u3_bare i r) (Gen.api.error.Error.code (α := α) (Gen.api.error.Error.from_TransformError (α := α) error))), err, r.toArray, i + 1) := by
        intro c
        dsimp -zeta only [jpC]
        extract_lets moved t20 other code why text23 t27 jpA jpB
        have hm : moved = (if Num.isNan c.x = true ∨ Num.isNan c.y = true ∨ Num.isNan c.z = true ∨ Num.isNan c.t = true then .ok ⟨Num.nan, Num.nan, Num.nan, Num.nan⟩
            else if options.inverse = true then operation.inverse c else operation.forward c) := by
          dsimp only [moved]
          refine ite_congr ?_ (fun _ => rfl) (fun _ => rfl)
          simp
        rw [← hm]
        clear_value moved
        have h27 : t27 = .ok (u3_put out text23, err) := u3_run_emit _ _ _ ho
        cases moved with
        | error error =>
          have h20 : t20 = .error error := rfl
          rw [h20]
          dsimp only
          rw [h27]
          dsimp -zeta only [jpB]
          rw [h27]
          rfl
        | ok got =>
          have h20 : t20 = .ok got := rfl
          rw [h20]
          dsimp only
          by_cases g : Num.eq got.x Num.infinity
          · rw [ite_eq_right (not_not.mpr g), ite_eq_left g, h27]
            dsimp -zeta only [jpA]
            rw [h27]
            rfl
          · rw [ite_eq_left g, ite_eq_right g]
            exact hR got
      clear_value jpC
      unfold u3_moved
      by_cases g : operation.angular_input options.inverse = true
      · refine (ite_eq_left g).trans ?_
        rw [ite_eq_left g, hC]
      · refine (ite_eq_right g).trans ?_
        rw [ite_eq_right g, hC]

/-! ## The files and the command -/

/-- The files of the command, one after the other: the first one that does not open, or whose reading fails, ends the work with its code. The lines to skip go on from a file to the next. -/
def u3_files (options : Gen.bin.cct.Options α) (operation : Gen.engine.Operation α) : List String → Gen.bin.cct.Progress → Gen.outside.Sink → Gen.outside.Sink → Int × Gen.bin.cct.Progress × Gen.outside.Sink × Gen.outside.Sink
  | [], progress, output, err_stream => (0, progress, output, err_stream)
  | path :: more, progress, output, err_stream => match Gen.outside.File.open' (α := α) path with
    | .error _ => (1, progress, output, Gen.outside.Sink.print (α := α) err_stream ("Cannot open file " ++ path ++ "\n"))
    | .ok file =>
      let done := Gen.bin.cct.transcribe options operation { progress with file := path } file output err_stream
      if done.1 ≠ 0 then (done.1, done.2.1, done.2.2.2.1, done.2.2.2.2) else u3_files options operation more done.2.1 done.2.2.2.1 done.2.2.2.2

/-- Without a file the standard input is read; with files, they are read in order and the standard input is left alone. -/
theorem u3_drive (options : Gen.bin.cct.Options α) (operation : Gen.engine.Operation α) (progress : Gen.bin.cct.Progress) (output err_stream : Gen.outside.Sink) (in_stream : Gen.outside.File) :
    Gen.bin.cct.drive options operation progress output err_stream in_stream =
      if options.files = #[] then
        let done := Gen.bin.cct.transcribe options operation progress in_stream output err_stream
        (done.1, done.2.1, done.2.2.2.1, done.2.2.2.2, done.2.2.1)
      else
        let done := u3_files options operation options.files.toList progress output err_stream
        (done.1, done.2.1, done.2.2.1, done.2.2.2, in_stream) := by
  unfold Gen.bin.cct.drive
  dsimp only [id_pure, id_run]
  by_cases h : options.files = #[]
  · rw [ite_eq_left h, ite_eq_left (by rw [h]; rfl)]
  · rw [ite_eq_right h, ite_eq_right (by rwa [Array.isEmpty_iff])]
    rw [← Array.forIn_toList]
    generalize options.files.toList = files
    clear h
    induction files generalizing progress output err_stream with
    | nil => rfl
    | cons path more ih =>
      rw [List.forIn_cons, u3_files]
      cases Gen.outside.File.open' (α := α) path with
      | error e => rfl
      | ok file =>
        dsimp only
        by_cases g : (Gen.bin.cct.transcribe options operation { progress with file := path } file output err_stream).1 ≠ 0
        · rw [ite_eq_left g, ite_eq_left g]; rfl
        · rw [ite_eq_right g, ite_eq_right g]
          exact ih _ _ _

/-- What `run_with` does once the options are read, and it asks for no help and no version. -/
def u3_work (options : Gen.bin.cct.Options α) (out_stream err_stream : Gen.outside.Sink) (in_stream : Gen.outside.File) : Int × Gen.outside.Sink × Gen.outside.Sink × Gen.outside.File :=
  match Gen.bin.cct.resolve_operation (α := α) options.definition with
  | .error message => (1, out_stream, Gen.outside.Sink.print (α := α) err_stream ("cct: " ++ message ++ "\n"), in_stream)
  | .ok operation =>
    if options.inverse = true ∧ ¬ operation.has_inverse = true then (1, out_stream, Gen.outside.Sink.print (α := α) err_stream "Inverse operation not available\n", in_stream)
    else match options.output with
      | none =>
        let done := Gen.bin.cct.drive options operation ⟨options.skip_lines, "<stdin>"⟩ out_stream err_stream in_stream
        (done.1, done.2.2.1, done.2.2.2.1, done.2.2.2.2)
      | some path => match Gen.outside.File.create (α := α) path with
        | .error _ => (1, out_stream, Gen.outside.Sink.print (α := α) err_stream ("cct: Cannot open '" ++ path ++ "' for output\n"), in_stream)
        | .ok file =>
          let done := Gen.bin.cct.drive options operation ⟨options.skip_lines, "<stdin>"⟩ file err_stream in_stream
          (done.1, out_stream, done.2.2.2.1, done.2.2.2.2)

/-- The command, its own name put aside: options that are refused give the message, the usage and 1; `--help` gives the usage and 0, before the version, which gives the release and 0; then the operation is built, refused with its message, or with another one when the inverse is asked and there is none; the lines go to the output, or to the file of `-o` when it can be written, and then nothing goes to the output. -/
theorem u3_run_with (argv : Array String) (out_stream err_stream : Gen.outside.Sink) (in_stream : Gen.outside.File) :
    Gen.bin.cct.run_with (α := α) argv out_stream err_stream in_stream =
      match Gen.bin.cct.Options.parse (α := α) (argv.toList.drop 1).toArray with
      | .error message => (1, out_stream, Gen.outside.Sink.print (α := α) (Gen.outside.Sink.print (α := α) err_stream ("cct: " ++ message ++ "\n")) (Gen.bin.cct.usage (α := α) ++ "\n"), in_stream)
      | .ok options =>
        if options.help = true then (0, Gen.outside.Sink.print (α := α) out_stream (Gen.bin.cct.usage (α := α) ++ "\n"), err_stream, in_stream)
        else if options.version = true then (0, Gen.outside.Sink.print (α := α) out_stream ("cct: " ++ Gen.bin.cct.RELEASE (α := α) ++ "\n"), err_stream, in_stream)
        else u3_work options out_stream err_stream in_stream := by
  have sl : Rs.slice argv 1 (Int.ofNat argv.size) = (argv.toList.drop 1).toArray := by
    unfold Rs.slice
    apply Array.toList_inj.mp
    rw [Array.toList_extract, List.extract_eq_take_drop]
    simp
  unfold Gen.bin.cct.run_with
  dsimp only [id_pure, id_run]
  rw [sl]
  cases Gen.bin.cct.Options.parse (α := α) (argv.toList.drop 1).toArray with
  | error message => rfl
  | ok options =>
    dsimp only
    by_cases h1 : options.help = true
    · rw [ite_eq_left h1, ite_eq_left h1]
    rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : options.version = true
    · rw [ite_eq_left h2, ite_eq_left h2]
    rw [ite_eq_right h2, ite_eq_right h2]
    unfold u3_work
    cases Gen.bin.cct.resolve_operation (α := α) options.definition with
    | error message => rfl
    | ok operation =>
      dsimp only
      by_cases h3 : options.inverse = true ∧ ¬ operation.has_inverse = true
      · rw [ite_eq_left h3, ite_eq_left h3]
      rw [ite_eq_right h3, ite_eq_right h3]
      cases options.output with
      | none => rfl
      | some path =>
        dsimp only
        cases Gen.outside.File.create (α := α) path <;> rfl

/-- By definition: the command on the words the program was called with, which come from the outside. -/
theorem u3_cct_main (out_stream err_stream : Gen.outside.Sink) (in_stream : Gen.outside.File) :
    Gen.bin.cct.main (α := α) out_stream err_stream in_stream = Gen.bin.cct.run_with (α := α) Rs.World.arguments out_stream err_stream in_stream := rfl

end ProjModel.U3CctRun
