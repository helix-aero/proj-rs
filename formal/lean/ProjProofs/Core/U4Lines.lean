import ProjProofs.Reals
import ProjModel.Gen.bin.geod_cli
import ProjModel.Gen.bin.proj_cli.s00
import ProjModel.Gen.bin.proj_cli.s17
import ProjModel.Gen.bin.proj_cli.monitor.s04

/-! # Lines of `geod`, `proj` and their loops -/

namespace ProjModel

section loops
variable {σ : Type}

def u4_run (f : σ → ForInStep σ) : ℕ → σ → σ
  | 0, s => s
  | n + 1, s => match f s with
    | .done t => t
    | .yield t => u4_run f n t

private theorem u4_list_run (f : σ → ForInStep σ) : ∀ (l : List ℕ) (s : σ),
    (forIn (m := Id) l s fun _ s => f s) = u4_run f l.length s
  | [], s => rfl
  | a :: l, s => by
    simp only [List.forIn_cons, bind, List.length_cons, u4_run]
    cases h : f s with
    | done t => rfl
    | yield t => exact u4_list_run f l t

private theorem u4_range_run (f : σ → ForInStep σ) (n : ℕ) (s : σ) :
    (forIn (m := Id) [0:n] s fun _ s => f s) = u4_run f n s := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', u4_list_run]
  simp [Std.Legacy.Range.size]

end loops

/-- The line `fgets` gives of the text `l`: up to 199 bytes before the first newline, then a newline. -/
def u4_first (l : List Int) : Array Int := ((l.takeWhile (· ≠ 10)).take 199 ++ [10]).toArray

/-- Where the line after it starts. -/
def u4_after (l : List Int) (pos : ℕ) : ℕ := min (pos + ((l.drop pos).takeWhile (· ≠ 10)).length + 1) l.length

private def u4_skip (input : Array Int) (p : Int) : ForInStep Int :=
  match Rs.getO input p with
  | some c => if c = 10 then .done (p + 1) else .yield (p + 1)
  | _ => .done p

private theorem u4_skip_run (input : Array Int) : ∀ (n p : ℕ), p ≤ input.size → input.size ≤ p + n →
    u4_run (u4_skip input) n (p : Int) = (u4_after input.toList p : ℕ) := by
  intro n
  induction n with
  | zero =>
    intro p h k
    have : p = input.size := by omega
    subst this
    simp [u4_run, u4_after]; omega
  | succ n ih =>
    intro p h k
    rcases Nat.lt_or_ge p input.size with q | q
    · have e : input.toList.drop p = input[p] :: input.toList.drop (p + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using q)]; simp
      have g : Rs.getO input (p : Int) = some input[p] := by simp [Rs.getO, q]
      by_cases c : input[p] = 10
      · simp only [u4_run, u4_skip, g, c, ite_true, u4_after, e, List.takeWhile_cons]
        simp; omega
      · have r : u4_skip input (p : Int) = .yield ((p + 1 : ℕ) : Int) := by simp [u4_skip, g, c]
        simp only [u4_run, r]
        rw [ih (p + 1) q (by omega)]
        simp only [u4_after, e, List.takeWhile_cons]
        simp [c]; omega
    · have : p = input.size := by omega
      subst this
      simp [u4_run, u4_skip, Rs.getO, u4_after]; omega

private theorem u4_found : ∀ (l : List Int) (m i : ℕ), (l.take m).findIdx? (fun c => decide (c = 10)) = some i →
    l.takeWhile (· ≠ 10) = l.take i ∧ i < m ∧ l.take (i + 1) = l.take i ++ [10]
  | [], m, i, h => by simp at h
  | a :: l, 0, i, h => by simp at h
  | a :: l, m + 1, i, h => by
    rw [List.take_succ_cons, List.findIdx?_cons] at h
    by_cases c : a = 10
    · simp [c] at h
      subst h
      simp [c]
    · simp only [c, decide_false, Bool.false_eq_true, ite_false, Option.map_eq_some_iff] at h
      obtain ⟨j, h, rfl⟩ := h
      obtain ⟨h1, h2, h3⟩ := u4_found l m j h
      refine ⟨?_, by omega, ?_⟩
      · rw [List.takeWhile_cons]; simp only [c, not_false_eq_true, ne_eq, decide_true, ite_true, List.take_succ_cons]; rw [← h1]
      · rw [List.take_succ_cons, h3]; simp

private theorem u4_absent : ∀ (l : List Int) (m : ℕ), (l.take m).findIdx? (fun c => decide (c = 10)) = none →
    l.takeWhile (· ≠ 10) = l.take m ++ (l.drop m).takeWhile (· ≠ 10)
  | [], m, h => by simp
  | a :: l, 0, h => by simp
  | a :: l, m + 1, h => by
    rw [List.take_succ_cons, List.findIdx?_cons] at h
    by_cases c : a = 10
    · simp [c] at h
    · simp only [c, decide_false, Bool.false_eq_true, ite_false, Option.map_eq_none_iff] at h
      have := u4_absent l m h
      rw [List.takeWhile_cons]; simp only [c, not_false_eq_true, ne_eq, decide_true, ite_true, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      rw [← this]

variable {α : Type} [Num α]

/-- `geod` reads its input line by line as `fgets` does with a buffer of 200 bytes. -/
theorem u4_geod_next_line (input : Array Int) (p : ℕ) (small : input.size ≤ 1000000) :
    Gen.bin.geod_cli.next_line (α := α) input p = if p < input.size then
      (some (u4_first (input.toList.drop p)), ((u4_after input.toList p : ℕ) : Int)) else (none, (p : Int)) := by
  unfold Gen.bin.geod_cli.next_line
  simp only [Id.run, pure, bind]
  by_cases q : p < input.size
  swap
  · by_cases r : p = input.size
    · subst r; simp [Rs.slice]
    · have : ¬ ((p : Int) ≤ Int.ofNat input.size ∧ Int.ofNat input.size ≤ Int.ofNat input.size) := by simp; omega
      simp only [this, ite_false, q]
  have : ((p : Int) ≤ Int.ofNat input.size ∧ Int.ofNat input.size ≤ Int.ofNat input.size) := by simp; omega
  simp only [this, q, and_self, ite_true]
  have hl : (Rs.slice input (p : Int) (Int.ofNat input.size)).toList = input.toList.drop p := by simp [Rs.slice]
  generalize hr : Rs.slice input (p : Int) (Int.ofNat input.size) = rest at hl
  have hs : rest.size = input.size - p := by rw [← Array.length_toList, hl]; simp
  have hne : rest.isEmpty = false := by
    cases e : rest.isEmpty
    · rfl
    · simp only [Array.isEmpty_iff] at e; rw [e] at hs; simp only [Array.size_empty] at hs; omega
  simp only [hne, Bool.false_eq_true, ite_false]
  have hm : Rs.imin (Int.ofNat rest.size) ((Gen.bin.geod_cli.MAX_LINE (α := α) : Int) - 1) = ((min rest.size 199 : ℕ) : Int) := by
    simp [Rs.imin, Gen.bin.geod_cli.MAX_LINE]
  rw [hm]
  have hx : ∀ k : ℕ, (Rs.slice rest 0 (k : Int)) = (rest.toList.take k).toArray := by
    intro k; apply Array.toList_inj.mp; simp [Rs.slice]
  have ht : rest.toList.take (min rest.size 199) = rest.toList.take 199 := by
    rcases le_total rest.size 199 with h | h
    · rw [min_eq_left h, List.take_of_length_le (by simp), List.take_of_length_le (by simpa using h)]
    · rw [min_eq_right h]
  rw [hx, ht, List.findIdx?_toArray]
  cases hf : (rest.toList.take 199).findIdx? (fun c => decide (c = 10)) with
  | some i =>
    obtain ⟨h1, h2, h3⟩ := u4_found _ _ _ hf
    have h4 : i + 1 ≤ rest.toList.length := by
      have := congrArg List.length h3
      simp at this ⊢; omega
    simp only [Option.map_some, Bool.false_eq_true, ite_false]
    have : (Int.ofNat i + 1) = ((i + 1 : ℕ) : Int) := by simp
    rw [this, hx, h3]
    rw [hl] at h1 h4
    refine Prod.ext ?_ ?_
    · simp only [u4_first, h1, hl, List.take_take]
      rw [min_eq_right (by omega)]
    · simp only [u4_after, h1]
      simp at h4 ⊢
      rw [hs]; omega
  | none =>
    have h1 := u4_absent _ _ hf
    rw [hl] at h1
    simp only [Option.map_none, ite_true]
    refine Prod.ext ?_ ?_
    · simp only [u4_first, h1, hl]
      rcases le_total (input.toList.drop p).length 199 with h | h
      · rw [List.drop_eq_nil_of_le h]; simp
      · rw [List.take_append_of_le_length (by rw [List.length_take]; omega), List.take_take]; simp
    · have e : (p : Int) + Int.ofNat ((List.take 199 rest.toList).toArray).size = ((p + min 199 (input.size - p) : ℕ) : Int) := by
        simp [hs]
      have run := u4_range_run (u4_skip input) Rs.loopFuel ((p + min 199 (input.size - p) : ℕ) : Int)
      have run2 := u4_skip_run input Rs.loopFuel (p + min 199 (input.size - p)) (by simp at this; omega) (by unfold Rs.loopFuel; omega)
      simp only [u4_skip] at run
      simp only [e]
      refine Eq.trans run (run2.trans ?_)
      simp only [u4_after, h1, List.length_append]
      rcases le_total (input.size - p) 199 with h | h
      · rw [min_eq_right h]
        rw [List.drop_eq_nil_of_le (as := input.toList) (by simp; omega)]
        simp; omega
      · rw [min_eq_left h]
        simp; omega

/-- `proj` reads its input line by line as `geod` does. -/
theorem u4_proj_next_line (input : Array Int) (p : ℕ) (small : input.size ≤ 1000000) :
    Gen.bin.proj_cli.next_line (α := α) input p = if p < input.size then
      (some (u4_first (input.toList.drop p)), ((u4_after input.toList p : ℕ) : Int)) else (none, (p : Int)) :=
  u4_geod_next_line (α := α) input p small

/-- The lines of a text, as the reader gives them: cut at each newline, at most 199 bytes kept, a newline at the end. -/
def u4_split (l : List Int) : List (Array Int) :=
  if h : l = [] then [] else u4_first l :: u4_split (l.drop ((l.takeWhile (· ≠ 10)).length + 1))
termination_by l.length
decreasing_by
  have := List.length_pos_iff.mpr h
  simp; omega

private theorem u4_after_drop (l : List Int) (p : ℕ) :
    l.drop (u4_after l p) = (l.drop p).drop (((l.drop p).takeWhile (· ≠ 10)).length + 1) := by
  unfold u4_after
  rw [List.drop_drop]
  rcases le_total (p + ((l.drop p).takeWhile (· ≠ 10)).length + 1) l.length with h | h
  · rw [min_eq_left h, Nat.add_assoc]
  · rw [min_eq_right h, List.drop_eq_nil_of_le le_rfl, List.drop_eq_nil_of_le (by omega)]

private theorem u4_line_loop {σ τ : Type} (input : Array Int) (F : σ → ForInStep σ) (pos : σ → Int) (seen : σ → τ)
    (step : τ → Array Int → τ)
    (h1 : ∀ (s : σ) (p : ℕ), pos s = p → p < input.size → ∃ t, F s = .yield t ∧
      pos t = (u4_after input.toList p : ℕ) ∧ seen t = step (seen s) (u4_first (input.toList.drop p)))
    (h2 : ∀ (s : σ) (p : ℕ), pos s = p → input.size ≤ p → ∃ t, F s = .done t ∧ seen t = seen s) :
    ∀ (n p : ℕ) (s : σ), pos s = p → input.size ≤ p + n →
      seen (u4_run F n s) = (u4_split (input.toList.drop p)).foldl step (seen s) := by
  intro n
  induction n with
  | zero =>
    intro p s h k
    rw [List.drop_eq_nil_of_le (by simpa using k), u4_split]
    simp [u4_run]
  | succ n ih =>
    intro p s h k
    rcases Nat.lt_or_ge p input.size with q | q
    · obtain ⟨t, a, b, c⟩ := h1 s p h q
      have e : u4_run F (n + 1) s = u4_run F n t := by simp only [u4_run, a]
      have big : p + 1 ≤ u4_after input.toList p := by
        unfold u4_after; simp; omega
      rw [e, ih _ t b (by omega), c]
      conv_rhs => rw [u4_split]
      have ne : input.toList.drop p ≠ [] := by
        intro z; have := congrArg List.length z; simp at this; omega
      rw [dite_eq_right ne, List.foldl_cons, u4_after_drop]
    · obtain ⟨t, a, b⟩ := h2 s p h q
      have e : u4_run F (n + 1) s = t := by simp only [u4_run, a]
      rw [e, b, List.drop_eq_nil_of_le (by simpa using q), u4_split]
      simp

/-- No line is lost, none is made up: a text of whole lines of less than 200 bytes is its lines, one after the other. -/
theorem u4_split_join (ls : List (List Int)) (h : ∀ l ∈ ls, 10 ∉ l ∧ l.length < 200) :
    u4_split (ls.flatMap (· ++ [10])) = ls.map fun l => (l ++ [10]).toArray := by
  induction ls with
  | nil => rw [u4_split]; simp
  | cons l ls ih =>
    obtain ⟨a, b⟩ := h l (by simp)
    have e : (l ++ [10] ++ ls.flatMap (· ++ [10])).takeWhile (· ≠ 10) = l := by
      rw [List.append_assoc, List.takeWhile_append_of_pos (by intro x hx; simp; rintro rfl; exact a hx)]
      simp
    rw [List.flatMap_cons, u4_split, dite_eq_right (by simp)]
    unfold u4_first
    rw [e, List.take_of_length_le (by omega), List.map_cons]
    congr 1
    rw [List.drop_left' (by simp)]
    exact ih fun l hl => h l (by simp [hl])

theorem u4_first_back (l : List Int) : (u4_first l).back? = some 10 := by simp [u4_first, Array.back?_eq_getElem?]

/-! ## `geod` -/

open Gen.bin.geod_cli in
/-- What `geod` writes for one line, and its state after it. -/
def u4_geod_line (o : Options) (s : Array Int × Calc α) (line : Array Int) : Array Int × Calc α :=
  if Rs.getO line 0 = some (o.tag' (α := α)) then (s.1 ++ line, s.2) else
    let (used, c) := parse_record line o s.2
    (s.1 ++ Rs.bytes (record_text o c) ++ Rs.slice line (if used = line.size then used - 1 else used) line.size, c)

/-- `geod` writes the lines of its input one after the other, in order: a tag line as it is, any other line
as the values of its record then the rest of the line after the text that was read. -/
theorem u4_geod_process (input : Array Int) (o : Gen.bin.geod_cli.Options) (c : Gen.bin.geod_cli.Calc α) (small : input.size ≤ 1000000) :
    Gen.bin.geod_cli.process input o c = (u4_split input.toList).foldl (u4_geod_line o) (#[], c) := by
  unfold Gen.bin.geod_cli.process
  simp only [Id.run, pure, bind]
  rw [u4_range_run]
  refine (u4_line_loop (σ := Gen.bin.geod_cli.Calc α × Array Int × Int) (τ := Array Int × Gen.bin.geod_cli.Calc α) input _
    (fun s => s.2.2) (fun s => (s.2.1, s.1)) (u4_geod_line o) ?_ ?_ Rs.loopFuel 0 (c, #[], 0) rfl (by unfold Rs.loopFuel; omega)).trans (by simp)
  · rintro ⟨c, out, pos⟩ p rfl q
    simp only [u4_geod_next_line input p small, q, ite_true, u4_geod_line]
    by_cases t : Rs.getO (u4_first (input.toList.drop p)) 0 = some (o.tag' (α := α))
    · simp only [t, ite_true]; exact ⟨_, rfl, rfl, rfl⟩
    · simp only [t, ite_false]
      split
      · next h => exact ⟨_, rfl, rfl, by simp only [Int.ofNat_eq_natCast] at h ⊢; simp only [h, ite_true]⟩
      · next h => exact ⟨_, rfl, rfl, by simp only [Int.ofNat_eq_natCast] at h ⊢; simp only [h, ite_false]⟩
  · rintro ⟨c, out, pos⟩ p rfl q
    simp only [u4_geod_next_line input p small, Nat.not_lt.mpr q, ite_false]
    exact ⟨_, rfl, rfl⟩

/-! ## `proj -V` -/

section monitor
open Gen.bin.proj_cli

/-- An `I` or `i` at the start of a line makes that line inverse and is not part of its numbers. -/
def u4_direction (o : Options α) (line : Array Int) : Bool × Int :=
  match Rs.getO line 0 with
  | some 73 | some 105 => (true, 1)
  | _ => (o.inverse, 0)

/-- What `proj -V` makes of one line that is not a tag line: its block, after the rest of the line, or a message. -/
def u4_verbose (o : Options α) (job : Job α) (line : Array Int) : Except String (Array Int) :=
  let (inverse, start) := u4_direction o line
  let (first, second, rest) := monitor.read_pair (Rs.slice line start (Int.ofNat line.size))
    (if inverse = true then Gen.dms.strtod (α := α) else Gen.bin.dms.dmstor)
  let (u, v) := if o.reversal.input = true then (second, first) else (first, second)
  let point : Except Unit (α × α × α × α) := if inverse = true then
      let (x, y) := match o.prescale with | some k => (u * k, v * k) | none => (u, v)
      (job.unproject x y).map fun (lam, phi) => (lam, phi, x, y)
    else (job.project u v).map fun (x, y) =>
      let (x, y) := match o.postscale with | some k => (x * k, y * k) | none => (x, y)
      (u, v, x, y)
  match point with
  | .error _ => .error "point cannot be projected"
  | .ok (lam, phi, x, y) => match monitor.block lam phi x y job o with
    | none => .error "failed to compute factors"
    | some block => .ok ((if rest ≠ #[10] then rest else #[]) ++ Rs.bytes block)

/-- One line of `proj -V`, on what was written and the messages. -/
def u4_verbose_line (o : Options α) (job : Job α) (s : Array Int × Array String) (line : Array Int) : Array Int × Array String :=
  if Rs.getO line 0 = some o.tag' then (s.1 ++ line, s.2) else match u4_verbose o job line with
    | .ok text => (s.1 ++ text, s.2)
    | .error e => (s.1, s.2.push e)

/-- `proj -V` goes through the lines in order. Each one is copied (a tag line), gives its block, or gives one message. -/
theorem u4_verbose_lines (input out : Array Int) (o : Options α) (job : Job α) (errs : Array String) (small : input.size ≤ 1000000) :
    monitor.verbose_lines input o job out errs = (u4_split input.toList).foldl (u4_verbose_line o job) (out, errs) := by
  unfold monitor.verbose_lines
  simp only [Id.run, pure, bind]
  rw [u4_range_run]
  refine (u4_line_loop (σ := Array Int × Array String × Int) (τ := Array Int × Array String) input _
      (fun s => s.2.2) (fun s => (s.1, s.2.1)) (u4_verbose_line o job) ?_ ?_ Rs.loopFuel 0 (out, errs, 0) rfl (by unfold Rs.loopFuel; omega)).trans (by simp)
  · rintro ⟨out, errs, pos⟩ p rfl q
    have back := u4_first_back (input.toList.drop p)
    simp only [u4_proj_next_line input p small, q, ite_true, u4_verbose_line]
    generalize u4_first (input.toList.drop p) = line at back
    simp only [back, ne_eq, not_true_eq_false, ite_false]
    by_cases t : Rs.getO line 0 = some o.tag'
    · simp only [t, ite_true]; exact ⟨_, rfl, rfl, rfl⟩
    · simp only [t, ite_false, u4_verbose]
      have e : monitor.verbose_lines.match_6 (fun _ => Bool × Int) (Rs.getO line 0) (fun _ => (true, 1)) (fun _ => (true, 1)) (fun _ => (o.inverse, 0)) = u4_direction o line := rfl
      simp only [e]
      generalize u4_direction o line = dir
      obtain ⟨b, st⟩ := dir
      simp only
      generalize monitor.read_pair (Rs.slice line st (Int.ofNat line.size)) (if b = true then Gen.dms.strtod (α := α) else Gen.bin.dms.dmstor) = r
      obtain ⟨x1, x2, rest⟩ := r
      simp only
      cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true]
      · generalize job.project _ _ = q
        cases q with
        | error e => exact ⟨_, rfl, rfl, rfl⟩
        | ok q =>
          cases hk : o.postscale <;> simp only [Except.map]
          all_goals
            generalize monitor.block _ _ _ _ job o = bl
            cases bl with
            | none => exact ⟨_, rfl, rfl, rfl⟩
            | some bl => simp only; split <;> exact ⟨_, rfl, rfl, by simp [*]⟩
      · cases hk : o.prescale <;> simp only
        all_goals
          generalize job.unproject _ _ = q
          cases q with
          | error e => exact ⟨_, rfl, rfl, rfl⟩
          | ok q =>
            simp only [Except.map]
            generalize monitor.block _ _ _ _ job o = bl
            cases bl with
            | none => exact ⟨_, rfl, rfl, rfl⟩
            | some bl => simp only; split <;> exact ⟨_, rfl, rfl, by simp [*]⟩
  · rintro ⟨out, errs, pos⟩ p rfl q
    simp only [u4_proj_next_line input p small, Nat.not_lt.mpr q, ite_false]
    exact ⟨_, rfl, rfl⟩

end monitor

/-! ## The whole programs -/

/-- What a stream holds after `b` is written on it: nothing more when it is closed. -/
def u4_put (s : Gen.outside.Sink) (b : Array Int) : Gen.outside.Sink :=
  if s.open' = true then { s with bytes := s.bytes ++ b } else s

/-- What is left to read of the standard input. -/
def u4_unread (i : Gen.outside.File) : Array Int := Rs.slice i.bytes (Rs.imin i.at' (Int.ofNat i.bytes.size)) (Int.ofNat i.bytes.size)

/-- The standard input, read to its end. -/
def u4_ended (i : Gen.outside.File) : Gen.outside.File := { i with at' := Int.ofNat i.bytes.size }

private theorem u4_write (s : Gen.outside.Sink) (b : Array Int) : ∃ e, s.write_all (α := α) b = if s.open' = true then .ok (u4_put s b) else .error e := by
  obtain ⟨l, op⟩ := s
  cases op
  · exact ⟨_, rfl⟩
  · exact ⟨default, rfl⟩

private theorem u4_write_on (s : Gen.outside.Sink) (b : Array Int) (h : s.open' = true) : s.write_all (α := α) b = .ok (u4_put s b) := by
  obtain ⟨e, k⟩ := u4_write (α := α) s b
  rw [k, h]; rfl

private theorem u4_write_off (s : Gen.outside.Sink) (b : Array Int) (h : s.open' = false) : (∃ e, s.write_all (α := α) b = .error e) ∧ u4_put s b = s := by
  obtain ⟨e, k⟩ := u4_write (α := α) s b
  exact ⟨⟨e, by rw [k, h]; rfl⟩, by simp [u4_put, h]⟩

private theorem u4_none (s : Gen.outside.Sink) (b : Array Int) (h : s.open' = false) :
    s.write_all (α := α) b = .error (Gen.outside.IoError.new (α := α) Gen.outside.ErrorKind.PermissionDenied "Permission denied (os error 13)") := by
  obtain ⟨l, op⟩ := s
  cases op
  · rfl
  · simp at h

private theorem u4_shut (s : Gen.outside.Sink) (b : Array Int) (h : s.open' = false) : u4_put s b = s := by simp [u4_put, h]

private theorem u4_yields {β σ τ : Type} (seen : σ → τ) (I : σ → Prop) (f : β → σ → Id (ForInStep σ)) (g : τ → β → τ)
    (h : ∀ a s, I s → ∃ t, f a s = ForInStep.yield t ∧ I t ∧ seen t = g (seen s) a) (l : Array β) : ∀ s, I s →
    I (forIn (m := Id) l s f) ∧ seen (forIn (m := Id) l s f) = l.foldl g (seen s) := by
  simp only [← Array.foldl_toList, ← Array.forIn_toList]
  induction l.toList with
  | nil => intro s hs; exact ⟨hs, rfl⟩
  | cons a l ih =>
    intro s hs
    obtain ⟨t, k, ht, e⟩ := h a s hs
    simp only [List.forIn_cons, bind, k, List.foldl_cons, ← e]
    exact ih t ht

open Gen.bin.geod_cli in
/-- `geod` on one input file: its lines on the standard output, or a message when it does not open. -/
def u4_geod_file (program : String) (o : Options) (s : Gen.outside.Sink × Gen.outside.Sink × Gen.outside.File × Calc α) (name : String) :
    Gen.outside.Sink × Gen.outside.Sink × Gen.outside.File × Calc α :=
  let (out, err, i, c) := s
  if name = "-" then (u4_put out (process (u4_unread i) o c).1, err, u4_ended i, (process (u4_unread i) o c).2)
  else match Gen.outside.read (α := α) name with
    | .ok bytes => (u4_put out (process bytes o c).1, err, i, (process bytes o c).2)
    | .error _ => (out, u4_put err (Rs.bytes ("<" ++ program ++ ">: input file: " ++ name ++ "\n")), i, c)

section geod
open Gen.bin.geod_cli

/-- The options `geod` starts from: the name of the program gives the direction. -/
def u4_geod_start (argv : Array String) : Options :=
  { full := false, inverse := decide (Gen.bin.dms.direction_of (α := α) (Gen.bin.dms.program_name (α := α) argv) = Gen.bin.dms.Direction.Inverse), tag := none, pos_azi := false, oform := none, osform := none, dms := Gen.dms.DmsFormat.default' (α := α), list := none }

/-- A refusal of `geod`: status 1 and two lines on the error stream, the message then `program abnormally terminated`. -/
theorem u4_geod_fail (program message : String) (err : Gen.outside.Sink) : fail (α := α) program message err =
    (1, u4_put (u4_put err (Rs.bytes ("<" ++ program ++ ">: " ++ message ++ "\n"))) (Rs.bytes "program abnormally terminated\n")) := by
  unfold fail
  simp only [Id.run, pure]
  cases k : err.open'
  · obtain ⟨⟨e, k1⟩, k2⟩ := u4_write_off (α := α) err (Rs.bytes ("<" ++ program ++ ">: " ++ message ++ "\n")) k
    obtain ⟨⟨e, k3⟩, k4⟩ := u4_write_off (α := α) err (Rs.bytes "program abnormally terminated\n") k
    simp only [k1, k2, k3, k4]
  · have k' : (u4_put err (Rs.bytes ("<" ++ program ++ ">: " ++ message ++ "\n"))).open' = true := by simp [u4_put, k]
    simp only [u4_write_on _ _ k, u4_write_on _ _ k']

/-- A list of `geod`: the text on the standard output, status 0. -/
theorem u4_geod_list_out (text : String) (out : Gen.outside.Sink) : list_out (α := α) text out = (0, u4_put out (Rs.bytes text)) := by
  unfold list_out
  simp only [Id.run, pure]
  cases k : out.open'
  · obtain ⟨⟨e, k1⟩, k2⟩ := u4_write_off (α := α) out (Rs.bytes text) k
    simp only [k1, k2]
  · simp only [u4_write_on _ _ k]

omit [Num α] in
private theorem u4_wrap {ρ β σ : Type} (l : Array β) (s : σ) (F : β → Option ρ × σ → Id (ForInStep (Option ρ × σ))) (g : σ → β → σ)
    (h : ∀ a s, s.1 = none → ∃ t, F a s = ForInStep.yield t ∧ t.1 = none ∧ t.2 = g s.2 a) :
    forIn (m := Id) l (none, s) F = (none, l.foldl g s) := by
  obtain ⟨k1, k2⟩ := u4_yields (fun s => s.2) (fun s => s.1 = none) F g h l (none, s) rfl
  exact Prod.ext k1 k2

variable (argv : Array String) (out err : Gen.outside.Sink) (i : Gen.outside.File)

/-- `geod` with no argument writes its usage on the error stream and ends with 0. With an argument it refuses, it writes the message, then
`program abnormally terminated`, and ends with 1. -/
theorem u4_geod_run_refused :
    (Rs.slice argv 1 argv.size = #[] → run (α := α) argv out err i = (0, out, u4_put err (Rs.bytes ("usage: " ++ Gen.bin.dms.program_name (α := α) argv ++ " [-afFIlptwW [args]] [+opt[=arg] ...] [file ...]\n")), i)) ∧
    ∀ m rest, Rs.slice argv 1 argv.size ≠ #[] → parse_args (α := α) (Rs.slice argv 1 argv.size) (u4_geod_start (α := α) argv) #[] #[] = .error (m, rest) →
      run (α := α) argv out err i = (1, out, (fail (α := α) (Gen.bin.dms.program_name (α := α) argv) m err).2, i) := by
  constructor
  · intro h
    unfold run
    simp only [Id.run, pure, bind, Int.ofNat_eq_natCast, h, Array.isEmpty_empty, ite_true]
    cases k : err.open'
    · obtain ⟨⟨e, k1⟩, k2⟩ := u4_write_off (α := α) err (Rs.bytes ("usage: " ++ Gen.bin.dms.program_name (α := α) argv ++ " [-afFIlptwW [args]] [+opt[=arg] ...] [file ...]\n")) k
      simp only [k1, k2]
    · simp only [u4_write_on _ _ k]
  · rintro m ⟨a, b, c⟩ h k
    have h' : (Rs.slice argv 1 argv.size).isEmpty = false := by simpa [Array.isEmpty_eq_false_iff] using h
    unfold run
    unfold u4_geod_start at k
    simp only [Id.run, pure, bind, Int.ofNat_eq_natCast, h', Bool.false_eq_true, ite_false, k, Except.map, Except.mapError]
    rw [u4_geod_fail]

/-- `geod` without a list or an arc mode: it goes through its files in order (`-`, the standard input, when there is none) and ends with 0. -/
theorem u4_geod_run_files (o : Options) (p files : Array String) (c : Calc α) (h1 : Rs.slice argv 1 argv.size ≠ #[])
    (h2 : parse_args (α := α) (Rs.slice argv 1 argv.size) (u4_geod_start (α := α) argv) #[] #[] = .ok (o, p, files))
    (h3 : o.list = none) (h4 : setup p = .ok (c, none)) :
    let r := (if files = #[] then #["-"] else files).foldl (u4_geod_file (Gen.bin.dms.program_name (α := α) argv) o) (out, err, i, c)
    run (α := α) argv out err i = (0, r.1, r.2.1, r.2.2.1) := by
  have h' : (Rs.slice argv 1 argv.size).isEmpty = false := by simpa [Array.isEmpty_eq_false_iff] using h1
  intro r
  unfold run
  unfold u4_geod_start at h2
  simp only [Id.run, pure, bind, Int.ofNat_eq_natCast, h', Bool.false_eq_true, ite_false, h2, h3, h4,  Except.map, Except.mapError, Gen.outside.File.read_to_end, Except.pure, Except.toOption]
  have e : (if files = #[] then #["-"] else files) = if files.isEmpty = true then files.push "-" else files := by
    by_cases hf : files = #[]
    · subst hf; rfl
    · have : files.isEmpty = false := by simpa [Array.isEmpty_eq_false_iff] using hf
      simp [this, hf]
  simp only [r, e]
  split
  all_goals
    generalize hr : forIn (m := Id) (_ : Array String) (_ : Option (Int × Gen.outside.Sink × Gen.outside.Sink × Gen.outside.File) × Gen.outside.Sink × Gen.outside.Sink × Gen.outside.File × Calc α) _ = r
    rw [← hr, u4_wrap _ (out, err, i, c) _ (u4_geod_file (Gen.bin.dms.program_name (α := α) argv) o)]
    clear hr
    rintro name ⟨_, out, err, i, c⟩ rfl
    unfold u4_geod_file
    by_cases hn : name = "-"
    · simp only [hn, ite_true, Option.isNone_some, Bool.false_eq_true, ite_false, Array.empty_append]
      cases k : out.open'
      · obtain ⟨⟨e, k1⟩, k2⟩ := u4_write_off (α := α) out (process (u4_unread i) o c).1 k
        simp only [u4_unread, Int.ofNat_eq_natCast] at k1 k2 ⊢
        simp only [k1, k2]
        exact ⟨_, rfl, rfl, rfl⟩
      · simp only [u4_write_on _ _ k]
        exact ⟨_, rfl, rfl, rfl⟩
    · simp only [hn, ite_false]
      cases hr : Gen.outside.read (α := α) name with
      | ok bytes =>
        cases k : out.open'
        · obtain ⟨⟨e, k1⟩, k2⟩ := u4_write_off (α := α) out (process bytes o c).1 k
          simp only [k1, k2]
          exact ⟨_, rfl, rfl, rfl⟩
        · simp only [u4_write_on _ _ k]
          exact ⟨_, rfl, rfl, rfl⟩
      | error e =>
        cases k : err.open'
        · obtain ⟨⟨e, k1⟩, k2⟩ := u4_write_off (α := α) err (Rs.bytes ("<" ++ Gen.bin.dms.program_name (α := α) argv ++ ">: input file: " ++ name ++ "\n")) k
          simp only [k1, k2]
          exact ⟨_, rfl, rfl, rfl⟩
        · simp only [u4_write_on _ _ k]
          exact ⟨_, rfl, rfl, rfl⟩

/-- What `geod` does once its arguments are read. `-l` and `-le` write the ellipsoids and `-lu` the units, with status 0; another letter is refused.
A set up that fails is refused. An arc or a geodesic takes no file: its points go to the standard output, with status 0, and the standard input is not read. -/
theorem u4_geod_run_modes (o : Options) (p files : Array String) (h1 : Rs.slice argv 1 argv.size ≠ #[])
    (h2 : parse_args (α := α) (Rs.slice argv 1 argv.size) (u4_geod_start (α := α) argv) #[] #[] = .ok (o, p, files)) :
    let refused := fun m => (((1 : Int), out, (fail (α := α) (Gen.bin.dms.program_name (α := α) argv) m err).2, i) : Int × Gen.outside.Sink × Gen.outside.Sink × Gen.outside.File)
    (∀ l, o.list = some l → run (α := α) argv out err i = match Rs.getO (Rs.chars l) 0 with
      | none | some 'e' => (0, u4_put out (Rs.bytes (Gen.bin.lists.ellipsoids (α := α))), err, i)
      | some 'u' => (0, u4_put out (Rs.bytes (Gen.bin.lists.units (α := α))), err, i)
      | some c => refused ("invalid list option: l" ++ String.singleton c)) ∧
    (∀ m, o.list = none → setup (α := α) p = .error m → run (α := α) argv out err i = refused m) ∧
    (∀ (c : Calc α) m, o.list = none → setup p = .ok (c, some m) → run (α := α) argv out err i =
      if files = #[] then (0, u4_put out (Rs.bytes (run_mode c o m).1), err, i) else refused "files specified for arc/geodesic mode") := by
  have h' : (Rs.slice argv 1 argv.size).isEmpty = false := by simpa [Array.isEmpty_eq_false_iff] using h1
  unfold u4_geod_start at h2
  refine ⟨fun l h3 => ?_, fun m h3 h4 => ?_, fun c m h3 h4 => ?_⟩
  · unfold run
    simp only [Id.run, pure, bind, Int.ofNat_eq_natCast, h', Bool.false_eq_true, ite_false, h2, h3, Except.map, Except.mapError, u4_geod_list_out, u4_geod_fail]
    split <;> simp only [*]
  · unfold run
    simp only [Id.run, pure, bind, Int.ofNat_eq_natCast, h', Bool.false_eq_true, ite_false, h2, h3, h4, Except.map, Except.mapError, u4_geod_fail]
  · unfold run
    simp only [Id.run, pure, bind, Int.ofNat_eq_natCast, h', Bool.false_eq_true, ite_false, h2, h3, h4, Except.map, Except.mapError, u4_geod_fail]
    by_cases hf : files = #[]
    · subst hf
      simp only [Array.isEmpty_empty, not_true_eq_false, ite_false, ite_true]
      cases k : out.open'
      · obtain ⟨⟨e, k1⟩, k2⟩ := u4_write_off (α := α) out (Rs.bytes (run_mode c o m).1) k
        simp only [k1, k2]
      · simp only [u4_write_on _ _ k]
    · have : files.isEmpty = false := by simpa [Array.isEmpty_eq_false_iff] using hf
      simp [this, hf]

end geod

section proj
open Gen.bin.proj_cli

/-- One line of `proj` in text mode, on what was written and on whether a factor failed before. -/
def u4_proj_line (o : Options α) (job : Job α) (s : Array Int × Bool) (line : Array Int) : Array Int × Bool :=
  if Rs.getO line 0 = some o.tag' then (if o.binary.output = true then s.1 else s.1 ++ line, s.2)
  else (s.1 ++ (record line o job s.2).1, (record line o job s.2).2)

/-- The record `k` of `proj -i`: two numbers of eight bytes. -/
def u4_proj_binary (o : Options α) (job : Job α) (input : Array Int) (s : Array Int × Bool) (k : Int) : Array Int × Bool :=
  let r := measure (Num.ofBits (Rs.leInt (Rs.slice input (16 * k) (16 * k + 8)))) (Num.ofBits (Rs.leInt (Rs.slice input (16 * k + 8) (16 * k + 16)))) o job s.2
  (s.1 ++ if o.binary.output = true then binary_out r.1 else (Rs.bytes (text_out r.1 o job)).push 10, r.2)

/-- The eight bytes of a number are the first eight of the slice. -/
theorem u4_to_array (b : Array Int) : to_array (α := α) b = Rs.slice b 0 8 := by
  unfold to_array
  simp only [Id.run, pure]

private theorem u4_record_first (x : Array Int) (k : Int) :
    to_array (α := α) (Rs.slice (Rs.slice x (16 * k) (16 * k + 16)) 0 8) = Rs.slice x (16 * k) (16 * k + 8) := by
  rw [u4_to_array]
  unfold Rs.slice
  apply Array.ext
  · simp; omega
  · intro j h1 h2
    simp

private theorem u4_record_second (x : Array Int) (k : Int) :
    to_array (α := α) (Rs.slice (Rs.slice x (16 * k) (16 * k + 16)) 8 (Rs.slice x (16 * k) (16 * k + 16)).size) = Rs.slice x (16 * k + 8) (16 * k + 16) := by
  rw [u4_to_array]
  unfold Rs.slice
  apply Array.ext
  · simp; omega
  · intro j h1 h2
    simp at h1 h2 ⊢
    congr 1
    omega

local macro "u4_send" s:ident : tactic => `(tactic|
  (rcases Bool.eq_false_or_eq_true (Gen.outside.Sink.open' $s) with k | k <;>
    first | simp only [u4_write_on $s _ k] | simp only [u4_none $s _ k, u4_shut $s _ k]))

variable (argv : Array String) (out err : Gen.outside.Sink) (i : Gen.outside.File)

/-- What `proj` writes before the points: the list of `-v`, then the figure of `-V`. -/
def u4_proj_head (o : Options α) (job : Job α) : Array Int :=
  (if o.monitor ≠ .Off then Rs.bytes (monitor.parameter_list job) else #[]) ++ if o.monitor = .Figure then Rs.bytes (monitor.figure job o) else #[]

/-- The usage of `proj` (status 0), and its refusals: bad arguments (status 1), a bad list letter, a projection that cannot be opened (status 3).
Each one writes its message on the error stream and reads nothing. -/
theorem u4_proj_run_refused :
    let program := Gen.bin.dms.program_name (α := α) argv
    let args := Rs.slice argv 1 argv.size
    let asked := args = #[] ∨ "-h" ∈ args ∨ "--help" ∈ args
    let parsed := Options.parse (α := α) args (Gen.bin.dms.direction_of (α := α) program)
    (asked → run (α := α) argv out err i = (0, out, u4_put err (Rs.bytes ("usage: " ++ program ++ " [-EfIStTwW [args]] [+opt[=arg] ...] [EPSG:code]\n")), i)) ∧
    (∀ m, ¬ asked → parsed = .error m → run (α := α) argv out err i = (1, out, u4_put err (Rs.bytes (program ++ ": " ++ m ++ "\n")), i)) ∧
    (∀ o l, ¬ asked → parsed = .ok o → o.list = some l →
      run (α := α) argv out err i = ((list_switch (α := α) program l out err).1, (list_switch (α := α) program l out err).2.1, (list_switch (α := α) program l out err).2.2, i)) ∧
    (∀ o m, ¬ asked → parsed = .ok o → o.list = none → Job.open' o = .error m →
      run (α := α) argv out err i = (3, out, u4_put err (Rs.bytes (program ++ ": " ++ m ++ "\n")), i)) := by
  intro program args asked parsed
  have h : asked ↔ (args.isEmpty = true ∨ args.any (fun arg => decide (arg = "-h") || decide (arg = "--help")) = true) := by
    simp only [asked, Array.isEmpty_iff, Array.any_eq_true', Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro (h | h | h)
      · exact .inl h
      · exact .inr ⟨_, h, .inl rfl⟩
      · exact .inr ⟨_, h, .inr rfl⟩
    · rintro (h | ⟨x, h, rfl | rfl⟩)
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
  rw [h]
  simp only [parsed, args, program]
  refine ⟨fun h => ?_, fun m h h1 => ?_, fun o l h h1 h2 => ?_, fun o m h h1 h2 h3 => ?_⟩
  all_goals
    unfold run
    simp only [Id.run, pure, bind, Int.ofNat_eq_natCast, h, ite_true, ite_false, *]
  all_goals
    generalize Rs.bytes _ = text
    cases k : err.open'
    · obtain ⟨⟨e, k1⟩, k2⟩ := u4_write_off (α := α) err text k
      simp only [k1, k2]
    · simp only [u4_write_on _ _ k]

/-- `proj` on lines of text: it writes its head, then what each line gives, in order; status 0. The error stream is left alone. -/
theorem u4_proj_run_text (o : Options α) (job : Job α)
    (h1 : ¬ ((Rs.slice argv 1 argv.size).isEmpty = true ∨ (Rs.slice argv 1 argv.size).any (fun arg => decide (arg = "-h") || decide (arg = "--help")) = true))
    (h2 : Options.parse (α := α) (Rs.slice argv 1 argv.size) (Gen.bin.dms.direction_of (α := α) (Gen.bin.dms.program_name (α := α) argv)) = .ok o)
    (h3 : o.list = none) (h4 : Job.open' o = .ok job) (small : (u4_unread i).size ≤ 1000000) :
    (o.monitor ≠ .Figure → o.binary.input = false → run (α := α) argv out err i =
      (0, u4_put out ((u4_split (u4_unread i).toList).foldl (u4_proj_line o job) (u4_proj_head o job, false)).1, err, u4_ended i)) ∧
    (o.monitor ≠ .Figure → o.binary.input = true → run (α := α) argv out err i =
      (0, u4_put out ((Rs.rangeI 0 (Int.tdiv (u4_unread i).size 16)).foldl (u4_proj_binary o job (u4_unread i)) (u4_proj_head o job, false)).1, err, u4_ended i)) ∧
    (o.monitor = .Figure → (o.binary.input = true ∨ o.binary.output = true) → run (α := α) argv out err i =
      (1, u4_put out (u4_proj_head o job), u4_put err (Rs.bytes (Gen.bin.dms.program_name (α := α) argv ++ ": while processing file: <stdin>\nbinary I/O not available in -V option\n")), u4_ended i)) ∧
    (o.monitor = .Figure → ¬ (o.binary.input = true ∨ o.binary.output = true) → run (α := α) argv out err i =
      (0, u4_put out (monitor.verbose_lines (u4_unread i) o job (u4_proj_head o job) #[]).1,
        (monitor.verbose_lines (u4_unread i) o job (u4_proj_head o job) #[]).2.foldl (fun s e => u4_put s (Rs.bytes (Gen.bin.dms.program_name (α := α) argv ++ ": " ++ e ++ "\n"))) err, u4_ended i)) := by
  have hu : Rs.slice i.bytes (Rs.imin i.at' (Int.ofNat i.bytes.size)) (Int.ofNat i.bytes.size) = u4_unread i := rfl
  have he : ({ bytes := i.bytes, at' := Int.ofNat i.bytes.size } : Gen.outside.File) = u4_ended i := rfl
  refine ⟨fun h5 h6 => ?_, fun h5 h6 => ?_, fun h5 h6 => ?_, fun h5 h6 => ?_⟩
  all_goals
    unfold run
    simp only [Id.run, pure, bind, Int.ofNat_eq_natCast, h1, h2, h3, h4, h5, h6, Bool.false_eq_true, ite_false, ite_true, Gen.outside.File.read_to_end, Except.map, Except.pure, Except.toOption,
      Option.isNone_some, Array.empty_append, ne_eq]
    simp only [Int.ofNat_eq_natCast] at hu he
    simp only [hu, he]
  · by_cases hm : o.monitor = .Off
    all_goals
      simp only [hm, not_true_eq_false, not_false_eq_true, ite_true, ite_false, u4_proj_head, h5, ne_eq, Array.append_empty, reduceCtorEq]
      rw [u4_range_run]
      generalize hr : u4_run _ Rs.loopFuel _ = r
      have key := (congrArg (fun r : Array Int × Bool × Int => (r.1, r.2.1)) hr.symm).trans (u4_line_loop (σ := Array Int × Bool × Int) (τ := Array Int × Bool) (u4_unread i) _
        (fun s => s.2.2) (fun s => (s.1, s.2.1)) (u4_proj_line o job) (by
          rintro ⟨out, seen, pos⟩ p rfl q
          simp only [u4_proj_next_line (u4_unread i) p small, q, ite_true, u4_proj_line]
          split
          · split
            · next h => exact ⟨_, rfl, rfl, by simp [h]⟩
            · next h => exact ⟨_, rfl, rfl, by simp at h; simp [h]⟩
          · exact ⟨_, rfl, rfl, rfl⟩) (by
          rintro ⟨out, seen, pos⟩ p rfl q
          simp only [u4_proj_next_line (u4_unread i) p small, Nat.not_lt.mpr q, ite_false]
          exact ⟨_, rfl, rfl⟩) Rs.loopFuel 0 _ rfl (by unfold Rs.loopFuel; omega))
      simp only [List.drop_zero] at key
      rw [← key]
      u4_send out
  · by_cases hm : o.monitor = .Off
    all_goals
      simp only [hm, not_true_eq_false, not_false_eq_true, ite_true, ite_false, u4_proj_head, h5, ne_eq, Array.append_empty, reduceCtorEq]
      generalize hr : forIn (m := Id) (Rs.rangeI 0 _) (_ : Array Int × Bool) _ = r
      have key := hr.symm.trans (u4_yields (fun s => s) (fun _ => True) _ (u4_proj_binary o job (u4_unread i)) (by
        rintro k ⟨out, seen⟩ -
        simp only [u4_record_first, u4_record_second, u4_proj_binary]
        split
        · next h => exact ⟨_, rfl, trivial, rfl⟩
        · next h => exact ⟨_, rfl, trivial, by simp⟩) _ _ trivial).2
      rw [← key]
      u4_send out
  · simp only [reduceCtorEq, not_false_eq_true, ite_true, u4_proj_head, h5, ne_eq]
    u4_send out <;> u4_send err
  · simp only [reduceCtorEq, not_false_eq_true, ite_true, u4_proj_head, h5, ne_eq]
    generalize monitor.verbose_lines _ o job _ #[] = v
    generalize hr : forIn (m := Id) v.2 err _ = r
    have key := hr.symm.trans (u4_yields (fun s => s) (fun _ => True) _ (fun s e => u4_put s (Rs.bytes (Gen.bin.dms.program_name (α := α) argv ++ ": " ++ e ++ "\n"))) (by
      rintro k err -
      u4_send err
      · exact ⟨_, rfl, trivial, rfl⟩
      · exact ⟨_, rfl, trivial, rfl⟩) _ _ trivial).2
    rw [← key]
    u4_send out

end proj

end ProjModel
