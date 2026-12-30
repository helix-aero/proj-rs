import ProjProofs.LemmasC
import ProjProofs.Reals
import ProjProofs.Core.U5Url
import ProjModel.Gen.network_builtin

/-! # `network_builtin`: the network functions used when the application gives none -/

set_option linter.unusedSectionVars false

namespace ProjModel.U5Builtin

open LotC Gen.network_builtin

variable {α : Type} [Num α]

/-- The reply after which the same request is sent again. -/
theorem u5_transient_reply (r : Gen.network_http.HttpReply) :
    transient_reply (α := α) r = true ↔ r.status = 429 ∨ r.status = 500 ∨ (502 ≤ r.status ∧ r.status ≤ 504) ∨
      (r.status = 400 ∧ Rs.contains (Rs.fromUtf8Lossy r.body) (Rs.pStr "RequestTimeout") = true) := by
  unfold transient_reply
  rw [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  tauto

/-- What one request asks for: `none` for a failure that is final, an answer, or another try. -/
inductive u5_answer
  | stop
  | found (r : Gen.network_http.HttpReply)
  | past (headers : Array (String × String))
  | again

/-- How the outcome of one request is taken: a status under 300 is the answer; 416, past the start of the file, means no bytes; a reply or a failure that
may pass asks for another try; any other ends it. -/
def u5_take (offset : ℤ) : Option Gen.network_http.HttpReply × Bool → u5_answer
  | (some r, _) => if r.status < 300 then .found r else if r.status = 416 ∧ offset > 0 then .past r.headers
      else if transient_reply (α := α) r = true then .again else .stop
  | (none, lost) => if lost = true then .again else .stop

/-- The bytes a request asks for, as the header `Range` writes them: from `offset`, `size` of them, one at least. -/
def u5_range (offset size : ℤ) : String := "bytes=" ++ toString offset ++ "-" ++ toString (min (2 ^ 64 - 1) (offset + max 0 (size - 1)))

private abbrev U5Out := Array ℤ × Array (String × String)
private abbrev U5S (α : Type) := Option U5Out × α × Option Gen.network_http.HttpReply

private theorem u5_tries (f : ℕ → U5S α → Option (ForInStep (U5S α))) (K : U5S α → Option U5Out) (fin : Gen.network_http.HttpReply → Option U5Out)
    (offset : ℤ) (t : Option Gen.network_http.HttpReply × Bool)
    (h1 : ∀ i d r, f i (none, d, some r) = some (.done (none, d, some r)))
    (h2 : ∀ i d, f i (none, d, none) = match u5_take (α := α) offset t with
      | .stop => none
      | .found r => some (.yield (none, d, some r))
      | .past h => some (.done (some (#[], h), d, none))
      | .again => (next_delay (α := α) d).bind fun d => some (.yield (none, d, none)))
    (k1 : ∀ r a b, K (some r, a, b) = some r) (k2 : ∀ a, K (none, a, none) = none) (k3 : ∀ a r, K (none, a, some r) = fin r) (l : List ℕ) (hl : l ≠ []) (d : α) :
    (forIn l ((none, d, none) : U5S α) f >>= K) = match u5_take (α := α) offset t with
      | .stop => none
      | .found r => fin r
      | .past h => some (#[], h)
      | .again => none := by
  have again : u5_take (α := α) offset t = .again → ∀ (l : List ℕ) (d : α), (forIn l ((none, d, none) : U5S α) f >>= K) = none := by
    intro e l
    induction l with
    | nil => intro d; exact k2 d
    | cons i l ih =>
      intro d
      rw [List.forIn_cons, h2, e]
      dsimp only
      cases next_delay (α := α) d with
      | none => rfl
      | some d => exact ih d
  cases l with
  | nil => exact absurd rfl hl
  | cons i l =>
    cases e : u5_take (α := α) offset t with
    | again => exact again e _ d
    | stop => rw [List.forIn_cons, h2, e]; rfl
    | past h => rw [List.forIn_cons, h2, e]; exact k1 _ _ _
    | found r =>
      rw [List.forIn_cons, h2, e]
      show (forIn l ((none, d, some r) : U5S α) f >>= K) = _
      cases l with
      | nil => exact k3 d r
      | cons j l => rw [List.forIn_cons, h1]; exact k3 d r

/-- What reading a range of an address gives, for every address and range: the bytes and the headers of a reply under 300, cut at `size` bytes, when the
range starts at 0 or the reply says it starts at `offset`; no bytes for a 416 past the start; else nothing. In the model a server always gives the same
reply to the same request, so a failure that may pass ends with nothing, when the wait reaches a minute. -/
theorem u5_get (url : String) (offset size : ℤ) (o0 : 0 ≤ offset) (h0 : 0 ≤ size) (h1 : size < 2 ^ 64) :
    BuiltinHttp.get (α := α) url offset size =
      match u5_take (α := α) offset (Gen.network_http.http_fetch (α := α) url (some (u5_range offset size))) with
      | .found r => if offset > 0 ∧ range_start (α := α) r ≠ some offset then none else some (r.body.extract 0 size.toNat, r.headers)
      | .past h => some (#[], h)
      | _ => none := by
  have last : Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (offset + Rs.imax 0 (Rs.imin (2 ^ 64 - 1) (size - 1)))) = min (2 ^ 64 - 1) (offset + max 0 (size - 1)) := by
    simp only [Rs.imax, Rs.imin]; omega
  unfold BuiltinHttp.get
  rw [ite_eq_left ⟨h0, by omega⟩]
  show Option.bind (some size) _ = _
  rw [Option.bind_some, last]
  dsimp only
  rw [show "bytes=" ++ toString offset ++ "-" ++ toString (min (2 ^ 64 - 1) (offset + max 0 (size - 1))) = u5_range offset size from rfl, Std.Legacy.Range.forIn_eq_forIn_range']
  generalize Gen.network_http.http_fetch (α := α) url (some (u5_range offset size)) = t
  refine (u5_tries (α := α) _ _ (fun r => if offset > 0 ∧ range_start (α := α) r ≠ some offset then none else some (r.body.extract 0 size.toNat, r.headers)) offset t
    ?_ ?_ (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) _ (by simp [Rs.loopFuel, Std.Legacy.Range.size]) _).trans ?_
  · intro i d r; rfl
  · intro i d
    obtain ⟨r, lost⟩ := t
    cases r with
    | none => cases lost <;> rfl
    | some r =>
      unfold u5_take
      dsimp only
      rw [ite_eq_right (by simp)]
      by_cases c1 : r.status < 300
      · rw [ite_eq_left c1, ite_eq_left c1]; rfl
      rw [ite_eq_right c1, ite_eq_right c1]
      by_cases c2 : r.status = 416 ∧ offset > 0
      · rw [ite_eq_left c2, ite_eq_left c2]; rfl
      rw [ite_eq_right c2, ite_eq_right c2]
      by_cases c3 : transient_reply (α := α) r = true
      · rw [ite_eq_left c3, ite_eq_left c3]; rfl
      · rw [ite_eq_right c3, ite_eq_right c3]; rfl
  · cases u5_take (α := α) offset t <;> rfl

/-- The first byte of `Content-Range`, for every reply: `n` exactly when the header, in small letters else as usual, is `bytes`, then blanks or `=`, then a
text without `-` that is the number `n` of 64 bits, then `-` and anything. -/
theorem u5_range_start (r : Gen.network_http.HttpReply) (n : ℤ) :
    range_start (α := α) r = some n ↔ ∃ value rest first last : String,
      (Gen.network_http.header_value (α := α) r.headers "content-range").or (Gen.network_http.header_value (α := α) r.headers "Content-Range") = some value ∧
      Rs.trim value = "bytes" ++ rest ∧ (Rs.trimStartMatches rest (Rs.pAny #[' ', '='])).toList = first.toList ++ '-' :: last.toList ∧ '-' ∉ first.toList ∧
      Rs.parseInt 0 (2 ^ 64 - 1) (Rs.trim first) = .ok n := by
  have opt : ∀ {ε β : Type} (e : Except ε β) (b : β), e.toOption = some b ↔ e = .ok b := by
    intro ε β e b; cases e <;> simp [Except.toOption]
  unfold range_start
  constructor
  · intro h
    obtain ⟨value, a1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨rest, a2, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨first, last⟩, a3, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨b1, b2⟩ := (U5Http.u5_split_once _ _ _ _).1 a3
    exact ⟨value, rest, first, last, a1, (U5Url.u5_strip _ _ _).1 a2, b1, b2, (opt _ _).1 h⟩
  · rintro ⟨value, rest, first, last, a1, a2, b1, b2, h⟩
    exact Option.bind_eq_some_iff.2 ⟨value, a1, Option.bind_eq_some_iff.2 ⟨rest, (U5Url.u5_strip _ _ _).2 a2,
      Option.bind_eq_some_iff.2 ⟨(first, last), (U5Http.u5_split_once _ _ _ _).2 ⟨b1, b2⟩, (opt _ _).2 h⟩⟩⟩

/-- The next wait, over the reals, `j` being the nanoseconds of the clock: twice the last one and at most a quarter of it more, so the waits grow, and
each is under a minute; there is none exactly when it would reach a minute. -/
theorem u5_next_delay (last : ℝ) (h0 : 0 < last) (j0 : 0 ≤ Gen.outside.nanoseconds (α := ℝ)) (j1 : Gen.outside.nanoseconds (α := ℝ) < 1000000000) :
    let d := last * (2 + 0.5 * (Gen.outside.nanoseconds (α := ℝ) : ℝ) / 1000000000)
    2 * last ≤ d ∧ d < 2.5 * last ∧ next_delay (α := ℝ) last = if d < 60000 then some d else none := by
  intro d
  have a0 : (0 : ℝ) ≤ (Gen.outside.nanoseconds (α := ℝ) : ℝ) := by exact_mod_cast j0
  have a1 : (Gen.outside.nanoseconds (α := ℝ) : ℝ) < 1000000000 := by exact_mod_cast j1
  refine ⟨?_, ?_, ?_⟩
  · show 2 * last ≤ last * _
    nlinarith
  · show last * _ < 2.5 * last
    nlinarith
  · unfold next_delay MAX_RETRY_DELAY_MS
    dsimp only
    have e : last * ((2.0 : ℝ) + (((0.5 : ℝ) * (Num.ofInt (Gen.outside.nanoseconds (α := ℝ)) : ℝ)) / (1.0e9 : ℝ))) = d := by
      show last * (2.0 + 0.5 * (Gen.outside.nanoseconds (α := ℝ) : ℝ) / 1.0e9) = last * _
      norm_num
    rw [e]
    have e2 : ((60000.0 : ℝ)) = 60000 := by norm_num
    by_cases c : d < 60000
    · rw [ite_eq_left c, ite_eq_left (decide_eq_true (by rw [e2]; exact c))]
    · rw [ite_eq_right c, ite_eq_right (by rw [decide_eq_true_eq, e2]; exact c)]

/-- The waits end: from the first one, half a second, there are never seven more, whatever the clock says; so a request is sent eight times at most. -/
theorem u5_waits_end (w : ℕ → ℝ) (h0 : w 0 = MIN_RETRY_DELAY_MS (α := ℝ)) (j0 : 0 ≤ Gen.outside.nanoseconds (α := ℝ)) (j1 : Gen.outside.nanoseconds (α := ℝ) < 1000000000) :
    ¬ ∀ i < 7, next_delay (α := ℝ) (w i) = some (w (i + 1)) := by
  intro h
  have e0 : w 0 = 500 := by rw [h0]; show (500.0 : ℝ) = 500; norm_num
  have st : ∀ i < 7, 0 < w i → 2 * w i ≤ w (i + 1) ∧ w (i + 1) < 60000 := by
    intro i hi p
    obtain ⟨a, _, c⟩ := u5_next_delay (w i) p j0 j1
    rw [h i hi] at c
    split at c
    · next k => rw [Option.some.inj c]; exact ⟨a, k⟩
    · cases c
  have a0 := st 0 (by omega) (by linarith)
  have a1 := st 1 (by omega) (by linarith)
  have a2 := st 2 (by omega) (by linarith)
  have a3 := st 3 (by omega) (by linarith)
  have a4 := st 4 (by omega) (by linarith)
  have a5 := st 5 (by omega) (by linarith)
  have a6 := st 6 (by omega) (by linarith)
  norm_num at a0 a1 a2 a3 a4 a5 a6
  linarith

/-- What an open handle gives: the table is the one of the state, a handle that is not in it has no header and cannot be read; a header is looked for in small
letters first, then as it is written. -/
theorem u5_handle (s : BuiltinHttp) (id : ℤ) (name : String) (offset size : ℤ) :
    BuiltinHttp.table (α := α) s = s.open' ∧
    BuiltinHttp.header (α := α) s ⟨id⟩ name = (Rs.mapGet s.open' id).bind (fun e =>
      (Gen.network_http.header_value (α := α) e.2 (Rs.lower name)).or (Gen.network_http.header_value (α := α) e.2 name)) ∧
    BuiltinHttp.read_range (α := α) s ⟨id⟩ offset size = (match Rs.mapGet s.open' id with
      | none => .error (.ReadRange "unknown handle")
      | some e => match BuiltinHttp.get (α := α) e.1 offset size with
        | none => .error (.ReadRange ("cannot read " ++ e.1))
        | some (data, _) => .ok data) := by
  refine ⟨rfl, ?_, ?_⟩
  · unfold BuiltinHttp.header
    show (Rs.mapGet s.open' id).bind _ = _
    refine congrArg _ (funext fun e => ?_)
    exact congrFun Option.map_id _
  · unfold BuiltinHttp.read_range
    show (Rs.okOr ((Rs.mapGet s.open' id).map _) _ >>= _) = _
    cases Rs.mapGet s.open' id with
    | none => rfl
    | some e =>
      show (Rs.okOr (BuiltinHttp.get (α := α) e.1 offset size) _ >>= _) = _
      dsimp only
      cases BuiltinHttp.get (α := α) e.1 offset size with
      | none => rfl
      | some r =>
        show (if Rs.mapHas s.open' id = true then _ else _) = _
        split <;> rfl

/-- Opening an address reads its first range and gives the next handle with these bytes, or says which address cannot be opened. -/
theorem u5_open (s : BuiltinHttp) (url : String) (offset size : ℤ) :
    BuiltinHttp.open'' (α := α) s url offset size = match BuiltinHttp.get (α := α) url offset size with
      | none => .error (.Open ("cannot open " ++ url))
      | some (data, _) => .ok { handle := ⟨s.next⟩, data := data } := by
  unfold BuiltinHttp.open''
  cases BuiltinHttp.get (α := α) url offset size with
  | none => rfl
  | some r => rfl

/-- The network functions used when the application gives none: those of a state without an open file, whose handles start at 0, with an empty cache. -/
theorem u5_builtin_callbacks :
    (builtin_callbacks (α := α)).chunks = default ∧ (builtin_callbacks (α := α)).imp.open' = BuiltinHttp.open'' (α := α) ⟨0, #[]⟩ ∧
      (builtin_callbacks (α := α)).imp.header = BuiltinHttp.header (α := α) ⟨0, #[]⟩ ∧
      (builtin_callbacks (α := α)).imp.read_range = BuiltinHttp.read_range (α := α) ⟨0, #[]⟩ ∧
      (builtin_callbacks (α := α)).imp.close = BuiltinHttp.close (α := α) ⟨0, #[]⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end ProjModel.U5Builtin
