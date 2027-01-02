import ProjProofs.Core.U3Bench
import ProjProofs.Core.W2Wire
import ProjModel.Gen.bin.serve
import ProjModel.Gen.network.s00

/-! # `proj-rs serve`: its options, and what a caller is told -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ProjModel.W2Serve

open LotC W2Wire Gen.bin.serve

variable {α : Type} [Num α]

/-- Built without a network, the crate opens nothing: there is no handle to close, and `close` gives nothing back. -/
theorem w2_no_network (self : Gen.network.NoNetwork) (handle : Gen.network.NetworkHandle) (url : String) (offset size : Int) :
    Gen.network.NoNetwork.close (α := α) self handle = () ∧ ∀ reply, Gen.network.NoNetwork.open' (α := α) self url offset size ≠ .ok reply :=
  ⟨rfl, fun _ h => by cases h⟩

/-- What the words of the command ask: to listen on a port, and to open the browser or not; or to stop with a code and a text. -/
inductive W2Ask where
  | listen (port : Int) (browser : Bool)
  | help
  | wrong (text : String)

/-- The words one after the other; the first that is wrong, or that asks for the help, ends the reading. -/
def w2_asked : Int → Bool → List String → W2Ask
  | port, browser, [] => .listen port browser
  | port, browser, "--port" :: rest =>
    match rest with
    | [] => .wrong "proj-rs serve: --port takes a number\n"
    | number :: rest =>
      match Rs.parseInt 0 (2 ^ 16 - 1) number with
      | .ok port => w2_asked port browser rest
      | .error _ => .wrong "proj-rs serve: --port takes a number\n"
  | port, browser, word :: rest =>
    if word = "--open" then w2_asked port true rest
    else if word = "-h" ∨ word = "--help" then .help
    else .wrong ("proj-rs serve: unknown argument '" ++ word ++ "'\n")

/-- The help. -/
def w2_help (α : Type) [Num α] : String :=
  "usage: proj-rs serve [--port N] [--open]\n\nServes a conversion page on http://localhost:N/ (default " ++ toString (DEFAULT_PORT (α := α)) ++ ").\n"

/-- What the program does once its words are read. -/
def w2_done (α : Type) [Num α] (out err : Gen.outside.Sink) : W2Ask → Int × Gen.outside.Sink × Gen.outside.Sink
  | .help => (0, out.print (α := α) (w2_help α), err)
  | .wrong text => (1, out, err.print (α := α) text)
  | .listen port browser =>
    match Rs.World.unreached ("127.0.0.1:" ++ toString port) with
    | some code => (1, out, err.print (α := α) ("proj-rs serve: cannot listen on 127.0.0.1:" ++ toString port ++ ": " ++ Gen.outside.IoError.to_string (α := α) (Gen.outside.system_error (α := α) code) ++ "\n"))
    | none =>
      (0, out.print (α := α) ("proj-rs serve: http://127.0.0.1:" ++ toString port ++ "/ (Ctrl+C to stop)\n"),
        if browser = true then open_browser (α := α) ("http://127.0.0.1:" ++ toString port ++ "/") err else err)

/-- How the reading of the words ends. -/
def w2_end (α : Type) [Num α] (out err : Gen.outside.Sink) (help : String) (asked : W2Ask)
    (s : Option (Int × Gen.outside.Sink × Gen.outside.Sink) × Gen.outside.Sink × Gen.outside.Sink × Int × Bool × Array String) : Prop :=
  (∃ port browser, s = (none, out, err, port, browser, #[]) ∧ asked = .listen port browser) ∨
    (asked = .help ∧ ∃ s', s = (some (0, out.print (α := α) help, err), s')) ∨
    ∃ text, asked = .wrong text ∧ ∃ s', s = (some (1, out, err.print (α := α) text), s')

/-- The program follows its words as `w2_asked` reads them: it stops with 0 after the help, with 1 after a word that is wrong or when it cannot listen, each
time with one text and before any caller is answered; else it says on which port it listens, 8765 when no word says another. Its words come from the
outside, under a million of them. -/
theorem w2_run (args : Array String) (out err : Gen.outside.Sink) (few : args.size < Rs.loopFuel) :
    run (α := α) args out err = w2_done α out err (w2_asked (DEFAULT_PORT (α := α)) false args.toList) := by
  unfold run Gen.outside.listen Gen.outside.unreached w2_done
  dsimp only [id_pure, id_run]
  refine U3Bench.u3_loop (Q := w2_end α out err (w2_help α) (w2_asked (DEFAULT_PORT (α := α)) false args.toList))
    (while_inv Rs.loopFuel (none, out, err, DEFAULT_PORT (α := α), false, args) _
      (fun s => ∃ l port browser, s = (none, out, err, port, browser, l.toArray) ∧ w2_asked (DEFAULT_PORT (α := α)) false args.toList = w2_asked port browser l) (w2_end α out err (w2_help α) (w2_asked (DEFAULT_PORT (α := α)) false args.toList))
      (fun s => s.2.2.2.2.2.size) ⟨args.toList, DEFAULT_PORT (α := α), false, by simp, rfl⟩ few ?_) ?_
  · rintro i s ⟨l, port, browser, rfl, e⟩
    rw [e]
    rw [U3Bench.u3_head, U3Bench.u3_tail]
    cases l with
    | nil => exact Or.inl ⟨_, rfl, Or.inl ⟨port, browser, rfl, by rw [w2_asked]⟩⟩
    | cons word rest =>
      dsimp only [List.head?_cons, List.tail_cons]
      by_cases c1 : word = "--port"
      · subst c1
        cases rest with
        | nil => exact Or.inl ⟨_, rfl, Or.inr (Or.inr ⟨_, by rw [w2_asked], _, rfl⟩)⟩
        | cons number rest =>
          rw [U3Bench.u3_head, U3Bench.u3_tail]
          dsimp only [List.head?_cons, List.tail_cons, Option.bind_some]
          rw [w2_asked]
          cases Rs.parseInt 0 (2 ^ 16 - 1) number with
          | ok p => exact Or.inr ⟨_, rfl, ⟨rest, p, browser, rfl, rfl⟩, by simp⟩
          | error _ => exact Or.inl ⟨_, rfl, Or.inr (Or.inr ⟨_, rfl, _, rfl⟩)⟩
      · by_cases c2 : word = "--open"
        · subst c2
          refine Or.inr ⟨_, rfl, ⟨rest, port, true, rfl, ?_⟩, by simp⟩
          rw [w2_asked, ite_eq_left rfl]
          intro h; exact absurd h (by decide)
        · by_cases c3 : word = "-h"
          · subst c3
            refine Or.inl ⟨_, rfl, Or.inr (Or.inl ⟨?_, _, rfl⟩)⟩
            rw [w2_asked, ite_eq_right (by decide), ite_eq_left (Or.inl rfl)]
            intro h; exact absurd h (by decide)
          · by_cases c4 : word = "--help"
            · subst c4
              refine Or.inl ⟨_, rfl, Or.inr (Or.inl ⟨?_, _, rfl⟩)⟩
              rw [w2_asked, ite_eq_right (by decide), ite_eq_left (Or.inr rfl)]
              intro h; exact absurd h (by decide)
            · have e' : w2_asked port browser (word :: rest) = .wrong ("proj-rs serve: unknown argument '" ++ word ++ "'\n") := by
                rw [w2_asked, ite_eq_right c2, ite_eq_right (by rintro (h | h); exacts [c3 h, c4 h])]
                exact c1
              rw [e']
              split
              · exact absurd rfl c1
              · exact absurd rfl c2
              · exact absurd rfl c3
              · exact absurd rfl c4
              · exact Or.inl ⟨_, rfl, Or.inr (Or.inr ⟨_, rfl, _, rfl⟩)⟩
  · rintro s (⟨port, browser, rfl, e⟩ | ⟨e, s', rfl⟩ | ⟨text, e, s', rfl⟩)
    · rw [e]
      dsimp only
      cases Rs.World.unreached ("127.0.0.1:" ++ toString port) with
      | some code => rfl
      | none =>
        dsimp only
        rw [show "proj-rs serve: " ++ ("http://127.0.0.1:" ++ toString port ++ "/") ++ " (Ctrl+C to stop)\n" = "proj-rs serve: http://127.0.0.1:" ++ toString port ++ "/ (Ctrl+C to stop)\n" by
          rw [show "proj-rs serve: http://127.0.0.1:" = "proj-rs serve: " ++ "http://127.0.0.1:" from rfl, show "/ (Ctrl+C to stop)\n" = "/" ++ " (Ctrl+C to stop)\n" from rfl]
          simp only [String.append_assoc]]
        cases browser <;> rfl
    · rw [e]
    · rw [e]

/-- The length that a line of the head tells, for a `Content-Length` line: the largest there is when it is no number. -/
def w2_length_of (line : String) : Option Int :=
  match Rs.splitOnce line (Rs.pChar ':') with
  | none => none
  | some (name, value) => if Rs.eqIgnoreCase name "content-length" = true then some ((Rs.parseInt 0 (2 ^ 64 - 1) (Rs.trim value)).toOption.getD (2 ^ 64 - 1)) else none

/-- A length told after another one: the same one keeps it, a different one gives the largest there is. -/
def w2_again (before : Option Int) (told : Int) : Option Int :=
  match before with
  | some before => if before ≠ told then some (2 ^ 64 - 1) else some told
  | none => some told

/-- What a line of the head changes in the length of the body and in whether the caller waits for a word before it sends it. -/
def w2_told (now : Option Int × Bool) (line : String) : Option Int × Bool :=
  match Rs.splitOnce line (Rs.pChar ':') with
  | none => now
  | some (name, value) =>
    if Rs.eqIgnoreCase name "content-length" = true then (w2_again now.1 ((Rs.parseInt 0 (2 ^ 64 - 1) (Rs.trim value)).toOption.getD (2 ^ 64 - 1)), now.2)
    else if Rs.eqIgnoreCase name "expect" = true then (now.1, Rs.eqIgnoreCase (Rs.trim value) "100-continue")
    else now

/-- The length of a head: none when no line tells one, the one told when all the lines that tell one agree, else the largest there is, which `handle` refuses. -/
theorem w2_length (lines : List String) (wait : Bool) :
    (lines.foldl w2_told (none, wait)).1 = match lines.filterMap w2_length_of with
      | [] => none
      | first :: rest => if ∀ n ∈ rest, n = first then some first else some (2 ^ 64 - 1) := by
  have step : ∀ (now : Option Int × Bool) (line : String), (w2_told now line).1 = match w2_length_of line with | none => now.1 | some n => w2_again now.1 n := by
    intro now line
    unfold w2_told w2_length_of
    cases Rs.splitOnce line (Rs.pChar ':') with
    | none => rfl
    | some p =>
      obtain ⟨name, value⟩ := p
      dsimp only
      split
      · rfl
      · split <;> rfl
  have go : ∀ (lines : List String) (now : Option Int × Bool), (lines.foldl w2_told now).1 = (lines.filterMap w2_length_of).foldl w2_again now.1 := by
    intro lines
    induction lines with
    | nil => intro now; rfl
    | cons line lines ih =>
      intro now
      rw [List.foldl_cons, ih, step, List.filterMap_cons]
      cases w2_length_of line <;> rfl
  have top : ∀ l : List Int, l.foldl w2_again (some (2 ^ 64 - 1)) = some (2 ^ 64 - 1) := by
    intro l
    induction l with
    | nil => rfl
    | cons n l ih =>
      rw [List.foldl_cons, show w2_again (some (2 ^ 64 - 1)) n = some (2 ^ 64 - 1) by unfold w2_again; dsimp only; split_ifs with c; rfl; rw [← not_not.1 c]]
      exact ih
  have all : ∀ (l : List Int) (first : Int), l.foldl w2_again (some first) = if ∀ n ∈ l, n = first then some first else some (2 ^ 64 - 1) := by
    intro l first
    induction l with
    | nil => simp
    | cons n l ih =>
      rw [List.foldl_cons]
      by_cases c : n = first
      · subst c
        rw [show w2_again (some n) n = some n by simp [w2_again], ih]
        simp
      · rw [show w2_again (some first) n = some (2 ^ 64 - 1) by simp [w2_again, Ne.symm c], top, if_neg (fun h => c (h n List.mem_cons_self))]
  rw [go]
  cases lines.filterMap w2_length_of with
  | nil => rfl
  | cons first rest => exact all rest first

/-- The lines of a head: each has more than two bytes, and the first that has not, or that cannot be read, ends it. -/
inductive W2Lines (α : Type) [Num α] : Gen.outside.Stream → List String → Gen.outside.Stream → Prop where
  | short (s after : Gen.outside.Stream) (n : Int) (line : String) (h : s.read_line (α := α) "" = .ok (n, after, line)) (few : n ≤ 2) : W2Lines α s [] after
  | lost (s : Gen.outside.Stream) (e : Gen.outside.IoError) (h : s.read_line (α := α) "" = .error e) : W2Lines α s [] s
  | more (s next after : Gen.outside.Stream) (n : Int) (line : String) (lines : List String) (h : s.read_line (α := α) "" = .ok (n, next, line)) (long : 2 < n)
      (rest : W2Lines α next lines after) : W2Lines α s (line :: lines) after

theorem w2_lines (f : Nat → Gen.outside.Stream × Option Int × Bool → Id (ForInStep (Gen.outside.Stream × Option Int × Bool))) (after : Gen.outside.Stream)
    (h1 : ∀ i s now n next line, s.read_line (α := α) "" = .ok (n, next, line) → n ≤ 2 → f i (s, now) = .done (next, now))
    (h2 : ∀ i s now e, s.read_line (α := α) "" = .error e → f i (s, now) = .done (s, now))
    (h3 : ∀ i s now n next line, s.read_line (α := α) "" = .ok (n, next, line) → 2 < n → f i (s, now) = .yield (next, w2_told now line))
    (s : Gen.outside.Stream) (lines : List String) (h : W2Lines α s lines after) (now : Option Int × Bool) (l : List Nat) (few : lines.length < l.length) :
    Id.run (forIn l (s, now) f) = (after, lines.foldl w2_told now) := by
  induction h generalizing now l with
  | short s after n line h few' =>
    cases l with
    | nil => simp at few
    | cons a l => rw [List.forIn_cons, h1 _ _ _ _ _ _ h few']; rfl
  | lost s e h =>
    cases l with
    | nil => simp at few
    | cons a l => rw [List.forIn_cons, h2 _ _ _ _ h]; rfl
  | more s next after n line lines h long rest ih =>
    cases l with
    | nil => simp at few
    | cons a l =>
      rw [List.forIn_cons, h3 _ _ _ _ _ _ h long]
      exact ih _ l (by simpa using few)

/-- The head is read line by line up to its empty line, and no further. The length is the one of `w2_length`; the caller waits when the last `Expect` is `100-continue`. -/
theorem w2_headers (s after : Gen.outside.Stream) (lines : List String) (h : W2Lines α s lines after) (few : lines.length < Rs.loopFuel) :
    headers (α := α) s = (lines.foldl w2_told (none, false), after) := by
  unfold headers
  dsimp only [id_pure, id_run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine (w2_go (w2_lines (α := α) _ after ?_ ?_ ?_ s lines h (none, false) _ (by simpa [Std.Legacy.Range.size] using few))).trans rfl
  · rintro i s now n next line e few
    dsimp only
    rw [e]
    exact ite_eq_left few
  · rintro i s now e' e
    dsimp only
    rw [e]
    exact ite_eq_left (show (0 : Int) ≤ 2 by omega)
  · rintro i s now n next line e long
    dsimp only
    rw [e]
    refine (ite_eq_right (show ¬ n ≤ 2 by omega)).trans ?_
    unfold w2_told
    cases Rs.splitOnce line (Rs.pChar ':') with
    | none => rfl
    | some p =>
      obtain ⟨name, value⟩ := p
      dsimp only
      split
      · cases now.1 with
        | none => rfl
        | some before => rfl
      · split <;> rfl

/-- What the server says of a reply before its body. -/
def w2_front (r : Reply) : Array Int :=
  Rs.bytes ("HTTP/1.1 " ++ r.status ++ "\r\nContent-Type: " ++ r.content_type ++ "\r\nContent-Length: " ++ toString (Int.ofNat r.body.size) ++
    "\r\nCache-Control: no-store\r\nConnection: close\r\n" ++ r.extra ++ "\r\n")

/-- The reply to a request, and the wire once its body is read. A body is read for the one path that takes one, and up to 64 MB; else what the caller sends is
left where it is. -/
def w2_reply (α : Type) [Num α] (state : State α) (first : String) (length : Int) (wire : Gen.outside.Stream) : Reply × Gen.outside.Stream :=
  let words := (Rs.words first).toList
  let target := words.tail.head?.getD "/"
  let parts := (Rs.splitOnce target (Rs.pChar '?')).getD (target, "")
  let params := parse_query (α := α) parts.2
  if words.head?.getD "" = "GET" then (route (α := α) state parts.1 params, wire)
  else if words.head?.getD "" = "POST" ∧ parts.1 = "/api/transform/batch" ∧ length ≤ MAX_BODY (α := α) then
    match wire.read_exact_len (α := α) length with
    | .ok (body, after) => (batch (α := α) state params (Rs.fromUtf8Lossy body), after)
    | .error e => (error (α := α) (Gen.outside.IoError.to_string (α := α) e), wire)
  else (error (α := α) "unsupported request", wire)

theorem w2_replied (w : Gen.outside.Stream) (r : Reply) :
    (match w.write_all (α := α) (w2_front r) with
      | .ok t =>
        if (Except.map (fun _ => ()) (w.write_all (α := α) (w2_front r))).toOption.isSome = true then
          (match t.write_all (α := α) r.body with | .ok t' => t' | .error _ => t) else t
      | .error _ =>
        if (Except.map (fun _ => ()) (w.write_all (α := α) (w2_front r))).toOption.isSome = true then
          (match w.write_all (α := α) r.body with | .ok t' => t' | .error _ => w) else w) =
      if w2_goes w (w2_front r) then w2_wrote (w2_put w (w2_front r)) r.body else w := by
  rw [w2_write (α := α) w (w2_front r)]
  by_cases h : w2_goes w (w2_front r)
  · rw [ite_eq_left h, ite_eq_left h]
    exact w2_write_run (α := α) (w2_put w (w2_front r)) r.body id
  · rw [ite_eq_right h, ite_eq_right h]; rfl

/-- A caller whose first line cannot be read is told nothing. Any other gets one reply: the word that makes it send its body when it waits for it, then the
head, and the body when the head went through. -/
theorem w2_handle (state : State α) (s : Gen.outside.Stream) :
    (∀ e, s.read_line (α := α) "" = .error e → handle (α := α) state s = s) ∧
    ∀ n s1 first, s.read_line (α := α) "" = .ok (n, s1, first) →
      let head := headers (α := α) s1
      let ready := if head.1.2 = true then w2_wrote head.2 (Rs.bytes "HTTP/1.1 100 Continue\r\n\r\n") else head.2
      let reply := w2_reply α state first (head.1.1.getD 0) ready
      handle (α := α) state s = if w2_goes reply.2 (w2_front reply.1) then w2_wrote (w2_put reply.2 (w2_front reply.1)) reply.1.body else reply.2 := by
  unfold handle
  dsimp only [id_pure, id_run]
  constructor
  · intro e h; rw [h]; rfl
  · intro n s1 first h
    rw [h]
    unfold w2_reply
    dsimp only
    rw [ite_eq_right (show ¬ ((Except.map (fun x => x.1) (Except.ok (n, s1, first) : Except Gen.outside.IoError (Int × Gen.outside.Stream × String))).toOption.isNone = true) from Bool.false_ne_true)]
    obtain ⟨words⟩ := Rs.words first
    rw [U3Bench.u3_head, U3Bench.u3_tail, U3Bench.u3_head]
    generalize headers (α := α) s1 = head
    obtain ⟨⟨length, waits⟩, s2⟩ := head
    dsimp only
    have waited : ∀ (k : Gen.outside.Stream → Gen.outside.Stream) (b : Array Int),
        (if waits = true then (match s2.write_all (α := α) b with | .ok t => k t | .error _ => k s2) else k s2) =
          k (if waits = true then w2_wrote s2 b else s2) := by
      intro k b
      cases waits with
      | false => rfl
      | true => exact w2_write_run (α := α) s2 b k
    refine (waited _ _).trans ?_
    generalize (if waits = true then w2_wrote s2 (Rs.bytes "HTTP/1.1 100 Continue\r\n\r\n") else s2) = w
    split
    · rename_i g
      rw [ite_eq_left g]
      exact w2_replied (α := α) w _
    · rename_i g
      rw [ite_eq_right (show ¬ _ = "GET" by rw [g]; decide)]
      split
      · rename_i c
        rw [ite_eq_left (show words.head?.getD "" = "POST" ∧ _ ∧ _ from ⟨g, c⟩)]
        cases w.read_exact_len (α := α) (length.getD 0) with
        | ok p =>
          obtain ⟨body, after⟩ := p
          exact w2_replied (α := α) after (batch (α := α) state _ (Rs.fromUtf8Lossy body))
        | error e => exact w2_replied (α := α) w (error (α := α) (Gen.outside.IoError.to_string (α := α) e))
      · rename_i c
        rw [ite_eq_right (show ¬ (words.head?.getD "" = "POST" ∧ _ ∧ _) from fun q => c q.2)]
        exact w2_replied (α := α) w _
    · rename_i g1 g2
      rw [ite_eq_right g1, ite_eq_right (show ¬ (words.head?.getD "" = "POST" ∧ _ ∧ _) from fun q => g2 q.1)]
      exact w2_replied (α := α) w _

/-- The callers are answered one after the other, each one on its own wire, from the same state. -/
theorem w2_served (state : State α) (callers : Array Gen.outside.Stream) : served (α := α) state callers = callers.map (handle (α := α) state) := by
  unfold served
  dsimp only [id_pure, id_run]
  have go : ∀ (l : List Gen.outside.Stream) (done : Array Gen.outside.Stream) (f : Gen.outside.Stream → Array Gen.outside.Stream → Id (ForInStep (Array Gen.outside.Stream))),
      (∀ c done, f c done = .yield (done.push (handle (α := α) state c))) → Id.run (forIn l done f) = done ++ (l.map (handle (α := α) state)).toArray := by
    intro l
    induction l with
    | nil => intro done f hf; simp
    | cons c l ih =>
      intro done f hf
      rw [List.forIn_cons, hf]
      refine (ih _ f hf).trans ?_
      rw [← Array.toList_inj]; simp
  have := go callers.toList #[] _ (fun c done => rfl)
  rw [Array.forIn_toList] at this
  refine this.trans ?_
  rw [← Array.toList_inj]; simp

end ProjModel.W2Serve
