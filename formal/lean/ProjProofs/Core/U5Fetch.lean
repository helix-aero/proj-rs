import ProjProofs.LemmasC
import ProjProofs.Core.W2Wire
import ProjModel.Gen.network_http

/-! # `network_http`: requests, their failures, and the proxy -/

set_option linter.unusedSectionVars false

namespace ProjModel.U5Fetch

open LotC W2Wire Gen.network_http

variable {α : Type} [Num α]

/-- The value of a header is the one of the first line of this very name. -/
theorem u5_header_value (headers : Array (String × String)) (name v : String) :
    header_value (α := α) headers name = some v ↔ ∃ i, ∃ h : i < headers.size, headers[i] = (name, v) ∧ ∀ j, ∀ g : j < i, (headers[j]'(by omega)).1 ≠ name := by
  unfold header_value
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨k, w⟩, h, rfl⟩
    rw [Array.find?_eq_some_iff_getElem] at h
    obtain ⟨h1, i, hi, h2, h3⟩ := h
    have h1 : k = name := by simpa using h1
    subst h1
    exact ⟨i, hi, h2, fun j g => by simpa using h3 j g⟩
  · rintro ⟨i, hi, h2, h3⟩
    refine ⟨(name, v), Array.find?_eq_some_iff_getElem.2 ⟨by simp, i, hi, h2, fun j g => by simpa using h3 j g⟩, rfl⟩

/-- The failures that a later try may cure. -/
def u5_transient (k : Gen.outside.ErrorKind) : Prop :=
  k = .ConnectionReset ∨ k = .ConnectionAborted ∨ k = .BrokenPipe ∨ k = .TimedOut ∨ k = .WouldBlock ∨ k = .UnexpectedEof

/-- One step on the wire gives its value, or nothing; the flag of a failure that may pass is set exactly for a reset or an aborted connection, a broken
pipe, a time out, a call that would block, and an end that comes too soon. -/
theorem u5_io_step {T : Type} [Inhabited T] (r : Except Gen.outside.IoError T) :
    (∀ v, (io_step (α := α) r).1 = some v ↔ r = .ok v) ∧
      ((io_step (α := α) r).2 = true ↔ ∃ e, r = .error e ∧ u5_transient e.code) := by
  cases r with
  | ok v => exact ⟨fun w => ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩, ⟨fun h => (by cases h), fun ⟨_, h, _⟩ => by cases h⟩⟩
  | error e =>
    obtain ⟨k, t⟩ := e
    refine ⟨fun w => ⟨fun h => (by cases h), fun h => by cases h⟩, ?_⟩
    unfold io_step Gen.outside.IoError.kind u5_transient
    cases k <;> simp [note_transient]

/-- The flag of a failure that may pass is set by `note_transient`, and reads as not set at the start of a thread. -/
theorem u5_transient_flag : note_transient (α := α) = true ∧ last_fetch_transient (α := α) = LAST_TRANSIENT (α := α) ∧ LAST_TRANSIENT (α := α) = false :=
  ⟨rfl, rfl, rfl⟩

/-! ## The proxy -/

private theorem u5_ends (s p : String) : Rs.endsWith s (Rs.pStr p) = true ↔ p.toList <:+ s.toList := by
  unfold Rs.endsWith Rs.pStr
  rw [List.any_eq_true]
  have lp : p.length = p.toList.length := String.length_toList.symm
  have ls : s.length = s.toList.length := String.length_toList.symm
  constructor
  · rintro ⟨k, hk, h⟩
    rw [List.mem_range] at hk
    split at h
    · next q =>
      have h : p.length = s.length - k := by simpa using h
      obtain ⟨t, e⟩ := List.isPrefixOf_iff_prefix.1 q
      have : t = [] := by
        have := congrArg List.length e
        rw [List.length_append, List.length_drop] at this
        exact List.length_eq_zero_iff.1 (by omega)
      rw [this, List.append_nil] at e
      rw [e]; exact List.drop_suffix _ _
    · simp at h
  · rintro ⟨t, e⟩
    refine ⟨t.length, ?_, ?_⟩
    · rw [List.mem_range, ls, ← e, List.length_append]; omega
    · rw [← e, List.drop_left, ls, ← e, List.length_append, lp]
      have : p.toList.isPrefixOf p.toList = true := List.isPrefixOf_iff_prefix.2 (List.prefix_refl _)
      simp [this]

/-- An entry of the list: without the blanks around, without the dots in front, in small letters. -/
def u5_entry (piece : String) : String := Rs.lower (Rs.trimStartMatches (Rs.trim piece) (Rs.pChar '.'))

/-- The list of the hosts the proxy is not for: `no_proxy`, else `NO_PROXY`, one that is empty counting as not set. -/
def u5_no_proxy : Option String := (Gen.network.nonempty_env (α := α) "no_proxy").or (Gen.network.nonempty_env (α := α) "NO_PROXY")

/-- A host goes without the proxy exactly when there is a list and one of its entries, between commas, not empty, is `*`, is this host, or is a domain
this host ends with after a dot; capital or small letters do not count. -/
theorem u5_bypasses_proxy (host : String) :
    bypasses_proxy (α := α) host = true ↔ ∃ list, u5_no_proxy (α := α) = some list ∧ ∃ piece ∈ Rs.split list (Rs.pChar ','), u5_entry piece ≠ "" ∧
      (u5_entry piece = "*" ∨ u5_entry piece = Rs.lower host ∨ '.' :: (u5_entry piece).toList <:+ (Rs.lower host).toList) := by
  unfold bypasses_proxy u5_no_proxy
  simp only [id_run, id_pure]
  cases (Gen.network.nonempty_env (α := α) "no_proxy").or (Gen.network.nonempty_env (α := α) "NO_PROXY") with
  | none => simp
  | some list =>
    simp only [Option.some.injEq, exists_eq_left']
    rw [Array.any_eq_true']
    constructor
    · rintro ⟨x, hx, h⟩
      obtain ⟨h1, h2⟩ := Array.mem_filter.1 hx
      obtain ⟨piece, h3, rfl⟩ := Array.mem_map.1 h1
      refine ⟨piece, h3, by simpa [u5_entry] using h2, ?_⟩
      rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, u5_ends, String.toList_append] at h
      rcases h with (h | h) | h
      · exact .inl h
      · exact .inr (.inl h.symm)
      · exact .inr (.inr h)
    · rintro ⟨piece, h3, h2, h⟩
      refine ⟨u5_entry piece, Array.mem_filter.2 ⟨Array.mem_map.2 ⟨piece, h3, rfl⟩, by simpa using h2⟩, ?_⟩
      rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, u5_ends, String.toList_append]
      rcases h with h | h | h
      · exact .inl (.inl h)
      · exact .inl (.inr h.symm)
      · exact .inr h

/-- The address of the proxy: what follows `http://` or `https://`, when it starts so, up to the first `/`. -/
def u5_authority (value : String) : Option String :=
  Rs.getO (Rs.split (((Rs.stripPrefix value (Rs.pStr "http://")).or (Rs.stripPrefix value (Rs.pStr "https://"))).getD value) (Rs.pChar '/')) 0

/-- A request goes through a proxy exactly when it is `https`, its host is not one that goes without, `https_proxy` or else `HTTPS_PROXY` is set, and its
address is not empty, has no `@` and has a host and a port, 80 when none is written. A plain `http` request never does. -/
theorem u5_https_proxy (t : HttpTarget) (h : String) (p : ℤ) :
    https_proxy (α := α) t = some (h, p) ↔ t.https = true ∧ bypasses_proxy (α := α) t.host = false ∧
      ∃ value server, (Gen.network.nonempty_env (α := α) "https_proxy").or (Gen.network.nonempty_env (α := α) "HTTPS_PROXY") = some value ∧
        u5_authority value = some server ∧ server ≠ "" ∧ Rs.contains server (Rs.pChar '@') = false ∧ split_host_port (α := α) server 80 = some (h, p) := by
  unfold https_proxy
  by_cases c : (¬ (t.https = true)) ∨ ((bypasses_proxy (α := α) t.host) = true)
  · rw [ite_eq_left c]
    constructor
    · intro k; cases k
    · rintro ⟨a, b, _⟩; rcases c with c | c
      · exact absurd a c
      · rw [b] at c; cases c
  rw [ite_eq_right c]
  rw [not_or, not_not] at c
  refine Option.bind_eq_some_iff.trans ?_
  constructor
  · rintro ⟨value, h1, k⟩
    obtain ⟨server, h2, k⟩ := Option.bind_eq_some_iff.1 k
    dsimp only at k
    split at k
    · cases k
    · next g =>
      rw [not_or] at g
      exact ⟨c.1, by simpa using c.2, value, server, h1, h2, fun e => g.1 (by rw [e]; rfl), by simpa using g.2, k⟩
  · rintro ⟨_, _, value, server, h1, h2, h3, h4, h5⟩
    refine ⟨value, h1, Option.bind_eq_some_iff.2 ⟨server, h2, ?_⟩⟩
    dsimp only
    rw [ite_eq_right (by rw [not_or]; exact ⟨fun e => h3 (String.isEmpty_iff.1 e), by rw [h4]; decide⟩)]
    exact h5

/-! ## A request -/

/-- The status of a redirection that is followed. -/
def u5_redirect (status : ℤ) : Prop := status = 301 ∨ status = 302 ∨ status = 303 ∨ status = 307 ∨ status = 308

local instance (s : ℤ) : Decidable (u5_redirect s) := by unfold u5_redirect; infer_instance

/-- Asking `url` with `n` exchanges at most: the address is read, asked, and the reply given back when it is no redirection, else its `location` is asked
the same way. The flag tells whether one of the exchanges met a failure that may pass. -/
def u5_walk (range : Option String) : ℕ → String → Option HttpReply × Bool
  | 0, _ => (none, false)
  | n + 1, url => match parse_http_url (α := α) url with
    | none => (none, false)
    | some target => match (http_exchange (α := α) target range).1 with
      | none => (none, (http_exchange (α := α) target range).2)
      | some reply => if u5_redirect reply.status then
          match (header_value (α := α) reply.headers "location").bind (resolve_location (α := α) target) with
          | none => (none, (http_exchange (α := α) target range).2)
          | some next => ((u5_walk range n next).1, (http_exchange (α := α) target range).2 || (u5_walk range n next).2)
        else (some reply, (http_exchange (α := α) target range).2)

private abbrev U5St := Option (Option HttpReply × Bool) × Bool × String

private def u5_end (s : U5St) : Option HttpReply × Bool := match s.1 with
  | some r => r
  | none => (none, s.2.1)

private theorem u5_hops (range : Option String) (f : ℤ → U5St → Id (ForInStep U5St))
    (hf : ∀ i lost url, (∃ r x a b, f i (none, lost, url) = .done (some (r, lost || x), a, b) ∧ ∀ n, u5_walk (α := α) range (n + 1) url = (r, x)) ∨
      ∃ next x, f i (none, lost, url) = .yield (none, lost || x, next) ∧
        ∀ n, u5_walk (α := α) range (n + 1) url = ((u5_walk (α := α) range n next).1, x || (u5_walk (α := α) range n next).2))
    (K : U5St → Option HttpReply × Bool) (h1 : ∀ r a b, K (some r, a, b) = r) (h2 : ∀ lost url, K (none, lost, url) = (none, lost)) (l : List ℤ) :
    ∀ lost url, K (forIn (m := Id) l (none, lost, url) f) = ((u5_walk (α := α) range l.length url).1, lost || (u5_walk (α := α) range l.length url).2) := by
  induction l with
  | nil => intro lost url; rw [show forIn (m := Id) ([] : List ℤ) ((none, lost, url) : U5St) f = (none, lost, url) from rfl, h2]; simp [u5_walk]
  | cons i l ih =>
    intro lost url
    rw [List.forIn_cons, List.length_cons]
    rcases hf i lost url with ⟨r, x, a, b, e, w⟩ | ⟨next, x, e, w⟩
    · rw [e, w]
      show K (some (r, lost || x), a, b) = _
      rw [h1]
    · rw [e, w]
      show K (forIn (m := Id) l (none, lost || x, next) f) = _
      rw [ih, Bool.or_assoc]

/-- Asking for an address follows the redirections, four exchanges at most: after a fourth one there is no answer. What is given back is never a
redirection, and it is the reply of a server to one of the addresses read on the way. The exchange itself is of the outside. -/
theorem u5_http_fetch (url : String) (range : Option String) :
    http_fetch (α := α) url range = u5_walk (α := α) range 4 url ∧
    ∀ r, (http_fetch (α := α) url range).1 = some r → ¬ u5_redirect r.status ∧ ∃ u target, parse_http_url (α := α) u = some target ∧
      (http_exchange (α := α) target range).1 = some r := by
  have main : http_fetch (α := α) url range = u5_walk (α := α) range 4 url := by
    unfold http_fetch
    simp only [id_run, id_pure, id_bind]
    rw [← Array.forIn_toList]
    generalize hq : forIn (m := Id) (Rs.rangeI 0 4).toList ((none, false, url) : U5St) _ = q
    refine Eq.trans (show _ = u5_end q by obtain ⟨_ | _, _, _⟩ := q <;> rfl) ?_
    rw [← hq]
    refine (u5_hops (α := α) range _ ?_ u5_end (fun _ _ _ => rfl) (fun _ _ => rfl) (Rs.rangeI 0 4).toList false url).trans ?_
    · intro i lost url
      dsimp only
      cases h1 : parse_http_url (α := α) url with
      | none => exact .inl ⟨none, false, _, _, by rw [Bool.or_false], fun n => by unfold u5_walk; rw [h1]⟩
      | some target =>
        dsimp only
        cases h2 : (http_exchange (α := α) target range).1 with
        | none => exact .inl ⟨none, _, _, _, rfl, fun n => by unfold u5_walk; rw [h1]; dsimp only; rw [h2]⟩
        | some reply =>
          dsimp only
          by_cases h3 : u5_redirect reply.status
          · unfold u5_redirect at h3
            rw [ite_eq_right (show ¬ ¬ decide (reply.status = 301 ∨ reply.status = 302 ∨ reply.status = 303 ∨ reply.status = 307 ∨ reply.status = 308) = true from not_not.2 (decide_eq_true h3))]
            cases h4 : header_value (α := α) reply.headers "location" with
            | none => exact .inl ⟨none, _, _, _, rfl, fun n => by unfold u5_walk; rw [h1]; dsimp only; rw [h2]; dsimp only; rw [ite_eq_left (show u5_redirect _ from h3), h4]; rfl⟩
            | some location =>
              dsimp only
              cases h5 : resolve_location (α := α) target location with
              | none => exact .inl ⟨none, _, _, _, rfl, fun n => by unfold u5_walk; rw [h1]; dsimp only; rw [h2]; dsimp only; rw [ite_eq_left (show u5_redirect _ from h3), h4, Option.bind_some, h5]⟩
              | some next => 
                refine .inr ⟨next, _, rfl, fun n => ?_⟩
                conv_lhs => unfold u5_walk
                rw [h1]; dsimp only; rw [h2]; dsimp only; rw [ite_eq_left (show u5_redirect _ from h3), h4, Option.bind_some, h5]
          · unfold u5_redirect at h3
            rw [ite_eq_left (show ¬ decide (reply.status = 301 ∨ reply.status = 302 ∨ reply.status = 303 ∨ reply.status = 307 ∨ reply.status = 308) = true from fun k => h3 (of_decide_eq_true k))]
            exact .inl ⟨some reply, _, _, _, rfl, fun n => by unfold u5_walk; rw [h1]; dsimp only; rw [h2]; dsimp only; rw [ite_eq_right (show ¬ u5_redirect _ from h3)]⟩
    · rw [show (Rs.rangeI 0 4).toList.length = 4 by simp]
      simp
  refine ⟨main, fun r => ?_⟩
  rw [main]
  clear main
  generalize 4 = n
  induction n generalizing url with
  | zero => intro h; cases h
  | succ n ih =>
    intro h
    unfold u5_walk at h
    cases h1 : parse_http_url (α := α) url with
    | none => rw [h1] at h; cases h
    | some target =>
      rw [h1] at h; dsimp only at h
      cases h2 : (http_exchange (α := α) target range).1 with
      | none => rw [h2] at h; cases h
      | some reply =>
        rw [h2] at h; dsimp only at h
        by_cases h3 : u5_redirect reply.status
        · rw [ite_eq_left h3] at h
          cases h4 : (header_value (α := α) reply.headers "location").bind (resolve_location (α := α) target) with
          | none => rw [h4] at h; cases h
          | some next => rw [h4] at h; exact ih next h
        · rw [ite_eq_right h3] at h
          cases h
          exact ⟨h3, url, target, h1, h2⟩

/-- A whole file is taken exactly when the last reply has the status 200 and a body that is not empty; its date and its tag are those of the headers,
empty when the server gives none. -/
theorem u5_http_get_validated (url : String) (f : Gen.network_cache.Fetched) :
    http_get_validated (α := α) url = some f ↔ ∃ r, (http_fetch (α := α) url none).1 = some r ∧ r.status = 200 ∧ r.body ≠ #[] ∧
      f = { body := r.body, last_modified := (header_value (α := α) r.headers "last-modified").getD "", etag := (header_value (α := α) r.headers "etag").getD "" } := by
  unfold http_get_validated
  refine Option.bind_eq_some_iff.trans (exists_congr fun r => and_congr_right fun _ => ?_)
  dsimp only
  by_cases h : r.status ≠ 200 ∨ r.body.isEmpty = true
  · rw [ite_eq_left h]
    constructor
    · intro k; cases k
    · rintro ⟨a, b, _⟩; rcases h with h | h
      · exact absurd a h
      · exact absurd (Array.isEmpty_iff.1 h) b
  · rw [ite_eq_right h]
    rw [not_or, not_not] at h
    constructor
    · intro k; cases k; exact ⟨h.1, fun e => h.2 (by rw [e]; rfl), rfl⟩
    · rintro ⟨_, _, rfl⟩; rfl

/-- The request that `read_http` sends. The port is written when it is not the one of the scheme. -/
def u5_request (α : Type) [Num α] (t : HttpTarget) (range : Option String) : String :=
  "GET " ++ t.path ++ " HTTP/1.1\r\nHost: " ++
    (if (t.https = true ∧ t.port = 443) ∨ (¬ (t.https = true) ∧ t.port = 80) then t.uri_host (α := α) else t.uri_host (α := α) ++ ":" ++ toString t.port) ++
    "\r\nUser-Agent: proj-rs\r\n" ++ (range.map fun range => "Range: " ++ range ++ "\r\n").getD "" ++ "Connection: close\r\n\r\n"

/-- One exchange on a wire. When the request does not go through there is nothing, and a failure that may pass exactly for the kinds of `u5_transient`.
When it goes, the wire has got the request and nothing else more, and what comes back, 512 MB and 64 KB at most, is read as a reply. When it is none, the
failure may pass; a body of more than 512 MB is refused. -/
theorem u5_read_http (s : Gen.outside.Stream) (t : HttpTarget) (range : Option String) :
    let request := Rs.bytes (u5_request α t range)
    (¬ w2_goes s request → (read_http (α := α) s t range).1 = none ∧
      ((read_http (α := α) s t range).2 = true ↔ u5_transient (w2_fault α s request).code)) ∧
    (w2_goes s request → read_http (α := α) s t range =
      match split_http (α := α) ((w2_put s request).answer.read_at_most (α := α) (512 * 1024 * 1024 + 65536)).1 with
      | none => (none, true)
      | some r => if (r.body.size : ℤ) > 512 * 1024 * 1024 then (none, false) else (some r, false)) := by
  intro request
  constructor
  · intro h
    have e : read_http (α := α) s t range = (none, (io_step (α := α) (.error (w2_fault α s request) : Except Gen.outside.IoError Unit)).2) := by
      unfold read_http
      dsimp only [id_pure, id_run]
      rw [show Rs.bytes (_ ++ "Connection: close\r\n\r\n") = request from rfl, w2_write (α := α) s request, ite_eq_right h]
      rfl
    rw [e]
    refine ⟨rfl, ?_⟩
    dsimp only
    rw [(u5_io_step (α := α) (.error (w2_fault α s request) : Except Gen.outside.IoError Unit)).2]
    constructor
    · rintro ⟨_, q, k⟩; cases q; exact k
    · intro k; exact ⟨_, rfl, k⟩
  · intro h
    unfold read_http
    dsimp only [id_pure, id_run]
    rw [show Rs.bytes (_ ++ "Connection: close\r\n\r\n") = request from rfl, w2_write (α := α) s request, ite_eq_left h]
    show (match split_http (α := α) ((w2_put s request).answer.read_at_most (α := α) (512 * 1024 * 1024 + 65536)).1 with | some _ => _ | _ => _) = _
    cases split_http (α := α) ((w2_put s request).answer.read_at_most (α := α) (512 * 1024 * 1024 + 65536)).1 with
    | none => rfl
    | some r => rfl

end ProjModel.U5Fetch
