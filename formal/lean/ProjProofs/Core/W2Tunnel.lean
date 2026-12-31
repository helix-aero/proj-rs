import ProjProofs.Core.U5Fetch

/-! # The connection to a host: straight, or through the proxy of the environment -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ProjModel.W2Tunnel

open LotC W2Wire U5Fetch Gen.network_http

variable {α : Type} [Num α]

/-- What a proxy is told: the host and the port to go to, on one request with no body. -/
def w2_asks (α : Type) [Num α] (t : HttpTarget) : Array Int :=
  Rs.bytes ("CONNECT " ++ t.uri_host (α := α) ++ ":" ++ toString t.port ++ " HTTP/1.1\r\nHost: " ++ t.uri_host (α := α) ++ ":" ++ toString t.port ++ "\r\nUser-Agent: proj-rs\r\n\r\n")

/-- A head is over at its empty line. -/
def w2_over (head : List Int) : Prop := [13, 10, 13, 10] <:+ head

local instance (head : List Int) : Decidable (w2_over head) := by unfold w2_over; infer_instance

/-- The word has three bytes and starts with a 2: the answers of success (RFC 9110, 9.3.6). -/
def w2_opens (word : String) : Prop := Rs.slen word = 3 ∧ Rs.startsWith word (Rs.pChar '2') = true

instance (word : String) : Decidable (w2_opens word) := by unfold w2_opens; infer_instance

/-- What the proxy says of the tunnel: the wire goes on only for a word of success; the five words of a server in trouble may pass. -/
def w2_verdict (α : Type) [Num α] (head : List Int) (wire : Gen.outside.Stream) : Option Gen.outside.Stream × Bool :=
  match tunnel_status (α := α) head.toArray with
  | none => (none, false)
  | some word => if w2_opens word then (some wire, false) else (none, decide (word ∈ ["429", "500", "502", "503", "504"]))

/-- The wire once `n` bytes more of its answer are read. -/
def w2_read (s : Gen.outside.Stream) (n : Nat) : Gen.outside.Stream := { s with answer := { s.answer with at' := s.answer.at' + n } }

/-- The bytes of the answer that are still to be read. -/
def w2_rest (s : Gen.outside.Stream) : List Int := s.answer.bytes.toList.drop s.answer.at'.toNat

/-- Whether a failure at the end of the answer may pass: an answer that stops with no error may, an error may for the kinds of `u5_transient`. -/
def w2_passes (α : Type) [Num α] (wire : Gen.outside.Stream) : Prop :=
  ∀ code, Rs.World.cut wire.peer wire.sent.bytes = some code → u5_transient (Gen.outside.system_error (α := α) code).code

theorem w2_step (wire : Gen.outside.Stream) (h0 : 0 ≤ wire.answer.at') (h1 : wire.answer.at' ≤ wire.answer.bytes.size) (m : Nat) (hm : m ≤ (w2_rest wire).length) :
    (∀ h : m < (w2_rest wire).length, (w2_read wire m).read_byte (α := α) = .ok (some (w2_rest wire)[m], w2_read wire (m + 1))) ∧
    (m = (w2_rest wire).length → (w2_read wire m).read_byte (α := α) =
      match Rs.World.cut wire.peer wire.sent.bytes with
      | none => .ok (none, w2_read wire m)
      | some code => .error (Gen.outside.system_error (α := α) code)) := by
  have len : (w2_rest wire).length = wire.answer.bytes.size - wire.answer.at'.toNat := by simp [w2_rest]
  have a : (w2_read wire m).answer.at' = wire.answer.at' + m := rfl
  have b : (w2_read wire m).answer.bytes = wire.answer.bytes := rfl
  rw [w2_byte (α := α) (w2_read wire m) (by omega) (by rw [a, b]; omega)]
  constructor
  · intro h
    rw [dite_eq_left (by rw [a, b]; omega)]
    refine congrArg Except.ok (Prod.ext (congrArg some ?_) ?_)
    · simp only [w2_rest, List.getElem_drop, Array.getElem_toList]
      congr 1
      rw [a]; omega
    · unfold w2_read
      dsimp only
      rw [add_assoc]; push_cast; rfl
  · intro h
    rw [dite_eq_right (by rw [a, b]; omega)]
    rfl

/-- How the reading of the head ends. -/
def w2_ended (α : Type) [Num α] (wire : Gen.outside.Stream) (final : Option (Option Gen.outside.Stream × Bool) × Gen.outside.Stream × Array Int) : Prop :=
  (∃ n, n ≤ (w2_rest wire).length ∧ n ≤ 16385 ∧ w2_over ((w2_rest wire).take n) ∧ (∀ m, m < n → ¬ w2_over ((w2_rest wire).take m)) ∧
    final = (none, w2_read wire n, ((w2_rest wire).take n).toArray)) ∨
  ((∀ m, m ≤ (w2_rest wire).length → m ≤ 16385 → ¬ w2_over ((w2_rest wire).take m)) ∧
    ∃ lost, final.1 = some (none, lost) ∧ (lost = true ↔ (w2_rest wire).length < 16385 ∧ w2_passes α wire))

theorem w2_head (wire : Gen.outside.Stream) (h0 : 0 ≤ wire.answer.at') (h1 : wire.answer.at' ≤ wire.answer.bytes.size)
    (f : Nat → Option (Option Gen.outside.Stream × Bool) × Gen.outside.Stream × Array Int → Id (ForInStep (Option (Option Gen.outside.Stream × Bool) × Gen.outside.Stream × Array Int)))
    (hf : ∀ i w (head : Array Int),
      (w2_over head.toList → f i (none, w, head) = .done (none, w, head)) ∧
      (¬ w2_over head.toList → 16384 < head.size → ∃ r, f i (none, w, head) = .done (some (none, false), r)) ∧
      (¬ w2_over head.toList → head.size ≤ 16384 →
        (∀ b w', w.read_byte (α := α) = .ok (some b, w') → f i (none, w, head) = .yield (none, w', head.push b)) ∧
        (∀ w', w.read_byte (α := α) = .ok (none, w') → ∃ r, f i (none, w, head) = .done (some (none, true), r)) ∧
        (∀ e, w.read_byte (α := α) = .error e → ∃ r lost, f i (none, w, head) = .done (some (none, lost), r) ∧ (lost = true ↔ u5_transient e.code)))) :
    w2_ended α wire (Id.run (forIn [0:Rs.loopFuel] (none, wire, #[]) f)) := by
  refine while_inv Rs.loopFuel (none, wire, #[]) f
    (fun s => ∃ n, n ≤ (w2_rest wire).length ∧ n ≤ 16385 ∧ (∀ m, m < n → ¬ w2_over ((w2_rest wire).take m)) ∧ s = (none, w2_read wire n, ((w2_rest wire).take n).toArray))
    (w2_ended α wire) (fun s => 16386 - s.2.2.size) ⟨0, by omega, by omega, fun m h => by omega, by simp [w2_read]⟩ (by unfold Rs.loopFuel; simp) ?_
  rintro i s ⟨n, n0, n1, n2, rfl⟩
  have size : ((w2_rest wire).take n).toArray.size = n := by simp; omega
  obtain ⟨c1, c2, c3⟩ := hf i (w2_read wire n) ((w2_rest wire).take n).toArray
  obtain ⟨s1, s2⟩ := w2_step (α := α) wire h0 h1 n n0
  dsimp only at c1 c2 c3
  rw [size] at c2 c3
  by_cases o : w2_over ((w2_rest wire).take n)
  · exact Or.inl ⟨_, c1 o, Or.inl ⟨n, n0, n1, o, n2, rfl⟩⟩
  · have none : ∀ m, m ≤ n → ¬ w2_over ((w2_rest wire).take m) := by
      intro m h
      rcases Nat.lt_or_eq_of_le h with h | rfl
      · exact n2 m h
      · exact o
    by_cases big : 16384 < n
    · obtain ⟨r, e⟩ := c2 o big
      exact Or.inl ⟨_, e, Or.inr ⟨fun m _ h => none m (by omega), false, rfl, ⟨fun h => (by cases h), fun h => by omega⟩⟩⟩
    · obtain ⟨d1, d2, d3⟩ := c3 o (by omega)
      by_cases more : n < (w2_rest wire).length
      · refine Or.inr ⟨_, d1 _ _ (s1 more), ⟨n + 1, by omega, by omega, fun m h => none m (by omega), ?_⟩, ?_⟩
        · refine Prod.ext rfl (Prod.ext rfl ?_)
          rw [← Array.toList_inj]
          simp
        · dsimp only
          rw [Array.size_push, size]
          omega
      · have full : n = (w2_rest wire).length := by omega
        have s2 := s2 full
        cases q : Rs.World.cut wire.peer wire.sent.bytes with
        | none =>
          rw [q] at s2
          obtain ⟨r, e⟩ := d2 _ s2
          exact Or.inl ⟨_, e, Or.inr ⟨fun m h _ => none m (by omega), true, rfl, ⟨fun _ => ⟨by omega, fun code h => by rw [q] at h; cases h⟩, fun _ => rfl⟩⟩⟩
        | some code =>
          rw [q] at s2
          obtain ⟨r, lost, e, k⟩ := d3 _ s2
          refine Or.inl ⟨_, e, Or.inr ⟨fun m h _ => none m (by omega), lost, rfl, k.trans ⟨fun h => ⟨by omega, fun c h' => ?_⟩, fun h => h.2 code q⟩⟩⟩
          rw [q] at h'; cases h'; exact h

theorem w2_told (wire : Gen.outside.Stream) (h0 : 0 ≤ wire.answer.at') (h1 : wire.answer.at' ≤ wire.answer.bytes.size)
    (f : Nat → Option (Option Gen.outside.Stream × Bool) × Gen.outside.Stream × Array Int → Id (ForInStep (Option (Option Gen.outside.Stream × Bool) × Gen.outside.Stream × Array Int)))
    (k : Option (Option Gen.outside.Stream × Bool) × Gen.outside.Stream × Array Int → Id (Option Gen.outside.Stream × Bool))
    (k1 : ∀ w (head : List Int), k (none, w, head.toArray) = w2_verdict α head w) (k2 : ∀ r s, k (some r, s) = r)
    (hf : ∀ i w (head : Array Int),
      (w2_over head.toList → f i (none, w, head) = .done (none, w, head)) ∧
      (¬ w2_over head.toList → 16384 < head.size → ∃ r, f i (none, w, head) = .done (some (none, false), r)) ∧
      (¬ w2_over head.toList → head.size ≤ 16384 →
        (∀ b w', w.read_byte (α := α) = .ok (some b, w') → f i (none, w, head) = .yield (none, w', head.push b)) ∧
        (∀ w', w.read_byte (α := α) = .ok (none, w') → ∃ r, f i (none, w, head) = .done (some (none, true), r)) ∧
        (∀ e, w.read_byte (α := α) = .error e → ∃ r lost, f i (none, w, head) = .done (some (none, lost), r) ∧ (lost = true ↔ u5_transient e.code)))) :
    (∀ n, n ≤ (w2_rest wire).length → n ≤ 16385 → w2_over ((w2_rest wire).take n) → (∀ m, m < n → ¬ w2_over ((w2_rest wire).take m)) →
      Id.run (forIn [0:Rs.loopFuel] (none, wire, #[]) f >>= k) = w2_verdict α ((w2_rest wire).take n) (w2_read wire n)) ∧
    ((∀ m, m ≤ (w2_rest wire).length → m ≤ 16385 → ¬ w2_over ((w2_rest wire).take m)) →
      (Id.run (forIn [0:Rs.loopFuel] (none, wire, #[]) f >>= k)).1 = none ∧
      ((Id.run (forIn [0:Rs.loopFuel] (none, wire, #[]) f >>= k)).2 = true ↔ (w2_rest wire).length < 16385 ∧ w2_passes α wire)) := by
  have key := w2_head (α := α) wire h0 h1 f hf
  have e : Id.run (forIn [0:Rs.loopFuel] (none, wire, #[]) f >>= k) = k (Id.run (forIn [0:Rs.loopFuel] (none, wire, #[]) f)) := rfl
  rw [e]
  generalize Id.run (forIn [0:Rs.loopFuel] (none, wire, #[]) f) = final at key ⊢
  constructor
  · intro n a b o first
    rcases key with ⟨m, m0, m1, m2, m3, rfl⟩ | ⟨no, -⟩
    · have : m = n := by
        rcases Nat.lt_trichotomy m n with h | h | h
        · exact absurd m2 (first m h)
        · exact h
        · exact absurd o (m3 n h)
      subst this
      exact k1 _ _
    · exact absurd o (no n a b)
  · intro no
    rcases key with ⟨m, m0, m1, m2, m3, rfl⟩ | ⟨-, lost, q, l⟩
    · exact absurd m2 (no m m0 m1)
    · obtain ⟨r, s⟩ := final
      dsimp only at q
      subst q
      rw [k2]
      exact ⟨rfl, l⟩

/-- The tunnel, when the proxy has got the request. The head of its answer ends at the first empty line, 16385 bytes at most, and the wire goes on right
after it, for a word of success only. When there is no such line there is no wire; the failure may pass when the answer stops before 16385 bytes, unless an error of
another kind stops it. -/
theorem w2_tunnel (s : Gen.outside.Stream) (t : HttpTarget) (h0 : 0 ≤ s.answer.at') (h1 : s.answer.at' ≤ s.answer.bytes.size)
    (go : w2_goes s (w2_asks α t)) :
    let wire := w2_put s (w2_asks α t)
    (∀ n, n ≤ (w2_rest wire).length → n ≤ 16385 → w2_over ((w2_rest wire).take n) → (∀ m, m < n → ¬ w2_over ((w2_rest wire).take m)) →
      open_tunnel (α := α) s t = w2_verdict α ((w2_rest wire).take n) (w2_read wire n)) ∧
    ((∀ m, m ≤ (w2_rest wire).length → m ≤ 16385 → ¬ w2_over ((w2_rest wire).take m)) → 
      (open_tunnel (α := α) s t).1 = none ∧
      ((open_tunnel (α := α) s t).2 = true ↔ (w2_rest wire).length < 16385 ∧
        w2_passes α wire)) := by
  intro wire
  have w0 : wire.answer.at' = s.answer.at' := rfl
  have w1 : wire.answer.at' ≤ wire.answer.bytes.size := by
    show s.answer.at' ≤ ((s.answer.bytes ++ _).size : Int)
    rw [Array.size_append]; push_cast; omega
  unfold open_tunnel
  dsimp only [id_pure, id_run]
  rw [show Rs.bytes (_ ++ "\r\nUser-Agent: proj-rs\r\n\r\n") = w2_asks α t from rfl, w2_write (α := α) s (w2_asks α t), ite_eq_left go]
  rw [show w2_put s (w2_asks α t) = wire from rfl]
  clear_value wire
  dsimp only
  rw [ite_eq_right (show ¬ ((io_step (α := α) (Except.map (fun _ => ()) (Except.ok wire : Except Gen.outside.IoError Gen.outside.Stream))).1.isNone = true) from Bool.false_ne_true)]
  refine w2_told (α := α) wire (by omega) w1 _ _ ?_ ?_ ?_
  · intro w head
    dsimp only
    unfold w2_verdict
    cases tunnel_status (α := α) head.toArray with
    | none => rfl
    | some word =>
      dsimp only
      by_cases h : w2_opens word
      · rw [ite_eq_left h, ite_eq_left (show (Rs.slen word = (3 : Int)) ∧ (Rs.startsWith word (Rs.pChar '2')) = true from h)]
        refine Prod.ext rfl ?_
        dsimp only
        unfold note_transient
        rw [Bool.and_true]
        split
        all_goals first | rfl | (revert h; decide)
      · rw [ite_eq_right h, ite_eq_right (show ¬ ((Rs.slen word = (3 : Int)) ∧ (Rs.startsWith word (Rs.pChar '2')) = true) from h)]
        refine Prod.ext rfl ?_
        dsimp only
        unfold note_transient
        rw [Bool.and_true]
        split
        all_goals simp_all
  · intro r s; rfl
  · intro i w head
    have ends : w2_over head.toList ↔ List.isSuffixOf [13, 10, 13, 10] head.toList = true := List.isSuffixOf_iff_suffix.symm
    refine ⟨?_, ?_, ?_⟩
    · intro o
      rw [ite_eq_left (by rw [not_not]; exact ends.1 o)]
    · intro o big
      rw [ite_eq_right (by rw [not_not]; exact fun q => o (ends.2 q)), ite_eq_left (by simp only [Int.ofNat_eq_natCast, gt_iff_lt]; omega)]
      exact ⟨_, rfl⟩
    · intro o small
      rw [ite_eq_right (by rw [not_not]; exact fun q => o (ends.2 q)), ite_eq_right (by simp only [Int.ofNat_eq_natCast, gt_iff_lt]; omega)]
      dsimp only
      refine ⟨?_, ?_, ?_⟩
      · intro b w' e; rw [e]; rfl
      · intro w' e; rw [e]; exact ⟨_, rfl⟩
      · intro e' e; rw [e]
        refine ⟨_, _, rfl, ?_⟩
        have := (u5_io_step (α := α) (.error e' : Except Gen.outside.IoError (Option Int))).2
        refine this.trans ⟨?_, fun h => ⟨_, rfl, h⟩⟩
        rintro ⟨_, q, k⟩; cases q; exact k

/-- When the proxy has not got the whole request there is no wire, and the failure may pass exactly for the kinds of `u5_transient`. -/
theorem w2_tunnel_unsent (s : Gen.outside.Stream) (t : HttpTarget) (stay : ¬ w2_goes s (w2_asks α t)) :
    (open_tunnel (α := α) s t).1 = none ∧ ((open_tunnel (α := α) s t).2 = true ↔ u5_transient (w2_fault α s (w2_asks α t)).code) := by
  have e : open_tunnel (α := α) s t = (none, (io_step (α := α) (.error (w2_fault α s (w2_asks α t)) : Except Gen.outside.IoError Unit)).2) := by
    unfold open_tunnel
    dsimp only [id_pure, id_run]
    rw [show Rs.bytes (_ ++ "\r\nUser-Agent: proj-rs\r\n\r\n") = w2_asks α t from rfl, w2_write (α := α) s (w2_asks α t), ite_eq_right stay]
    rfl
  rw [e]
  refine ⟨rfl, ((u5_io_step (α := α) (.error (w2_fault α s (w2_asks α t)) : Except Gen.outside.IoError Unit)).2).trans ?_⟩
  constructor
  · rintro ⟨_, q, k⟩; cases q; exact k
  · intro k; exact ⟨_, rfl, k⟩

/-- A wire that comes out of the tunnel has told the proxy the host and the port, once and nothing else, and the second word of the first line of what the
proxy said is one of success. -/
theorem w2_tunnel_only (s after : Gen.outside.Stream) (t : HttpTarget) (h0 : 0 ≤ s.answer.at') (h1 : s.answer.at' ≤ s.answer.bytes.size)
    (h : (open_tunnel (α := α) s t).1 = some after) :
    after.peer = s.peer ∧ after.sent.bytes = s.sent.bytes ++ w2_asks α t ∧
      ∃ n word, n ≤ 16385 ∧ tunnel_status (α := α) ((w2_rest (w2_put s (w2_asks α t))).take n).toArray = some word ∧ w2_opens word ∧ after = w2_read (w2_put s (w2_asks α t)) n := by
  by_cases go : w2_goes s (w2_asks α t)
  · obtain ⟨a, b⟩ := w2_tunnel (α := α) s t h0 h1 go
    by_cases some_end : ∃ n, n ≤ (w2_rest (w2_put s (w2_asks α t))).length ∧ n ≤ 16385 ∧ w2_over ((w2_rest (w2_put s (w2_asks α t))).take n)
    · classical
      obtain ⟨n1, n2, n3⟩ := Nat.find_spec some_end
      have := a (Nat.find some_end) n1 n2 n3 fun m hm q => Nat.find_min some_end hm ⟨by omega, by omega, q⟩
      rw [this] at h
      unfold w2_verdict at h
      generalize Nat.find some_end = n at *
      cases q : tunnel_status (α := α) ((w2_rest (w2_put s (w2_asks α t))).take n).toArray with
      | none => rw [q] at h; cases h
      | some word =>
        rw [q] at h
        dsimp only at h
        by_cases w : w2_opens word
        · rw [ite_eq_left w] at h
          cases h
          exact ⟨rfl, rfl, n, word, n2, q, w, rfl⟩
        · rw [ite_eq_right w] at h; cases h
    · have := (b fun m h1 h2 h3 => some_end ⟨m, h1, h2, h3⟩).1
      rw [this] at h; cases h
  · rw [(w2_tunnel_unsent (α := α) s t go).1] at h; cases h

/-- Where the connection goes: to the proxy when the environment names one for this host, else to the host. -/
def w2_dial (α : Type) [Num α] (t : HttpTarget) : String × Int := (https_proxy (α := α) t).getD (t.host, t.port)

/-- The name of a host and a port on the wire. -/
def w2_at (p : String × Int) : String := p.1 ++ ":" ++ toString p.2

/-- A connection that fails gives nothing, and the failure may pass for the kinds of `u5_transient`. One that succeeds is the wire itself, where nothing was
said, when no proxy stands between; else what the tunnel of the proxy makes of it. -/
theorem w2_connect (t : HttpTarget) :
    (∀ code, Rs.World.unreached (w2_at (w2_dial α t)) = some code →
      (connect (α := α) t).1 = none ∧ ((connect (α := α) t).2 = true ↔ u5_transient (Gen.outside.system_error (α := α) code).code)) ∧
    (Rs.World.unreached (w2_at (w2_dial α t)) = none →
      connect (α := α) t = if (https_proxy (α := α) t).isSome then open_tunnel (α := α) (w2_fresh (w2_at (w2_dial α t))) t else (some (w2_fresh (w2_at (w2_dial α t))), false)) := by
  have e : connect (α := α) t = match Rs.World.unreached (w2_at (w2_dial α t)) with
      | some code => (none, (io_step (α := α) (.error (Gen.outside.system_error (α := α) code) : Except Gen.outside.IoError Unit)).2)
      | none => if (https_proxy (α := α) t).isSome then open_tunnel (α := α) (w2_fresh (w2_at (w2_dial α t))) t else (some (w2_fresh (w2_at (w2_dial α t))), false) := by
    unfold connect w2_dial Gen.outside.Stream.connect Gen.outside.unreached w2_at
    dsimp only [id_pure, id_run]
    cases https_proxy (α := α) t with
    | none =>
      dsimp only [Option.getD_none]
      cases Rs.World.unreached (t.host ++ ":" ++ toString t.port) <;> rfl
    | some p =>
      obtain ⟨host, port⟩ := p
      dsimp only [Option.getD_some]
      cases Rs.World.unreached (host ++ ":" ++ toString port) <;> rfl
  constructor
  · intro code h
    rw [e, h]
    refine ⟨rfl, ((u5_io_step (α := α) (.error (Gen.outside.system_error (α := α) code) : Except Gen.outside.IoError Unit)).2).trans ?_⟩
    constructor
    · rintro ⟨_, q, k⟩; cases q; exact k
    · intro k; exact ⟨_, rfl, k⟩
  · intro h
    rw [e, h]

/-- Any wire `connect` gives goes to the proxy when there is one, and this proxy has said yes to the request for this very host; without a proxy it goes to
the host, and nothing was said on it yet. -/
theorem w2_connect_only (t : HttpTarget) (wire : Gen.outside.Stream) (h : (connect (α := α) t).1 = some wire) :
    wire.peer = w2_at (w2_dial α t) ∧
    (https_proxy (α := α) t = none → wire = w2_fresh (w2_at (t.host, t.port))) ∧
    (https_proxy (α := α) t ≠ none → wire.sent.bytes = w2_asks α t ∧
      ∃ n word, tunnel_status (α := α) ((w2_rest (w2_put (w2_fresh (w2_at (w2_dial α t))) (w2_asks α t))).take n).toArray = some word ∧ w2_opens word) := by
  obtain ⟨a, b⟩ := w2_connect (α := α) t
  cases q : Rs.World.unreached (w2_at (w2_dial α t)) with
  | some code => rw [(a code q).1] at h; cases h
  | none =>
    rw [b q] at h
    cases p : https_proxy (α := α) t with
    | none =>
      rw [p] at h
      cases h
      have : w2_dial α t = (t.host, t.port) := by unfold w2_dial; rw [p]; rfl
      exact ⟨rfl, fun _ => by rw [this], fun k => absurd rfl k⟩
    | some proxy =>
      rw [p] at h
      obtain ⟨c1, c2, n, word, -, c3, c4, -⟩ := w2_tunnel_only (α := α) _ _ _ (by simp [w2_fresh]) (by simp [w2_fresh]) h
      exact ⟨c1, ⟨fun k => absurd k (Option.some_ne_none proxy), fun _ => ⟨by rw [c2]; simp [w2_fresh], n, word, c3, c4⟩⟩⟩

/-- The name of the wire after a TLS handshake with a host over another wire. -/
def w2_sealed (host : String) (s : Gen.outside.Stream) : String := host ++ " over " ++ s.peer ++ " after " ++ Rs.fromUtf8Lossy s.sent.bytes

/-- One exchange. Without a wire there is no reply. For `http` the request goes on the wire as it is. For `https` it goes on a new wire only, the one that a TLS
handshake with this very host opens; when the handshake fails nothing is sent and there is no reply, and the failure may pass unless its text speaks of a
certificate. The flag is set when any of the steps may pass. -/
theorem w2_exchange (t : HttpTarget) (range : Option String) :
    ((connect (α := α) t).1 = none → http_exchange (α := α) t range = (none, (connect (α := α) t).2)) ∧
    ∀ wire, (connect (α := α) t).1 = some wire →
      (t.https = false → http_exchange (α := α) t range =
        ((read_http (α := α) wire t range).1, (connect (α := α) t).2 || (read_http (α := α) wire t range).2)) ∧
      (t.https = true → http_exchange (α := α) t range = match Rs.World.unsecured t.host (w2_sealed t.host wire) with
        | none => ((read_http (α := α) (w2_fresh (w2_sealed t.host wire)) t range).1,
            (connect (α := α) t).2 || (read_http (α := α) (w2_fresh (w2_sealed t.host wire)) t range).2)
        | some why => (none, (connect (α := α) t).2 || !(Rs.contains why (Rs.pStr "certificate")))) := by
  unfold http_exchange Gen.outside.Stream.secure Gen.outside.unsecured note_transient
  dsimp only [id_pure, id_run]
  generalize connect (α := α) t = c
  obtain ⟨c1, c2⟩ := c
  constructor
  · intro h; dsimp only at h; subst h; rfl
  · intro wire h
    dsimp only at h
    subst h
    constructor
    · intro k; dsimp only; rw [k]; rfl
    · intro k
      dsimp only
      rw [k, ite_eq_left rfl]
      show _ = match Rs.World.unsecured t.host (t.host ++ " over " ++ wire.peer ++ " after " ++ Rs.fromUtf8Lossy wire.sent.bytes) with | none => _ | some why => _
      cases Rs.World.unsecured t.host (t.host ++ " over " ++ wire.peer ++ " after " ++ Rs.fromUtf8Lossy wire.sent.bytes) with
      | none => rfl
      | some why => dsimp only; rw [Bool.and_true]

end ProjModel.W2Tunnel
