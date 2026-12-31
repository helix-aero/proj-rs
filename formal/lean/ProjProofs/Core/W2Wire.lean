import ProjProofs.LemmasC
import ProjModel.Gen.outside.s00

/-! # A wire to a peer: what a write and a read of one byte do to it -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ProjModel.W2Wire

open LotC Gen.outside

variable {α : Type} [Num α]

/-- The wire once the peer has got `b` more: what it answers to all it has got comes after what it had answered. -/
def w2_put (s : Stream) (b : Array Int) : Stream :=
  { peer := s.peer, sent := { bytes := s.sent.bytes ++ b, open' := s.sent.open' },
    answer := { bytes := s.answer.bytes ++ Rs.World.heard s.peer (s.sent.bytes ++ b), at' := s.answer.at' } }

/-- Whether a write of `b` goes through: the wire is open, and the outside gives no error. -/
def w2_goes (s : Stream) (b : Array Int) : Prop := s.sent.open' = true ∧ Rs.World.unsent s.peer (s.sent.bytes ++ b) = none

instance (s : Stream) (b : Array Int) : Decidable (w2_goes s b) := by unfold w2_goes; infer_instance

/-- The error of a write that does not go through. -/
def w2_fault (α : Type) [Num α] (s : Stream) (b : Array Int) : IoError :=
  if s.sent.open' = true then system_error (α := α) ((Rs.World.unsent s.peer (s.sent.bytes ++ b)).getD 0)
  else IoError.new (α := α) .PermissionDenied "Permission denied (os error 13)"

theorem w2_write (s : Stream) (b : Array Int) :
    s.write_all (α := α) b = if w2_goes s b then .ok (w2_put s b) else .error (w2_fault α s b) := by
  obtain ⟨peer, ⟨sent, op⟩, ⟨got, k⟩⟩ := s
  unfold w2_goes w2_fault w2_put
  cases op with
  | false => rfl
  | true =>
    have k : (Stream.write_all (α := α) ⟨peer, ⟨sent, true⟩, ⟨got, k⟩⟩ b) = (match Rs.World.unsent peer (sent ++ b) with
        | some code => .error (system_error (α := α) code)
        | none => .ok ⟨peer, ⟨sent ++ b, true⟩, ⟨got ++ Rs.World.heard peer (sent ++ b), k⟩⟩) := by
      unfold Stream.write_all Sink.write_all unsent heard
      simp only [not_true_eq_false, if_false, except_bind_ok, except_pure, except_throw]
      cases Rs.World.unsent peer (sent ++ b) <;> rfl
    rw [k]
    dsimp only
    obtain ⟨o, h⟩ : ∃ o, Rs.World.unsent peer (sent ++ b) = o := ⟨_, rfl⟩
    cases o with
    | none => rw [ite_eq_left ⟨rfl, h⟩, h]
    | some code => rw [ite_eq_right (fun q => by rw [h] at q; cases q.2), h]; rfl

/-- The wire after a write, whether it goes through or not. -/
def w2_wrote (s : Stream) (b : Array Int) : Stream := if w2_goes s b then w2_put s b else s

theorem w2_write_run {β : Type} (s : Stream) (b : Array Int) (k : Stream → β) :
    (match s.write_all (α := α) b with | .ok t => k t | .error _ => k s) = k (w2_wrote s b) := by
  unfold w2_wrote; rw [w2_write]; by_cases h : w2_goes s b
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

/-- One byte: the next one of the answer; at the end of it nothing, or the error that cuts the answer. -/
theorem w2_byte (s : Stream) (h0 : 0 ≤ s.answer.at') (h1 : s.answer.at' ≤ s.answer.bytes.size) :
    s.read_byte (α := α) =
      if h : s.answer.at'.toNat < s.answer.bytes.size then
        .ok (some s.answer.bytes[s.answer.at'.toNat], { s with answer := { s.answer with at' := s.answer.at' + 1 } })
      else match Rs.World.cut s.peer s.sent.bytes with
        | none => .ok (none, s)
        | some code => .error (system_error (α := α) code) := by
  obtain ⟨peer, sent, ⟨got, k⟩⟩ := s
  dsimp only at h0 h1 ⊢
  have e1 : Rs.imin k (Int.ofNat got.size) = k := by unfold Rs.imin; simp only [Int.ofNat_eq_natCast]; omega
  by_cases h : k.toNat < got.size
  · rw [dite_eq_left h]
    have e2 : Rs.imin 1 (Int.ofNat got.size - k) = 1 := by unfold Rs.imin; simp only [Int.ofNat_eq_natCast]; omega
    have e3 : Rs.slice got k (k + 1) = #[got[k.toNat]] := by
      unfold Rs.slice
      apply Array.ext
      · simp; omega
      · intro i h2 h3
        simp at h3
        subst h3
        simp
    unfold Stream.read_byte File.read_at_most
    dsimp only [id_pure, id_run]
    rw [e1, e2, e3]
    rfl
  · rw [dite_eq_right h]
    have e2 : Rs.imin 1 (Int.ofNat got.size - k) = 0 := by unfold Rs.imin; simp only [Int.ofNat_eq_natCast]; omega
    have e3 : Rs.slice got k (k + 0) = #[] := by
      unfold Rs.slice
      apply Array.ext
      · simp
      · intro i h2 h3; simp at h3
    unfold Stream.read_byte File.read_at_most Stream.end' cut
    dsimp only [id_pure, id_run]
    rw [e1, e2, e3, add_zero]
    cases Rs.World.cut peer sent.bytes with
    | none => rfl
    | some code => rfl

/-- A read takes nothing from what was sent, nor from the bytes of the answer: it only moves the place where the next read begins. -/
def w2_same (s t : Stream) : Prop := t.peer = s.peer ∧ t.sent = s.sent ∧ t.answer.bytes = s.answer.bytes

theorem w2_line_same (s t : Stream) (out line : String) (n : Int) (h : s.read_line (α := α) out = .ok (n, t, line)) : w2_same s t := by
  unfold Stream.read_line at h
  dsimp only at h
  obtain ⟨⟨r, a, l⟩, e, h⟩ := bind_eq_ok h
  have ha : a.bytes = s.answer.bytes := by
    unfold File.read_until at e
    dsimp only [id_pure, id_run] at e
    obtain ⟨far, -, e⟩ := bind_eq_ok e
    have := congrArg (fun x => x.2.1.bytes) (Except.ok.inj e)
    exact this.symm
  dsimp only at h
  have fin : (match Rs.fromUtf8 l with
      | .ok text => (pure (r, ⟨s.peer, s.sent, a⟩, out ++ text) : Except IoError (Int × Stream × String))
      | .error _ => throw (IoError.new (α := α) .InvalidData "stream did not contain valid UTF-8")) = .ok (n, t, line) → w2_same s t := by
    intro h
    cases q : Rs.fromUtf8 l with
    | error e => rw [q] at h; cases h
    | ok text =>
      rw [q] at h
      cases h
      exact ⟨rfl, rfl, ha⟩
  split at h
  · obtain ⟨u, -, h⟩ := bind_eq_ok h
    exact fin h
  · exact fin h

theorem w2_exact_same (s t : Stream) (len : Int) (got : Array Int) (h : s.read_exact_len (α := α) len = .ok (got, t)) : w2_same s t := by
  unfold Stream.read_exact_len File.read_at_most at h
  dsimp only [id_pure, id_run] at h
  split at h
  · obtain ⟨u, -, h⟩ := bind_eq_ok h
    cases h
  · cases h; exact ⟨rfl, rfl, rfl⟩

theorem w2_go {β γ : Type} {x : Id β} {v : β} {k : β → Id γ} (h : Id.run x = v) : (x >>= k) = k v := congrArg k h

/-- A wire where nothing was sent yet; what the peer says first is there. -/
def w2_fresh (peer : String) : Stream := { peer := peer, sent := { bytes := #[], open' := true }, answer := { bytes := Rs.World.heard peer #[], at' := 0 } }

theorem w2_open (peer : String) : Stream.open' (α := α) peer = w2_fresh peer := rfl

end ProjModel.W2Wire
