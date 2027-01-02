import ProjProofs.LemmasA
import ProjModel.Gen.crs_text

/-! # The numbers of a WKT text and of a PROJJSON text -/

namespace ProjModel.Q2CrsNumber

open ProjModel Gen.crs_text LotA

variable {α : Type} [Num α]

private theorem q2_bind_ok {ε β γ : Type} {x : Except ε β} {f : β → Except ε γ} {c : γ} (h : (x >>= f) = .ok c) :
    ∃ b, x = .ok b ∧ f b = .ok c := by
  cases x with
  | error e => cases h
  | ok b => exact ⟨b, rfl, h⟩

private theorem q2_mapError_ok {ε ε' β : Type} {f : ε → ε'} {x : Except ε β} {a : β} (h : Except.mapError f x = .ok a) :
    x = .ok a := by
  cases x with
  | ok b => cases h; rfl
  | error e => cases h

private theorem q2_finite_ok {s e : String} {v : α}
    (h : Rs.okOr ((Rs.parseF s : Except Unit α).toOption.filter (fun (number : α) => Num.isFinite number)) e = .ok v) :
    (Rs.parseF s : Except Unit α) = .ok v ∧ Num.isFinite v = true := by
  cases k : (Rs.parseF s : Except Unit α) with
  | error u => rw [k] at h; cases h
  | ok w =>
    rw [k] at h
    by_cases f : Num.isFinite w = true
    · simp only [Except.toOption, Option.filter, f, Rs.okOr] at h
      cases h
      exact ⟨rfl, f⟩
    · simp only [Except.toOption, Option.filter, f, Rs.okOr] at h
      cases h

private theorem q2_ite {β : Type} {P c : Prop} [Decidable c] {a b x : β} (h : (if c then a else b) = x)
    (h1 : c → a = x → P) (h2 : ¬ c → b = x → P) : P := by
  by_cases k : c
  · exact h1 k ((ite_eq_left k).symm.trans h)
  · exact h2 k ((ite_eq_right k).symm.trans h)

/-! ## PROJJSON -/

/-- The same bytes, read further. -/
def Q2Fwd (r r' : JsonParser) : Prop := r'.bytes = r.bytes ∧ r.index ≤ r'.index

theorem Q2Fwd.trans {a b c : JsonParser} (h : Q2Fwd a b) (k : Q2Fwd b c) : Q2Fwd a c := ⟨k.1.trans h.1, h.2.trans k.2⟩
theorem Q2Fwd.one (r : JsonParser) : Q2Fwd r { r with index := r.index + 1 } := ⟨rfl, by show r.index ≤ r.index + 1; omega⟩

private theorem q2_digits {n : Nat} {p q : JsonParser} (h : forIn [0:n] p (fun _ (s : JsonParser) =>
      if ¬((Option.map (fun byte => Rs.isDigit byte) (Rs.getO s.bytes s.index)).getD false) = true then (pure (ForInStep.done s) : Except String _)
      else pure (ForInStep.yield { s with index := s.index + 1 })) = .ok q) : Q2Fwd p q := by
  have := range_inv _ _ (Q2Fwd p) (Q2Fwd p) ?_ ?_ p q ⟨rfl, le_rfl⟩ h
  · tauto
  · intro i s t hs k
    split at k <;> cases k
    exact hs.trans (Q2Fwd.one s)
  · intro i s t hs k
    split at k <;> cases k
    exact hs

/-- White space is passed over and nothing else changes: the parser never goes back, every byte passed is white space, and
the one it stands on is not, unless there were a million of them (bound of the model). -/
theorem q2_json_skip (r : JsonParser) :
    (r.skip (α := α)).bytes = r.bytes ∧ ∃ n : Nat, (r.skip (α := α)).index = r.index + n ∧
      (∀ k < n, ∃ b, Rs.getO r.bytes (r.index + k) = some b ∧ Rs.isAsciiWs b = true) ∧
      (n = Rs.loopFuel ∨ ∀ b, Rs.getO r.bytes (r.index + n) = some b → Rs.isAsciiWs b = false) := by
  have key : ∀ (l : List Nat) (s : JsonParser), ∃ n : Nat, n ≤ l.length ∧
      (forIn (m := Id) l s fun _ (s : JsonParser) =>
        if ¬ (((Option.map (fun (x__ : Int) => Rs.isAsciiWs x__) (Rs.getO s.bytes s.index)).getD false) = true) then pure (.done s)
        else pure (.yield { s with index := s.index + 1 })) = { s with index := s.index + n } ∧
      (∀ k < n, ∃ b, Rs.getO s.bytes (s.index + k) = some b ∧ Rs.isAsciiWs b = true) ∧
      (n = l.length ∨ ∀ b, Rs.getO s.bytes (s.index + n) = some b → Rs.isAsciiWs b = false) := by
    intro l
    induction l with
    | nil => intro s; exact ⟨0, le_rfl, by simp; rfl, by simp, .inl rfl⟩
    | cons a l ih =>
      intro s
      rw [List.forIn_cons]
      by_cases c : ((Option.map (fun (x__ : Int) => Rs.isAsciiWs x__) (Rs.getO s.bytes s.index)).getD false) = true
      · obtain ⟨n, h1, h2, h3, h4⟩ := ih { s with index := s.index + 1 }
        refine ⟨n + 1, by simpa using h1, ?_, ?_, ?_⟩
        · simp only [c, not_true_eq_false, ite_false]
          refine h2.trans ?_
          exact congrArg (JsonParser.mk s.text s.bytes) (by push_cast; omega)
        · intro k hk
          cases k with
          | zero =>
            cases e : Rs.getO s.bytes s.index with
            | none => rw [e] at c; simp at c
            | some b => rw [e] at c; exact ⟨b, by simpa using e, by simpa using c⟩
          | succ k =>
            obtain ⟨b, hb⟩ := h3 k (by omega)
            refine ⟨b, ?_⟩
            rw [show s.index + ((k + 1 : Nat) : Int) = s.index + 1 + k by push_cast; omega]
            exact hb
        · rcases h4 with h4 | h4
          · exact .inl (by simp [h4])
          · right
            rw [show s.index + ((n + 1 : Nat) : Int) = s.index + 1 + n by push_cast; omega]
            exact h4
      · refine ⟨0, by simp, ?_, by simp, .inr ?_⟩
        · simp only [c]; simp; rfl
        · intro b hb
          rw [Nat.cast_zero, add_zero] at hb
          rw [hb] at c; simpa using c
  unfold JsonParser.skip
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range']
  obtain ⟨n, h1, h2, h3, h4⟩ := key (List.range' 0 (Std.Legacy.Range.size [0:Rs.loopFuel]) 1) r
  have e := h2
  dsimp only [bind] at e ⊢
  have lenEq : (List.range' 0 (Std.Legacy.Range.size [0:Rs.loopFuel]) 1).length = Rs.loopFuel := by
    simp [Std.Legacy.Range.size]
  rw [lenEq] at h4
  rw [show (forIn (m := Id) (List.range' 0 (Std.Legacy.Range.size [0:Rs.loopFuel]) 1) r _) = _ from e]
  exact ⟨rfl, n, rfl, h3, h4⟩

/-- What is said of a number read from `s`. -/
def Q2Goal (s r' : JsonParser) (v : Value α) : Prop :=
  r'.bytes = s.bytes ∧ s.index < r'.index ∧ ∃ x text, v = .Number x ∧ Num.isFinite x = true ∧
    Rs.fromUtf8 (Rs.slice s.bytes s.index r'.index) = .ok text ∧ (Rs.parseF text : Except Unit α) = .ok x

/-- A number of a PROJJSON text: it is finite, it is the one written between the first byte that is not white space and the
place the parser stops at, and at least one byte is read. -/
theorem q2_json_number (r r' : JsonParser) (v : Value α) (h : r.number (α := α) = .ok (v, r')) :
    r'.bytes = r.bytes ∧ (r.skip (α := α)).index < r'.index ∧
      ∃ x text, v = .Number x ∧ Num.isFinite x = true ∧
        Rs.fromUtf8 (Rs.slice r.bytes (r.skip (α := α)).index r'.index) = .ok text ∧ (Rs.parseF text : Except Unit α) = .ok x := by
  have hb := (q2_json_skip (α := α) r).1
  rw [← hb]
  show Q2Goal (r.skip (α := α)) r' v
  unfold JsonParser.number at h
  extract_lets s0 s1 s start j3 j2 j1 j0 s' at h
  change (ite _ _ _) = _ at h
  have e0 : start = s.index := rfl
  change Q2Goal s r' v
  clear_value s
  have q3 : ∀ q, Q2Fwd s q → s.index < q.index → j3 () q = .ok (v, r') → Q2Goal s r' v := by
    intro q h1 h2 h
    unfold j3 at h
    obtain ⟨text, ht, h⟩ := q2_bind_ok h
    obtain ⟨x, hx, h⟩ := q2_bind_ok h
    cases h
    obtain ⟨hp, hf⟩ := q2_finite_ok hx
    have ht := q2_mapError_ok ht
    rw [h1.1, e0] at ht
    exact ⟨h1.1, h2, x, text, rfl, hf, ht, hp⟩
  clear_value j3
  have q2 : ∀ q, Q2Fwd s q → s.index < q.index → j2 () q = .ok (v, r') → Q2Goal s r' v := by
    intro q h1 h2 h
    unfold j2 at h
    extract_lets ex at h
    obtain ⟨t, ht, h⟩ := q2_bind_ok h
    have m := q2_digits ht
    extract_lets t' at h
    split at h
    · cases h
    · exact q3 _ (h1.trans m) (lt_of_lt_of_le h2 m.2) h
  clear_value j2
  have q1 : ∀ q, Q2Fwd s q → s.index < q.index → j1 () q = .ok (v, r') → Q2Goal s r' v := by
    intro q h1 h2 h
    unfold j1 at h
    extract_lets q' q'' at h
    have m := Q2Fwd.one q
    have m' := m.trans (Q2Fwd.one _)
    refine q2_ite h (fun _ h => q2_ite h (fun _ h => ?_) (fun _ h => ?_)) (fun _ h => ?_)
    · exact q2 _ (h1.trans m') (lt_of_lt_of_le h2 m'.2) h
    · exact q2 _ (h1.trans m) (lt_of_lt_of_le h2 m.2) h
    · exact q3 _ h1 h2 h
  clear_value j1
  have q0 : ∀ q, Q2Fwd s q → j0 () q = .ok (v, r') → Q2Goal s r' v := by
    intro q h1 h
    unfold j0 at h
    extract_lets ds at h
    obtain ⟨t, ht, h⟩ := q2_bind_ok h
    have m := q2_digits ht
    extract_lets t' w1 w2 jx at h
    have hx : s.index < t.index → jx () = .ok (v, r') → Q2Goal s r' v := by
      intro h2 h
      unfold jx at h
      refine q2_ite h (fun _ h => ?_) (fun _ h => q1 _ (h1.trans m) h2 h)
      obtain ⟨u, hu, h⟩ := q2_bind_ok h
      extract_lets u' at h
      have m' := (Q2Fwd.one t).trans (q2_digits hu)
      exact q2_ite h (fun _ h => by cases h) (fun _ h => q1 _ ((h1.trans m).trans m') (lt_of_lt_of_le h2 m'.2) h)
    clear_value jx
    refine q2_ite h (fun _ h => by cases h) (fun c h => hx ?_ h)
    have a := m.2
    have b := h1.2
    have c : ¬ t.index = q.index := c
    omega
  clear_value j0
  exact q2_ite h (fun _ h => q0 _ (Q2Fwd.one s) h) (fun _ h => q0 _ ⟨rfl, le_rfl⟩ h)

/-! ## WKT -/

/-- The same text, read further. -/
def Q2FwdW (r r' : WktParser) : Prop := r'.text = r.text ∧ r.index ≤ r'.index

theorem Q2FwdW.trans {a b c : WktParser} (h : Q2FwdW a b) (k : Q2FwdW b c) : Q2FwdW a c := ⟨k.1.trans h.1, h.2.trans k.2⟩
theorem Q2FwdW.one (r : WktParser) : Q2FwdW r { r with index := r.index + 1 } := ⟨rfl, by show r.index ≤ r.index + 1; omega⟩

private theorem q2_digitsW {n : Nat} {p q : WktParser} (h : forIn [0:n] p (fun _ (s : WktParser) =>
      if ¬((Option.map (fun ch => Rs.isDigit (Rs.cp ch)) (Rs.getO (Rs.chars (Rs.sliceStr s.text s.index (Rs.slen s.text))) 0)).getD false) = true
      then (pure (ForInStep.done s) : Except String _)
      else pure (ForInStep.yield { s with index := s.index + 1 })) = .ok q) : Q2FwdW p q := by
  have := range_inv _ _ (Q2FwdW p) (Q2FwdW p) ?_ ?_ p q ⟨rfl, le_rfl⟩ h
  · tauto
  · intro i s t hs k
    split at k <;> cases k
    exact hs.trans (Q2FwdW.one s)
  · intro i s t hs k
    split at k <;> cases k
    exact hs

/-- The WKT parser passes over white space, never goes back and never changes its text; what `peek` shows is the character
at the place it moved to. -/
theorem q2_wkt_skip (r : WktParser) :
    (r.skip (α := α)).text = r.text ∧ r.index ≤ (r.skip (α := α)).index ∧
      r.peek (α := α) = (Rs.getO (Rs.chars (Rs.sliceStr r.text (r.skip (α := α)).index (Rs.slen r.text))) 0, r.skip (α := α)) := by
  have h : Q2FwdW r (r.skip (α := α)) := by
    unfold WktParser.skip
    simp only [Id.run]
    have := range_inv_id [0:Rs.loopFuel] (fun _ (s : WktParser) =>
      if ¬ (((Option.map (fun (ch : Char) => Rs.isAsciiWs (Rs.cp ch)) (Rs.getO (Rs.chars (Rs.sliceStr s.text s.index (Rs.slen s.text))) 0)).getD false) = true)
      then (pure (ForInStep.done s) : Id _) else pure (ForInStep.yield { s with index := s.index + 1 })) (Q2FwdW r) (Q2FwdW r) ?_ ?_ r ⟨rfl, le_rfl⟩
    · exact or_self_iff.mp this
    · intro i s t hs k
      split at k <;> cases k
      exact hs.trans (Q2FwdW.one s)
    · intro i s t hs k
      split at k <;> cases k
      exact hs
  refine ⟨h.1, h.2, ?_⟩
  unfold WktParser.peek
  simp only [Id.run, pure]
  rw [h.1]

/-- What is said of a number read from `s`. -/
def Q2GoalW (s r' : WktParser) (x : α) : Prop :=
  r'.text = s.text ∧ s.index < r'.index ∧ Num.isFinite x = true ∧
    (Rs.parseF (Rs.sliceStr s.text s.index r'.index) : Except Unit α) = .ok x

/-- A number of a WKT text: it is finite, it is the one written between the first character that is not white space and the
place the parser stops at, and at least one character is read. -/
theorem q2_wkt_number (r r' : WktParser) (x : α) (h : r.number (α := α) = .ok (x, r')) :
    r'.text = r.text ∧ (r.skip (α := α)).index < r'.index ∧ Num.isFinite x = true ∧
      (Rs.parseF (Rs.sliceStr r.text (r.skip (α := α)).index r'.index) : Except Unit α) = .ok x := by
  have hb := (q2_wkt_skip (α := α) r).1
  rw [← hb]
  show Q2GoalW (r.skip (α := α)) r' x
  unfold WktParser.number at h
  extract_lets s0 s1 s start j3 j1 j0 s' at h
  change (ite _ _ _) = _ at h
  have e0 : start = s.index := rfl
  change Q2GoalW s r' x
  clear_value s
  have q3 : ∀ q, Q2FwdW s q → s.index < q.index → j3 () q = .ok (x, r') → Q2GoalW s r' x := by
    intro q h1 h2 h
    unfold j3 at h
    obtain ⟨y, hx, h⟩ := q2_bind_ok h
    cases h
    obtain ⟨hp, hf⟩ := q2_finite_ok hx
    rw [h1.1, e0] at hp
    exact ⟨h1.1, h2, hf, hp⟩
  clear_value j3
  have q1 : ∀ q, Q2FwdW s q → s.index < q.index → j1 () q = .ok (x, r') → Q2GoalW s r' x := by
    intro q h1 h2 h
    unfold j1 at h
    refine q2_ite h (fun _ h => ?_) (fun _ h => q3 _ h1 h2 h)
    extract_lets mark q' jx q'' at h
    have m := Q2FwdW.one q
    have m' := m.trans (Q2FwdW.one _)
    have hx : ∀ u, Q2FwdW q u → jx () u = .ok (x, r') → Q2GoalW s r' x := by
      intro u hu h
      unfold jx at h
      extract_lets ex at h
      obtain ⟨t, ht, h⟩ := q2_bind_ok h
      have m2 := hu.trans (q2_digitsW ht)
      extract_lets t' t'' at h
      exact q2_ite h (fun _ h => q3 t'' (h1.trans ⟨m2.1, le_rfl⟩) h2 h) (fun _ h => q3 _ (h1.trans m2) (lt_of_lt_of_le h2 m2.2) h)
    clear_value jx
    exact q2_ite h (fun _ h => hx _ m' h) (fun _ h => hx _ m h)
  clear_value j1
  have q0 : ∀ q, Q2FwdW s q → j0 () q = .ok (x, r') → Q2GoalW s r' x := by
    intro q h1 h
    unfold j0 at h
    extract_lets ds at h
    obtain ⟨t, ht, h⟩ := q2_bind_ok h
    have m := q2_digitsW ht
    extract_lets t' w1 w2 jx at h
    have hx : s.index < t.index → jx () = .ok (x, r') → Q2GoalW s r' x := by
      intro h2 h
      unfold jx at h
      refine q2_ite h (fun _ h => ?_) (fun _ h => q1 _ (h1.trans m) h2 h)
      obtain ⟨u, hu, h⟩ := q2_bind_ok h
      extract_lets u' at h
      have m' := (Q2FwdW.one t).trans (q2_digitsW hu)
      exact q2_ite h (fun _ h => by cases h) (fun _ h => q1 _ ((h1.trans m).trans m') (lt_of_lt_of_le h2 m'.2) h)
    clear_value jx
    refine q2_ite h (fun _ h => by cases h) (fun c h => hx ?_ h)
    have a := m.2
    have b := h1.2
    have c : ¬ t.index = q.index := c
    omega
  clear_value j0
  exact q2_ite h (fun _ h => q0 _ (Q2FwdW.one s) h) (fun _ h => q0 _ ⟨rfl, le_rfl⟩ h)

end ProjModel.Q2CrsNumber
