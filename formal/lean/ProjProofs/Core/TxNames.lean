import ProjProofs.Reals
import ProjModel.Gen.names

/-! # Names and name spaces: the full name says every segment, equality tells names apart -/

namespace ProjModel.TxNames

open ProjModel Gen.names

variable {α : Type} [Num α]

/-- At most `n` names from this one up to the global name space. -/
def Within : ℕ → LocalName → Prop
  | 0, _ => False
  | n + 1, x => ∀ p, x.scope.name = some p → Within n p

theorem within_mono {n m : ℕ} (h : n ≤ m) {x : LocalName} (hx : Within n x) : Within m x := by
  induction n generalizing m x with
  | zero => exact hx.elim
  | succ n ih =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact fun p hp => ih (by omega) (hx p hp)

/-- Names under a root, each with the separator that joins it to the one before. -/
def chain (root : LocalName) (segments : List (String × String)) : LocalName :=
  segments.foldl (fun p s => LocalName.new (α := α) s.2 (some (NameSpace.new (α := α) p s.1))) root

theorem once_step (r : LocalName → LocalName) (p : LocalName) (sep n : String) :
    LocalName.to_fully_qualified_name.once (α := α) r (LocalName.new (α := α) n (some (NameSpace.new (α := α) p sep)))
      = LocalName.new (α := α) ((r p).name ++ sep ++ n) none := by
  simp [LocalName.to_fully_qualified_name.once, NameSpace.is_global, LocalName.new, NameSpace.new, NameSpace.name',
    NameSpace.separator', LocalName.fmt, Id.run, Except.toOption, bind, Except.bind, pure, Except.pure]

theorem once_global (r : LocalName → LocalName) (x : LocalName) (h : NameSpace.is_global (α := α) x.scope = true) :
    LocalName.to_fully_qualified_name.once (α := α) r x = x := by
  simp [LocalName.to_fully_qualified_name.once, h, Id.run, pure]

theorem deep_chain (root : LocalName) (hr : NameSpace.is_global (α := α) root.scope = true)
    (segments : List (String × String)) (n : ℕ) (hn : segments.length < n) :
    (LocalName.to_fully_qualified_name.deep (α := α) n (chain (α := α) root segments)).name
      = segments.foldl (fun t s => t ++ s.1 ++ s.2) root.name := by
  induction segments using List.reverseRecOn generalizing n with
  | nil =>
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at hn; omega⟩
    show (LocalName.to_fully_qualified_name.once (α := α) _ root).name = _
    rw [once_global _ _ hr]; rfl
  | append_singleton l s ih =>
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at hn; omega⟩
    show (LocalName.to_fully_qualified_name.once (α := α) _ _).name = _
    unfold chain
    rw [List.foldl_append, List.foldl_append]
    show (LocalName.to_fully_qualified_name.once (α := α) _ (LocalName.new (α := α) s.2 _)).name = _
    rw [once_step]
    exact congrArg (fun t => t ++ s.1 ++ s.2) (ih n (by simpa using hn))

/-- The full name of a name under any chain of name spaces is the text of the root, then each separator and
each name, in order: no segment is lost, none is added. -/
theorem tx_full_name_joins (root : LocalName) (hr : NameSpace.is_global (α := α) root.scope = true)
    (segments : List (String × String)) (hn : segments.length < Rs.loopFuel) :
    (LocalName.to_fully_qualified_name (α := α) (chain (α := α) root segments)).name
      = segments.foldl (fun t s => t ++ s.1 ++ s.2) root.name :=
  deep_chain (α := α) root hr segments (Rs.loopFuel + 1) (by omega)

/-- The answer is always in the global name space. -/
theorem tx_full_name_global (x : LocalName) :
    NameSpace.is_global (α := α) (LocalName.to_fully_qualified_name (α := α) x).scope = true := by
  unfold LocalName.to_fully_qualified_name
  by_cases h : NameSpace.is_global (α := α) x.scope = true
  · rw [once_global _ _ h]; exact h
  · have h' : ¬ x.scope.name = none := by simpa [NameSpace.is_global] using h
    simp [LocalName.to_fully_qualified_name.once, h', Id.run, pure, NameSpace.global, NameSpace.is_global]

/-- Asked twice, the full name does not change. -/
theorem tx_full_name_twice (x : LocalName) :
    LocalName.to_fully_qualified_name (α := α) (LocalName.to_fully_qualified_name (α := α) x)
      = LocalName.to_fully_qualified_name (α := α) x := by
  conv_lhs => unfold LocalName.to_fully_qualified_name
  rw [once_global]
  · rfl
  · exact tx_full_name_global (α := α) x

theorem beq_deep (n : ℕ) : ∀ k, 2 * n ≤ k → ∀ a b, Within n a →
    ((LocalName.beq.deep (α := α) k ()).names_LocalName_beq a b = true ↔ a = b) := by
  induction n with
  | zero => intro k _ a b h; exact h.elim
  | succ n ih =>
    intro k hk a b h
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    obtain ⟨an, as, asep⟩ := a
    obtain ⟨bn, bs, bsep⟩ := b
    show LocalName.beq.once (α := α) (LocalName.beq.deep (α := α) (k + 1)) _ _ = true ↔ _
    unfold LocalName.beq.once
    show (_ && NameSpace.beq.once (α := α) (LocalName.beq.deep (α := α) k) _ _) = true ↔ _
    unfold NameSpace.beq.once
    cases as with
    | none => cases bs <;> simp
    | some p =>
      cases bs with
      | none => simp
      | some q => simp [ih k (by omega) p q (h p rfl)]

/-- `==` on names is equality: the text, every separator and every enclosing name count. -/
theorem tx_names_beq_iff (n : ℕ) (hn : 2 * n ≤ Rs.loopFuel) (a b : LocalName) (h : Within n a) :
    LocalName.beq (α := α) a b = true ↔ a = b :=
  beq_deep (α := α) n (Rs.loopFuel + 1) (by omega) a b h

theorem tx_spaces_beq_iff (n : ℕ) (hn : 2 * n ≤ Rs.loopFuel) (a b : NameSpace) (h : ∀ p, a.name = some p → Within n p) :
    NameSpace.beq (α := α) a b = true ↔ a = b := by
  obtain ⟨as, asep⟩ := a
  obtain ⟨bs, bsep⟩ := b
  unfold NameSpace.beq NameSpace.beq.once
  cases as with
  | none => cases bs <;> simp
  | some p =>
    cases bs with
    | none => simp
    | some q => simp [beq_deep (α := α) n _ hn p q (h p rfl)]

/-- Two different names can have the same full name: the separator inside a name is not escaped. -/
theorem tx_full_name_not_injective : ∃ a b : LocalName, a ≠ b ∧
    LocalName.to_fully_qualified_name (α := α) a = LocalName.to_fully_qualified_name (α := α) b := by
  refine ⟨LocalName.new (α := α) "a/b" none,
    LocalName.new (α := α) "b" (some (NameSpace.new (α := α) (LocalName.new (α := α) "a" none) "/")), ?_, ?_⟩
  · simp [LocalName.new, NameSpace.new, NameSpace.global]
  · unfold LocalName.to_fully_qualified_name
    rw [once_step, once_global _ _ (by simp [LocalName.new, NameSpace.global, NameSpace.is_global])]
    show _ = LocalName.new (α := α) ((LocalName.to_fully_qualified_name.once (α := α) _ _).name ++ "/" ++ "b") none
    rw [once_global _ _ (by simp [LocalName.new, NameSpace.global, NameSpace.is_global])]
    rfl

end ProjModel.TxNames
