import ProjProofs.LemmasC
import ProjModel.Gen.projections.models.inflate

/-! # `inflate`: what a block of codes writes -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel.Gen.projections.models.inflate

open LotC

theorem n7_loop {β σ : Type} (l : List β) (f : β → σ → Id (ForInStep σ)) (P Q : σ → Prop)
    (hf : ∀ a s t, P s → f a s = t → (match t with | .yield s' => P s' | .done s' => Q s')) :
    ∀ s, P s → P (forIn (m := Id) l s f) ∨ Q (forIn (m := Id) l s f) := by
  induction l with
  | nil => intro s h; exact Or.inl h
  | cons a l ih =>
    intro s h
    have h1 := hf a s _ h rfl
    rw [List.forIn_cons]
    cases e : f a s with
    | done s' => rw [e] at h1; exact Or.inr h1
    | yield s' => rw [e] at h1; exact ih s' h1

/-- `o` is `out`, or `out` and more, within the limit. -/
def N7Grown (out o : Array ℤ) : Prop := o = out ∨ ((∃ t, o = out ++ t) ∧ (o.size : ℤ) ≤ 33554432)

theorem N7Grown.push {out o : Array ℤ} (h : ∃ t, o = out ++ t) (b : ℤ) : ∃ t, o.push b = out ++ t := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t.push b, by simp⟩

theorem n7_copy (out o : Array ℤ) (q : Bits) (d n : ℤ) (h : ∃ t, o = out ++ t)
    (f : ℤ → Option (Option Unit × Bits × Array ℤ) × Array ℤ → Id (ForInStep (Option (Option Unit × Bits × Array ℤ) × Array ℤ)))
    (hf : f = fun x s => match Rs.getO s.2 (Int.ofNat s.2.size - d) with
      | some b => if Int.ofNat (s.2.push b).size > MAX_OUT (α := ℝ) then pure (ForInStep.done (some (none, q, s.2.push b), s.2.push b))
        else pure (ForInStep.yield (none, s.2.push b))
      | _ => pure (ForInStep.done (some (none, q, s.2), s.2))) :
    let r := Id.run (forIn (Rs.rangeI 0 n) (none, o) f)
    (∀ x, r.1 = some x → x.1 = none) ∧ (r.1 = none → ∃ t, r.2 = out ++ t) := by
  intro r
  have key := n7_loop (Rs.rangeI 0 n).toList f (fun s => s.1 = none ∧ ∃ t, s.2 = out ++ t) (fun s => ∃ x, s.1 = some x ∧ x.1 = none) ?_ (none, o) ⟨rfl, h⟩
  · have e : r = forIn (m := Id) (Rs.rangeI 0 n).toList (none, o) f := by rw [Array.forIn_toList]; rfl
    rw [← e] at key
    rcases key with ⟨k1, k2⟩ | ⟨x, k1, k2⟩
    · exact ⟨fun x hx => (by rw [k1] at hx; cases hx), fun _ => k2⟩
    · exact ⟨fun y hy => (by rw [k1] at hy; cases hy; exact k2), fun hn => (by rw [k1] at hn; cases hn)⟩
  · rintro a s t ⟨h1, h2⟩ e
    subst hf
    simp only at e
    split at e
    · split_ifs at e
      · subst e; exact ⟨_, rfl, rfl⟩
      · subst e; exact ⟨rfl, N7Grown.push h2 _⟩
    · subst e; exact ⟨_, rfl, rfl⟩

/-- A block of codes that ends well only adds bytes after those that were there, and past the first byte added the whole is never longer
than 32 MiB: a stream cannot fill the memory. -/
theorem n7_inflate_codes (bits : Bits) (lit dist : Huff) (out : Array ℤ) (h : (inflate_codes (α := ℝ) bits lit dist out).1 = some ()) :
    N7Grown out (inflate_codes (α := ℝ) bits lit dist out).2.2 := by
  revert h
  unfold inflate_codes
  simp only [id_bind]
  generalize hr : Id.run (forIn [0:Rs.loopFuel] _ _) = r
  have key : (r.1 = none ∧ N7Grown out r.2.2) ∨ (∃ x, r.1 = some x ∧ (x.1 = some () → N7Grown out x.2.2)) := by
    rw [← hr, id_run, Std.Legacy.Range.forIn_eq_forIn_range']
    refine n7_loop _ _ (fun (s : Option (Option Unit × Bits × Array ℤ) × Bits × Array ℤ) => s.1 = none ∧ N7Grown out s.2.2) (fun s => ∃ x, s.1 = some x ∧ (x.1 = some () → N7Grown out x.2.2)) ?_ (none, bits, out) ⟨rfl, Or.inl rfl⟩
    clear hr
    rintro a ⟨o, q, w⟩ t ⟨h1, h2⟩ e
    simp only at h1 h2 e
    have w' : ∃ t, w = out ++ t := by
      rcases h2 with rfl | ⟨h, -⟩
      · exact ⟨#[], by simp⟩
      · exact h
    have lim : ∀ (v : Array ℤ), ¬ Int.ofNat v.size > MAX_OUT (α := ℝ) → (∃ t, v = out ++ t) → N7Grown out v := by
      intro v h h'
      refine Or.inr ⟨h', ?_⟩
      have : MAX_OUT (α := ℝ) = 33554432 := by unfold MAX_OUT; norm_num
      rw [this] at h; simpa using h
    split at e
    swap
    · subst e; exact ⟨_, rfl, fun k => by cases k⟩
    rename_i sym _
    by_cases c1 : sym < 256
    · rw [if_pos c1] at e
      split at e
      · split_ifs at e with c
        · subst e; exact ⟨_, rfl, fun k => by cases k⟩
        · subst e; exact ⟨rfl, lim _ c (N7Grown.push w' _)⟩
      · subst e; exact ⟨_, rfl, fun k => by cases k⟩
    rw [if_neg c1] at e
    by_cases c2 : sym = 256
    · rw [if_pos c2] at e; subst e; exact ⟨_, rfl, fun _ => h2⟩
    rw [if_neg c2] at e
    iterate 9
      split at e
      swap
      · subst e; exact ⟨_, rfl, fun k => by cases k⟩
    rcases ite_eq_iff.mp e with ⟨-, e⟩ | ⟨-, e⟩
    · subst e; exact ⟨_, rfl, fun k => by cases k⟩
    split at e
    · rename_i x hx
      subst e
      refine ⟨x, rfl, fun k => ?_⟩
      rw [(n7_copy out w _ _ _ w' _ rfl).1 x hx] at k
      cases k
    · rename_i hx
      have g := (n7_copy out w _ _ _ w' _ rfl).2 hx
      rcases ite_eq_iff.mp e with ⟨-, e⟩ | ⟨c, e⟩
      · subst e; exact ⟨_, rfl, fun k => by cases k⟩
      · subst e; exact ⟨rfl, lim _ c g⟩
  rcases key with ⟨k, -⟩ | ⟨x, k, k'⟩
  · simp only [k, id_run, id_pure]; intro h; cases h
  · simp only [k, id_run, id_pure]; exact k'

end ProjModel.Gen.projections.models.inflate
