import ProjProofs.LemmasC
import ProjModel.Gen.projections.models.tinshift.s00

/-! # `tinshift`: what a JSON triangulation that is read looks like -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace ProjModel.Gen.projections.models.tinshift

open LotC

theorem n7_loop_o {β σ : Type} (l : List β) (f : β → σ → Option (ForInStep σ)) (P : ℕ → σ → Prop) (Q : σ → Prop)
    (hf : ∀ a ∈ l, ∀ n s t, P n s → f a s = some t → (match t with | .yield s' => P (n + 1) s' | .done s' => Q s')) :
    ∀ n s r, P n s → forIn l s f = some r → P (n + l.length) r ∨ Q r := by
  induction l with
  | nil => intro n s r h e; cases e; exact Or.inl h
  | cons a l ih =>
    intro n s r h e
    rw [List.forIn_cons] at e
    obtain ⟨t, e1, e2⟩ := Option.bind_eq_some_iff.mp e
    have h1 := hf a (by simp) n s t h e1
    cases t with
    | done s' => cases e2; exact Or.inr h1
    | yield s' =>
      have := ih (fun b hb => hf b (by simp [hb])) (n + 1) s' r h1 e2
      rwa [show n + 1 + l.length = n + (a :: l).length by simp; omega] at this

theorem n7_ob' {β γ : Type} {x : Option β} {k : β → Option γ} {r : γ} (hx : (x >>= k) = some r) : ∃ a, x = some a ∧ k a = some r := by
  cases x with
  | none => cases hx
  | some a => exact ⟨a, rfl, hx⟩

theorem n7_peel' {γ : Type} {c : Prop} [Decidable c] {x y : Option γ} {r : γ} (h : (if c then x else y) = some r) (hx : x = none) : ¬ c ∧ y = some r := by
  split_ifs at h with k
  · rw [hx] at h; cases h
  · exact ⟨k, h⟩

theorem n7_yes {γ : Type} {c : Prop} [Decidable c] {x y : Option γ} {r : γ} (h : (if c then x else y) = some r) (hc : c) : x = some r := by rwa [if_pos hc] at h
theorem n7_no {γ : Type} {c : Prop} [Decidable c] {x y : Option γ} {r : γ} (h : (if c then x else y) = some r) (hc : ¬ c) : y = some r := by rwa [if_neg hc] at h

set_option hygiene false in
local macro "n7_end" k:term : tactic => `(tactic| (
  obtain ⟨raw, -, h1⟩ := n7_ob' h2
  clear h2
  obtain ⟨⟨o2, verts⟩, l2, h2⟩ := n7_ob' h1
  clear h1
  rw [← Array.forIn_toList] at l2
  have n2 := n7_loop_o raw.toList _ (fun n (s : Option (Tin ℝ) × Array ℝ) => s.1 = none ∧ (s.2.size : ℤ) = n * $k) (fun _ => False) (by
    rintro a - n s t ⟨hs, hz⟩ e
    obtain ⟨row, -, e⟩ := n7_ob' e
    obtain ⟨-, e⟩ := n7_peel' e rfl
    iterate 4 obtain ⟨_, -, e⟩ := n7_ob' e
    first
      | (replace e := n7_yes e rfl
         iterate 6 obtain ⟨_, -, e⟩ := n7_ob' e)
      | replace e := n7_no e Bool.false_ne_true
    first
      | (replace e := n7_yes e rfl
         cases oz with
         | some v =>
           iterate 2 obtain ⟨_, -, e⟩ := n7_ob' e
           cases e
           exact ⟨rfl, by simp only [Array.size_push]; push_cast; rw [hz]; ring⟩
         | none =>
           iterate 6 obtain ⟨_, -, e⟩ := n7_ob' e
           cases e
           exact ⟨rfl, by simp only [Array.size_push]; push_cast; rw [hz]; ring⟩)
      | (replace e := n7_no e Bool.false_ne_true
         cases e
         exact ⟨rfl, by simp only [Array.size_push]; push_cast; rw [hz]; ring⟩)) 0 _ _ ⟨rfl, by simp⟩ l2
  rcases n2 with ⟨n2, n3⟩ | n2
  swap
  · exact n2.elim
  simp only at n2 n3
  subst n2
  clear l2
  obtain ⟨tris, -, h1⟩ := n7_ob' h2
  clear h2
  obtain ⟨⟨o3, triangles⟩, l3, h2⟩ := n7_ob' h1
  clear h1
  rw [← Array.forIn_toList] at l3
  have n4 := n7_loop_o tris.toList _ (fun _ (s : Option (Tin ℝ) × Array (Array ℤ)) => s.1 = none ∧
      ∀ t ∈ s.2, ∃ a b c : ℤ, t = #[a, b, c] ∧ a < raw.size ∧ b < raw.size ∧ c < raw.size) (fun _ => False) (by
    rintro x - n s t ⟨hs, hz⟩ e
    obtain ⟨row, -, e⟩ := n7_ob' e
    obtain ⟨-, e⟩ := n7_peel' e rfl
    obtain ⟨_, -, e⟩ := n7_ob' e
    obtain ⟨a, -, e⟩ := n7_ob' e
    obtain ⟨_, -, e⟩ := n7_ob' e
    obtain ⟨b, -, e⟩ := n7_ob' e
    obtain ⟨_, -, e⟩ := n7_ob' e
    obtain ⟨c, -, e⟩ := n7_ob' e
    obtain ⟨big, e⟩ := n7_peel' e rfl
    cases e
    simp only [Int.ofNat_eq_natCast, not_or, ge_iff_le, not_le] at big
    refine ⟨rfl, fun t ht => ?_⟩
    rcases Array.mem_push.mp ht with ht | rfl
    · exact hz t ht
    · exact ⟨a, b, c, rfl, big.1.1, big.1.2, big.2⟩) 0 _ _ ⟨rfl, by simp⟩ l3
  rcases n4 with ⟨n4, n5⟩ | n4
  swap
  · exact n4.elim
  simp only at n4 n5
  subst n4
  clear l3
  have e := Option.some.inj h2
  subst e
  refine ⟨by simp, raw.size, ?_, n5⟩
  simp only [Array.length_toList, zero_add] at n3
  refine n3.trans ?_
  norm_num))

/-- A triangulation that is read: two numbers a vertex, two more when it moves the point, one more when it moves the height, every vertex
complete; and every triangle names three vertices that are in the file, so the search never reads outside the table. -/
theorem n7_parse_json (text : String) (tin : Tin ℝ) (h : parse_json text = some tin) :
    tin.columns = 2 + (if tin.horizontal then 2 else 0) + (if tin.vertical then 1 else 0) ∧
      ∃ n : ℕ, (tin.vertices.size : ℤ) = n * tin.columns ∧
        ∀ t ∈ tin.triangles, ∃ a b c : ℤ, t = #[a, b, c] ∧ a < n ∧ b < n ∧ c < n := by
  unfold parse_json at h
  obtain ⟨j, -, h1⟩ := n7_ob' h
  clear h
  obtain ⟨root, -, h2⟩ := n7_ob' h1
  clear h1
  obtain ⟨ft, -, h1⟩ := n7_ob' h2
  clear h2
  obtain ⟨-, h2⟩ := n7_peel' h1 rfl
  clear h1
  obtain ⟨version, -, h1⟩ := n7_ob' h2
  clear h2
  obtain ⟨-, h2⟩ := n7_peel' h1 rfl
  clear h1
  rcases ite_eq_iff.mp h2 with ⟨-, h1⟩ | ⟨-, h1⟩
  on_goal 1 =>
    clear h2
    obtain ⟨-, h2⟩ := n7_peel' h1 rfl
    clear h1
    obtain ⟨word, -, h1⟩ := n7_ob' h2
    clear h2
    split at h1
  on_goal 4 => cases h1
  all_goals
    try clear h2
    obtain ⟨comps, -, h2⟩ := n7_ob' h1
    clear h1
    obtain ⟨⟨o1, hor, ver⟩, l1, h1⟩ := n7_ob' h2
    clear h2
    rw [← Array.forIn_toList] at l1
    have n1 := n7_loop_o comps.toList _ (fun _ (s : Option (Tin ℝ) × Bool × Bool) => s.1 = none) (fun _ => False) (by
      rintro a - n s t hs e
      obtain ⟨w, -, e⟩ := n7_ob' e
      split at e <;> cases e <;> rfl) 0 _ _ rfl l1
    rcases n1 with n1 | n1
    swap
    · exact n1.elim
    simp only at n1
    subst n1
    clear l1
    obtain ⟨columns, -, h2⟩ := n7_ob' h1
    clear h1
    obtain ⟨⟨sx, sy, sz, tx, ty, tz, oz⟩, -, h1⟩ := n7_ob' h2
    clear h2
    obtain ⟨sx, -, h2⟩ := n7_ob' h1
    clear h1
    obtain ⟨sy, -, h1⟩ := n7_ob' h2
    clear h2
    obtain ⟨-, h2⟩ := n7_peel' h1 rfl
    clear h1
    obtain ⟨-, h1⟩ := n7_peel' h2 rfl
    clear h2
    obtain ⟨tri_cols, -, h2⟩ := n7_ob' h1
    clear h1
    obtain ⟨⟨i1, i2, i3⟩, -, h1⟩ := n7_ob' h2
    clear h2
    obtain ⟨i1, -, h2⟩ := n7_ob' h1
    clear h1
    obtain ⟨i2, -, h1⟩ := n7_ob' h2
    clear h2
    obtain ⟨i3, -, h2⟩ := n7_ob' h1
    clear h1
    cases hor with
    | false => cases ver with
      | false => (have h1 := n7_no h2 Bool.false_ne_true); clear h2; (have h2 := n7_no h1 Bool.false_ne_true); clear h1; n7_end 2
      | true => (have h1 := n7_no h2 Bool.false_ne_true); clear h2; (have h2 := n7_yes h1 rfl); clear h1; n7_end 3
    | true => cases ver with
      | false => (have h1 := n7_yes h2 rfl); clear h2; (have h2 := n7_no h1 Bool.false_ne_true); clear h1; n7_end 4
      | true => (have h1 := n7_yes h2 rfl); clear h2; (have h2 := n7_yes h1 rfl); clear h1; n7_end 5

end ProjModel.Gen.projections.models.tinshift
