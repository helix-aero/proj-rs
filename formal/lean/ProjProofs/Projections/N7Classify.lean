import ProjProofs.LemmasC
import ProjModel.Gen.projections.gridshift.s10

/-! # `gridshift`: what the grids of a list are -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace ProjModel.Gen.projections.gridshift

open LotC

theorem n7_pre {β σ ε : Type} (l : List β) (f : β → σ → Except ε (ForInStep σ)) (P : List β → σ → Prop)
    (hf : ∀ a ∈ l, ∀ pre s t, P pre s → f a s = .ok t → ∃ s', t = .yield s' ∧ P (pre ++ [a]) s') :
    ∀ pre s r, P pre s → forIn l s f = .ok r → P (pre ++ l) r := by
  induction l with
  | nil => intro pre s r h e; cases e; simpa using h
  | cons a l ih =>
    intro pre s r h e
    rw [List.forIn_cons] at e
    obtain ⟨t, e1, e2⟩ := bind_eq_ok e
    obtain ⟨s', rfl, h'⟩ := hf a (by simp) pre s t h e1
    have := ih (fun b hb => hf b (by simp [hb])) (pre ++ [a]) s' r h' e2
    simpa using this

/-- One of the sets that are not `null` has a root of this type. -/
def n7_has (l : List (GridSet ℝ)) (kind : String) : Prop := ∃ set ∈ l, set.null = false ∧ ∃ r ∈ set.roots, GridSet.kind_of (α := ℝ) set r = kind

/-- What the loops of `classify` know when the types seen are those of `K`. -/
structure N7Seen (K : String → Prop) (s : Bool × Bool × Bool × Bool × Bool × String × String × ℤ × Bool) : Prop where
  h : s.1 = true ↔ K "HORIZONTAL_OFFSET"
  g : s.2.1 = true ↔ K "GEOGRAPHIC_3D_OFFSET"
  e : s.2.2.1 = true ↔ K "ELLIPSOIDAL_HEIGHT_OFFSET"
  v : s.2.2.2.1 = true ↔ K "VERTICAL_OFFSET_VERTICAL_TO_VERTICAL"
  w : s.2.2.2.2.1 = true ↔ K "VERTICAL_OFFSET_GEOGRAPHIC_TO_VERTICAL"
  known : ∀ k, K k → k = "HORIZONTAL_OFFSET" ∨ k = "GEOGRAPHIC_3D_OFFSET" ∨ k = "ELLIPSOIDAL_HEIGHT_OFFSET" ∨
    k = "VERTICAL_OFFSET_VERTICAL_TO_VERTICAL" ∨ k = "VERTICAL_OFFSET_GEOGRAPHIC_TO_VERTICAL"

theorem N7Seen.congr {K K' : String → Prop} {s} (h : N7Seen K s) (e : ∀ k, K k ↔ K' k) : N7Seen K' s := by
  have : K = K' := funext fun k => propext (e k)
  rwa [← this]

/-- `classify` accepts a list of grids only when each root of each grid that is not `null` has one of the five types that PROJ knows, and
at most one of the three types of height. The model has a 3D or a horizontal part exactly when a root has that type; the main type and
the added type are types of roots that are there, and the main type is empty only when there is no root at all. -/
theorem n7_classify (sets : Array (GridSet ℝ)) (m : Model ℝ) (h : classify sets = .ok m) :
    (∀ k, n7_has sets.toList k → k = "HORIZONTAL_OFFSET" ∨ k = "GEOGRAPHIC_3D_OFFSET" ∨ k = "ELLIPSOIDAL_HEIGHT_OFFSET" ∨
      k = "VERTICAL_OFFSET_VERTICAL_TO_VERTICAL" ∨ k = "VERTICAL_OFFSET_GEOGRAPHIC_TO_VERTICAL") ∧
    (m.mix.geog3d = true ↔ n7_has sets.toList "GEOGRAPHIC_3D_OFFSET") ∧
    (m.mix.horizontal = true ↔ n7_has sets.toList "HORIZONTAL_OFFSET") ∧
    ¬ (n7_has sets.toList "ELLIPSOIDAL_HEIGHT_OFFSET" ∧ n7_has sets.toList "VERTICAL_OFFSET_VERTICAL_TO_VERTICAL") ∧
    ¬ (n7_has sets.toList "ELLIPSOIDAL_HEIGHT_OFFSET" ∧ n7_has sets.toList "VERTICAL_OFFSET_GEOGRAPHIC_TO_VERTICAL") ∧
    ¬ (n7_has sets.toList "VERTICAL_OFFSET_VERTICAL_TO_VERTICAL" ∧ n7_has sets.toList "VERTICAL_OFFSET_GEOGRAPHIC_TO_VERTICAL") ∧
    ((m.main = "" ∧ ∀ k, ¬ n7_has sets.toList k) ∨ n7_has sets.toList m.main) ∧
    (m.aux = "" ∨ (n7_has sets.toList m.aux ∧ n7_has sets.toList "HORIZONTAL_OFFSET" ∧ m.aux ≠ "HORIZONTAL_OFFSET" ∧ m.aux ≠ "GEOGRAPHIC_3D_OFFSET")) := by
  unfold classify at h
  obtain ⟨r, h1, h2⟩ := bind_eq_ok h
  clear h
  rw [← Array.forIn_toList] at h1
  have key := n7_pre sets.toList _ (fun pre s => N7Seen (n7_has pre) s) ?_ [] _ _
    ⟨by simp [n7_has], by simp [n7_has], by simp [n7_has], by simp [n7_has], by simp [n7_has], by simp [n7_has]⟩ h1
  · clear h1
    rw [List.nil_append] at key
    obtain ⟨hh, h3, he, hv, hg, ox, oy, c, pr⟩ := r
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := key
    simp only at k1 k2 k3 k4 k5
    simp only [except_throw] at h2
    refine ⟨k6, ?_⟩
    have none' : hh = false → h3 = false → he = false → hv = false → hg = false → ∀ k, ¬ n7_has sets.toList k := by
      intro a1 a2 a3 a4 a5 k hk
      rcases k6 k hk with rfl | rfl | rfl | rfl | rfl
      · have := k1.mpr hk; rw [a1] at this; cases this
      · have := k2.mpr hk; rw [a2] at this; cases this
      · have := k3.mpr hk; rw [a3] at this; cases this
      · have := k4.mpr hk; rw [a4] at this; cases this
      · have := k5.mpr hk; rw [a5] at this; cases this
    split at h2
    · cases h2
    rw [← k1, ← k2, ← k3, ← k4, ← k5]
    by_cases nv : ((if he = true then (1 : ℤ) else 0) + (if hv = true then (1 : ℤ) else 0)) + (if hg = true then (1 : ℤ) else 0) > 1
    · rw [if_pos nv] at h2; cases h2
    rw [if_neg nv] at h2
    obtain ⟨o1, -, h2⟩ := bind_eq_ok h2
    obtain ⟨o2, -, h2⟩ := bind_eq_ok h2
    cases h2
    refine ⟨Iff.rfl, Iff.rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨rfl, rfl⟩; revert nv; cases hg <;> simp
    · rintro ⟨rfl, rfl⟩; revert nv; cases hv <;> simp
    · rintro ⟨rfl, rfl⟩; revert nv; cases he <;> simp
    · clear nv
      cases h3 with
      | true => right; exact k2.mp rfl
      | false =>
        cases hh with
        | true => right; exact k1.mp rfl
        | false =>
          cases he with
          | true => right; exact k3.mp rfl
          | false =>
            cases hg with
            | true => right; exact k5.mp rfl
            | false =>
              cases hv with
              | true => right; exact k4.mp rfl
              | false => left; exact ⟨rfl, none' rfl rfl rfl rfl rfl⟩
    · clear nv
      cases hh with
      | false => left; rfl
      | true =>
        cases he with
        | true => right; exact ⟨k3.mp rfl, rfl, (by decide : ("ELLIPSOIDAL_HEIGHT_OFFSET" : String) ≠ "HORIZONTAL_OFFSET"), (by decide : ("ELLIPSOIDAL_HEIGHT_OFFSET" : String) ≠ "GEOGRAPHIC_3D_OFFSET")⟩
        | false =>
          cases hg with
          | true => right; exact ⟨k5.mp rfl, rfl, (by decide : ("VERTICAL_OFFSET_GEOGRAPHIC_TO_VERTICAL" : String) ≠ "HORIZONTAL_OFFSET"), (by decide : ("VERTICAL_OFFSET_GEOGRAPHIC_TO_VERTICAL" : String) ≠ "GEOGRAPHIC_3D_OFFSET")⟩
          | false =>
            cases hv with
            | true => right; exact ⟨k4.mp rfl, rfl, (by decide : ("VERTICAL_OFFSET_VERTICAL_TO_VERTICAL" : String) ≠ "HORIZONTAL_OFFSET"), (by decide : ("VERTICAL_OFFSET_VERTICAL_TO_VERTICAL" : String) ≠ "GEOGRAPHIC_3D_OFFSET")⟩
            | false => left; rfl
  · intro set hset pre s t hs ht
    simp only at ht
    split at ht
    · rename_i nul
      cases ht
      refine ⟨_, rfl, hs.congr fun k => ?_⟩
      simp [n7_has, nul]
    · rename_i nul
      have nul : set.null = false := by simpa using nul
      obtain ⟨q, i1, i2⟩ := bind_eq_ok ht
      cases i2
      refine ⟨_, rfl, ?_⟩
      rw [← Array.forIn_toList] at i1
      have key := n7_pre set.roots.toList _ (fun rp s => N7Seen (fun k => n7_has pre k ∨ ∃ r ∈ rp, GridSet.kind_of (α := ℝ) set r = k) s) ?_ [] _ _
        (hs.congr fun k => by simp) i1
      · exact key.congr fun k => by simp [n7_has, nul, or_and_right, exists_or]
      · clear i1 ht hs
        intro root _ rp s t hs ht
        generalize hk : GridSet.kind_of (α := ℝ) set root = kind at ht
        have K : ∀ k, (n7_has pre k ∨ ∃ r ∈ rp ++ [root], GridSet.kind_of (α := ℝ) set r = k) ↔ ((n7_has pre k ∨ ∃ r ∈ rp, GridSet.kind_of (α := ℝ) set r = k) ∨ k = kind) := by
          intro k
          simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, hk, or_assoc, eq_comm (a := kind)]
        obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hs
        simp only [except_throw] at ht
        split at ht
        case h_6 => cases ht
        case h_7 => cases ht
        all_goals
          repeat' split at ht
          all_goals
            cases ht
            exact ⟨_, rfl, N7Seen.congr ⟨by simp [k1], by simp [k2], by simp [k3], by simp [k4], by simp [k5], by
              rintro k (hk | rfl)
              · exact k6 k hk
              · simp⟩ fun k => (K k).symm⟩

end ProjModel.Gen.projections.gridshift
