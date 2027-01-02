import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.bound.s04
import ProjModel.Gen.iso19111.bound.s05

/-! # `iso19111::bound`: the one transformation a `+towgs84` may stand for -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.bound

open LotC

variable {α : Type} [Num α]

/-- A candidate that can be written as `+towgs84`: a Helmert with readable parameters that is not a ballpark. -/
def usable (crs : Gen.iso19111.model.Crs α) (op : Gen.iso19111.model.CoordinateOperation α) : Option (Gen.iso19111.model.Transformation α) :=
  (helmert_for_towgs84 crs op).filter fun t =>
    !Rs.startsWith t.name (Rs.pStr "Ballpark geo") && t.towgs84_lenient.isSome

/-- The loop of `single_towgs84_candidate`: the first usable transformation and how many there are. -/
def Tally (l : List (Gen.iso19111.model.Transformation α)) (s : ℤ × Option (Gen.iso19111.model.Transformation α)) : Prop :=
  s.2 = l.head? ∧ s.1 = l.length

/-- A transformation is given for `+towgs84` exactly when the list holds one usable candidate, and it is that one:
with two or more, none is chosen in silence. -/
theorem single_towgs84_spec (crs : Gen.iso19111.model.Crs α) (ops : Array (Gen.iso19111.model.CoordinateOperation α)) :
    single_towgs84_candidate crs ops = match ops.toList.filterMap (usable crs) with
      | [t] => some t
      | _ => none := by
  unfold single_towgs84_candidate
  simp only [id_bind]
  generalize hr : Id.run (forIn ops _ _) = r
  have key' : Tally (ops.toList.filterMap (usable crs)) (r.1, r.2) := by
    rw [← hr, ← Array.forIn_toList]
    generalize ops.toList = l
    suffices H : ∀ (l : List (Gen.iso19111.model.CoordinateOperation α))
        (f : Gen.iso19111.model.CoordinateOperation α → ℤ × Option (Gen.iso19111.model.Transformation α) →
          Id (ForInStep (ℤ × Option (Gen.iso19111.model.Transformation α)))),
        (∀ op s, f op s = ForInStep.yield (match usable crs op with
          | none => s
          | some t => if s.2.isNone = true then (0 + 1, some t) else (s.1 + 1, s.2))) →
        ∀ (seen : List (Gen.iso19111.model.Transformation α)) s, Tally seen s →
          Tally (seen ++ l.filterMap (usable crs)) (Id.run (forIn l s f)) by
      refine H l _ (fun op s => ?_) [] _ ⟨rfl, rfl⟩
      unfold usable
      cases h : helmert_for_towgs84 crs op with
      | none => rfl
      | some t =>
        by_cases a : Rs.startsWith t.name (Rs.pStr "Ballpark geo") = true
        · simp [a, Option.filter] <;> rfl
        by_cases b : t.towgs84_lenient.isNone = true
        · have b' : t.towgs84_lenient.isSome = false := by
            cases e : t.towgs84_lenient <;> simp [e] at b ⊢
          simp [a, b, b', Option.filter] <;> rfl
        · have b' : t.towgs84_lenient.isSome = true := by
            cases e : t.towgs84_lenient <;> simp [e] at b ⊢
          have a' : Rs.startsWith t.name (Rs.pStr "Ballpark geo") = false := by simpa using a
          simp [a', b, b', Option.filter]
          cases s.2 <;> rfl
    intro l f hf
    induction l with
    | nil => intro seen s h; simpa using h
    | cons a l ih =>
      intro seen s h
      rw [List.forIn_cons, hf, List.filterMap_cons]
      cases e : usable crs a with
      | none => exact ih seen s h
      | some t =>
        have h' : Tally (seen ++ [t]) (if s.2.isNone = true then (0 + 1, some t) else (s.1 + 1, s.2)) := by
          obtain ⟨h1, h2⟩ := h
          cases seen with
          | nil => simp [h1, Tally]
          | cons x xs => simp [h1, h2, Tally]
        have := ih (seen ++ [t]) _ h'
        rw [List.append_assoc] at this
        exact this
  obtain ⟨c, n⟩ := r
  obtain ⟨h1, h2⟩ := key'
  dsimp only at h1 h2 ⊢
  subst h1 h2
  rcases ops.toList.filterMap (usable crs) with _ | ⟨x, _ | ⟨y, l⟩⟩
  · rfl
  · rfl
  · have : ¬ ((x :: y :: l).length : ℤ) = 1 := by simp; omega
    simp only [List.head?_cons]
    rw [if_neg (by exact_mod_cast this)]
    rfl

/-- The seven places of `+towgs84` take the EPSG parameters 8605 to 8611, in order, and no other. -/
theorem towgs84_slot_iff (p : Gen.iso19111.model.Parameter α) (k : ℤ) :
    towgs84_slot p = some k ↔ p.epsg_code = 8605 + k ∧ 0 ≤ k ∧ k < 7 := by
  unfold towgs84_slot
  split <;> constructor <;> intro h
  all_goals first
    | (cases h; omega)
    | (obtain ⟨h1, h2, h3⟩ := h; congr 1; omega)
    | (cases h; done)
    | (exfalso
       obtain ⟨h1, h2, h3⟩ := h
       have : p.epsg_code = 8605 ∨ p.epsg_code = 8606 ∨ p.epsg_code = 8607 ∨ p.epsg_code = 8608 ∨ p.epsg_code = 8609 ∨
         p.epsg_code = 8610 ∨ p.epsg_code = 8611 := by omega
       rcases this with e | e | e | e | e | e | e <;> first
         | exact (‹p.epsg_code = 8605 → False› e).elim
         | exact (‹p.epsg_code = 8606 → False› e).elim
         | exact (‹p.epsg_code = 8607 → False› e).elim
         | exact (‹p.epsg_code = 8608 → False› e).elim
         | exact (‹p.epsg_code = 8609 → False› e).elim
         | exact (‹p.epsg_code = 8610 → False› e).elim
         | exact (‹p.epsg_code = 8611 → False› e).elim)

end ProjModel.Gen.iso19111.bound
