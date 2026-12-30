import ProjProofs.LemmasC
import ProjProofs.Core.M6CrsSteps
import ProjModel.Gen.crs.s01
import ProjModel.Gen.crs.s07
import ProjModel.Gen.crs.s06

/-! # `crs`: the texts it writes and cuts

Over any `Num`. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace ProjModel.N6CrsText

open Gen.crs LotC

variable {α : Type} [Num α]

/-- The word of a number: none for a zero. -/
def num (k : String) (v : α) : Array String := if ¬ Num.eq v 0.0 then #["+" ++ k ++ "=" ++ format_f64 (α := α) v] else #[]

theorem push_num_eq (p : Array String) (k : String) (v : α) : push_num p k v = p ++ num k v := by
  unfold push_num num
  simp only [id_run, id_pure]
  split <;> simp

/-- The words of a transformation after its direction. -/
def words (s : TimeShift α) : Array String :=
  (#["+proj=helmert"] ++ num "x" s.x ++ num "y" s.y ++ num "z" s.z ++ num "rx" s.rx ++
    num "ry" s.ry ++ num "rz" s.rz ++ num "s" s.scale ++
    (if s.rated = true then num "dx" s.dx ++ num "dy" s.dy ++ num "dz" s.dz ++ num "drx" s.drx ++
      num "dry" s.dry ++ num "drz" s.drz ++ num "ds" s.ds ++ #["+t_epoch=" ++ format_f64 (α := α) s.epoch] else #[])) ++
    (if (((((decide (¬ Num.eq s.rx 0.0) || decide (¬ Num.eq s.ry 0.0)) || decide (¬ Num.eq s.rz 0.0)) || decide (¬ Num.eq s.drx 0.0)) ||
      decide (¬ Num.eq s.dry 0.0)) || decide (¬ Num.eq s.drz 0.0)) = true ∧ ¬ s.convention.isEmpty = true then #["+convention=" ++ s.convention] else #[])

theorem step_words (s : TimeShift α) : s.step = Rs.join ((if ¬ s.forward = true then #["+inv"] else #[]) ++ words s) " " := by
  unfold TimeShift.step words
  simp only [id_run, id_pure]
  by_cases h1 : s.forward = true <;> by_cases h2 : s.rated = true <;>
    by_cases h3 : (((((decide (¬ Num.eq s.rx 0.0) || decide (¬ Num.eq s.ry 0.0)) || decide (¬ Num.eq s.rz 0.0)) || decide (¬ Num.eq s.drx 0.0)) ||
      decide (¬ Num.eq s.dry 0.0)) || decide (¬ Num.eq s.drz 0.0)) = true ∧ ¬ s.convention.isEmpty = true <;>
    simp only [h1, h2, not_true_eq_false, not_false_eq_true, if_true, if_false, Bool.false_eq_true]
  all_goals first
    | rw [if_pos h3]
    | rw [if_neg h3]
  all_goals first
    | rw [if_pos h3]
    | rw [if_neg h3]
    | skip
  all_goals
    simp only [push_num_eq, Array.push_eq_append, Array.append_assoc, Array.append_empty, Array.empty_append]

/-- The step written for a transformation: its words are the same both ways, with `+inv` in front for the way back; the
rates and their epoch are written only for one that has rates, and the convention only when something turns. -/
theorem n6_time_shift_step (s : TimeShift α) :
    ({ s with forward := true } : TimeShift α).step = Rs.join (words s) " " ∧
    ({ s with forward := false } : TimeShift α).step = "+inv " ++ ({ s with forward := true } : TimeShift α).step := by
  have h1 : ({ s with forward := true } : TimeShift α).step = Rs.join (words s) " " := by
    rw [step_words]; simp [words]
  refine ⟨h1, ?_⟩
  rw [h1, step_words]
  have h : (if ¬ ({ s with forward := false } : TimeShift α).forward = true then #["+inv"] else #[]) ++ words { s with forward := false } =
      #["+inv"] ++ words s := by simp [words]
  rw [h]
  have hw : ∃ a l, (words s).toList = a :: l := by
    simp only [words, Array.toList_append, List.append_assoc]
    generalize List.append _ _ = r
    exact ⟨"+proj=helmert", _, List.singleton_append⟩
  obtain ⟨a, l, hl⟩ := hw
  unfold Rs.join
  rw [Array.toList_append, hl]
  show " ".intercalate ("+inv" :: a :: l) = _
  rw [String.intercalate_cons_cons]
  simp

/-- Without a call of a dictionary (`init=file:code`) in it, a definition is not looked at; with one, it is changed or refused. -/
theorem n6_expand_dictionary_init (d : String) :
    expand_dictionary_init (α := α) d = .ok none ↔ ∀ w ∈ Rs.words d, dictionary_spec (α := α) w = none := by
  unfold expand_dictionary_init
  constructor
  · intro h
    dsimp only at h
    split at h
    · next c =>
      intro w hw
      by_contra k
      exact c (Array.any_eq_true'.2 ⟨w, hw, by cases e : dictionary_spec (α := α) w with
        | none => exact absurd e k
        | some x => rfl⟩)
    · exfalso
      obtain ⟨r, _, h⟩ := bind_eq_ok h
      cases h
  · intro h
    dsimp only
    rw [if_pos (by
      intro c
      obtain ⟨w, hw, k⟩ := Array.any_eq_true'.1 c
      rw [h w hw] at k; cases k)]
    rfl

/-- Cutting a list of words at each `step`: one group more than there are such words, and the groups one after the other
are the other words, in their order. -/
theorem n6_split_steps (w : Array String) :
    (split_steps (α := α) w).size = (w.filter fun x => decide (bare (α := α) x = "step")).size + 1 ∧
      (split_steps (α := α) w).toList.flatMap Array.toList = (w.filter fun x => decide (bare (α := α) x ≠ "step")).toList := by
  unfold split_steps
  simp only [id_run, id_pure, id_bind]
  generalize hr : (forIn w ((#[], #[]) : Array (Array String) × Array String) _ : Id (Array (Array String) × Array String)) = r
  have key : r.1.size = (w.toList.filter fun x => decide (bare (α := α) x = "step")).length ∧
      r.1.toList.flatMap Array.toList ++ r.2.toList = w.toList.filter fun x => decide (bare (α := α) x ≠ "step") := by
    rw [← hr]
    refine array_inv w _ _ (fun n (s : Array (Array String) × Array String) =>
        s.1.size = ((w.toList.take n).filter fun x => decide (bare (α := α) x = "step")).length ∧
          s.1.toList.flatMap Array.toList ++ s.2.toList = (w.toList.take n).filter fun x => decide (bare (α := α) x ≠ "step"))
      (fun (s : Array (Array String) × Array String) => s.1.size = (w.toList.filter fun x => decide (bare (α := α) x = "step")).length ∧
          s.1.toList.flatMap Array.toList ++ s.2.toList = w.toList.filter fun x => decide (bare (α := α) x ≠ "step")) ?_ ?_ ?_
    · simp
    · intro s hs
      have e : w.toList.take w.size = w.toList := List.take_of_length_le (by simp)
      rw [e] at hs; exact hs
    · rintro i hi s ⟨h1, h2⟩
      have e : w.toList.take (i + 1) = w.toList.take i ++ [w[i]] := by
        rw [List.take_succ_eq_append_getElem (by simpa using hi)]; simp
      right
      by_cases c : bare (α := α) w[i] = "step"
      · rw [if_pos c]
        refine ⟨_, rfl, ?_, ?_⟩
        · rw [e, List.filter_append]; simp [c, h1]
        · rw [e, List.filter_append, ← h2]; simp [c]
      · rw [if_neg c]
        refine ⟨_, rfl, ?_, ?_⟩
        · rw [e, List.filter_append]; simp [c, h1]
        · rw [e, List.filter_append, ← h2]; simp [c]
  clear hr
  refine ⟨?_, ?_⟩
  · rw [Array.size_push, key.1]; simp [← Array.length_toList]
  · rw [Array.toList_push, List.flatMap_append, Array.toList_filter, ← key.2]; simp

/-- The pipeline of a derived projected CRS: its base is written, without `+no_defs` and `+type=crs`, then its own
conversion; the unit is the one of its first axis. -/
theorem n6_derived_projected_pipeline (d : Gen.iso19111.model.DerivedProjectedCRS α) (s : String) (u : α)
    (h : derived_projected_pipeline d = .ok (s, u)) :
    ∃ base own ax head, Gen.iso19111.model.Crs.export_to_proj_string (α := α) (.Projected d.base_crs) = .ok base ∧
      d.deriving_conversion.export_to_proj_string = .ok own ∧ Rs.getO d.coordinate_system'.axes 0 = some ax ∧
      u = ax.unit'.conversion_to_si ∧ s = "+proj=pipeline " ++ head ++ " +step " ++
        Rs.join ((Rs.words base).filter fun t => !(match t with | "+no_defs" | "+type=crs" => true | _ => false)) " " ++ " +step " ++ own := by
  have ex : ∀ {ε ε' β : Type} {f : ε → ε'} {x : Except ε β} {a : β}, Except.mapError f x = .ok a → x = .ok a := by
    intro ε ε' β f x a h
    cases x with
    | ok b => cases h; rfl
    | error e => cases h
  unfold derived_projected_pipeline at h
  obtain ⟨base, h1, h⟩ := bind_eq_ok h
  obtain ⟨own, h2, h⟩ := bind_eq_ok h
  obtain ⟨ax, h3, h⟩ := bind_eq_ok h
  cases h
  refine ⟨base, own, ax, _, ex h1, ex h2, ?_, rfl, rfl⟩
  revert h3
  cases Rs.getO d.coordinate_system'.axes 0 with
  | none => intro e; cases e
  | some a => intro e; cases e; rfl

/-- The unit of an angle asked in a unit read of the database is the factor of its row. -/
theorem n6_conv_of (c : Gen.outside.Connection α) (a k : Option String) (v : Option α) (h : conv_of c a k = .ok v) :
    (v = none ∧ (a = none ∨ k = none)) ∨ ∃ a' k' t n, a = some a' ∧ k = some k' ∧ unit_of c a' k' = .ok (t, v, n) := by
  unfold conv_of at h
  cases a with
  | none => left; cases h; exact ⟨rfl, .inl rfl⟩
  | some a =>
    cases k with
    | none => left; cases h; exact ⟨rfl, .inr rfl⟩
    | some k =>
      right
      obtain ⟨⟨t, v', n⟩, h1, h⟩ := bind_eq_ok h
      cases h
      exact ⟨a, k, t, n, rfl, rfl, h1⟩

end ProjModel.N6CrsText
