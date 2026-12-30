import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.model.s05

/-! # The inverse of a transformation, of a conversion and of a concatenation -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.model

open LotC

/-- The parameter with the opposite value, when it is a measure. -/
noncomputable def opposite (p : Parameter ℝ) : Parameter ℝ :=
  match p.value with
  | .Measure m => { p with value := .Measure { m with value := 0 - m.value } }
  | _ => p

theorem opposite_twice (p : Parameter ℝ) : opposite (opposite p) = p := by
  obtain ⟨n, s, c, v⟩ := p
  cases v <;> simp [opposite]

/-- The first `i` elements are changed by `g`, the others are as they were. -/
def Upto {β : Type} (g : β → β) (a : Array β) (i : ℤ) (b : Array β) : Prop :=
  b.size = a.size ∧ ∀ (j : ℕ) (h : j < b.size) (h' : j < a.size), b[j] = if (j : ℤ) < i then g a[j] else a[j]

theorem Upto.start {β : Type} (g : β → β) (a : Array β) : Upto g a 0 a := ⟨rfl, fun j h h' => by rw [if_neg (by omega)]⟩

theorem Upto.done {β : Type} {g : β → β} {a b : Array β} (h : Upto g a (Int.ofNat a.size) b) : b = a.map g := by
  apply Array.ext (by simpa using h.1)
  intro j x y
  have y : j < a.size := by simpa using y
  have z : (j : ℤ) < Int.ofNat a.size := Int.ofNat_lt.mpr y
  rw [h.2 j x y, if_pos z, Array.getElem_map]

theorem Upto.step {β : Type} [Inhabited β] {g : β → β} {a b : Array β} {i : ℤ} (h0 : 0 ≤ i) (h1 : i < Int.ofNat a.size) (h : Upto g a i b) :
    Upto g a (i + 1) (Rs.setIdx b i (g (Rs.idx b i))) := by
  obtain ⟨e, h⟩ := h
  have h1 : i < (a.size : ℤ) := h1
  have hi : i.toNat < b.size := by omega
  refine ⟨by simp [Rs.setIdx, e], ?_⟩
  intro j x y
  have hj : j < b.size := by omega
  simp only [Rs.setIdx, idx_eq _ _ hi]
  rw [Array.getElem_setIfInBounds hj]
  by_cases c : i.toNat = j
  · subst c
    rw [if_pos rfl, h _ hi y, if_neg (by omega), if_pos (by omega)]
  · rw [if_neg c, h j hj y]
    by_cases d : (j : ℤ) < i
    · rw [if_pos d, if_pos (by omega)]
    · rw [if_neg d, if_neg (by omega)]

private theorem params_loop (t : Transformation ℝ) (g : Parameter ℝ → Parameter ℝ) (f : ℤ → Transformation ℝ → Id (ForInStep (Transformation ℝ)))
    (hf : ∀ i s, 0 ≤ i → i.toNat < s.parameters.size → f i s = .yield { s with parameters := Rs.setIdx s.parameters i (g (Rs.idx s.parameters i)) }) :
    Id.run (forIn (Rs.rangeI 0 (Int.ofNat t.parameters.size)) t f) = { t with parameters := t.parameters.map g } := by
  refine range_inv 0 (Int.ofNat t.parameters.size) (Int.natCast_nonneg _) t f
    (fun i s => ∃ ps : Array (Parameter ℝ), s = { t with parameters := ps } ∧ Upto g t.parameters i ps)
    (fun s => s = { t with parameters := t.parameters.map g }) ⟨t.parameters, by cases t; rfl, Upto.start _ _⟩ ?_ ?_
  · rintro s ⟨ps, rfl, h⟩
    rw [h.done]
  · rintro i s h0 h1 ⟨ps, rfl, h⟩
    have h1' : i < (t.parameters.size : ℤ) := h1
    exact Or.inr ⟨_, hf i _ h0 (by have := h.1; simp only; omega), _, rfl, h.step h0 h1⟩

/-- `negate_values` changes the sign of each measure and nothing else. -/
theorem negate_values_spec (t : Transformation ℝ) : t.negate_values = { t with parameters := t.parameters.map opposite } := by
  unfold Transformation.negate_values
  refine params_loop t opposite _ ?_
  intro i s h0 h
  unfold opposite
  cases e : (Rs.idx s.parameters i).value
  all_goals simp only [e, id_run, id_pure, id_bind]
  · norm_num [num_sub, num_ofScientific]
  all_goals
    have k : Rs.setIdx s.parameters i (Rs.idx s.parameters i) = s.parameters := by
      rw [idx_eq _ _ h]
      unfold Rs.setIdx
      apply Array.ext (by simp)
      intro j a b
      rw [Array.getElem_setIfInBounds]
      split_ifs with c
      · subst c; rfl
      · rfl
    rw [k]
    cases s; rfl

/-- The factor of a change of unit, turned over: the reciprocal of its SI value, 0 for 0. -/
noncomputable def reciprocal (p : Parameter ℝ) : Parameter ℝ :=
  match p.value' with
  | .Measure m => { p with value := .scale (if Num.eq m.si_value (0.0 : ℝ) then (0.0 : ℝ) else (1.0 : ℝ) / m.si_value) }
  | _ => p

theorem invert_unit_factor_spec (t : Transformation ℝ) : t.invert_unit_factor = { t with parameters := t.parameters.map reciprocal } := by
  unfold Transformation.invert_unit_factor
  refine params_loop t reciprocal _ ?_
  intro i s h0 h
  unfold reciprocal
  cases e : (Rs.idx s.parameters i).value'
  all_goals simp only [e, id_run, id_pure, id_bind, num_div]
  all_goals
    have k : Rs.setIdx s.parameters i (Rs.idx s.parameters i) = s.parameters := by
      rw [idx_eq _ _ h]
      unfold Rs.setIdx
      apply Array.ext (by simp)
      intro j a b
      rw [Array.getElem_setIfInBounds]
      split_ifs with c
      · subst c; rfl
      · rfl
    rw [k]
    cases s; rfl

/-- An identifier of the inverse: the authority between `INVERSE(` and `)`, or without them when it had them. -/
noncomputable def turnedId (i : Identifier) : Identifier := { i with code_space := buildop.inverse_code_space (α := ℝ) i.code_space }

private theorem ids_loop {β : Type} (s0 : β) (ids : Array Identifier) (put : Array Identifier → β) (hp : put ids = s0) (f : ℤ → β → Id (ForInStep β))
    (hf : ∀ i a, f i (put a) = .yield (put (Rs.setIdx a i (turnedId (Rs.idx a i))))) :
    Id.run (forIn (Rs.rangeI 0 (Int.ofNat ids.size)) s0 f) = put (ids.map turnedId) := by
  refine range_inv 0 (Int.ofNat ids.size) (Int.natCast_nonneg _) s0 f (fun i s => ∃ ps : Array Identifier, s = put ps ∧ Upto turnedId ids i ps)
    (fun s => s = put (ids.map turnedId)) ⟨ids, hp.symm, Upto.start _ _⟩ ?_ ?_
  · rintro s ⟨ps, rfl, h⟩
    rw [h.done]
  · rintro i s h0 h1 ⟨ps, rfl, h⟩
    exact Or.inr ⟨_, hf i _, _, rfl, h.step h0 h1⟩

/-- The inverse of a conversion that no method of its own turns over: the same method and the same parameters, marked the other way, between the
same two systems exchanged. The two epochs are dropped, and every identifier is marked. -/
theorem conversion_inverse_marks (c : Conversion ℝ) (h : c.inverse_by_method = none) :
    c.inverse = { c with
      inverted := !c.inverted, source := c.target, target := c.source, source_epoch := none, target_epoch := none,
      identified := { c.identified with
        name := geodetic_ops.inverse_operation_name c.name c.source_crs c.target_crs .Conversion
        identifiers := c.identified.identifiers.map turnedId } } := by
  unfold Conversion.inverse
  simp only [h, id_run, id_pure, id_bind]
  refine ids_loop _ c.identified.identifiers (fun a => { c with
      inverted := !c.inverted, source := c.target, target := c.source, source_epoch := none, target_epoch := none,
      identified := { c.identified with
        name := geodetic_ops.inverse_operation_name c.name c.source_crs c.target_crs .Conversion
        identifiers := a } }) rfl _ ?_
  exact fun i a => rfl

/-- An EPSG:1069 change of vertical unit that is not marked as an inverse: its factor is turned over. -/
noncomputable def ChangesUnit (t : Transformation ℝ) : Bool :=
  !t.inverted && decide (t.method.epsg_number = 1069)

/-- What `Transformation::inverse` does to every field, for a method that is not a PROJ string. -/
noncomputable def turned (t : Transformation ℝ) : Transformation ℝ :=
  { t with
    identified := { t.identified with
      name := if t.point_motion = true then buildop.point_motion_name t.name (if t.is_built_from_exports = true then none else t.target_epoch)
          (if t.is_built_from_exports = true then none else t.source_epoch)
        else geodetic_ops.inverse_operation_name t.name t.source_crs t.target_crs .Transformation
      identifiers := t.identified.identifiers.map turnedId }
    source := t.target, target := t.source,
    source_epoch := if t.is_built_from_exports = true then none else t.target_epoch,
    target_epoch := if t.is_built_from_exports = true then none else t.source_epoch,
    forward := match t.forward with
      | some _ => none
      | none => some { version := t.version, accuracy_text := t.accuracy_text, unit_change := if ChangesUnit t then some t.parameters else none },
    version := match t.forward with | some f => f.version | none => none,
    accuracy_text := match t.forward with | some f => f.accuracy_text | none => if t.method.epsg_text = "9601" then some "0" else t.accuracy_text,
    accuracy := match t.forward with | some _ => t.accuracy | none => if t.method.epsg_text = "9601" then some (0.0 : ℝ) else t.accuracy,
    inverted := if t.has_translation_inverse = false ∧ ChangesUnit t = false ∧ t.point_motion = false ∧ t.method.epsg_text ≠ "9602" then !t.inverted else t.inverted,
    parameters :=
      let p := match t.forward with
        | some f => f.unit_change.getD t.parameters
        | none => if ChangesUnit t then t.parameters.map reciprocal else t.parameters
      if t.has_translation_inverse = true then p.map opposite else p }

private theorem t_ids (n : ℤ) (s : Transformation ℝ) (hn : n = Int.ofNat s.identified.identifiers.size) (f : ℤ → Transformation ℝ → Id (ForInStep (Transformation ℝ)))
    (hf : ∀ i (x : Transformation ℝ), f i x = .yield { x with identified := { x.identified with
      identifiers := Rs.setIdx x.identified.identifiers i (turnedId (Rs.idx x.identified.identifiers i)) } }) :
    Id.run (forIn (Rs.rangeI 0 n) s f) =
      { s with identified := { s.identified with identifiers := s.identified.identifiers.map turnedId } } := by
  subst hn
  exact ids_loop s s.identified.identifiers (fun a => { s with identified := { s.identified with identifiers := a } })
    (by obtain ⟨i⟩ := s; cases i; rfl) f (fun i a => hf i _)

theorem transformation_inverse_eq (t : Transformation ℝ) (hp : t.method.proj_based_text = none) : t.inverse = turned t := by
  unfold Transformation.inverse
  have cu : (!t.inverted && decide (t.method.epsg_number = 1069)) = ChangesUnit t := rfl
  simp only [cu, negate_values_spec, invert_unit_factor_spec, Transformation.set_accuracy_zero, hp, id_run, id_pure, id_bind]
  cases h0 : t.forward with
  | some f =>
    obtain ⟨v, a, u⟩ := f
    cases u <;> cases h1 : t.has_translation_inverse <;> cases h2 : t.is_built_from_exports <;> cases h3 : t.point_motion <;>
      by_cases h5 : t.method.epsg_text = "9602" <;> cases h6 : ChangesUnit t <;>
      simp only [if_true, if_false, reduceCtorEq, Bool.false_eq_true, h5, not_true, not_false_eq_true, and_true, and_false, true_and, false_and, ne_eq] <;>
      refine Eq.trans (t_ids _ _ ?_ _ ?_) ?_ <;> first | exact fun i x => rfl | skip
    all_goals first | rfl | skip
    all_goals simp only [turned, h0, h1, h2, h3, h5, h6, if_true, if_false, reduceCtorEq, Bool.false_eq_true, not_true, not_false_eq_true, and_true, and_false,
      true_and, false_and, ne_eq, Option.getD_some, Option.getD_none]
  | none =>
    by_cases h4 : t.method.epsg_text = "9601"
    · have h5 : ¬ ("9601" : String) = "9602" := by decide
      cases h1 : t.has_translation_inverse <;> cases h2 : t.is_built_from_exports <;> cases h3 : t.point_motion <;> cases h6 : ChangesUnit t <;>
        simp only [if_true, if_false, reduceCtorEq, Bool.false_eq_true, h4, h5, not_true, not_false_eq_true, and_true, and_false, true_and, false_and, ne_eq] <;>
        refine Eq.trans (t_ids _ _ ?_ _ ?_) ?_ <;> first | exact fun i x => rfl | skip
      all_goals first | rfl | skip
      all_goals simp only [turned, h0, h1, h2, h3, h4, h5, h6, if_true, if_false, reduceCtorEq, Bool.false_eq_true, not_true, not_false_eq_true, and_true, and_false,
        true_and, false_and, ne_eq]
    · have h7 : ¬ ("9602" : String) = "9601" := by decide
      cases h1 : t.has_translation_inverse <;> cases h2 : t.is_built_from_exports <;> cases h3 : t.point_motion <;>
        by_cases h5 : t.method.epsg_text = "9602" <;> cases h6 : ChangesUnit t <;>
        simp only [if_true, if_false, reduceCtorEq, Bool.false_eq_true, h4, h5, not_true, not_false_eq_true, and_true, and_false, true_and, false_and, ne_eq] <;>
        refine Eq.trans (t_ids _ _ ?_ _ ?_) ?_ <;> first | exact fun i x => rfl | skip
      all_goals first | rfl | skip
      all_goals simp only [turned, h0, h1, h2, h3, h4, h5, h6, h7, if_true, if_false, reduceCtorEq, Bool.false_eq_true, not_true, not_false_eq_true, and_true, and_false,
        true_and, false_and, ne_eq]

/-- The inverse of the inverse of a transformation is that transformation: every field but the name, the identifiers and the accuracy (the inverse of
EPSG:9601, longitude rotation, sets it to 0), for one whose method is not a PROJ string and that was not built from exports. `inverted` false and no kept
forward fields are what every constructor starts from; the number 1069 is read from the code or, without one, from the name. -/
theorem transformation_inverse_twice (t : Transformation ℝ) (hp : t.method.proj_based_text = none) (hx : t.is_built_from_exports = false)
    (hf : t.forward = none) (hi : t.inverted = false) (hu : t.method.epsg_number = 1069 → t.method.epsg_text = "1069") :
    ({ t.inverse.inverse with identified := t.identified, accuracy := t.accuracy } : Transformation ℝ) = t ∧
    (t.method.epsg_text ≠ "9601" → t.inverse.inverse.accuracy = t.accuracy) := by
  have m : (turned t).method = t.method := rfl
  have tr : (turned t).has_translation_inverse = t.has_translation_inverse := rfl
  have ex : (turned t).is_built_from_exports = false := hx
  have pm : (turned t).point_motion = t.point_motion := rfl
  rw [transformation_inverse_eq t hp, transformation_inverse_eq (turned t) hp]
  have oo : (t.parameters.map opposite).map opposite = t.parameters := by
    apply Array.ext (by simp)
    intro i a b
    simp [opposite_twice]
  have iv : (turned t).inverted = if t.has_translation_inverse = false ∧ ChangesUnit t = false ∧ t.point_motion = false ∧ t.method.epsg_text ≠ "9602" then true else false := by
    simp only [turned, hi, Bool.not_false]
  have cu : ChangesUnit t = true → ChangesUnit (turned t) = true := by
    intro h
    have : (turned t).inverted = false := by rw [iv, h]; simp
    unfold ChangesUnit at h ⊢
    rw [this, m]; rw [hi] at h; exact h
  have cv : ChangesUnit t = false → ChangesUnit (turned t) = false := by
    intro h
    unfold ChangesUnit at h ⊢
    rw [hi] at h; rw [m]
    simp only [Bool.not_false, Bool.true_and] at h
    rw [h, Bool.and_false]
  have ct : ChangesUnit t = true → t.has_translation_inverse = false := by
    intro h
    unfold ChangesUnit at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have c : t.method.epsg_text = "1069" := hu h.2
    unfold Transformation.has_translation_inverse
    rw [c]
    decide +kernel
  have fw : (turned t).forward = some { version := t.version, accuracy_text := t.accuracy_text, unit_change := if ChangesUnit t then some t.parameters else none } := by
    simp only [turned, hf]
  have pa : (turned t).parameters = if t.has_translation_inverse = true then (if ChangesUnit t then t.parameters.map reciprocal else t.parameters).map opposite
      else if ChangesUnit t then t.parameters.map reciprocal else t.parameters := by
    simp only [turned, hf]
  have e1 : (turned (turned t)).parameters = t.parameters := by
    show (let p := match (turned t).forward with
        | some f => f.unit_change.getD (turned t).parameters
        | none => if ChangesUnit (turned t) then (turned t).parameters.map reciprocal else (turned t).parameters
      if (turned t).has_translation_inverse = true then p.map opposite else p) = _
    rw [fw, tr, pa]
    cases h1 : ChangesUnit t with
    | true => rw [ct h1]; rfl
    | false => cases h2 : t.has_translation_inverse
               · rfl
               · exact oo
  have e2 : (turned (turned t)).inverted = t.inverted := by
    show (if (turned t).has_translation_inverse = false ∧ ChangesUnit (turned t) = false ∧ (turned t).point_motion = false ∧ (turned t).method.epsg_text ≠ "9602"
      then !(turned t).inverted else (turned t).inverted) = _
    rw [tr, pm, m, iv, hi]
    cases h1 : ChangesUnit t with
    | true => rw [cu h1]; simp
    | false => rw [cv h1]; split_ifs <;> rfl
  have e3 : (turned (turned t)).forward = t.forward := by
    show (match (turned t).forward with | some _ => none | none => _) = _
    rw [fw, hf]
  have e4 : (turned (turned t)).version = t.version := by
    show (match (turned t).forward with | some f => f.version | none => none) = _
    rw [fw]
  have e5 : (turned (turned t)).accuracy_text = t.accuracy_text := by
    show (match (turned t).forward with | some f => f.accuracy_text | none => _) = _
    rw [fw]
  have e6 : (turned (turned t)).source_epoch = t.source_epoch := by
    show (if (turned t).is_built_from_exports = true then none else if t.is_built_from_exports = true then none else t.source_epoch) = _
    rw [ex, hx]; rfl
  have e7 : (turned (turned t)).target_epoch = t.target_epoch := by
    show (if (turned t).is_built_from_exports = true then none else if t.is_built_from_exports = true then none else t.target_epoch) = _
    rw [ex, hx]; rfl
  constructor
  · simp only [e1, e2, e3, e4, e5, e6, e7]
    cases t; rfl
  · intro c
    show (match (turned t).forward with | some _ => (turned t).accuracy | none => _) = _
    rw [fw]
    show (match t.forward with | some _ => t.accuracy | none => if t.method.epsg_text = "9601" then some (0.0 : ℝ) else t.accuracy) = _
    rw [hf]
    exact if_neg c

/-- A conversion already marked as an inverse has no method of its own for its inverse. -/
theorem inverse_by_method_none (c : Conversion ℝ) (h : c.inverted = true) : c.inverse_by_method = none := by
  unfold Conversion.inverse_by_method
  rw [if_pos h]

/-- The inverse of the inverse of a conversion that is only marked: the conversion, every field but the name, the identifiers and the two epochs, which
are lost. -/
theorem conversion_inverse_twice (c : Conversion ℝ) (h : c.inverse_by_method = none) (hi : c.inverted = false) :
    ({ c.inverse.inverse with identified := c.identified } : Conversion ℝ) = { c with source_epoch := none, target_epoch := none } := by
  have k : c.inverse.inverted = true := by rw [conversion_inverse_marks c h]; simp [hi]
  rw [conversion_inverse_marks c.inverse (inverse_by_method_none _ k), conversion_inverse_marks c h]
  simp only [Bool.not_not]

private theorem c_ids (n : ℤ) (s : ConcatenatedOperation ℝ) (hn : n = Int.ofNat s.identified.identifiers.size)
    (f : ℤ → ConcatenatedOperation ℝ → Id (ForInStep (ConcatenatedOperation ℝ)))
    (hf : ∀ i (x : ConcatenatedOperation ℝ), f i x = .yield { x with identified := { x.identified with
      identifiers := Rs.setIdx x.identified.identifiers i (turnedId (Rs.idx x.identified.identifiers i)) } }) :
    Id.run (forIn (Rs.rangeI 0 n) s f) =
      { s with identified := { s.identified with identifiers := s.identified.identifiers.map turnedId } } := by
  subst hn
  exact ids_loop s s.identified.identifiers (fun a => { s with identified := { s.identified with identifiers := a } })
    (by obtain ⟨i⟩ := s; cases i; rfl) f (fun i a => hf i _)

/-- What the inverse of a concatenation is made of, whatever inverts its steps: the steps backwards, each inverted and with its own direction, between the
same two systems exchanged. -/
theorem concatenated_once (rec' : Unit → ConcatenatedOperation.inverse.Cycle ℝ) (c : ConcatenatedOperation ℝ) :
    (ConcatenatedOperation.inverse.once rec' c).steps = c.steps.reverse.map (fun s => ⟨(rec' ()).iso19111_model_CoordinateOperation_inverse s.operation, s.reverse⟩) ∧
    (ConcatenatedOperation.inverse.once rec' c).source = c.target ∧ (ConcatenatedOperation.inverse.once rec' c).target = c.source ∧
    (ConcatenatedOperation.inverse.once rec' c).interpolation = c.interpolation ∧ (ConcatenatedOperation.inverse.once rec' c).accuracy = c.accuracy := by
  unfold ConcatenatedOperation.inverse.once
  simp only [id_run, id_pure, id_bind]
  cases c.proj_based <;> simp only
  all_goals
    generalize hx : (forIn (m := Id) (Rs.rangeI 0 _) _ _) = x
    have e := hx.symm.trans (Eq.trans (c_ids _ _ ?_ _ ?_) rfl)
    · rw [e]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · rfl
    · exact fun i x => rfl

/-- Concatenations at most `n` deep. -/
inductive Layers : ℕ → CoordinateOperation ℝ → Prop
  | conversion (n) (c) : Layers n (.Conversion c)
  | transformation (n) (t) : Layers n (.Transformation t)
  | concatenated (n) (c : ConcatenatedOperation ℝ) : (∀ s ∈ c.steps, Layers n s.operation) → Layers (n + 1) (.Concatenated c)

theorem inverse_once_congr (r r' : Unit → ConcatenatedOperation.inverse.Cycle ℝ) (c : ConcatenatedOperation ℝ)
    (h : ∀ s ∈ c.steps, (r ()).iso19111_model_CoordinateOperation_inverse s.operation = (r' ()).iso19111_model_CoordinateOperation_inverse s.operation) :
    ConcatenatedOperation.inverse.once r c = ConcatenatedOperation.inverse.once r' c := by
  have e : c.steps.reverse.map (fun s => (⟨(r ()).iso19111_model_CoordinateOperation_inverse s.operation, s.reverse⟩ : ConcatenatedStep ℝ)) =
      c.steps.reverse.map (fun s => ⟨(r' ()).iso19111_model_CoordinateOperation_inverse s.operation, s.reverse⟩) := by
    apply Array.map_congr_left
    intro s hs
    rw [h s (by simpa using hs)]
  unfold ConcatenatedOperation.inverse.once
  rw [e]

/-- An operation whose concatenations are `n` deep is inverted by `2 n + 1` levels of calls: more change nothing. -/
theorem inverse_deep_enough (n : ℕ) : ∀ (o : CoordinateOperation ℝ) (m : ℕ), Layers n o →
    (ConcatenatedOperation.inverse.deep (2 * n + 1 + m) ()).iso19111_model_CoordinateOperation_inverse o =
      (ConcatenatedOperation.inverse.deep (2 * n + 1) ()).iso19111_model_CoordinateOperation_inverse o := by
  induction n with
  | zero =>
    intro o m h
    rw [show 2 * 0 + 1 + m = m + 1 by omega]
    cases h <;> rfl
  | succ n ih =>
    intro o m h
    rw [show 2 * (n + 1) + 1 + m = (2 * n + 1 + m) + 2 by omega, show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega]
    cases h with
    | conversion => rfl
    | transformation => rfl
    | concatenated _ c h =>
      show CoordinateOperation.Concatenated (ConcatenatedOperation.inverse.once _ c) = CoordinateOperation.Concatenated (ConcatenatedOperation.inverse.once _ c)
      exact congrArg _ (inverse_once_congr _ _ c fun s hs => ih s.operation m (h s hs))

theorem Layers.more {n : ℕ} {o : CoordinateOperation ℝ} (h : Layers n o) : Layers (n + 1) o := by
  induction h with
  | conversion => exact .conversion _ _
  | transformation => exact .transformation _ _
  | concatenated _ _ _ ih => exact .concatenated _ _ ih

/-- `ConcatenatedOperation::inverse`: the inverses of the steps, last one first, each with its own direction (concatenations less than 500 000 deep). -/
theorem concatenated_inverse_steps (c : ConcatenatedOperation ℝ) (h : ∀ s ∈ c.steps, Layers 499999 s.operation) :
    c.inverse.steps = c.steps.reverse.map fun s => ⟨s.operation.inverse, s.reverse⟩ := by
  have a := (concatenated_once (ConcatenatedOperation.inverse.deep Rs.loopFuel) c).1
  refine Eq.trans a ?_
  apply Array.map_congr_left
  intro s hs
  have h := h s (by simpa using hs)
  have b : s.operation.inverse = (ConcatenatedOperation.inverse.deep 999999 ()).iso19111_model_CoordinateOperation_inverse s.operation :=
    inverse_deep_enough 499999 s.operation 2 h
  rw [b]
  exact congrArg (fun x => (⟨x, s.reverse⟩ : ConcatenatedStep ℝ)) (inverse_deep_enough 499999 s.operation 1 h)

theorem Layers.inverse_deep (n : ℕ) : ∀ (o : CoordinateOperation ℝ) (k : ℕ), Layers n o →
    Layers n ((ConcatenatedOperation.inverse.deep (2 * n + 1 + k) ()).iso19111_model_CoordinateOperation_inverse o) := by
  induction n with
  | zero =>
    intro o k h
    rw [show 2 * 0 + 1 + k = k + 1 by omega]
    cases h
    · exact .conversion _ _
    · exact .transformation _ _
  | succ n ih =>
    intro o k h
    rw [show 2 * (n + 1) + 1 + k = (2 * n + 1 + k) + 2 by omega]
    cases h with
    | conversion => exact .conversion _ _
    | transformation => exact .transformation _ _
    | concatenated _ c h =>
      refine .concatenated _ (ConcatenatedOperation.inverse.once (ConcatenatedOperation.inverse.deep (2 * n + 1 + k)) c) ?_
      rw [(concatenated_once _ c).1]
      intro s hs
      obtain ⟨x, hx, rfl⟩ := Array.mem_map.mp hs
      exact ih x.operation k (h x (by simpa using hx))

/-- The inverse of the inverse of a concatenation has the same steps in the same order and directions, each inverted twice, between the same two systems. -/
theorem concatenated_inverse_twice (c : ConcatenatedOperation ℝ) (h : ∀ s ∈ c.steps, Layers 499999 s.operation) :
    c.inverse.inverse.steps = c.steps.map (fun s => ⟨s.operation.inverse.inverse, s.reverse⟩) ∧
    c.inverse.inverse.source = c.source ∧ c.inverse.inverse.target = c.target := by
  have a := concatenated_inverse_steps c h
  have k : ∀ s ∈ c.inverse.steps, Layers 499999 s.operation := by
    rw [a]
    intro s hs
    obtain ⟨x, hx, rfl⟩ := Array.mem_map.mp hs
    exact Layers.inverse_deep 499999 x.operation 2 (h x (by simpa using hx))
  have e := fun d : ConcatenatedOperation ℝ => (concatenated_once (ConcatenatedOperation.inverse.deep Rs.loopFuel) d).2
  refine ⟨?_, (e c.inverse).1.trans (e c).2.1, (e c.inverse).2.1.trans (e c).1⟩
  rw [concatenated_inverse_steps _ k, a, ← Array.map_reverse, Array.reverse_reverse, Array.map_map]
  rfl

end ProjModel.Gen.iso19111.model
