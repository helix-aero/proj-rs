import ProjProofs.Reals
import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.esri_parammap.s02

/-! # The parameters of the ESRI projections -/

namespace ProjModel.M4Esri

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.esri_parammap

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {α : Type} [Num α]

/-! ## Lists of names and values -/

/-- What `set_alias` does: the first alias of the WKT 2 name is replaced, or a new one is added at the end. -/
theorem set_alias_eq (l : Array (String × String)) (w e : String) :
    set_alias (α := α) l w e = match l.findIdx? (fun x => decide (x.1 = w)) with
      | some i => Rs.setIdx l i (w, e)
      | none => l.push (w, e) := by
  unfold set_alias
  simp only [Id.run, pure, bind]
  generalize hT : forIn (m := Id) (Rs.rangeI 0 (Int.ofNat l.size))
    ((none, l) : Option (Array (String × String)) × Array (String × String)) _ = T
  obtain ⟨Q, hQ⟩ : ∃ Q : Option (Array (String × String)) × Array (String × String) → Prop, Q =
    (fun s => (match s.1 with | some r => r | none => s.2.push (w, e)) =
      match l.findIdx? (fun x => decide (x.1 = w)) with
      | some i => Rs.setIdx l i (w, e)
      | none => l.push (w, e)) := ⟨_, rfl⟩
  suffices h : Q T by
    rw [hQ] at h
    obtain ⟨t, p⟩ := T
    cases t <;> exact h
  rw [← hT]
  refine LotC.range_inv 0 (Int.ofNat l.size) (by simp) _ _
    (fun i s => s = (none, l) ∧ ∀ j : Nat, (j : Int) < i → (hj : j < l.size) → l[j].1 ≠ w)
    Q ⟨rfl, fun j hj => absurd hj (by omega)⟩ ?_ ?_ <;> subst hQ
  · rintro s ⟨rfl, hs⟩
    have : l.findIdx? (fun x => decide (x.1 = w)) = none := by
      rw [Array.findIdx?_eq_none_iff]
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hx
      simpa using hs j (by simpa using hj) hj
    simp [this]
  · rintro i s h0 hi ⟨rfl, hs⟩
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hk : k < l.size := by simpa using hi
    have hx : Rs.idx l (k : Int) = l[k] := by simp [Rs.idx, hk]
    by_cases c : l[k].1 = w
    · refine .inl ⟨_, by simp only [hx, c, ite_true]; rfl, ?_⟩
      have : l.findIdx? (fun x => decide (x.1 = w)) = some k :=
        Array.findIdx?_eq_some_iff_getElem.mpr ⟨hk, by simpa using c, fun j hj => by
          simpa using hs j (by exact_mod_cast hj) (by omega)⟩
      simp [this]
    · refine .inr ⟨_, by simp only [hx, c, ite_false], rfl, fun j hj hl => ?_⟩
      by_cases e : j = k
      · subst e; exact c
      · exact hs j (by omega) hl

/-- An alias just set is the first one found under its WKT 2 name; the other names keep theirs, and a list without
doubled names stays so. -/
theorem m4_set_alias (l : Array (String × String)) (w e : String) :
    (set_alias (α := α) l w e).find? (fun x => decide (x.1 = w)) = some (w, e) ∧
    (set_alias (α := α) l w e).size ≤ l.size + 1 ∧
    ((l.toList.map (·.1)).Nodup → ((set_alias (α := α) l w e).toList.map (·.1)).Nodup) := by
  rw [set_alias_eq]
  cases h : l.findIdx? (fun x => decide (x.1 = w)) with
  | none =>
    have hn := Array.findIdx?_eq_none_iff.mp h
    refine ⟨?_, by simp, fun hd => ?_⟩
    · have : l.find? (fun x => decide (x.1 = w)) = none := by
        rw [Array.find?_eq_none]; intro x hx; simpa using hn x hx
      simp [Array.find?_push, this]
    · simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil]
      refine List.nodup_append.mpr ⟨hd, by simp, ?_⟩
      intro a ha b hb
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      simp only [List.mem_singleton] at hb
      subst hb
      simpa using hn x (Array.mem_toList_iff.mp hx)
  | some i =>
    obtain ⟨hi, hw, hlt⟩ := Array.findIdx?_eq_some_iff_getElem.mp h
    simp only [decide_eq_true_eq] at hw
    refine ⟨?_, by simp [Rs.setIdx], fun hd => ?_⟩
    · rw [Array.find?_eq_some_iff_getElem]
      refine ⟨by simp, i, by simpa [Rs.setIdx] using hi, by simp [Rs.setIdx], fun j hj => ?_⟩
      have ne : (Rs.setIdx l i (w, e))[j]'(by simp only [LotC.setIdx_size]; omega) = l[j]'(by omega) := by
        exact Array.getElem_setIfInBounds_ne (by omega) (Nat.ne_of_gt hj)
      rw [ne]
      simpa using hlt j hj
    · have : (Rs.setIdx l i (w, e)).toList.map (·.1) = l.toList.map (·.1) := by
        apply List.ext_getElem (by simp [Rs.setIdx])
        intro j h1 h2
        simp only [Rs.setIdx, Int.toNat_natCast, Array.toList_setIfInBounds, List.getElem_map, List.getElem_set]
        split
        · rename_i e; subst e; simp [hw]
        · rfl
      rw [this]; exact hd

/-! ## Rows of the table -/

/-- Only a fixed parameter has no WKT 2 name. -/
theorem m4_wkt2_link (p : EsriParam) :
    (wkt2_link (α := α) p = none ↔ ∃ n t, p = .Fixed n t) ∧
    ∀ e w, wkt2_link (α := α) p = some (e, w) → esri_param_name (α := α) p = e := by
  cases p <;> simp [wkt2_link, esri_param_name]

/-- The score of a row counts each of its parameters at most once, and the parameters given stay first in the list. -/
theorem m4_score (m : EsriMethod) (l : Array (String × String)) :
    let r := score_esri_row (α := α) m l
    (∀ s, r.1 = some s → 0 ≤ s.hits ∧ 0 ≤ s.misses ∧ s.hits + s.misses ≤ m.params.size) ∧
      l.toList <+: r.2.toList ∧ r.2.size ≤ l.size + m.params.size := by
  unfold score_esri_row
  simp only [Id.run, pure, bind]
  generalize hT : forIn (m := Id) m.params ((none, l, 0, 0) :
    Option (Option RowScore × Array (String × String)) × Array (String × String) × Int × Int) _ = T
  have key : match T.1 with
      | some r => r.1 = none ∧ l.toList <+: r.2.toList ∧ r.2.size ≤ l.size + m.params.size
      | none => 0 ≤ T.2.2.1 ∧ 0 ≤ T.2.2.2 ∧ T.2.2.1 + T.2.2.2 ≤ m.params.size ∧ l.toList <+: T.2.1.toList ∧
          T.2.1.size ≤ l.size + m.params.size := by
    rw [← hT]
    refine LotC.array_inv m.params _ _
      (fun i (s : Option (Option RowScore × Array (String × String)) × Array (String × String) × Int × Int) =>
        s.1 = none ∧ 0 ≤ s.2.2.1 ∧ 0 ≤ s.2.2.2 ∧ s.2.2.1 + s.2.2.2 ≤ i ∧ l.toList <+: s.2.1.toList ∧
        s.2.1.size ≤ l.size + i)
      (fun (T : Option (Option RowScore × Array (String × String)) × Array (String × String) × Int × Int) => match T.1 with
        | some r => r.1 = none ∧ l.toList <+: r.2.toList ∧ r.2.size ≤ l.size + m.params.size
        | none => 0 ≤ T.2.2.1 ∧ 0 ≤ T.2.2.2 ∧ T.2.2.1 + T.2.2.2 ≤ m.params.size ∧ l.toList <+: T.2.1.toList ∧
          T.2.1.size ≤ l.size + m.params.size)
      ⟨rfl, le_refl _, le_refl _, le_refl _, List.prefix_refl _, le_refl _⟩ ?_ ?_
    · rintro ⟨r, p, h, k⟩ ⟨e, hs⟩
      simp only at e
      subst e
      exact hs
    · rintro i hi ⟨r, p, h, k⟩ ⟨e, h1, h2, h3, h4, h5⟩
      simp only at e h1 h2 h3 h4 h5
      subst e
      have h6 : p.size ≤ l.size + (i + 1) := by omega
      dsimp only
      repeat' split
      · exact .inl ⟨_, rfl, rfl, h4, by dsimp only; omega⟩
      · exact .inr ⟨_, rfl, rfl, by dsimp only; omega, h2, by push_cast; omega, h4, h6⟩
      · exact .inr ⟨_, rfl, rfl, by dsimp only; omega, h2, by push_cast; omega, h4, h6⟩
      · refine .inr ⟨_, rfl, rfl, h1, h2, by push_cast; omega, ?_, by simp only [Array.size_push]; omega⟩
        simpa using h4.trans (List.prefix_append _ _)
      · exact .inr ⟨_, rfl, rfl, h1, by dsimp only; omega, by push_cast; omega, h4, h6⟩
  obtain ⟨r, p, h, k⟩ := T
  cases r with
  | some r =>
    obtain ⟨a, b, c⟩ := key
    exact ⟨fun s hs => (by simp only at hs; rw [a] at hs; cases hs), b, c⟩
  | none =>
    obtain ⟨a, b, c, d, e⟩ := key
    exact ⟨fun s hs => by simp only [Option.some.injEq] at hs; subst hs; exact ⟨a, b, c⟩, d, e⟩

/-- Comparing two numbers written as text does not depend on the order. -/
theorem m4_numbers_equal (a b : String) : numbers_equal (α := ℝ) a b = numbers_equal (α := ℝ) b a := by
  unfold numbers_equal
  cases (Rs.parseF (Rs.trim a) : Except Unit ℝ) <;> cases (Rs.parseF (Rs.trim b) : Except Unit ℝ) <;> try rfl
  rename_i x y
  show (if x = y then true else false) = (if y = x then true else false)
  simp only [eq_comm]

/-- Two texts are equal numbers exactly when both are numbers, of the same value: a text that is not a number equals
nothing, itself included. -/
theorem m4_numbers_equal_iff (a b : String) : numbers_equal (α := ℝ) a b = true ↔
    ∃ x : ℝ, (Rs.parseF (Rs.trim a) : Except Unit ℝ) = .ok x ∧ (Rs.parseF (Rs.trim b) : Except Unit ℝ) = .ok x := by
  unfold numbers_equal
  cases (Rs.parseF (Rs.trim a) : Except Unit ℝ) <;> cases (Rs.parseF (Rs.trim b) : Except Unit ℝ) <;> simp
  exact eq_comm

/-- The row found for a method has its EPSG code, or its name when the case is ignored; code 0 finds nothing by itself. -/
theorem m4_first_mapping (n : String) (c : Int) (m : EsriMethod) (h : first_mapping (α := α) n c = some m) :
    (c ≠ 0 ∧ m.epsg_code = c) ∨ Rs.eqIgnoreCase m.wkt2_name n = true := by
  have p := Array.find?_some h
  simpa using p

/-! ## Values of a conversion -/

/-- A parameter that the conversion does not have, or that is not a measure, counts as zero. -/
theorem m4_missing_is_zero (c : Conversion α) (k : Int) (u : UnitOfMeasure α)
    (h : ∀ p ∈ c.parameters, (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) p.code).toOption = some k → ∀ m, p.value ≠ .Measure m) :
    measure_by_code (α := α) c k = none ∧ si_value (α := α) c k = 0.0 ∧ numeric (α := α) c k u = 0.0 := by
  have e : measure_by_code (α := α) c k = none := by
    unfold measure_by_code
    cases hf : c.parameters.find? (fun p => decide ((Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) p.code).toOption = some k)) with
    | none => rfl
    | some p =>
      have h1 := h p (Array.mem_of_find?_eq_some hf) (by simpa using Array.find?_some hf)
      simp only [bind, Option.bind]
  exact ⟨e, by simp [si_value, e], by simp [numeric, e]⟩

/-- A measure found by its code belongs to the conversion. -/
theorem m4_measure_by_code (c : Conversion α) (k : Int) (m : Measure α) (h : measure_by_code (α := α) c k = some m) :
    ∃ p ∈ c.parameters, (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) p.code).toOption = some k ∧ p.value = .Measure m := by
  unfold measure_by_code at h
  cases hf : c.parameters.find? (fun p => decide ((Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) p.code).toOption = some k)) with
  | none => rw [hf] at h; cases h
  | some p =>
    rw [hf] at h
    refine ⟨p, Array.mem_of_find?_eq_some hf, by simpa using Array.find?_some hf, ?_⟩
    simp only [bind, Option.bind] at h
    cases hv : p.value <;> simp_all

/-- With neither the azimuth nor the rectified grid angle, the two are the same angle. -/
theorem m4_rectified_absent (c : Conversion ℝ) (h : c.parameters = #[]) :
    rectified_angle_is_azimuth (α := ℝ) c = true := by
  have z := fun k => (m4_missing_is_zero c k (UnitOfMeasure.degree (α := ℝ)) (by simp [h])).2.1
  simp only [rectified_angle_is_azimuth, z, decide_eq_true_eq]
  show |((0.0 : ℝ) - 0.0)| < 1.0e-15
  norm_num

/-- A parameter found has the EPSG code asked for, or the WKT 2 name; with code 0 only the name counts. -/
theorem m4_find_parameter (c : Conversion α) (w : String) (k : Int) (p : Parameter α)
    (h : find_parameter (α := α) c w k = some p) :
    p ∈ c.parameters ∧ ((k ≠ 0 ∧ (Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) p.code).toOption = some k) ∨
      buildop.names_match (α := α) p.name w = true) := by
  simp only [find_parameter, Option.or_eq_some_iff] at h
  rcases h with h | ⟨-, h⟩
  · exact ⟨Array.mem_of_find?_eq_some h, .inl (by simpa using Array.find?_some h)⟩
  · exact ⟨Array.mem_of_find?_eq_some h, .inr (by simpa using Array.find?_some h)⟩

/-! ## Reading an ESRI projection -/

/-- A projection name that is in no row of the ESRI table gives nothing, without an error. -/
theorem m4_import_unknown (n crs : String) (l : Array (String × String)) (s : ReferenceSurface) (c : EsriRowChoice)
    (h : ∀ m ∈ ESRI_METHODS (α := α), Rs.eqIgnoreCase m.esri_name n = false) :
    import_esri_projection (α := α) n crs l s c = .ok none := by
  have : (ESRI_METHODS (α := α)).filter (fun m => Rs.eqIgnoreCase m.esri_name n) = #[] := by
    simpa [Array.filter_eq_empty_iff] using h
  unfold import_esri_projection
  simp only [this]
  rfl

/-- Only six methods depend on the reference surface; any other one is left as it is. -/
theorem m4_surface_other (m : parammap.MethodMap) (s : ReferenceSurface)
    (h : m.epsg_code ∉ [9834, 9835, 1027, 9820, 1028, 1029]) : spherical_or_ellipsoidal (α := α) m s = m := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨a, b, c, d, e, f⟩ := h
  unfold spherical_or_ellipsoidal
  split <;> simp_all [Id.run]

end ProjModel.M4Esri
