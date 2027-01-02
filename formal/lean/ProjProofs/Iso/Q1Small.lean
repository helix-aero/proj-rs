import ProjProofs.LemmasC
import ProjProofs.Reals
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.model.s03

/-! # `iso19111::factory`: what is read in a cell, a CRS or a conversion -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ProjModel.Q1Small

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.factory

section any
variable {α : Type} [Num α]

/-- The licence of a grid: its own cell decides when it is written, the one of its package only when it is not; anything but 1 is a no. -/
theorem q1_license_flag (primary fallback : Cell α) :
    license_flag primary fallback = true ↔ (primary.empty = false ∧ primary.text = "1") ∨ (primary.empty = true ∧ fallback.text = "1") := by
  unfold license_flag
  cases h : primary.empty <;> simp

/-- An accuracy is missing exactly when its cell is empty; a text is kept as it is written, and a finite number always shows a decimal point. -/
theorem q1_accuracy_text (c : Cell α) :
    (accuracy_text c = none ↔ (∀ x, c ≠ .Real x) ∧ c.text = "") ∧ (∀ s, c = .Text s → s ≠ "" → accuracy_text c = some s)
      ∧ ∀ x t, c = .Real x → Num.isFinite x = true → accuracy_text c = some t → t = Num.disp x ∧ Rs.contains t (Rs.pChar '.') = true ∨ t = Num.disp x ++ ".0" := by
  refine ⟨?_, ?_, ?_⟩
  · cases c with
    | Empty => simp [accuracy_text, optional_text, Cell.text]
    | Text s => simp [accuracy_text, optional_text, Cell.text]
    | Real x => simp [accuracy_text]
  · rintro s rfl n
    simp [accuracy_text, optional_text, Cell.text, n]
  · rintro x t rfl fin h
    simp only [accuracy_text, fin, true_and] at h
    split at h
    · cases h; exact Or.inr rfl
    · rename_i k
      cases h; exact Or.inl ⟨rfl, by simpa using k⟩

/-- A longitude written with W is the opposite of the same number written with E, and a text that ends with neither is not a longitude. -/
theorem q1_meridian_degrees (text : String) :
    (∀ v : α, meridian_degrees text = some v → ∃ (rest : String) (w : α), Rs.parseF (Rs.trim rest) = .ok w
        ∧ (Rs.stripSuffix (Rs.trim text) (Rs.pStr "°W") = some rest ∧ v = -w
          ∨ Rs.stripSuffix (Rs.trim text) (Rs.pStr "°W") = none ∧ Rs.stripSuffix (Rs.trim text) (Rs.pStr "°E") = some rest ∧ v = w))
      ∧ (Rs.stripSuffix (Rs.trim text) (Rs.pStr "°W") = none → Rs.stripSuffix (Rs.trim text) (Rs.pStr "°E") = none → meridian_degrees (α := α) text = none) := by
  have ok : ∀ {x : Except Unit α} {v : α}, x.toOption = some v → x = .ok v := by
    intro x v h; cases x <;> cases h; rfl
  constructor
  · intro v h
    unfold meridian_degrees at h
    generalize Rs.trim text = t at h ⊢
    cases hW : Rs.stripSuffix t (Rs.pStr "°W") with
    | some rest =>
      simp only [hW] at h
      have h : Option.map (fun v => -v) (Rs.parseF (Rs.trim rest) : Except Unit α).toOption = some v := h
      obtain ⟨w, hw, e⟩ := Option.map_eq_some_iff.mp h
      exact ⟨rest, w, ok hw, Or.inl ⟨rfl, e.symm⟩⟩
    | none =>
      simp only [hW] at h
      cases hE : Rs.stripSuffix t (Rs.pStr "°E") with
      | some rest =>
        simp only [hE] at h
        have h : (Rs.parseF (Rs.trim rest) : Except Unit α).toOption = some v := h
        exact ⟨rest, v, ok h, Or.inr ⟨rfl, rfl, rfl⟩⟩
      | none =>
        simp only [hE] at h
        have h : none = some v := h
        cases h
  · intro a b
    unfold meridian_degrees
    simp only [a, b]; rfl

/-- A measure found by its name is the one of a parameter of the conversion whose name is taken for it; a parameter that is a file or a text is not one. -/
theorem q1_conversion_measure_by_name (c : Conversion α) (name : String) (m : Measure α) (h : conversion_measure_by_name c name = some m) :
    ∃ p ∈ c.parameters', equiv.equivalent_name_bigger_differences (α := α) name p.name' = true ∧ p.value' = .Measure m := by
  unfold conversion_measure_by_name at h
  obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · rename_i m' hm
    cases h
    exact ⟨p, Array.mem_of_find?_eq_some hp, by simpa using Array.find?_some hp, hm⟩
  · cases h

/-- The projection known for a method has its code, when the method has one, or a name taken for its name; and its name for the WKT of GDAL is the
one of that projection, but for the pseudo-Mercator, whose is always the same. -/
theorem q1_projection_mapping (code : Int) (name : String) :
    (∀ m, projection_mapping (α := α) code name = some m → m ∈ parammap.PROJECTION_METHODS (α := α) ++ parammap.OTHER_METHODS (α := α)
        ∧ (code ≠ 0 ∧ m.epsg_code = code ∨ equiv.equivalent_name_bigger_differences (α := α) m.wkt2_name name = true))
      ∧ wkt1_gdal_method_name (α := α) (EPSG_METHOD_POPULAR_VISUALISATION_PSEUDO_MERCATOR (α := α)) name = some "Mercator_1SP"
      ∧ ∀ s, code ≠ EPSG_METHOD_POPULAR_VISUALISATION_PSEUDO_MERCATOR (α := α) → wkt1_gdal_method_name (α := α) code name = some s
        → ∃ m, projection_mapping (α := α) code name = some m ∧ m.wkt1_name = some s := by
  refine ⟨?_, ?_, ?_⟩
  · intro m h
    unfold projection_mapping at h
    exact ⟨Array.mem_of_find?_eq_some h, by simpa using Array.find?_some h⟩
  · unfold wkt1_gdal_method_name
    simp only [ite_true]; rfl
  · intro s n h
    unfold wkt1_gdal_method_name at h
    simp only [n, ite_false] at h
    exact Option.bind_eq_some_iff.mp h

/-- A geodetic CRS made a CRS is geographic exactly when it was, with the same geographic CRS inside. -/
theorem q1_from_geodetic (c : GeodeticCRS α) :
    (∀ g, geographic_of (Crs.from_GeodeticCRS c) = some g ↔ c = .Geographic g) ∧ Crs.name (Crs.from_GeodeticCRS c) = GeodeticCRS.name c := by
  cases c <;> constructor <;> first
    | rfl
    | (intro g; simp [Crs.from_GeodeticCRS, geographic_of])

/-- The CRS given for one that carries a canonical bound CRS is that bound CRS; any other is given back as it is. -/
theorem q1_canonical_or_self (c : Crs α) :
    (c.identified.canonical_bound = none → canonical_or_self c = c) ∧ ∀ b, c.identified.canonical_bound = some b → canonical_or_self c = .Bound b := by
  unfold canonical_or_self Crs.canonical_bound_crs
  exact ⟨fun h => by rw [h], fun b h => by rw [h]⟩

/-- The accuracy of a chain is known exactly when each of its steps that is not a conversion has one: a conversion counts for zero. -/
theorem q1_steps_accuracy (steps : Array (ConcatenatedStep α)) :
    (steps_accuracy steps).isSome = true ↔ ∀ s ∈ steps, s.operation.accuracy = none → ∃ c, s.operation = .Conversion c := by
  have seq : ∀ (l : List (Option α)) (acc : Option (Array α)), (l.foldl (fun acc x => do let acc ← acc; let x ← x; return acc.push x) acc).isSome = true
      ↔ acc.isSome = true ∧ ∀ x ∈ l, x.isSome = true := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons a l ih =>
      intro acc
      rw [List.foldl_cons, ih]
      cases acc <;> cases a <;> simp
  unfold steps_accuracy
  rw [Option.isSome_map, Option.isSome_map]
  unfold Rs.sequenceO
  rw [← Array.foldl_toList, seq, Array.toList_map]
  simp only [Option.isSome_some, true_and, List.mem_map, Array.mem_toList_iff, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun s _ => ?_
  cases h : s.operation <;> cases k : CoordinateOperation.accuracy s.operation <;> simp_all

end any

/-- Over the reals, a CRS has the axes of itself: the comparison of the axes is reflexive, and it says no as soon as the numbers of axes differ. -/
theorem q1_same_coordinate_system (c d : Crs ℝ) (g h : GeographicCRS ℝ) :
    same_coordinate_system c c = true
      ∧ (geographic_of c = some g → geographic_of d = some h → g.coordinate_system'.axes'.size ≠ h.coordinate_system'.axes'.size → same_coordinate_system c d = false) := by
  constructor
  · unfold same_coordinate_system
    dsimp only
    have key : ∀ a : Array (String × ℝ × String), (decide (Int.ofNat a.size = Int.ofNat a.size) && (a.zip a).all fun x => decide (x.1.1 = x.2.1) && decide (x.1.2.2 = x.2.2.2)
        && equiv.close_si x.1.2.1 x.2.2.1 (1.0e-10 : ℝ)) = true := by
      intro a
      simp only [Bool.and_eq_true, decide_eq_true_eq, true_and]
      rw [Array.all_eq_true]
      intro i hi
      simp only [Array.getElem_zip, decide_true, Bool.true_and]
      unfold equiv.close_si
      show decide (|(_ : ℝ) - _| ≤ (1.0e-10 : ℝ) * max |_| |_|) = true
      rw [sub_self, abs_zero, decide_eq_true_eq]
      positivity
    exact key _
  · intro a b n
    unfold same_coordinate_system
    simp only [a, b, Option.map_some, Option.getD_some, Array.size_map]
    simp [n]

end ProjModel.Q1Small
