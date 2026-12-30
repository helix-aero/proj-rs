import ProjProofs.LemmasC
import ProjProofs.Iso.ChoiceBound
import ProjModel.Gen.iso19111.bound.s04
import ProjModel.Gen.iso19111.bound.s05

/-! # `iso19111::bound`: which method, which area and which file a bound CRS is made from -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ProjModel.Gen.iso19111.bound
open LotC ProjModel.Gen.iso19111.model

variable {α : Type} [Num α]

/-- Whatever is printed, a zero is written without its sign and no other number changes. -/
theorem m5_fix_negative_zero (x : ℝ) : fix_negative_zero x = x := by
  unfold fix_negative_zero
  split
  · rename_i h; exact (show x = 0.0 from h).symm
  · rfl

private theorem lowerC_twice (c : Char) : Rs.lowerC (Rs.lowerC c) = Rs.lowerC c := by
  by_cases h : Rs.isUpper (Rs.cp c) = true
  · have h' := h
    simp only [Rs.isUpper, Rs.cp, Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨l, u⟩ := h'
    have l2 := of_decide_eq_true l
    have u2 := of_decide_eq_true u
    have l' : 65 ≤ c.toNat := by omega
    have u' : c.toNat ≤ 90 := by omega
    rw [← Char.ofNat_toNat c]
    generalize c.toNat = n at l' u'
    interval_cases n <;> decide
  · have e : Rs.lowerC c = c := by unfold Rs.lowerC; exact ite_eq_right h
    rw [e, e]

/-- Lower case is stable: writing a text in lower case twice is writing it once. -/
theorem m5_lower_twice (s : String) : Rs.lower (Rs.lower s) = Rs.lower s := by
  unfold Rs.lower
  simp [List.map_map, Function.comp_def, lowerC_twice]

/-- The two searches do not see the case, neither of the text nor of the word. -/
theorem m5_ci (text word : String) :
    contains_ci (α := α) (Rs.lower text) word = contains_ci (α := α) text word ∧
    contains_ci (α := α) text (Rs.lower word) = contains_ci (α := α) text word := by
  unfold contains_ci
  constructor <;> rw [m5_lower_twice]

/-- The code of a method is its EPSG number: its identifier, or else what its name gives. -/
theorem m5_epsg_method_code (t : Transformation α) : epsg_method_code t = t.method.epsg_number := rfl

/-- The file of a geoid model comes from a parameter of the transformation, which is the one numbered 8666 or named as it. -/
theorem m5_geoid_file (t : Transformation α) (f : String) (h : geoid_file_parameter t = some f) :
    ∃ p ∈ t.parameters, p.value = .Filename f ∧
      (p.epsg_code = 8666 ∨ p.name = "Geoid (height correction) model file") := by
  unfold geoid_file_parameter at h
  rw [Array.findSome?_eq_some_iff] at h
  obtain ⟨l, p, r, e, h1, _⟩ := h
  refine ⟨p, ?_, ?_⟩
  · have : p ∈ (l.push p ++ r) := by simp
    have e' : t.parameters = l.push p ++ r := e
    rw [e']; exact this
  · dsimp only [Parameter.value', Parameter.name'] at h1
    split at h1
    · rename_i name hv
      split_ifs at h1 with c
      cases h1
      refine ⟨hv, ?_⟩
      rw [Bool.or_eq_true] at c
      exact c.imp of_decide_eq_true of_decide_eq_true
    · cases h1

/-- A method is about gravity-related heights by its name or by its EPSG number, and in no other way. -/
theorem m5_gravity_by_name_or_number (t : Transformation α) :
    is_gravity_related_height t = (starts_with_ci (α := α) t.method.name "Geographic3D to GravityRelatedHeight" ||
      (GRAVITY_RELATED_HEIGHT_METHODS (α := α) : Array Int).contains t.method.epsg_number) := by
  unfold is_gravity_related_height
  simp only [id_run, id_pure, id_bind]
  by_cases s : starts_with_ci (α := α) t.method'.name' "Geographic3D to GravityRelatedHeight" = true
  · rw [ite_eq_left s]
    change starts_with_ci (α := α) t.method.name "Geographic3D to GravityRelatedHeight" = true at s
    rw [s, Bool.true_or]
  · rw [ite_eq_right s]
    change ¬ starts_with_ci (α := α) t.method.name "Geographic3D to GravityRelatedHeight" = true at s
    rw [(Bool.not_eq_true _).mp s, Bool.false_or]; rfl

/-- The area kept for a bound CRS is one that the CRS declares. -/
theorem m5_bound_extent_mem (crs : Crs α) (d : ObjectDomain α) (h : bound_extent crs = some d) : d ∈ crs.domains := by
  unfold bound_extent at h
  simp only [id_run, id_pure, id_bind] at h
  generalize crs.domains = a at h ⊢
  by_cases s : a.size = 2
  · have m : ∀ k : ℕ, k < 2 → Rs.idx a k ∈ a := by
      intro k hk
      have : k < a.size := by omega
      simp [Rs.idx, Array.getD, this]
    simp only [s, ite_true] at h
    split at h
    · split_ifs at h
      · cases h; exact m 0 (by omega)
      · cases h; exact m 1 (by omega)
    · cases h
  · simp only [s, ite_false] at h
    exact Array.mem_of_getElem? h

/-- Two areas, one inside the other: the larger is kept. Two areas that only cross: none is, and no area is invented. -/
theorem m5_bound_extent_two (crs : Crs α) (d e : ObjectDomain α) (a b : BoundingBox α) (h : crs.domains = #[d, e])
    (ha : d.bounding_box = some a) (hb : e.bounding_box = some b) :
    bound_extent crs = if a.contains b then some d else if b.contains a then some e else none := by
  unfold bound_extent
  simp only [id_run, id_pure, id_bind, h]
  have i0 : Rs.idx #[d, e] 0 = d := rfl
  have i1 : Rs.idx #[d, e] 1 = e := rfl
  simp only [i0, i1, ha, hb, List.size_toArray, List.length_cons, List.length_nil]
  cases a.contains b <;> cases b.contains a <;> rfl

/-- What `+towgs84` may be read from: a transformation itself, or the second of two steps, the first being a longitude rotation (method 9601) or, for a
projected or a derived CRS, a conversion; never a conversion alone, never a chain of another length. -/
theorem m5_helmert_for_towgs84 (crs : Crs α) (t : Transformation α) (c : Conversion α) (k : ConcatenatedOperation α) :
    helmert_for_towgs84 crs (.Transformation t) = some t ∧ helmert_for_towgs84 crs (.Conversion c) = none ∧
    (k.steps.size ≠ 2 → helmert_for_towgs84 crs (.Concatenated k) = none) ∧
    (∀ s1 s2 r, k.steps = #[s1, s2] → s1.operation = .Transformation r →
      helmert_for_towgs84 crs (.Concatenated k) = if r.method.epsg_text = "9601" then
        (match s2.operation with | .Transformation x => some x | _ => none) else none) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro h
    unfold helmert_for_towgs84
    have h' : Int.ofNat k.steps.size ≠ 2 := by intro e; exact h (Int.ofNat_inj.mp e)
    simp only [ConcatenatedOperation.steps', h', ne_eq, not_false_iff, ite_true, id_run, id_pure]
  · intro s1 s2 r h h1
    unfold helmert_for_towgs84
    simp only [ConcatenatedOperation.steps', h, id_run, id_pure, id_bind, ConcatenatedStep.operation',
      Transformation.method', OperationMethod.code']
    have i0 : Rs.idx #[s1, s2] 0 = s1 := rfl
    have i1 : Rs.idx #[s1, s2] 1 = s2 := rfl
    simp only [i0, i1, h1, List.size_toArray, List.length_cons, List.length_nil]
    by_cases m : r.method.epsg_text = "9601"
    · simp [m]; cases s2.operation <;> rfl
    · simp [m]

/-- The hub of a bound CRS is WGS 84 by name, case apart, and only when it is a geographic or geodetic CRS. -/
theorem m5_hub_is_wgs84 (hub : Crs α) (h : hub_is_wgs84 hub = true) :
    Rs.lower hub.name = "wgs 84" ∧ ((∃ g, hub = .Geographic g) ∨ ∃ g, hub = .Geodetic g) := by
  unfold hub_is_wgs84 at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  constructor
  · have e : Rs.lower "WGS 84" = "wgs 84" := by decide
    simpa [Rs.eqIgnoreCase, e] using h2
  · cases hub <;> simp at h1
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨_, rfl⟩

/-- `bind` keeps the CRS, the hub and the transformation as given, and takes the name of the CRS. -/
theorem m5_bind (s h : Crs α) (t : Transformation α) :
    ∃ b, bind' s h t = .Bound b ∧ b.source = s ∧ b.target = h ∧ b.transformation = .Transformation t ∧
      b.identified.name = s.name := ⟨_, rfl, rfl, rfl, rfl, rfl⟩

/-- A geographic CRS has a known datum when it has one whose name is not `unknown`. -/
theorem m5_has_known_datum (g : GeographicCRS α) :
    has_known_datum (.Geographic g) = true ↔ ∃ f, g.datum = some f ∧ f.name ≠ "unknown" := by
  have e : has_known_datum (.Geographic g) =
      (g.datum.map fun f => decide (f.name ≠ "unknown")).getD false := rfl
  rw [e]
  cases g.datum <;> simp

end ProjModel.Gen.iso19111.bound
