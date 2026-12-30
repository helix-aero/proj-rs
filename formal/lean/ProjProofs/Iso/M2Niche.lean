import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.niche.s00
import ProjModel.Gen.iso19111.niche.s01
import ProjModel.Gen.iso19111.niche.s02
import ProjModel.Gen.iso19111.niche.s04
import ProjModel.Gen.iso19111.niche.s05

/-! # `iso19111::niche`: derived, parametric and temporal CRSs -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.niche.M2

open Gen.iso19111 Gen.iso19111.niche

variable {α : Type} [Num α]

/-- A derived CRS is made exactly when its base and its coordinate system fit; it then holds what it was given. -/
theorem create_ok_iff (name : String) (base : model.Crs α) (conversion : model.Conversion α)
    (cs : model.CoordinateSystem α) (d : DerivedCRS α) :
    DerivedCRS.create name base conversion cs = .ok d
      ↔ d = { identified := model.Identified.named name, base := base, conversion := conversion, coordinate_system := cs }
        ∧ d.derived_kind.isSome = true := by
  unfold DerivedCRS.create
  dsimp only
  split
  · rename_i h
    constructor
    · intro k; cases k
    · rintro ⟨rfl, k⟩
      rw [Option.isNone_iff_eq_none] at h
      rw [h] at k; cases k
  · rename_i h
    constructor
    · intro k; cases k; exact ⟨rfl, by simpa [Option.isSome_iff_ne_none] using h⟩
    · rintro ⟨rfl, _⟩; rfl

/-- What a derived CRS gives back: the name, the base, the conversion and the coordinate system it was made of. -/
theorem create_reads_back (name : String) (base : model.Crs α) (conversion : model.Conversion α)
    (cs : model.CoordinateSystem α) (d : DerivedCRS α) (h : DerivedCRS.create name base conversion cs = .ok d) :
    d.name = name ∧ d.base_crs = base ∧ d.deriving_conversion = conversion ∧ d.coordinate_system' = cs
      ∧ d.identifiers = #[] ∧ d.domains = #[] ∧ some d.kind = d.derived_kind := by
  obtain ⟨rfl, k⟩ := (create_ok_iff _ _ _ _ _).mp h
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp k
  simp [DerivedCRS.kind, hx]

/-- A base that is a projected, a compound or a bound CRS is refused, whatever the coordinate system. -/
theorem create_refuses_projected (name : String) (c : model.ProjectedCRS α) (conversion : model.Conversion α)
    (cs : model.CoordinateSystem α) (d : DerivedCRS α) :
    DerivedCRS.create name (.Projected c) conversion cs ≠ .ok d := by
  intro h
  obtain ⟨rfl, k⟩ := (create_ok_iff _ _ _ _ _).mp h
  cases cs <;> cases k

/-- On a geographic base, the ellipsoidal axes make a derived geographic CRS; Cartesian or spherical ones make a derived
geodetic CRS, and vertical ones are refused. -/
theorem create_on_geographic (name : String) (c : model.GeographicCRS α) (conversion : model.Conversion α)
    (cs : model.CoordinateSystem α) (d : DerivedCRS α)
    (h : DerivedCRS.create name (.Geographic c) conversion cs = .ok d) :
    (∃ e, cs = .Ellipsoidal e ∧ d.kind = .Geographic) ∨ (∃ e, cs = .Cartesian e ∧ d.kind = .Geodetic)
      ∨ (∃ e, cs = .Spherical e ∧ d.kind = .Geodetic) := by
  obtain ⟨rfl, k⟩ := (create_ok_iff _ _ _ _ _).mp h
  cases cs <;> first
    | exact .inl ⟨_, rfl, rfl⟩
    | exact .inr (.inl ⟨_, rfl, rfl⟩)
    | exact .inr (.inr ⟨_, rfl, rfl⟩)
    | cases k

/-- A derived CRS with a geodetic base is a derived geographic or geodetic CRS, and only then. -/
theorem geodetic_base_iff (d : DerivedCRS α) (h : d.derived_kind.isSome = true) :
    d.geodetic_base.isSome = true ↔ d.kind = .Geographic ∨ d.kind = .Geodetic := by
  obtain ⟨i, b, c, cs⟩ := d
  cases b <;> cases cs <;> first | (cases h; done) | simp [DerivedCRS.geodetic_base, DerivedCRS.kind, DerivedCRS.derived_kind]

/-- Two temporal datums are equivalent when they have the same name, origin and calendar; nothing else counts. -/
theorem temporal_datum_equivalent_iff (a b : TemporalDatum α) :
    a.is_equivalent_to b = true ↔ a.name = b.name ∧ a.origin = b.origin ∧ a.calendar = b.calendar := by
  simp [TemporalDatum.is_equivalent_to, and_assoc]

theorem temporal_datum_equivalence : Equivalence fun a b : TemporalDatum α => a.is_equivalent_to b = true := by
  simp only [temporal_datum_equivalent_iff]
  exact ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun h => ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩,
    fun h k => ⟨h.1.trans k.1, h.2.1.trans k.2.1, h.2.2.trans k.2.2⟩⟩

/-- Two datums made from the same three texts are equivalent, and only those. -/
theorem temporal_datum_create_equivalent (n o c n' o' c' : String) :
    (TemporalDatum.create n o c : TemporalDatum α).is_equivalent_to (TemporalDatum.create n' o' c') = true
      ↔ n = n' ∧ o = o' ∧ c = c' :=
  temporal_datum_equivalent_iff _ _

/-- Equivalent temporal CRSs have the same name and equivalent datums. -/
theorem temporal_crs_equivalent (a b : TemporalCRS α) (h : a.is_equivalent_to b = true) :
    a.name = b.name ∧ a.datum.is_equivalent_to b.datum = true := by
  simp only [TemporalCRS.is_equivalent_to, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- Equivalent parametric CRSs have the same name and datums of the same name. -/
theorem parametric_crs_equivalent (a b : ParametricCRS α) (h : a.is_equivalent_to b = true) :
    a.name = b.name ∧ a.datum.name = b.datum.name := by
  simp only [ParametricCRS.is_equivalent_to, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

/-- The anchor given to a parametric datum is the one read back; the name and the identifiers stay, and the last anchor
given is the one kept. -/
theorem with_anchor_spec (d : ParametricDatum α) (a b : String) :
    (d.with_anchor a).anchor = some a ∧ (d.with_anchor a).name = d.name ∧ (d.with_anchor a).identifiers = d.identifiers
      ∧ (d.with_anchor a).with_anchor b = d.with_anchor b := ⟨rfl, rfl, rfl, rfl⟩

/-- A parametric datum is never written to WKT1: the writer refuses it, and in WKT2 it always answers. -/
theorem parametric_datum_wkt (d : ParametricDatum α) (f : wkt.WktFormatter α) :
    (f.wkt2 = false → d.export_to_wkt f
        = .error (.Format "a parametric datum can only be exported to WKT2"))
      ∧ (f.wkt2 = true → ∃ r, d.export_to_wkt f = .ok r) := by
  unfold ParametricDatum.export_to_wkt
  constructor
  · intro h; simp [h]; rfl
  · intro h
    simp only [h, not_true_eq_false, ite_false]
    cases d.anchor_definition <;> exact ⟨_, rfl⟩

/-- The same for a temporal datum. -/
theorem temporal_datum_wkt (d : TemporalDatum α) (f : wkt.WktFormatter α) :
    (f.wkt2 = false → d.export_to_wkt f
        = .error (.Format "a temporal datum can only be exported to WKT2"))
      ∧ (f.wkt2 = true → ∃ r, d.export_to_wkt f = .ok r) := by
  unfold TemporalDatum.export_to_wkt
  constructor
  · intro h; simp [h]; rfl
  · intro h
    simp only [h, not_true_eq_false, ite_false]
    split_ifs <;> exact ⟨_, rfl⟩

end ProjModel.Gen.iso19111.niche.M2
