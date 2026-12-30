import ProjModel.Gen.iso19111.niche.s01
import ProjModel.Gen.iso19111.niche.s02

/-! # `src/iso19111/niche.rs`: what the constructors of the rare CRSs put in comes back by their getters -/

namespace ProjModel.S4Niche

open ProjModel Gen.iso19111 Gen.iso19111.model Gen.iso19111.niche

variable {α : Type} [Num α]

/-- By definition: a parametric CRS gives back its name, datum and coordinate system, and starts without identifier or domain;
those written in its record are the ones it gives. -/
theorem s4_parametric_crs (n : String) (d : ParametricDatum α) (s : ParametricCS α) (i : Identified α) :
    let c := ParametricCRS.create n d s
    c.name = n ∧ c.datum' = d ∧ c.coordinate_system' = s ∧ c.identifiers = #[] ∧ c.domains = #[] ∧
      c.identified = Identified.named n ∧
      ({ c with identified := i }.identifiers = i.identifiers ∧ { c with identified := i }.domains = i.domains ∧
        { c with identified := i }.name = i.name) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- By definition: a temporal CRS gives back its name, datum and coordinate system, and starts without identifier or domain;
those written in its record are the ones it gives. -/
theorem s4_temporal_crs (n : String) (d : TemporalDatum α) (s : TemporalCS α) (i : Identified α) :
    let c := TemporalCRS.create n d s
    c.name = n ∧ c.datum' = d ∧ c.coordinate_system' = s ∧ c.identifiers = #[] ∧ c.domains = #[] ∧
      c.identified = Identified.named n ∧
      ({ c with identified := i }.identifiers = i.identifiers ∧ { c with identified := i }.domains = i.domains ∧
        { c with identified := i }.name = i.name) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- By definition: the axis, and the kind of a temporal system, come back; both systems start with an empty name. -/
theorem s4_niche_cs (k : TemporalCsKind) (a : Axis α) :
    (TemporalCS.create k a).axis' = a ∧ (TemporalCS.create k a).kind' = k ∧
    (TemporalCS.create k a).identified = Identified.named "" ∧
    (ParametricCS.create a).axis' = a ∧ (ParametricCS.create a).identified = Identified.named "" :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- By definition: a parametric datum starts with its name alone; the anchor set comes back and nothing else changes. -/
theorem s4_parametric_datum (n : String) (d : ParametricDatum α) (a : String) :
    (ParametricDatum.create (α := α) n).identified = Identified.named n ∧
    (ParametricDatum.create (α := α) n).name = n ∧ (ParametricDatum.create (α := α) n).identifiers = #[] ∧
    (ParametricDatum.create (α := α) n).anchor_definition = none ∧
    (d.with_anchor a).anchor_definition = some a ∧ (d.with_anchor a).name = d.name ∧
    (d.with_anchor a).identifiers = d.identifiers ∧
    (d.with_anchor a).identified = { d.identified with anchor := some a } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- By definition: an engineering datum starts without an anchor; the anchor set comes back and nothing else changes. -/
theorem s4_engineering_datum (n : String) (d : EngineeringDatum α) (a : String) :
    (EngineeringDatum.create (α := α) n).anchor_definition = none ∧
    (d.with_anchor a).anchor_definition = some a ∧
    (d.with_anchor a).identified = { d.identified with anchor := some a } := ⟨rfl, rfl, rfl⟩

/-- By definition: a temporal datum gives back its name, its origin and its calendar, each in its place, without identifier. -/
theorem s4_temporal_datum (n o c : String) (i : Identified α) :
    let d := TemporalDatum.create (α := α) n o c
    d.name = n ∧ d.temporal_origin = o ∧ d.calendar' = c ∧ d.identifiers = #[] ∧
      { d with identified := i }.identifiers = i.identifiers := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A derived CRS is refused exactly when its base and its coordinate system make no kind of derived CRS; the one made holds its
base, conversion and coordinate system, the name, no identifier and no domain. -/
theorem s4_derived_crs (n : String) (b : Crs α) (v : Conversion α) (s : CoordinateSystem α) (i : Identified α) :
    ((∃ e, DerivedCRS.create n b v s = .error e) ↔
      DerivedCRS.derived_kind (α := α) ⟨Identified.named n, b, v, s⟩ = none) ∧
    ∀ c, DerivedCRS.create n b v s = .ok c →
      c.name = n ∧ c.base_crs = b ∧ c.deriving_conversion = v ∧ c.coordinate_system' = s ∧ c.identifiers = #[] ∧
        c.domains = #[] ∧ { c with identified := i }.identifiers = i.identifiers ∧
        { c with identified := i }.domains = i.domains := by
  unfold DerivedCRS.create
  rcases h : DerivedCRS.derived_kind (α := α) ⟨Identified.named n, b, v, s⟩ with _ | k
  · refine ⟨⟨fun _ => rfl, fun _ => ⟨.Invalid "the base CRS and the coordinate system do not make a derived CRS", ?_⟩⟩, fun c hc => ?_⟩
    · simp [h]; rfl
    · simp [h] at hc; cases hc
  · refine ⟨⟨fun ⟨e, he⟩ => ?_, fun h => by cases h⟩, fun c hc => ?_⟩
    · simp [h] at he; cases he
    · simp [h] at hc; cases hc; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- By definition: the unit asked for, of the parametric kind, without a code. -/
theorem s4_parametric_unit (n : String) (f : α) :
    parametric_unit n f = ⟨n, f, .Parametric, "", ""⟩ := rfl

end ProjModel.S4Niche
