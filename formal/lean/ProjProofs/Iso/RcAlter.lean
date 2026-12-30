import ProjProofs.LemmasC
import ProjModel.Gen.iso19111.crs_ops.s03
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.bound.s02
import ProjModel.Gen.iso19111.model.s04
import ProjModel.Gen.iso19111.bound.s03

/-! # `alter_geodetic_crs`, and three readers of the geographic system that agree -/

set_option linter.unusedSimpArgs false

namespace ProjModel.Gen.iso19111.model.Crs

open LotC

/-- Geographic, geodetic, projected and derived projected systems: those with one geodetic system in them. -/
inductive HasGeodetic : Crs ℝ → Prop
  | geographic (g) : HasGeodetic (.Geographic g)
  | geodetic (g) : HasGeodetic (.Geodetic g)
  | projected (p) : HasGeodetic (.Projected p)
  | derived (p) : HasGeodetic (.DerivedProjected p)

theorem alter_geodetic_anchor (c : Crs ℝ) (h : HasGeodetic c) (g : GeodeticCRS ℝ) :
    crs_ops.geodetic_anchor (c.alter_geodetic_crs g) = (g.datum, g.datum_ensemble) := by
  cases h <;> cases g <;> rfl

/-- Altered twice, a system is as altered once with the last geodetic system given. -/
theorem alter_geodetic_twice (c : Crs ℝ) (h : HasGeodetic c) (g g' : GeodeticCRS ℝ) :
    (c.alter_geodetic_crs g).alter_geodetic_crs g' = c.alter_geodetic_crs g' := by
  cases h <;> cases g <;> rfl

theorem extract_geographic_deep (n : ℕ) : ∀ (c : Crs ℝ) (g : GeographicCRS ℝ), bound.extract_geographic.deep n c = some g →
    extract_geographic_crs.deep n c = some g := by
  induction n with
  | zero => intro c g h; cases h
  | succ n ih =>
    intro c g h
    change bound.extract_geographic.once _ c = some g at h
    show extract_geographic_crs.once _ c = some g
    cases c with
    | Bound b => exact ih _ _ h
    | Geographic x => exact h
    | Geodetic x => cases x <;> exact h
    | Projected p => exact h
    | _ => cases h

/-- When the reader of `bound.rs` finds a geographic system, `extract_geographic_crs` finds the same one. -/
theorem extract_geographic_agree (c : Crs ℝ) (g : GeographicCRS ℝ) (h : bound.extract_geographic c = some g) : c.extract_geographic_crs = some g :=
  extract_geographic_deep (Rs.loopFuel + 1) c g h

/-- Compounds are left out: their anchor is that of the first component that has one. -/
inductive Alone : Crs ℝ → Prop
  | geographic (g) : Alone (.Geographic g)
  | geodetic (g) : Alone (.Geodetic g)
  | projected (p) : Alone (.Projected p)
  | derivedProjected (p) : Alone (.DerivedProjected p)
  | derived (d) : Alone (niche.DerivedCRS.base_crs d) → Alone (.Derived d)
  | bound (b : BoundCRS ℝ) : Alone b.source_crs → Alone (.Bound b)

theorem anchor_of_geographic_deep (n : ℕ) : ∀ (c : Crs ℝ) (g : GeographicCRS ℝ), Alone c → extract_geographic_crs.deep n c = some g →
    crs_ops.geodetic_anchor.deep n c = (g.datum, g.datum_ensemble) := by
  induction n with
  | zero => intro c g _ h; cases h
  | succ n ih =>
    have held (r) (p : ProjectedCRS ℝ) (g : GeographicCRS ℝ) (h : extract_geographic_crs.once r (.Projected p) = some g) :
        crs_ops.anchor_of_geodetic p.base_crs = (g.datum, g.datum_ensemble) := by
      cases p with
      | mk i base c s => cases base <;> cases h; rfl
    intro c g a h
    change extract_geographic_crs.once _ c = some g at h
    show crs_ops.geodetic_anchor.once _ c = _
    cases a with
    | geographic x => cases h; rfl
    | geodetic x => cases x <;> first | (cases h; rfl) | cases h
    | projected p => exact held _ p g h
    | derivedProjected p =>
      cases n with
      | zero => cases h
      | succ n => exact held (extract_geographic_crs.deep n) p.base g h
    | derived d a =>
      by_cases k : d.kind = niche.DerivedKind.Geographic
      · simp only [extract_geographic_crs.once, if_pos k] at h
        exact ih _ _ a h
      · simp only [extract_geographic_crs.once, if_neg k] at h
        cases h
    | bound b a => exact ih _ _ a h

/-- The datum of the geographic system extracted from a system is the anchor `geodetic_anchor` gives for that system. -/
theorem anchor_of_geographic (c : Crs ℝ) (g : GeographicCRS ℝ) (a : Alone c) (h : c.extract_geographic_crs = some g) :
    crs_ops.geodetic_anchor c = (g.datum, g.datum_ensemble) :=
  anchor_of_geographic_deep (Rs.loopFuel + 1) c g a h

end ProjModel.Gen.iso19111.model.Crs
