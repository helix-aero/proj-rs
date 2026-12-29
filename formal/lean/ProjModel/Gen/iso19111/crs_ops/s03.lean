-- Written by formal/extract from src/iso19111/crs_ops.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.iso19111.crs_ops.s02
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.niche.s02

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

@[nospecialize] def Gen.iso19111.crs_ops.geodetic_anchor.once {α : Type} [Num α] (rec' : ∀ (crs : (Gen.iso19111.model.Crs α)), ((Option (Gen.iso19111.model.GeodeticReferenceFrame α)) × (Option (Gen.iso19111.model.DatumEnsemble α)))) (crs : (Gen.iso19111.model.Crs α)) : ((Option (Gen.iso19111.model.GeodeticReferenceFrame α)) × (Option (Gen.iso19111.model.DatumEnsemble α))) :=
  match crs with | Gen.iso19111.model.Crs.Geographic crs'1 => (Gen.iso19111.model.GeographicCRS.datum' (α := α) crs'1, Gen.iso19111.model.GeographicCRS.datum_ensemble (α := α) crs'1) | Gen.iso19111.model.Crs.Geodetic crs'2 => (Gen.iso19111.model.GeodeticCRS.datum (α := α) crs'2, Gen.iso19111.model.GeodeticCRS.datum_ensemble (α := α) crs'2) | Gen.iso19111.model.Crs.Projected crs'3 => (Gen.iso19111.crs_ops.anchor_of_geodetic (α := α)) (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) crs'3) | Gen.iso19111.model.Crs.DerivedProjected crs'4 => (Gen.iso19111.crs_ops.anchor_of_geodetic (α := α)) (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) (Gen.iso19111.model.DerivedProjectedCRS.base_crs (α := α) crs'4)) | Gen.iso19111.model.Crs.Derived crs'5 => (rec') (Gen.iso19111.niche.DerivedCRS.base_crs (α := α) crs'5) | Gen.iso19111.model.Crs.Compound crs'6 => (((Gen.iso19111.model.CompoundCRS.components' (α := α) crs'6).map (rec')).find? (fun ((datum, ensemble) : ((Option (Gen.iso19111.model.GeodeticReferenceFrame α)) × (Option (Gen.iso19111.model.DatumEnsemble α)))) => datum.isSome || ensemble.isSome)).getD (none, none) | Gen.iso19111.model.Crs.Bound crs'7 => (rec') (Gen.iso19111.model.BoundCRS.source_crs (α := α) crs'7) | _ => (none, none)

@[nospecialize] def Gen.iso19111.crs_ops.geodetic_anchor.deep {α : Type} [Num α] (n : Nat) : ∀ (crs : (Gen.iso19111.model.Crs α)), ((Option (Gen.iso19111.model.GeodeticReferenceFrame α)) × (Option (Gen.iso19111.model.DatumEnsemble α))) :=
  match n with
  | 0 => fun crs => default
  | n + 1 => fun crs => Gen.iso19111.crs_ops.geodetic_anchor.once (α := α) (Gen.iso19111.crs_ops.geodetic_anchor.deep (α := α) n) crs

@[nospecialize] def Gen.iso19111.crs_ops.geodetic_anchor {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : ((Option (Gen.iso19111.model.GeodeticReferenceFrame α)) × (Option (Gen.iso19111.model.DatumEnsemble α))) :=
  Gen.iso19111.crs_ops.geodetic_anchor.once (α := α) (Gen.iso19111.crs_ops.geodetic_anchor.deep (α := α) Rs.loopFuel) crs

@[nospecialize] def Gen.iso19111.crs_ops.named_wgs84 {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) : Bool :=
  (let (datum, ensemble) := (Gen.iso19111.crs_ops.geodetic_anchor (α := α)) crs; ((Option.map (fun (datum'1 : (Gen.iso19111.model.GeodeticReferenceFrame α)) => decide ((Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) datum'1) = "World Geodetic System 1984")) datum).getD false) || ((Option.map (fun (ensemble'2 : (Gen.iso19111.model.DatumEnsemble α)) => decide ((Gen.iso19111.model.DatumEnsemble.name (α := α) ensemble'2) = "World Geodetic System 1984 ensemble")) ensemble).getD false))

end ProjModel
