-- Written by formal/extract from src/crs.rs, src/engine.rs, src/iso19111/bound.rs, src/iso19111/bound_ops.rs, src/iso19111/compound.rs, src/iso19111/coordinate_metadata.rs, src/iso19111/crs_ops.rs, src/iso19111/derived.rs, src/iso19111/engineering.rs, src/iso19111/factory.rs, src/iso19111/geodetic_ops.rs, src/iso19111/json.rs, src/iso19111/json_read.rs, src/iso19111/model.rs, src/iso19111/projstring.rs, src/iso19111/select.rs, src/iso19111/transform_export.rs, src/iso19111/wkt_import.rs, src/projections/interrupted.rs, src/projections/legacy.rs, src/projections/mod.rs, src/projections/nkg.rs, src/projections/ob_tran.rs. Do not edit.
import ProjModel.World
import ProjModel.Gen.context.s01
import ProjModel.Gen.crs.s00
import ProjModel.Gen.crs.s01
import ProjModel.Gen.crs.s02
import ProjModel.Gen.crs.s06
import ProjModel.Gen.crs.s07
import ProjModel.Gen.crs_text
import ProjModel.Gen.ellipsoid
import ProjModel.Gen.engine.datum_ops.s01
import ProjModel.Gen.engine.datum_ops.s03
import ProjModel.Gen.engine.framed.s02
import ProjModel.Gen.engine.legacy.s00
import ProjModel.Gen.engine.legacy.s02
import ProjModel.Gen.engine.nkg.s00
import ProjModel.Gen.engine.nkg.s01
import ProjModel.Gen.engine.nkg.s03
import ProjModel.Gen.engine.nkg.s08
import ProjModel.Gen.engine.plan.s02
import ProjModel.Gen.engine.s00
import ProjModel.Gen.engine.s01
import ProjModel.Gen.engine.s02
import ProjModel.Gen.engine.s03
import ProjModel.Gen.engine.s04
import ProjModel.Gen.errno
import ProjModel.Gen.error
import ProjModel.Gen.iso19111.bound.s02
import ProjModel.Gen.iso19111.bound.s03
import ProjModel.Gen.iso19111.bound.s04
import ProjModel.Gen.iso19111.bound.s05
import ProjModel.Gen.iso19111.bound_export.s05
import ProjModel.Gen.iso19111.bound_import.s02
import ProjModel.Gen.iso19111.bound_import.s03
import ProjModel.Gen.iso19111.bound_import.s04
import ProjModel.Gen.iso19111.bound_ops.s02
import ProjModel.Gen.iso19111.bound_ops.s03
import ProjModel.Gen.iso19111.bound_ops.s04
import ProjModel.Gen.iso19111.bound_ops.s09
import ProjModel.Gen.iso19111.buildop.s00
import ProjModel.Gen.iso19111.buildop.s02
import ProjModel.Gen.iso19111.buildop.s11
import ProjModel.Gen.iso19111.compound.s00
import ProjModel.Gen.iso19111.compound.s02
import ProjModel.Gen.iso19111.compound.s03
import ProjModel.Gen.iso19111.compound.s04
import ProjModel.Gen.iso19111.compound.s05
import ProjModel.Gen.iso19111.compound.s06
import ProjModel.Gen.iso19111.compound.s10
import ProjModel.Gen.iso19111.compound.s12
import ProjModel.Gen.iso19111.coordinate_metadata.s02
import ProjModel.Gen.iso19111.coordinate_metadata.s05
import ProjModel.Gen.iso19111.crs_ops.s00
import ProjModel.Gen.iso19111.crs_ops.s05
import ProjModel.Gen.iso19111.derived.s03
import ProjModel.Gen.iso19111.derived.s04
import ProjModel.Gen.iso19111.equiv.s00
import ProjModel.Gen.iso19111.equiv.s02
import ProjModel.Gen.iso19111.equiv.s04
import ProjModel.Gen.iso19111.esri_parammap.s00
import ProjModel.Gen.iso19111.esri_parammap.s02
import ProjModel.Gen.iso19111.factory.s00
import ProjModel.Gen.iso19111.factory.s01
import ProjModel.Gen.iso19111.factory.s02
import ProjModel.Gen.iso19111.factory.s03
import ProjModel.Gen.iso19111.factory.s04
import ProjModel.Gen.iso19111.factory.s05
import ProjModel.Gen.iso19111.factory.s06
import ProjModel.Gen.iso19111.factory.s09
import ProjModel.Gen.iso19111.factory.s10
import ProjModel.Gen.iso19111.geodetic_ops.s00
import ProjModel.Gen.iso19111.geodetic_ops.s02
import ProjModel.Gen.iso19111.geodetic_ops.s03
import ProjModel.Gen.iso19111.geodetic_ops.s04
import ProjModel.Gen.iso19111.identify.s02
import ProjModel.Gen.iso19111.json.s00
import ProjModel.Gen.iso19111.json.s01
import ProjModel.Gen.iso19111.json.s02
import ProjModel.Gen.iso19111.json.s03
import ProjModel.Gen.iso19111.json.s04
import ProjModel.Gen.iso19111.json.s06
import ProjModel.Gen.iso19111.json_read.s00
import ProjModel.Gen.iso19111.json_read.s01
import ProjModel.Gen.iso19111.json_read.s02
import ProjModel.Gen.iso19111.json_read.s04
import ProjModel.Gen.iso19111.json_read.s05
import ProjModel.Gen.iso19111.json_read.s06
import ProjModel.Gen.iso19111.model.s00
import ProjModel.Gen.iso19111.model.s01
import ProjModel.Gen.iso19111.model.s02
import ProjModel.Gen.iso19111.model.s03
import ProjModel.Gen.iso19111.model.s04
import ProjModel.Gen.iso19111.model.s05
import ProjModel.Gen.iso19111.model.s08
import ProjModel.Gen.iso19111.model.s09
import ProjModel.Gen.iso19111.model.s10
import ProjModel.Gen.iso19111.model.s11
import ProjModel.Gen.iso19111.niche.s00
import ProjModel.Gen.iso19111.niche.s02
import ProjModel.Gen.iso19111.parammap.s01
import ProjModel.Gen.iso19111.pipeline.s00
import ProjModel.Gen.iso19111.pipeline.s01
import ProjModel.Gen.iso19111.proj_crs.s05
import ProjModel.Gen.iso19111.projfam.s05
import ProjModel.Gen.iso19111.projstring.s00
import ProjModel.Gen.iso19111.projstring.s01
import ProjModel.Gen.iso19111.projstring.s02
import ProjModel.Gen.iso19111.projstring.s04
import ProjModel.Gen.iso19111.projstring.s06
import ProjModel.Gen.iso19111.search_cache.s02
import ProjModel.Gen.iso19111.select.s00
import ProjModel.Gen.iso19111.select.s02
import ProjModel.Gen.iso19111.select.s04
import ProjModel.Gen.iso19111.select.s08
import ProjModel.Gen.iso19111.shared.s02
import ProjModel.Gen.iso19111.transform_export.s00
import ProjModel.Gen.iso19111.transform_export.s01
import ProjModel.Gen.iso19111.transform_export.s02
import ProjModel.Gen.iso19111.transform_export.s03
import ProjModel.Gen.iso19111.transform_export.s04
import ProjModel.Gen.iso19111.transform_export.s05
import ProjModel.Gen.iso19111.transform_export.s09
import ProjModel.Gen.iso19111.wkt.s00
import ProjModel.Gen.iso19111.wkt_grammar.s02
import ProjModel.Gen.iso19111.wkt_import.niche.s02
import ProjModel.Gen.iso19111.wkt_import.s00
import ProjModel.Gen.iso19111.wkt_import.s01
import ProjModel.Gen.iso19111.wkt_import.s02
import ProjModel.Gen.iso19111.wkt_import.s03
import ProjModel.Gen.iso19111.wkt_import.s04
import ProjModel.Gen.iso19111.wkt_import.s05
import ProjModel.Gen.iso19111.wkt_import.s11
import ProjModel.Gen.log_channel
import ProjModel.Gen.network.s00
import ProjModel.Gen.outside.s00
import ProjModel.Gen.proj.s00
import ProjModel.Gen.proj.s01
import ProjModel.Gen.proj_words
import ProjModel.Gen.projdb.s01
import ProjModel.Gen.projections.adams.s02
import ProjModel.Gen.projections.aea.s02
import ProjModel.Gen.projections.aeqd.s02
import ProjModel.Gen.projections.affine.s02
import ProjModel.Gen.projections.airocean.s02
import ProjModel.Gen.projections.airy.s02
import ProjModel.Gen.projections.axisswap.s02
import ProjModel.Gen.projections.bipc.s02
import ProjModel.Gen.projections.bonne.s02
import ProjModel.Gen.projections.calcofi.s02
import ProjModel.Gen.projections.cass.s02
import ProjModel.Gen.projections.ccon.s02
import ProjModel.Gen.projections.cea.s02
import ProjModel.Gen.projections.chamb.s02
import ProjModel.Gen.projections.col_urban.s02
import ProjModel.Gen.projections.conversions.s02
import ProjModel.Gen.projections.ellip.s02
import ProjModel.Gen.projections.eqc.s02
import ProjModel.Gen.projections.eqdc.s02
import ProjModel.Gen.projections.geos.s02
import ProjModel.Gen.projections.gnom.s02
import ProjModel.Gen.projections.gridshift.s10
import ProjModel.Gen.projections.guyou.s02
import ProjModel.Gen.projections.healpix.s02
import ProjModel.Gen.projections.hourglass.s02
import ProjModel.Gen.projections.imw_p.s02
import ProjModel.Gen.projections.interrupt.s02
import ProjModel.Gen.projections.interrupted.s00
import ProjModel.Gen.projections.interrupted.s01
import ProjModel.Gen.projections.interrupted.s02
import ProjModel.Gen.projections.interrupted.s03
import ProjModel.Gen.projections.krovak.s02
import ProjModel.Gen.projections.labrd.s02
import ProjModel.Gen.projections.laea.s02
import ProjModel.Gen.projections.lagrng.s02
import ProjModel.Gen.projections.lcca.s02
import ProjModel.Gen.projections.misc.s02
import ProjModel.Gen.projections.mod_ster.s02
import ProjModel.Gen.projections.models.s14
import ProjModel.Gen.projections.more.s02
import ProjModel.Gen.projections.nsper.s02
import ProjModel.Gen.projections.nzmg.s02
import ProjModel.Gen.projections.ob_tran.s00
import ProjModel.Gen.projections.ob_tran.s01
import ProjModel.Gen.projections.ob_tran.s03
import ProjModel.Gen.projections.ocea.s02
import ProjModel.Gen.projections.oea.s02
import ProjModel.Gen.projections.omerc.s02
import ProjModel.Gen.projections.ortho.s02
import ProjModel.Gen.projections.patterson.s02
import ProjModel.Gen.projections.peirce.s02
import ProjModel.Gen.projections.polyhedral.s02
import ProjModel.Gen.projections.qsc.s02
import ProjModel.Gen.projections.robin.s02
import ProjModel.Gen.projections.rouss.s02
import ProjModel.Gen.projections.s2.s02
import ProjModel.Gen.projections.sch.s02
import ProjModel.Gen.projections.simple.s02
import ProjModel.Gen.projections.som.s02
import ProjModel.Gen.projections.sphere2.s02
import ProjModel.Gen.projections.sphere3.s02
import ProjModel.Gen.projections.sphere_ops.s02
import ProjModel.Gen.projections.spheroid.s02
import ProjModel.Gen.projections.spilhaus.s02
import ProjModel.Gen.projections.stere.s02
import ProjModel.Gen.projections.sterea.s02
import ProjModel.Gen.projections.tmerczoned.s02
import ProjModel.Gen.projections.topocentric.s02
import ProjModel.Gen.projections.tpeqd.s02
import ProjModel.Gen.tmerc.s00

set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option match.ignoreUnusedAlts true

namespace ProjModel

set_option genInjectivity false in
set_option genSizeOf false in
structure Gen.crs.ignf_definition.Cycle0 (α : Type) [Num α] where
  crs_ignf_definition : ∀ (code : String), (Except Gen.engine.CreateError String)
  crs_init_definition : ∀ (spec : String), (Except Gen.engine.CreateError String)
  engine_Operation_create : ∀ (definition : String), (Except Gen.engine.CreateError (Gen.engine.Operation α))
  engine_Operation_create_keeping_unknown : ∀ (definition : String), (Except Gen.engine.CreateError (Gen.engine.Operation α))
  engine_Operation_create_with : ∀ (definition : String) (datum : Gen.engine.DatumMode) (over : Gen.proj.ForceOver) (unknown : Gen.engine.UnknownKeys), (Except Gen.engine.CreateError (Gen.engine.Operation α))
  engine_build_pipeline : ∀ (definition : String) (over : Gen.proj.ForceOver) (unknown : Gen.engine.UnknownKeys), (Except Gen.engine.CreateError (Gen.engine.Pipeline α))
  engine_build_step : ∀ (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)), (Except Gen.engine.CreateError (Gen.engine.Step α))
  engine_expand_init : ∀ (params : Gen.engine.Params), (Except Gen.engine.CreateError Gen.engine.Params)
  engine_finish_step : ∀ (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) (unknown : Gen.engine.UnknownKeys), (Except Gen.engine.CreateError (Gen.engine.Step α))
  engine_prepare_params : ∀ (params : Gen.engine.Params), (Except Gen.engine.CreateError Gen.engine.Params)
  engine_legacy_datum_cart : ∀ (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)), (Except Gen.engine.CreateError (Option (Gen.engine.legacy.DatumCart α)))
  engine_legacy_open' : ∀ (definition : String), (Except Gen.engine.CreateError (Gen.engine.Step α))
  engine_legacy_wrap : ∀ (name : String) (inner : (Gen.engine.Step α)) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)), (Except Gen.engine.CreateError (Gen.engine.Step α))
  engine_nkg_bake : ∀ (link : (Gen.engine.nkg.Link α)), (Except Gen.engine.CreateError (Gen.engine.nkg.Baked α))
  engine_nkg_build : ∀ (name : String) (params : Gen.engine.Params) (u_frame : (Gen.engine.Frame α)), (Except Gen.engine.CreateError (Option (Gen.engine.Step α)))
  engine_nkg_chain_from : ∀ (links : (Array (Gen.engine.nkg.Link α))), (Except Gen.engine.CreateError (Gen.engine.Step α))
  engine_nkg_from_code : ∀ (code : String), (Except Gen.engine.CreateError (Gen.engine.Step α))
  engine_nkg_from_definition : ∀ (definition : String), (Except Gen.engine.CreateError (Option (Gen.engine.Step α)))
  iso19111_bound_candidate_operations : ∀ (db : (Gen.iso19111.factory.DatabaseContext α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (authority : String) (area : (Option (Gen.iso19111.model.ObjectDomain α))), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_bound_compound_bound : ∀ (compound : (Gen.iso19111.model.CompoundCRS α)) (db : (Gen.iso19111.factory.DatabaseContext α)), (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Crs α)))
  iso19111_bound_geodetic_extent : ∀ (crs : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)), (Option (Gen.iso19111.model.ObjectDomain α))
  iso19111_bound_horizontal_bound : ∀ (crs : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (authority : String), (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Crs α)))
  iso19111_bound_resolved_domains : ∀ (crs : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)), (Option (Array (Gen.iso19111.model.ObjectDomain α)))
  iso19111_bound_vertical_bound : ∀ (vertical : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (authority : String), (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Crs α)))
  iso19111_bound_ops_bound_candidates : ∀ (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Except Gen.iso19111.model.FactoryError (Option (Array (Gen.iso19111.model.CoordinateOperation α))))
  iso19111_bound_ops_bound_of_spherical_planetocentric : ∀ (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (bound : (Gen.iso19111.model.BoundCRS α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_bound_ops_bound_to_bound : ∀ (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (source_bound : (Gen.iso19111.model.BoundCRS α)) (target : (Gen.iso19111.model.Crs α)) (target_bound : (Gen.iso19111.model.BoundCRS α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_bound_ops_bound_to_compound : ∀ (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (bound_src : (Gen.iso19111.model.BoundCRS α)) (target : (Gen.iso19111.model.Crs α)) (compound_dst : (Gen.iso19111.model.CompoundCRS α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_bound_ops_bound_to_geod : ∀ (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (geodetic : (Gen.iso19111.model.GeodeticCRS α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_bound_ops_bound_to_geog : ∀ (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (bound : (Gen.iso19111.model.BoundCRS α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_bound_ops_bound_to_vertical : ∀ (factory : Gen.iso19111.factory.CoordinateOperationFactory) (bound : (Gen.iso19111.model.BoundCRS α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_bound_ops_concatenate : ∀ (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Option (Gen.iso19111.model.CoordinateOperation α))
  iso19111_bound_ops_intermediate_operation : ∀ (factory : Gen.iso19111.factory.CoordinateOperationFactory) (base_geog : (Gen.iso19111.model.Crs α)) (transformation : (Gen.iso19111.model.CoordinateOperation α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_bound_ops_skip_horizontal_transformation : ∀ (firsts : (Array (Gen.iso19111.model.CoordinateOperation α))) (hub : (Gen.iso19111.model.Crs α)) (hub_geog : (Gen.iso19111.model.GeographicCRS α)) (geog_dst : (Gen.iso19111.model.GeographicCRS α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_compound_bound_cancels : ∀ (horizontal : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (interpolation : (Gen.iso19111.model.GeographicCRS α)), Bool
  iso19111_compound_bound_compound_to_geog3d : ∀ (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_compound_bound_horizontal_and_vertical_to_other_datum : ∀ (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Except Gen.iso19111.model.FactoryError (Option (Array (Gen.iso19111.model.CoordinateOperation α))))
  iso19111_compound_chain : ∀ (steps : (Array (Gen.iso19111.model.CoordinateOperation α))) (extent : (Option (Gen.iso19111.model.ObjectDomain α))), (Gen.iso19111.model.CoordinateOperation α)
  iso19111_compound_combine : ∀ (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (horizontal : (Gen.iso19111.model.CoordinateOperation α)) (vertical : (Gen.iso19111.model.CoordinateOperation α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Option (Gen.iso19111.model.CoordinateOperation α))
  iso19111_compound_compound_horizontal_vertical : ∀ (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (horizontal : (Gen.iso19111.model.Crs α)) (vertical : (Gen.iso19111.model.Crs α)) (geog_src : (Gen.iso19111.model.GeographicCRS α)) (geog_dst : (Gen.iso19111.model.GeographicCRS α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_compound_compound_point_motion : ∀ (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_compound_compound_to_compound : ∀ (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_compound_compound_to_geog3d : ∀ (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_compound_compute_metadata : ∀ (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Option (Gen.iso19111.model.CoordinateOperation α))
  iso19111_compound_compute_metadata_unchecked : ∀ (operations : (Array (Gen.iso19111.model.CoordinateOperation α))), (Gen.iso19111.model.CoordinateOperation α)
  iso19111_compound_concatenate_vertical_steps : ∀ (steps : (Array (Gen.iso19111.model.CoordinateOperation α))) (vertical : (Gen.iso19111.model.Crs α)) (geog : (Gen.iso19111.model.GeographicCRS α)), (Gen.iso19111.model.CoordinateOperation α)
  iso19111_compound_derived_horizontal_to_geog : ∀ (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (base : (Gen.iso19111.model.Crs α)) (vertical : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_compound_geog_to_compound : ∀ (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_compound_geog_to_vertical_alternative : ∀ (factory : Gen.iso19111.factory.CoordinateOperationFactory) (geog : (Gen.iso19111.model.Crs α)) (vertical : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (extents : (Gen.iso19111.factory.SortExtents α)), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_compound_geog_to_vertical_intermediate : ∀ (factory : Gen.iso19111.factory.CoordinateOperationFactory) (geog : (Gen.iso19111.model.Crs α)) (vertical : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_compound_geoid_vertical : ∀ (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_compound_geoid_vertical_non_metre : ∀ (vertical : (Gen.iso19111.model.VerticalCRS α)) (geog : (Gen.iso19111.model.GeographicCRS α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_compound_geoid_vertical_non_metre_geographic : ∀ (vertical : (Gen.iso19111.model.VerticalCRS α)) (geog : (Gen.iso19111.model.GeographicCRS α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_compound_get_accuracy : ∀ (operation : (Gen.iso19111.model.CoordinateOperation α)), α
  iso19111_compound_get_accuracy_of_steps : ∀ (operations : (Array (Gen.iso19111.model.CoordinateOperation α))), α
  iso19111_compound_horiz_vertical_horiz_checked : ∀ (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (first : (Gen.iso19111.model.CoordinateOperation α)) (vertical : (Gen.iso19111.model.CoordinateOperation α)) (last : (Gen.iso19111.model.CoordinateOperation α)) (interpolation : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Option (Gen.iso19111.model.CoordinateOperation α))
  iso19111_compound_horizontal_null_vertical : ∀ (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (horizontal : (Gen.iso19111.model.CoordinateOperation α)) (vertical : (Gen.iso19111.model.CoordinateOperation α)) (interpolation : (Gen.iso19111.model.Crs α)), (Option (Gen.iso19111.model.CoordinateOperation α))
  iso19111_compound_horizontal_only : ∀ (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (horizontal : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_compound_interpolation_geographic : ∀ (operation : (Gen.iso19111.model.CoordinateOperation α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))), (Option (Gen.iso19111.model.GeographicCRS α))
  iso19111_compound_interpolation_geographic_2d : ∀ (operation : (Gen.iso19111.model.CoordinateOperation α)), (Option (Gen.iso19111.model.GeographicCRS α))
  iso19111_compound_interpolation_legs : ∀ (factory : Gen.iso19111.factory.CoordinateOperationFactory) (horizontal : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (interpolation : (Gen.iso19111.model.GeographicCRS α)) (geog_dst : (Gen.iso19111.model.GeographicCRS α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Except Gen.iso19111.model.FactoryError ((Array (Gen.iso19111.model.CoordinateOperation α)) × (Array (Gen.iso19111.model.CoordinateOperation α))))
  iso19111_compound_is_noop : ∀ (operation : (Gen.iso19111.model.CoordinateOperation α)), Bool
  iso19111_compound_model_operations : ∀ (vertical_metre : (Gen.iso19111.model.VerticalCRS α)) (geog : (Gen.iso19111.model.GeographicCRS α)) (model : (Gen.iso19111.model.GeoidModel α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_compound_nad83_csrs_v7_epoch_hack : ∀ (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (horizontal : (Gen.iso19111.model.Crs α)) (vertical : (Gen.iso19111.model.Crs α)) (geog_dst : (Gen.iso19111.model.GeographicCRS α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Except Gen.iso19111.model.FactoryError (Option (Array (Gen.iso19111.model.CoordinateOperation α))))
  iso19111_compound_proj_based_horiz_vertical : ∀ (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (horizontal : (Gen.iso19111.model.CoordinateOperation α)) (vertical : (Gen.iso19111.model.CoordinateOperation α)) (geog_dst : (Gen.iso19111.model.GeographicCRS α)), (Option (Gen.iso19111.model.CoordinateOperation α))
  iso19111_compound_proj_based_horiz_vertical_horiz : ∀ (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (first : (Gen.iso19111.model.CoordinateOperation α)) (vertical : (Gen.iso19111.model.CoordinateOperation α)) (last : (Gen.iso19111.model.CoordinateOperation α)) (interpolation : (Gen.iso19111.model.Crs α)), (Option (Gen.iso19111.model.CoordinateOperation α))
  iso19111_compound_proj_based_operation : ∀ (name : String) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (steps : (Array (Gen.iso19111.model.CoordinateOperation α))) (accuracy : (Option α)) (proj_based : (Gen.iso19111.model.ProjBased α)), (Option (Gen.iso19111.model.CoordinateOperation α))
  iso19111_compound_proj_geoid_operation : ∀ (vertical : (Gen.iso19111.model.VerticalCRS α)) (geog : (Gen.iso19111.model.GeographicCRS α)) (model : (Gen.iso19111.model.GeoidModel α)) (grid : String) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_compound_promote_with_axis : ∀ (geographic : (Gen.iso19111.model.GeographicCRS α)) (height : (Option (Gen.iso19111.model.Axis α))), (Gen.iso19111.model.GeographicCRS α)
  iso19111_compound_through_crs : ∀ (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (interm : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (res : (Array (Gen.iso19111.model.CoordinateOperation α))), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_compound_two_steps : ∀ (ops1 : (Array (Gen.iso19111.model.CoordinateOperation α))) (ops2 : (Array (Gen.iso19111.model.CoordinateOperation α))) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (res : (Array (Gen.iso19111.model.CoordinateOperation α))) (best : (α × Int)), ((Array (Gen.iso19111.model.CoordinateOperation α)) × (α × Int))
  iso19111_compound_vertical_geog_fallback : ∀ (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_compound_vertical_pivot : ∀ (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_compound_vertical_to_geog_candidates : ∀ (factory : Gen.iso19111.factory.CoordinateOperationFactory) (vertical : (Gen.iso19111.model.Crs α)) (vertical_crs : (Gen.iso19111.model.VerticalCRS α)) (geographic : (Gen.iso19111.model.Crs α)) (horizontal : (Gen.iso19111.model.GeographicCRS α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_coordinate_metadata_CoordinateMetadata_checked : ∀ (crs : (Gen.iso19111.model.Crs α)) (epoch : α) (db : (Option (Gen.iso19111.factory.DatabaseContext α))), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.coordinate_metadata.CoordinateMetadata α))
  iso19111_coordinate_metadata_CoordinateMetadata_create : ∀ (crs : (Gen.iso19111.model.Crs α)) (epoch : α) (db : (Gen.iso19111.factory.DatabaseContext α)), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.coordinate_metadata.CoordinateMetadata α))
  iso19111_coordinate_metadata_CoordinateMetadata_create_without_database : ∀ (crs : (Gen.iso19111.model.Crs α)) (epoch : α), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.coordinate_metadata.CoordinateMetadata α))
  iso19111_coordinate_metadata_has_point_motion : ∀ (crs : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)), (Except Gen.iso19111.model.FactoryError Bool)
  iso19111_crs_ops_demote_bound : ∀ (crs : (Gen.iso19111.model.BoundCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))), (Gen.iso19111.model.Crs α)
  iso19111_crs_ops_demote_derived_geographic : ∀ (crs : (Gen.iso19111.niche.DerivedCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))), (Gen.iso19111.model.Crs α)
  iso19111_crs_ops_demote_operation : ∀ (operation : (Gen.iso19111.model.CoordinateOperation α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))), (Gen.iso19111.model.CoordinateOperation α)
  iso19111_crs_ops_promote_bound : ∀ (crs : (Gen.iso19111.model.BoundCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))), (Gen.iso19111.model.Crs α)
  iso19111_crs_ops_promote_derived_geographic : ∀ (crs : (Gen.iso19111.niche.DerivedCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))), (Gen.iso19111.model.Crs α)
  iso19111_crs_ops_promote_operation : ∀ (operation : (Gen.iso19111.model.CoordinateOperation α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))), (Gen.iso19111.model.CoordinateOperation α)
  iso19111_derived_derived_candidates : ∀ (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Except Gen.iso19111.model.FactoryError (Option (Array (Gen.iso19111.model.CoordinateOperation α))))
  iso19111_derived_derived_to : ∀ (factory : Gen.iso19111.factory.CoordinateOperationFactory) (conversion : (Gen.iso19111.model.Conversion α)) (base : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_engineering_engineering_operations : ∀ (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (extents : (Gen.iso19111.factory.SortExtents α)), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_engineering_through_registered_crs : ∀ (factory : Gen.iso19111.factory.CoordinateOperationFactory) (engineering : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (extents : (Gen.iso19111.factory.SortExtents α)), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_factory_AuthorityFactory_collect_geodetic_crs : ∀ (self : (Gen.iso19111.factory.AuthorityFactory α)) (sql : String) (params : (Array String)), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.GeodeticCRS α)))
  iso19111_factory_AuthorityFactory_concatenated : ∀ (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) (grids : Gen.iso19111.factory.AlternativeGridNames), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.ConcatenatedOperation α))
  iso19111_factory_AuthorityFactory_create_compound_crs : ∀ (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CompoundCRS α))
  iso19111_factory_AuthorityFactory_create_conversion : ∀ (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α))
  iso19111_factory_AuthorityFactory_create_coordinate_metadata : ∀ (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.coordinate_metadata.CoordinateMetadata α))
  iso19111_factory_AuthorityFactory_create_coordinate_operation : ∀ (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) (grids : Gen.iso19111.factory.AlternativeGridNames), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateOperation α))
  iso19111_factory_AuthorityFactory_create_coordinate_operation_typed : ∀ (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) (concatenated : Gen.iso19111.factory.ConcatenatedSteps) (grids : Gen.iso19111.factory.AlternativeGridNames) (type_hint : String), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateOperation α))
  iso19111_factory_AuthorityFactory_create_coordinate_reference_system : ∀ (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α))
  iso19111_factory_AuthorityFactory_create_derived_projected_crs : ∀ (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.DerivedProjectedCRS α))
  iso19111_factory_AuthorityFactory_create_derived_projected_crs_from_columns : ∀ (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.DerivedProjectedCRS α))
  iso19111_factory_AuthorityFactory_create_geodetic_crs : ∀ (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.GeodeticCRS α))
  iso19111_factory_AuthorityFactory_create_geodetic_crs_from_datum : ∀ (self : (Gen.iso19111.factory.AuthorityFactory α)) (datum_auth : String) (datum_code : String) (crs_type : String), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.GeodeticCRS α)))

set_option genInjectivity false in
set_option genSizeOf false in
structure Gen.crs.ignf_definition.Cycle1 (α : Type) [Num α] where
  iso19111_factory_AuthorityFactory_create_geographic_2d_crs_from_name : ∀ (self : (Gen.iso19111.factory.AuthorityFactory α)) (name : String), (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.GeographicCRS α)))
  iso19111_factory_AuthorityFactory_create_geographic_3d_crs_from_name : ∀ (self : (Gen.iso19111.factory.AuthorityFactory α)) (name : String), (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.GeographicCRS α)))
  iso19111_factory_AuthorityFactory_create_geographic_crs : ∀ (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.GeographicCRS α))
  iso19111_factory_AuthorityFactory_create_objects_from_name : ∀ (self : (Gen.iso19111.factory.AuthorityFactory α)) (name : String) (types : (Array Gen.iso19111.factory.ObjectType)) (mode : Gen.iso19111.factory.NameMatch) (limit : Int), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.factory.AuthorityObject α)))
  iso19111_factory_AuthorityFactory_create_projected_crs : ∀ (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.ProjectedCRS α))
  iso19111_factory_AuthorityFactory_create_projected_crs_by_name_matched : ∀ (self : (Gen.iso19111.factory.AuthorityFactory α)) (name : String) (mode : Gen.iso19111.factory.NameMatch), (Except Gen.iso19111.model.FactoryError (Array ((Gen.iso19111.model.ProjectedCRS α) × String)))
  iso19111_factory_AuthorityFactory_create_projected_crs_from_columns : ∀ (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.ProjectedCRS α))
  iso19111_factory_AuthorityFactory_create_shared_crs : ∀ (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α))
  iso19111_factory_AuthorityFactory_datum_by_name : ∀ (db : (Gen.iso19111.factory.DatabaseContext α)) (name : String), (Option (String × String))
  iso19111_factory_AuthorityFactory_derived_projected_crs_from_definition : ∀ (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.DerivedProjectedCRS α))
  iso19111_factory_AuthorityFactory_expand_geodetic_text : ∀ (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) (text : String) (name : String) (deprecated : (Gen.iso19111.factory.Cell α)) (remarks : String), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.GeodeticCRS α))
  iso19111_factory_AuthorityFactory_finish_transformation : ∀ (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) (table : String) (name : String) (description : String) (method_auth : String) (method_code : String) (method_name : String) (source_auth : String) (source_code : String) (target_auth : String) (target_code : String) (accuracy : (Gen.iso19111.factory.Cell α)) (version : String) (deprecated : (Gen.iso19111.factory.Cell α)) (parameters : (Array (Gen.iso19111.model.Parameter α))) (interpolation : (Option (Gen.iso19111.model.Crs α))) (motion : Gen.iso19111.factory.PointMotion), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Transformation α))
  iso19111_factory_AuthorityFactory_geodetic_crs : ∀ (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) (filter : Gen.iso19111.factory.GeodeticFilter), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.GeodeticCRS α))
  iso19111_factory_AuthorityFactory_geodetic_crs_from_text : ∀ (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) (text : String) (name : String) (deprecated : (Gen.iso19111.factory.Cell α)) (remarks : String), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.GeodeticCRS α))
  iso19111_factory_AuthorityFactory_geographic_crs_from_name : ∀ (self : (Gen.iso19111.factory.AuthorityFactory α)) (name : String) (crs_type : String), (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.GeographicCRS α)))
  iso19111_factory_AuthorityFactory_get_point_motion_operations_for : ∀ (self : (Gen.iso19111.factory.AuthorityFactory α)) (crs : (Gen.iso19111.model.GeodeticCRS α)) (grids : Gen.iso19111.factory.AlternativeGridNames), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.Transformation α)))
  iso19111_factory_AuthorityFactory_grid_transformation : ∀ (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) (grids : Gen.iso19111.factory.AlternativeGridNames), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Transformation α))
  iso19111_factory_AuthorityFactory_helmert : ∀ (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Transformation α))
  iso19111_factory_AuthorityFactory_other_transformation : ∀ (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) (grids : Gen.iso19111.factory.AlternativeGridNames), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateOperation α))
  iso19111_factory_AuthorityFactory_proj_method_operation : ∀ (self : (Gen.iso19111.factory.AuthorityFactory α)) (row : (Array (Gen.iso19111.factory.Cell α))), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateOperation α))
  iso19111_factory_AuthorityFactory_projected_crs_from_definition : ∀ (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.ProjectedCRS α))
  iso19111_factory_AuthorityFactory_projected_from_text : ∀ (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.ProjectedCRS α))
  iso19111_factory_CoordinateOperationFactory_candidates_at_epochs : ∀ (self : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_factory_CoordinateOperationFactory_create_candidates : ∀ (self : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_factory_CoordinateOperationFactory_create_candidates_at : ∀ (self : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_factory_CoordinateOperationFactory_create_operation : ∀ (self : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)), (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_factory_CoordinateOperationFactory_create_operations : ∀ (self : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_factory_CoordinateOperationFactory_create_operations_between_epochs : ∀ (self : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_factory_CoordinateOperationFactory_forced_geodetic_operations : ∀ (self : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_factory_CoordinateOperationFactory_geographic_geocentric_pivot : ∀ (self : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (rule : Gen.iso19111.geodetic_ops.BallparkRule) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Except Gen.iso19111.model.FactoryError (Option (Array (Gen.iso19111.model.CoordinateOperation α))))
  iso19111_factory_CoordinateOperationFactory_point_motion_from_database : ∀ (self : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (source_epoch : α) (target : (Gen.iso19111.model.Crs α)) (target_epoch : α) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Except Gen.iso19111.model.FactoryError (Option (Array (Gen.iso19111.model.CoordinateOperation α))))
  iso19111_factory_CoordinateOperationFactory_registry_operations : ∀ (self : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_factory_accuracy_allowed : ∀ (operation : (Gen.iso19111.model.CoordinateOperation α)) (desired : α), Bool
  iso19111_factory_append_vertical_ballpark : ∀ (found : (Array (Gen.iso19111.model.CoordinateOperation α))) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Array (Gen.iso19111.model.CoordinateOperation α))
  iso19111_factory_ballpark_operations : ∀ (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (rule : Gen.iso19111.geodetic_ops.BallparkRule), (Array (Gen.iso19111.model.CoordinateOperation α))
  iso19111_factory_candidate_geodetic_crs : ∀ (db : (Gen.iso19111.factory.DatabaseContext α)) (context_authority : String) (datum : (String × String)) (crs : (Gen.iso19111.model.Crs α)), (Array (Gen.iso19111.model.Crs α))
  iso19111_factory_crs_codes_intermediate_operations : ∀ (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (scope : Gen.iso19111.factory.PivotScope), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_factory_crs_with_same_datum : ∀ (db : (Gen.iso19111.factory.DatabaseContext α)) (crs : (Gen.iso19111.model.Crs α)), (Except Gen.iso19111.model.FactoryError (Array (String × String)))
  iso19111_factory_datum_based_intermediate_operations : ∀ (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_factory_datum_identity : ∀ (crs : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)), (Option (String × String))
  iso19111_factory_datum_pivot_operations : ∀ (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Array (Gen.iso19111.model.CoordinateOperation α))
  iso19111_factory_direct_registry_operations : ∀ (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (source : (String × String)) (target : (String × String)) (crs_boxes : ((Option (Gen.iso19111.model.BoundingBox α)) × (Option (Gen.iso19111.model.BoundingBox α)))), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_factory_ends_with_perfect_registry_result : ∀ (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), Bool
  iso19111_factory_ensemble_to_other_geodetic : ∀ (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_factory_filter_and_sort : ∀ (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (extents : (Gen.iso19111.factory.SortExtents α)), (Gen.iso19111.factory.Filtered α)
  iso19111_factory_filter_only : ∀ (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Array (Gen.iso19111.model.CoordinateOperation α))
  iso19111_factory_filtered_indices : ∀ (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (extents : (Gen.iso19111.factory.SortExtents α)), ((Array Int) × Bool)
  iso19111_factory_find_ops_in_registry_direct_to : ∀ (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (target : (Gen.iso19111.model.Crs α)) (extents : (Gen.iso19111.factory.SortExtents α)), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_factory_forced_ballpark_operations : ∀ (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)), (Array (Gen.iso19111.model.CoordinateOperation α))
  iso19111_factory_geoid_model_operations : ∀ (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (name : String), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_factory_grid_name_operations : ∀ (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (grid : String), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_factory_has_perfect_accuracy_result : ∀ (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (extent1 : (Option (Gen.iso19111.model.ObjectDomain α))) (extent2 : (Option (Gen.iso19111.model.ObjectDomain α))), Bool
  iso19111_factory_intermediate_through_candidates : ∀ (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_factory_load_named : ∀ (factory : (Gen.iso19111.factory.AuthorityFactory α)) (row : Gen.iso19111.factory.NameRow) (types : (Array Gen.iso19111.factory.ObjectType)), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.factory.AuthorityObject α))
  iso19111_factory_operations_between : ∀ (db : (Gen.iso19111.factory.DatabaseContext α)) (authority : String) (source : (String × String)) (target : (String × String)) (crs_boxes : ((Option (Gen.iso19111.model.BoundingBox α)) × (Option (Gen.iso19111.model.BoundingBox α)))) (search : Gen.iso19111.factory.RegistrySearch) (grids : Gen.iso19111.factory.AlternativeGridNames), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_factory_pivot_chains : ∀ (second : (Array (Gen.iso19111.model.CoordinateOperation α))) (first : (Option (Gen.iso19111.model.CoordinateOperation α))) (third : (Option (Gen.iso19111.model.CoordinateOperation α))) (epoch_changes : ((Array (Gen.iso19111.model.CoordinateOperation α)) × (Array (Gen.iso19111.model.CoordinateOperation α)))) (prepare : ((Gen.iso19111.model.CoordinateOperation α) → (Gen.iso19111.model.CoordinateOperation α))) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Array (Gen.iso19111.model.CoordinateOperation α))
  iso19111_factory_pivot_epoch_changes : ∀ (factory : Gen.iso19111.factory.CoordinateOperationFactory) (left : (Gen.iso19111.model.Crs α)) (right : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Except Gen.iso19111.model.FactoryError ((Array (Gen.iso19111.model.CoordinateOperation α)) × (Array (Gen.iso19111.model.CoordinateOperation α))))
  iso19111_factory_point_motion_candidates : ∀ (crs : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.Transformation α)))
  iso19111_factory_promote_crs_to_3d : ∀ (crs : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)), (Gen.iso19111.model.Crs α)
  iso19111_factory_promote_operation_to_3d : ∀ (operation : (Gen.iso19111.model.CoordinateOperation α)) (db : (Gen.iso19111.factory.DatabaseContext α)), (Gen.iso19111.model.CoordinateOperation α)
  iso19111_factory_promote_pivot_operation_to_3d : ∀ (operation : (Gen.iso19111.model.CoordinateOperation α)) (db : (Gen.iso19111.factory.DatabaseContext α)), (Gen.iso19111.model.CoordinateOperation α)
  iso19111_factory_promoted_registry_vertical : ∀ (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (boxes : ((Option (Gen.iso19111.model.BoundingBox α)) × (Option (Gen.iso19111.model.BoundingBox α)))) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_factory_registered_operation : ∀ (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (authority : String) (code : String), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateOperation α))
  iso19111_factory_registry_identity : ∀ (crs : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Option (String × String))
  iso19111_factory_remove_duplicate_ops : ∀ (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) (db : (Gen.iso19111.factory.DatabaseContext α)), (Array (Gen.iso19111.model.CoordinateOperation α))
  iso19111_factory_remove_uninteresting_ops : ∀ (operations : (Array (Gen.iso19111.model.CoordinateOperation α))), (Array (Gen.iso19111.model.CoordinateOperation α))
  iso19111_factory_resolve_crs : ∀ (crs : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), ((Gen.iso19111.model.Crs α) × (Option (Gen.iso19111.model.ObjectDomain α)) × Bool)
  iso19111_factory_select_candidates : ∀ (found : (Array (Gen.iso19111.model.CoordinateOperation α))) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Array (Gen.iso19111.model.CoordinateOperation α))
  iso19111_geodetic_ops_geodetic_operations : ∀ (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (rule : Gen.iso19111.geodetic_ops.BallparkRule), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_geodetic_ops_geographic_geocentric_different_datum : ∀ (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (rule : Gen.iso19111.geodetic_ops.BallparkRule), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_geodetic_ops_geographic_to_geographic : ∀ (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (left : (Gen.iso19111.model.GeographicCRS α)) (right : (Gen.iso19111.model.GeographicCRS α)) (rule : Gen.iso19111.geodetic_ops.BallparkRule), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_geodetic_ops_spherical_planetocentric_operations : ∀ (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α)))
  iso19111_json_authority_crs : ∀ (db : (Gen.iso19111.factory.DatabaseContext α)) (authority : String) (version : String) (code : String), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α))
  iso19111_json_compound_of_names : ∀ (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)), (Option (Gen.iso19111.model.Crs α))
  iso19111_json_concatenated_operation_from_urn : ∀ (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateOperation α))
  iso19111_json_create_from_user_input : ∀ (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α))
  iso19111_json_create_from_user_input_with_init_rules : ∀ (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)) (rules : Gen.iso19111.json.InitRules), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α))
  iso19111_json_create_from_user_input_with_optional_database : ∀ (text : String) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) (rules : Gen.iso19111.json.InitRules), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α))
  iso19111_json_crs_from_authority_code : ∀ (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)), (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Crs α)))
  iso19111_json_crs_from_init_text : ∀ (text : String) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) (rules : Gen.iso19111.json.InitRules), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α))
  iso19111_json_crs_from_init_with_parameters : ∀ (text : String) (title : (Option String)) (crs : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α))
  iso19111_json_crs_from_urn : ∀ (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)), (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Crs α)))
  iso19111_json_crs_from_urn_combination : ∀ (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α))
  iso19111_json_crs_from_urn_derived : ∀ (parts : (Array String)) (db : (Gen.iso19111.factory.DatabaseContext α)), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α))
  iso19111_json_crs_from_urn_part : ∀ (db : (Gen.iso19111.factory.DatabaseContext α)) (kind : String) (authority : String) (version : String) (code : String), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α))
  iso19111_json_crs_of_compound_name : ∀ (name : String) (db : (Gen.iso19111.factory.DatabaseContext α)), (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Crs α)))
  iso19111_json_datum_by_name : ∀ (db : (Gen.iso19111.factory.DatabaseContext α)) (name : String), (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Datum α)))
  iso19111_json_ensemble_members_by_name : ∀ (db : (Gen.iso19111.factory.DatabaseContext α)) (name : String), (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.Datum α)))
  iso19111_json_implicit_compound : ∀ (db : (Gen.iso19111.factory.DatabaseContext α)) (first_factory : (Gen.iso19111.factory.AuthorityFactory α)) (first_code : String) (second_factory : (Gen.iso19111.factory.AuthorityFactory α)) (second_code : String), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α))
  iso19111_json_import_json_object : ∀ (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.json.UserObject α))
  iso19111_json_import_ogc_crs_url : ∀ (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α))
  iso19111_json_import_user_object : ∀ (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.json.UserObject α))
  iso19111_json_object_from_name : ∀ (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)), (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.json.UserObject α)))
  iso19111_json_object_from_urn : ∀ (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)), (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.json.UserObject α)))
  iso19111_json_read_coordinate_metadata : ∀ (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.coordinate_metadata.CoordinateMetadata α))
  iso19111_json_read_crs_object : ∀ (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α))
  iso19111_json_read_crs_of_type : ∀ (type_name : String) (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)), (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Crs α)))
  iso19111_json_read_derived : ∀ (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.niche.DerivedCRS α))
  iso19111_json_read_derived_projected : ∀ (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.DerivedProjectedCRS α))
  iso19111_json_read_projected_crs : ∀ (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.ProjectedCRS α))

set_option genInjectivity false in
set_option genSizeOf false in
structure Gen.crs.ignf_definition.Cycle2 (α : Type) [Num α] where
  iso19111_json_read_user_conversion : ∀ (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α))
  iso19111_json_read_user_object : ∀ (text : String) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) (rules : Gen.iso19111.json.InitRules), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.json.UserObject α))
  iso19111_json_search_object : ∀ (db : (Gen.iso19111.factory.DatabaseContext α)) (name : String) (mode : Gen.iso19111.factory.NameMatch) (types : (Array Gen.iso19111.factory.ObjectType)), (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.factory.AuthorityObject α)))
  iso19111_json_take_json_interpolation : ∀ (parameters : (Array (Gen.iso19111.model.Parameter α))) (db : (Gen.iso19111.factory.DatabaseContext α)), ((Option (Gen.iso19111.model.Crs α)) × (Array (Gen.iso19111.model.Parameter α)))
  iso19111_json_typed_object : ∀ (factory : (Gen.iso19111.factory.AuthorityFactory α)) (kind : String) (code : String), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.json.UserObject α))
  iso19111_json_wkt_user_object : ∀ (text : String) (db : (Option (Gen.iso19111.factory.DatabaseContext α))), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.json.UserObject α))
  iso19111_json_read_Reader_build_bound_crs : ∀ (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)), (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.BoundCRS α) × (Gen.iso19111.json_read.Reader α)))
  iso19111_json_read_Reader_build_compound_crs : ∀ (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)), (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.CompoundCRS α) × (Gen.iso19111.json_read.Reader α)))
  iso19111_json_read_Reader_build_concatenated : ∀ (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)), (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.ConcatenatedOperation α) × (Gen.iso19111.json_read.Reader α)))
  iso19111_json_read_Reader_build_crs : ∀ (self : (Gen.iso19111.json_read.Reader α)) (value : (Gen.crs_text.Value α)), (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.Crs α) × (Gen.iso19111.json_read.Reader α)))
  iso19111_json_read_Reader_build_derived_crs : ∀ (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)), (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.niche.DerivedCRS α) × (Gen.iso19111.json_read.Reader α)))
  iso19111_json_read_Reader_build_derived_projected_crs : ∀ (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)), (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.DerivedProjectedCRS α) × (Gen.iso19111.json_read.Reader α)))
  iso19111_json_read_Reader_build_ensemble : ∀ (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.DatumEnsemble α))
  iso19111_json_read_Reader_build_ensemble_member : ∀ (self : (Gen.iso19111.json_read.Reader α)) (parent : (Gen.crs_text.Object α)) (member : (Gen.crs_text.Object α)) (has_ellipsoid : Bool), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Datum α))
  iso19111_json_read_Reader_build_geodetic_crs : ∀ (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)), (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.GeodeticCRS α) × (Gen.iso19111.json_read.Reader α)))
  iso19111_json_read_Reader_build_geodetic_datum_or_ensemble : ∀ (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)), (Except Gen.iso19111.model.FactoryError (((Option (Gen.iso19111.model.GeodeticReferenceFrame α)) × (Option (Gen.iso19111.model.DatumEnsemble α))) × (Gen.iso19111.json_read.Reader α)))
  iso19111_json_read_Reader_build_geographic_crs : ∀ (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)), (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.GeographicCRS α) × (Gen.iso19111.json_read.Reader α)))
  iso19111_json_read_Reader_build_geoid_model : ∀ (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)), (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.GeoidModel α) × (Gen.iso19111.json_read.Reader α)))
  iso19111_json_read_Reader_build_projected_crs : ∀ (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)), (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.ProjectedCRS α) × (Gen.iso19111.json_read.Reader α)))
  iso19111_json_read_Reader_build_transformation : ∀ (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) (motion : Gen.iso19111.json_read.Motion), (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.Transformation α) × (Gen.iso19111.json_read.Reader α)))
  iso19111_json_read_Reader_build_vertical_crs : ∀ (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)), (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.VerticalCRS α) × (Gen.iso19111.json_read.Reader α)))
  iso19111_json_read_Reader_create : ∀ (self : (Gen.iso19111.json_read.Reader α)) (value : (Gen.crs_text.Value α)), (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.json_read.JsonObject α) × (Gen.iso19111.json_read.Reader α)))
  iso19111_json_read_create_object_from_json : ∀ (text : String) (db : (Option (Gen.iso19111.factory.DatabaseContext α))), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.json_read.JsonObject α))
  iso19111_json_read_read_crs_value : ∀ (value : (Gen.crs_text.Value α)) (db : (Gen.iso19111.factory.DatabaseContext α)), (Option (Gen.iso19111.model.Crs α))
  iso19111_model_CompoundCRS_create_lax_with_database : ∀ (name : String) (components : (Array (Gen.iso19111.model.Crs α))) (db : (Option (Gen.iso19111.factory.DatabaseContext α))), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α))
  iso19111_model_ConcatenatedOperation_export_steps : ∀ (self : (Gen.iso19111.model.ConcatenatedOperation α)) (formatter : Gen.iso19111.pipeline.PipelineFormatter), (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter)
  iso19111_model_ConcatenatedOperation_export_to_proj_string : ∀ (self : (Gen.iso19111.model.ConcatenatedOperation α)) (lines : Gen.iso19111.pipeline.ProjLines), (Except Gen.iso19111.model.FactoryError String)
  iso19111_model_CoordinateOperation_export_to_proj_string_with_database : ∀ (self : (Gen.iso19111.model.CoordinateOperation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (lines : Gen.iso19111.pipeline.ProjLines), (Except Gen.iso19111.model.FactoryError String)
  iso19111_model_CoordinateOperation_export_to_proj_string_with_tmerc : ∀ (self : (Gen.iso19111.model.CoordinateOperation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (lines : Gen.iso19111.pipeline.ProjLines) (tmerc : Gen.iso19111.pipeline.TmercExport), (Except Gen.iso19111.model.FactoryError String)
  iso19111_model_CoordinateOperation_reads_input_time : ∀ (self : (Gen.iso19111.model.CoordinateOperation α)), Bool
  iso19111_model_CoordinateOperation_requires_per_coordinate_input_time : ∀ (self : (Gen.iso19111.model.CoordinateOperation α)), Bool
  iso19111_model_Crs_bound_to_wgs84 : ∀ (self : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)), (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Crs α)))
  iso19111_model_Crs_create_bound_crs_to_wgs84_if_possible : ∀ (self : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)), (Gen.iso19111.model.Crs α)
  iso19111_model_Crs_demote_to_2d : ∀ (self : (Gen.iso19111.model.Crs α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))), (Gen.iso19111.model.Crs α)
  iso19111_model_Crs_promote_to_3d : ∀ (self : (Gen.iso19111.model.Crs α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))), (Gen.iso19111.model.Crs α)
  iso19111_model_Crs_promote_to_3d_as : ∀ (self : (Gen.iso19111.model.Crs α)) (name : String) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) (axis : (Gen.iso19111.model.Axis α)), (Gen.iso19111.model.Crs α)
  iso19111_model_DerivedProjectedCRS_demote_to_2d : ∀ (self : (Gen.iso19111.model.DerivedProjectedCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))), (Gen.iso19111.model.DerivedProjectedCRS α)
  iso19111_model_DerivedProjectedCRS_promote_to_3d : ∀ (self : (Gen.iso19111.model.DerivedProjectedCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))), (Gen.iso19111.model.DerivedProjectedCRS α)
  iso19111_model_GeographicCRS_demote_to_2d : ∀ (self : (Gen.iso19111.model.GeographicCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))), (Gen.iso19111.model.GeographicCRS α)
  iso19111_model_GeographicCRS_promote_to_3d_with_axis : ∀ (self : (Gen.iso19111.model.GeographicCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) (axis : (Option (Gen.iso19111.model.Axis α))), (Gen.iso19111.model.GeographicCRS α)
  iso19111_model_GeographicCRS_promote_to_3d_with_db : ∀ (self : (Gen.iso19111.model.GeographicCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))), (Gen.iso19111.model.GeographicCRS α)
  iso19111_model_ProjectedCRS_demote_to_2d : ∀ (self : (Gen.iso19111.model.ProjectedCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))), (Gen.iso19111.model.ProjectedCRS α)
  iso19111_model_ProjectedCRS_promote_to_3d : ∀ (self : (Gen.iso19111.model.ProjectedCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))), (Gen.iso19111.model.ProjectedCRS α)
  iso19111_model_Transformation_export_steps : ∀ (self : (Gen.iso19111.model.Transformation α)) (formatter : Gen.iso19111.pipeline.PipelineFormatter), (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter)
  iso19111_model_Transformation_export_to_proj_string : ∀ (self : (Gen.iso19111.model.Transformation α)) (lines : Gen.iso19111.pipeline.ProjLines), (Except Gen.iso19111.model.FactoryError String)
  iso19111_model_lax_geographic_pair : ∀ (first : (Gen.iso19111.model.Crs α)) (second : (Gen.iso19111.model.Crs α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))), (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Crs α)))
  iso19111_projstring_create_crs_from_proj_string : ∀ (definition : String), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α))
  iso19111_projstring_create_crs_from_proj_string_with_database : ∀ (definition : String) (db : (Gen.iso19111.factory.DatabaseContext α)), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α))
  iso19111_projstring_crs_from_proj_string : ∀ (definition : String) (db : (Option (Gen.iso19111.factory.DatabaseContext α))), (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α))
  iso19111_projstring_keys_read_by_proj : ∀ (definition : String) (tokens : (Array (String × String))), (Array (String × String))
  iso19111_projstring_proj_string_refusal : ∀ (definition : String), (Option (Int × String))
  iso19111_select_characteristics : ∀ (operation : (Gen.iso19111.model.CoordinateOperation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (availability : Gen.iso19111.factory.GridAvailabilityUse) (names : Gen.iso19111.factory.AlternativeGridNames) (extents : (Gen.iso19111.factory.SortExtents α)), (Gen.iso19111.select.Characteristics α)
  iso19111_select_export' : ∀ (operation : (Gen.iso19111.model.CoordinateOperation α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)), (Except Gen.iso19111.model.FactoryError String)
  iso19111_select_sort_candidates : ∀ (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) (db : (Gen.iso19111.factory.DatabaseContext α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (availability : Gen.iso19111.factory.GridAvailabilityUse) (names : Gen.iso19111.factory.AlternativeGridNames) (extents : (Gen.iso19111.factory.SortExtents α)), (Array (Gen.iso19111.model.CoordinateOperation α))
  iso19111_transform_export_export_forward : ∀ (operation : (Gen.iso19111.model.Transformation α)) (source : (Option (Gen.iso19111.model.Crs α))) (target : (Option (Gen.iso19111.model.Crs α))) (formatter : Gen.iso19111.pipeline.PipelineFormatter), (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter)
  iso19111_transform_export_export_operation_steps : ∀ (operation : (Gen.iso19111.model.CoordinateOperation α)) (formatter : Gen.iso19111.pipeline.PipelineFormatter), (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter)
  iso19111_transform_export_export_proj_based : ∀ (proj_based : (Gen.iso19111.model.ProjBased α)) (formatter : Gen.iso19111.pipeline.PipelineFormatter), (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter)
  iso19111_transform_export_geographic3d_velocity_grid : ∀ (operation : (Gen.iso19111.model.Transformation α)) (source : (Option (Gen.iso19111.model.Crs α))) (target : (Option (Gen.iso19111.model.Crs α))) (formatter : Gen.iso19111.pipeline.PipelineFormatter), (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter)
  iso19111_transform_export_saves_horizontal_coordinates : ∀ (proj_based : (Gen.iso19111.model.ProjBased α)), Bool
  iso19111_wkt_import_WktParser_base_projected_cs : ∀ (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode), (Except Gen.iso19111.model.FactoryError ((Option (Gen.iso19111.model.CoordinateSystem α)) × (Gen.iso19111.wkt_import.WktParser α)))
  iso19111_wkt_import_WktParser_build_bound : ∀ (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode), (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α)))
  iso19111_wkt_import_WktParser_build_compound : ∀ (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode), (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α)))
  iso19111_wkt_import_WktParser_build_concatenated : ∀ (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode), (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.ConcatenatedOperation α) × (Gen.iso19111.wkt_import.WktParser α)))
  iso19111_wkt_import_WktParser_build_conversion : ∀ (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) (linear : (Gen.iso19111.model.UnitOfMeasure α)) (angular : (Gen.iso19111.model.UnitOfMeasure α)), (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.Conversion α) × (Gen.iso19111.wkt_import.WktParser α)))
  iso19111_wkt_import_WktParser_build_coordinate_metadata : ∀ (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode), (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α)))
  iso19111_wkt_import_WktParser_build_derived_geodetic : ∀ (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode), (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α)))
  iso19111_wkt_import_WktParser_build_derived_projected : ∀ (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode), (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α)))
  iso19111_wkt_import_WktParser_build_derived_vertical : ∀ (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode), (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α)))
  iso19111_wkt_import_WktParser_build_engineering_object : ∀ (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode), (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α)))
  iso19111_wkt_import_WktParser_build_from_wkt : ∀ (self : (Gen.iso19111.wkt_import.WktParser α)) (wkt : String), (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α)))
  iso19111_wkt_import_WktParser_build_geodetic_crs : ∀ (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode), (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α)))
  iso19111_wkt_import_WktParser_build_object : ∀ (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode), (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α)))
  iso19111_wkt_import_WktParser_build_parametric_object : ∀ (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode), (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α)))
  iso19111_wkt_import_WktParser_build_projected : ∀ (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode), (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α)))
  iso19111_wkt_import_WktParser_build_temporal_object : ∀ (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode), (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α)))
  iso19111_wkt_import_WktParser_build_transformation : ∀ (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode), (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.Transformation α) × (Gen.iso19111.wkt_import.WktParser α)))
  iso19111_wkt_import_WktParser_build_wkt1_projection : ∀ (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) (projection : Gen.iso19111.wkt_import.WktNode) (linear : (Gen.iso19111.model.UnitOfMeasure α)) (angular : (Gen.iso19111.model.UnitOfMeasure α)) (surface : Gen.iso19111.esri_parammap.ReferenceSurface), (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.Conversion α) × (Gen.iso19111.wkt_import.WktParser α)))
  iso19111_wkt_import_WktParser_conversion_from_proj4_extension : ∀ (node : Gen.iso19111.wkt_import.WktNode), (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Conversion α)))
  iso19111_wkt_import_WktParser_create_from_wkt : ∀ (self : (Gen.iso19111.wkt_import.WktParser α)) (wkt : String), (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α)))
  iso19111_wkt_import_WktParser_deriving_conversion : ∀ (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode), (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.Conversion α) × (Gen.iso19111.wkt_import.WktParser α)))
  iso19111_wkt_import_WktParser_finish_vertical : ∀ (self : (Gen.iso19111.wkt_import.WktParser α)) (vertical : (Gen.iso19111.model.VerticalCRS α)), ((Gen.iso19111.model.Crs α) × (Gen.iso19111.wkt_import.WktParser α))
  iso19111_wkt_import_WktParser_geocentric_cs_of_base_id : ∀ (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode), ((Option (Gen.iso19111.model.CoordinateSystem α)) × (Gen.iso19111.wkt_import.WktParser α))
  iso19111_wkt_import_WktParser_projected_bound : ∀ (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) (props : (Gen.iso19111.wkt_import.Props α)) (bound : (Gen.iso19111.model.BoundCRS α)), (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α)))
  iso19111_wkt_import_WktParser_reconcile_geographic_id : ∀ (self : (Gen.iso19111.wkt_import.WktParser α)) (crs : (Gen.iso19111.model.GeographicCRS α)) (node : Gen.iso19111.wkt_import.WktNode), ((Gen.iso19111.wkt_import.WktParser α) × (Gen.iso19111.model.GeographicCRS α))
  iso19111_wkt_import_WktParser_take_interpolation_crs : ∀ (self : (Gen.iso19111.wkt_import.WktParser α)) (parameters : (Array (Gen.iso19111.model.Parameter α))), ((Option (Gen.iso19111.model.Crs α)) × (Array (Gen.iso19111.model.Parameter α)))
  iso19111_wkt_import_WktParser_vertical_grid_hub : ∀ (self : (Gen.iso19111.wkt_import.WktParser α)), (Gen.iso19111.model.GeographicCRS α)
  iso19111_wkt_import_WktParser_wrapped_crs : ∀ (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) (keyword : String), (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.Crs α) × (Gen.iso19111.wkt_import.WktParser α)))
  iso19111_wkt_import_derived_geographic_from_extension : ∀ (proj4 : String), (Option (Gen.iso19111.model.Crs α))
  iso19111_wkt_import_lax_compd_cs : ∀ (name : String) (components : (Array (Gen.iso19111.model.Crs α))) (db : (Option (Gen.iso19111.factory.DatabaseContext α))), (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Crs α)))
  projections_build : ∀ (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)), (Except Gen.engine.CreateError (Option (Gen.engine.Step α)))
  projections_interrupted_base_step : ∀ (name : String) (frame : (Gen.engine.Frame α)), (Except Gen.engine.CreateError (Gen.engine.Step α))
  projections_interrupted_build : ∀ (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)), (Except Gen.engine.CreateError (Option (Gen.engine.Step α)))
  projections_interrupted_tmerc_step : ∀ (frame : (Gen.engine.Frame α)), (Except Gen.engine.CreateError (Gen.engine.Step α))
  projections_ob_tran_build : ∀ (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)), (Except Gen.engine.CreateError (Option (Gen.engine.Step α)))

set_option genInjectivity false in
set_option genSizeOf false in
structure Gen.crs.ignf_definition.Cycle (α : Type) [Num α] where
  part0 : Gen.crs.ignf_definition.Cycle0 α
  part1 : Gen.crs.ignf_definition.Cycle1 α
  part2 : Gen.crs.ignf_definition.Cycle2 α

@[nospecialize] def Gen.crs.ignf_definition.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (code : String) : (Except Gen.engine.CreateError String) := do
  let t'1 ← Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => Gen.engine.CreateError.Unsupported "proj.db") (Gen.iso19111.factory.DatabaseContext.create (α := α))
  let db := t'1
  let t'2 ← Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => Gen.engine.CreateError.IllegalValue "init") (((rec' ()).part1.iso19111_json_create_from_user_input) ("IGNF:" ++ code) db)
  let crs := t'2
  Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => Gen.engine.CreateError.IllegalValue "init") (Gen.iso19111.model.Crs.export_to_proj_string (α := α) ((rec' ()).part2.iso19111_model_Crs_create_bound_crs_to_wgs84_if_possible crs db))

@[nospecialize] def Gen.crs.init_definition.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (spec : String) : (Except Gen.engine.CreateError String) := do
  let spec'1 := Rs.trim spec
  match Rs.splitOnce spec'1 (Rs.pChar ':') with
  | some (file, section') =>
    if file = "IGNF" then
      return (← ((rec' ()).part0.crs_ignf_definition) section')
    if ¬ ((Rs.eqIgnoreCase file "epsg") = true) then
      return (← (Gen.crs.init_file_section (α := α)) file section')
  | _ =>
    pure ()
  let t'2 ← Rs.okOr ((Rs.stripPrefix spec'1 (Rs.pStr "epsg:")).or (Rs.stripPrefix spec'1 (Rs.pStr "EPSG:"))) (Gen.engine.CreateError.IllegalValue "init")
  let code := t'2
  let t'3 ← Except.mapError (fun (_ : Unit) => Gen.engine.CreateError.IllegalValue "init") (Rs.parseInt 0 (2 ^ 32 - 1) code)
  let code'4 := t'3
  match Gen.iso19111.factory.DatabaseContext.create (α := α) with
  | .ok db =>
    let t'5 := ((rec' ()).part1.iso19111_json_create_from_user_input) ("EPSG:" ++ (toString code'4)) db
    match t'5 with
    | .ok part__7 =>
      if ((match part__7 with | Gen.iso19111.model.Crs.Projected _ => true | _ => false) = true) then
        let crs := part__7
        let bound := (rec' ()).part2.iso19111_model_Crs_create_bound_crs_to_wgs84_if_possible crs db
        match Gen.iso19111.model.Crs.export_to_proj_string (α := α) bound with
        | .ok definition =>
          return definition
        | _ =>
          pure ()
      else
        match t'5 with
        | _ =>
          pure ()
    | _ =>
      match t'5 with
      | _ =>
        pure ()
  | _ =>
    pure ()
  match ((Gen.projdb.with_db (α := α)) (fun (connection : (Gen.outside.Connection α)) => (Gen.crs.load_crs (α := α)) connection code'4) : (Except Gen.projdb.DbFail (Gen.crs.Loaded α))) with
  | .ok loaded =>
    return loaded.definition
  | .error (Gen.projdb.DbFail.Open _) =>
    throw (Gen.engine.CreateError.Unsupported "proj.db")
  | .error (Gen.projdb.DbFail.Sql _) =>
    throw (Gen.engine.CreateError.IllegalValue "init")

@[nospecialize] def Gen.engine.Operation.create.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (definition : String) : (Except Gen.engine.CreateError (Gen.engine.Operation α)) :=
  ((rec' ()).part0.engine_Operation_create_with) definition Gen.engine.DatumMode.Shift Gen.proj.ForceOver.No Gen.engine.UnknownKeys.Refuse

@[nospecialize] def Gen.engine.Operation.create_keeping_unknown.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (definition : String) : (Except Gen.engine.CreateError (Gen.engine.Operation α)) :=
  ((rec' ()).part0.engine_Operation_create_with) definition Gen.engine.DatumMode.Shift Gen.proj.ForceOver.No Gen.engine.UnknownKeys.Keep

@[nospecialize] def Gen.engine.Operation.create_with.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (definition : String) (datum : Gen.engine.DatumMode) (over : Gen.proj.ForceOver) (unknown : Gen.engine.UnknownKeys) : (Except Gen.engine.CreateError (Gen.engine.Operation α)) := do
  let t'1 ← (Gen.crs.expand_dictionary_init (α := α)) definition
  let expanded := t'1
  let definition'2 := expanded.getD definition
  let t'3 ← ((rec' ()).part0.engine_nkg_from_definition) definition'2
  match t'3 with
  | some step =>
    return ({ step := step, name := "pipeline", context := Gen.context.Context.new (α := α), parameters := #[] } : (Gen.engine.Operation α))
  | _ =>
    pure ()
  let t'4 ← (Gen.engine.Params.parse (α := α)) definition'2
  let mut params := t'4
  let t'6 ← (rec' ()).part0.engine_expand_init params
  params := t'6
  let name := (Gen.engine.Params.text (α := α) params "proj").getD ""
  if name.isEmpty = true then
    throw (if (Rs.contains definition'2 (Rs.pStr "proj=")) = true then (Gen.engine.CreateError.MissingArgument "proj") else (Gen.engine.CreateError.IllegalValue "proj"))
  if name = "pipeline" then
    let t'7 ← ((rec' ()).part0.engine_build_pipeline) definition'2 over unknown
    return ({ step := Gen.engine.Pipeline.toStep (α := α) t'7, name := "pipeline", context := Gen.context.Context.new (α := α), parameters := #[] } : (Gen.engine.Operation α))
  if (datum = Gen.engine.DatumMode.Shift) ∧ (((Gen.engine.has_word (α := α)) definition'2 #["inv", "omit_fwd", "omit_inv"]) = true) then
    let definition'8 := "+proj=pipeline +step " ++ definition'2
    return (← ((rec' ()).part0.engine_Operation_create_with) definition'8 datum over unknown)
  if over = Gen.proj.ForceOver.Yes then
    let (t'9, t'10) := Gen.engine.Params.append (α := α) params "over" true
    params := t'10
  let t'12 ← (rec' ()).part0.engine_prepare_params params
  params := t'12
  let t'14 := Gen.engine.append_default_ellipsoid (α := α) params
  params := t'14
  if datum = Gen.engine.DatumMode.Projection then
    for key in #["towgs84", "nadgrids", "geoidgrids"] do
      let t'16 := Gen.engine.Params.hide (α := α) params key
      params := t'16
    let t'18 := Gen.engine.Params.hide (α := α) params "axis"
    params := t'18
  let name'19 := (Gen.engine.Params.text (α := α) params "proj").getD ""
  if name'19.isEmpty = true then
    throw (Gen.engine.CreateError.MissingArgument "proj")
  let t'20 ← (Gen.engine.Frame.from_params (α := α)) params
  let mut frame := t'20
  if (datum = Gen.engine.DatumMode.Shift) ∧ ((Gen.engine.Params.flag (α := α) params "break_cs2cs_recursion") = true) then
    frame := ({ frame with prepare := Gen.engine.Prepare.Skip } : (Gen.engine.Frame α))
  let t'21 ← ((rec' ()).part0.engine_finish_step) name'19 params frame unknown
  let step := t'21
  return ({ step := step, name := name'19, context := Gen.context.Context.new (α := α), parameters := Gen.engine.Params.listing (α := α) params } : (Gen.engine.Operation α))

@[nospecialize] def Gen.engine.build_pipeline.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (definition : String) (over : Gen.proj.ForceOver) (unknown : Gen.engine.UnknownKeys) : (Except Gen.engine.CreateError (Gen.engine.Pipeline α)) := do
  let parts := (Gen.engine.split_pipeline (α := α)) definition
  if (¬ ((Rs.contains (Rs.idx parts (0 : Int)) (Rs.pStr "proj=pipeline")) = true)) ∨ (((Gen.engine.step_precedes_pipeline (α := α)) definition) = true) then
    throw (Gen.engine.CreateError.Syntax "+step found outside pipeline")
  if (Int.ofNat parts.size) < (2 : Int) then
    throw ((Gen.engine.CreateError.rejected (α := α)) (Gen.errno.PROJ_ERR_INVALID_OP_WRONG_SYNTAX (α := α) : Int) "")
  let header := (Gen.proj_words.words (α := α)) (Rs.idx parts (0 : Int))
  let header_words := header.map (fun (word : String) => Rs.trimStartMatches word (Rs.pChar '+'))
  if (Int.ofNat (header_words.filter (fun (word : String) => Rs.startsWith word (Rs.pStr "proj="))).size) > (1 : Int) then
    throw ((Gen.engine.CreateError.rejected (α := α)) (Gen.errno.PROJ_ERR_INVALID_OP_WRONG_SYNTAX (α := α) : Int) "Pipeline: proj= operator before first step not allowed")
  if (header_words.any (fun (word : String) => Rs.startsWith word (Rs.pStr "o_proj="))) = true then
    throw ((Gen.engine.CreateError.rejected (α := α)) (Gen.errno.PROJ_ERR_INVALID_OP_WRONG_SYNTAX (α := α) : Int) "Pipeline: o_proj= operator before first step not allowed")
  let t'1 ← (Gen.engine.Params.parse (α := α)) (Rs.idx parts (0 : Int))
  let mut header_params := t'1
  let t'2 ← Gen.engine.Params.switch (α := α) header_params "over"
  let t'3 ← Gen.engine.Params.switch (α := α) header_params "geoc"
  if over = Gen.proj.ForceOver.Yes then
    let (t'4, t'5) := Gen.engine.Params.append (α := α) header_params "over" true
    header_params := t'5
  let frame : (Gen.engine.Frame α) := ((Gen.engine.Frame.from_params (α := α)) header_params).toOption.getD (((Gen.engine.Frame.from_params (α := α)) (((Gen.engine.Params.parse (α := α)) "+proj=pipeline +ellps=GRS80").toOption.getD default)).toOption.getD default)
  let mut steps : (Array (Gen.engine.PipeStep α)) := #[]
  for chunk in Rs.slice parts (1 : Int) (Int.ofNat parts.size) do
    let t'6 ← (Gen.engine.Params.parse (α := α)) chunk
    let mut step_params := t'6
    for (key, value) in Gen.engine.Params.pairs (α := α) header_params do
      if ((key = "proj") ∨ (key = "step")) ∨ (key = "inv") then
        continue
      if ¬ ((Gen.engine.Params.flag (α := α) step_params key) = true) then
        let text := match value with | some value'7 => key ++ "=" ++ value'7 | none => key
        let (t'8, t'9) := Gen.engine.Params.append (α := α) step_params text true
        step_params := t'9
    let t'11 ← (rec' ()).part0.engine_prepare_params step_params
    step_params := t'11
    let inverted := (Gen.engine.has_inv (α := α)) chunk
    let t'12 ← Gen.engine.Params.switch (α := α) step_params "omit_fwd"
    let omit_fwd := t'12
    let t'13 ← Gen.engine.Params.switch (α := α) step_params "omit_inv"
    let omit_inv := t'13
    let name := (Gen.engine.Params.text (α := α) step_params "proj").getD ""
    if name = "pipeline" then
      throw (Gen.engine.CreateError.Syntax "nested pipeline not supported")
    if name.isEmpty = true then
      throw (Gen.engine.CreateError.MissingArgument "proj")
    let t'14 ← (Gen.engine.Frame.from_params (α := α)) step_params
    let step_frame := t'14
    let t'15 ← ((rec' ()).part0.engine_finish_step) name step_params step_frame unknown
    let step := t'15
    steps := steps.push ({ name := name, inverted := inverted, omit_fwd := omit_fwd, omit_inv := omit_inv, inner := step } : (Gen.engine.PipeStep α))
  if ((Gen.engine.has_inv (α := α)) (Rs.idx parts (0 : Int))) = true then
    steps := steps.reverse
    for t'17 in Rs.rangeI 0 (Int.ofNat steps.size) do
      let t'20 := t'17
      steps := Rs.setIdx steps t'20 ({ (Rs.idx steps t'20) with inverted := !(Rs.idx steps t'20).inverted } : (Gen.engine.PipeStep α))
  if steps.isEmpty = true then
    throw ((Gen.engine.CreateError.rejected (α := α)) (Gen.errno.PROJ_ERR_INVALID_OP_WRONG_SYNTAX (α := α) : Int) "")
  for step in steps do
    if ((step.omit_fwd = true) ∨ (¬ (step.inverted = true))) ∨ (step.inner.needs_pipeline_stack = true) then
      continue
    let probe := ((Gen.network.with_inverse_probe (α := α)) (fun (_ : Unit) => step.inner.inverse ((Gen.engine.Coord.xy (α := α)) (0.0 : α) (0.0 : α))) : (Except Gen.engine.TransformError (Gen.engine.Coord α)))
    if (match probe with | .error Gen.engine.TransformError.NoInverse => true | _ => false) = true then
      throw (Gen.engine.CreateError.NoInverse step.name)
  let uses_stack := steps.any (fun (step : (Gen.engine.PipeStep α)) => step.inner.needs_pipeline_stack)
  let kinds := (Gen.engine.step_kinds (α := α)) steps
  for (index, pair) in (Rs.windowsA kinds (2 : Int)).mapIdx fun k x => ((k : Int), x) do
    if ¬ (((Gen.engine.kinds_compatible (α := α)) (Rs.idx pair (0 : Int)).2 (Rs.idx pair (1 : Int)).1) = true) then
      throw ((Gen.engine.CreateError.rejected (α := α)) (Gen.errno.PROJ_ERR_INVALID_OP_WRONG_SYNTAX (α := α) : Int) ("Pipeline: Mismatched units between step " ++ (toString (index + (1 : Int))) ++ " and " ++ (toString (index + (2 : Int)))))
  let forward_plan := (Gen.engine.plan.plan (α := α)) steps false
  let inverse_plan := (Gen.engine.plan.plan (α := α)) steps true
  return ({ batch_stack_forward := (Gen.engine.plan.stack_balanced (α := α)) forward_plan, batch_stack_inverse := (Gen.engine.plan.stack_balanced (α := α)) inverse_plan, forward_plan := forward_plan, inverse_plan := inverse_plan, reads := (Option.map (fun (kind : (Gen.engine.IoKind × Gen.engine.IoKind)) => kind.1) (Rs.getO kinds 0)).getD Gen.engine.IoKind.Any, writes := (Option.map (fun (kind : (Gen.engine.IoKind × Gen.engine.IoKind)) => kind.2) (kinds.back?)).getD Gen.engine.IoKind.Any, steps := steps, stack := Gen.engine.PipelineStack.new (α := α), uses_stack := uses_stack, a := Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth, es := Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth } : (Gen.engine.Pipeline α))

@[nospecialize] def Gen.engine.build_step.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  match (Gen.engine.catalogue (α := α)).find? (fun (spec : (Gen.engine.Built α)) => decide (spec.name = name)) with
  | some spec =>
    let t'1 ← spec.build params frame
    return t'1
  | _ =>
    pure ()
  let t'2 ← (Gen.engine.datum_ops.build (α := α)) name params frame
  match t'2 with
  | some step =>
    return step
  | _ =>
    pure ()
  let t'3 ← ((rec' ()).part2.projections_build) name params frame
  match t'3 with
  | some step =>
    return step
  | _ =>
    pure ()
  throw (Gen.engine.CreateError.UnknownProj name)

@[nospecialize] def Gen.engine.expand_init.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (params : Gen.engine.Params) : (Except Gen.engine.CreateError Gen.engine.Params) := do
  let mut params := params
  let some spec := Option.map (fun (x__ : String) => x__) (Gen.engine.Params.text (α := α) params "init")
    | return params
  let t'1 ← ((rec' ()).part0.crs_init_definition) spec
  let definition := t'1
  let t'2 ← (Gen.engine.Params.parse (α := α)) definition
  let extra := t'2
  for item in extra.items do
    let visible := !(Gen.engine.Params.contains (α := α) params item.key)
    params := ({ params with items := params.items.push ({ item with visible := visible, used := false } : Gen.engine.Item) } : Gen.engine.Params)
  let t'4 := Gen.engine.Params.remove (α := α) params "init"
  params := t'4
  return params

@[nospecialize] def Gen.engine.finish_step.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) (unknown : Gen.engine.UnknownKeys) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  let wrapped := (Gen.engine.legacy.applies (α := α)) params frame
  let geodetic := if (wrapped && frame.geoc) then some ({ frame with geoc := false } : (Gen.engine.Frame α)) else none
  let inner_frame := geodetic.getD frame
  let t'1 ← ((rec' ()).part0.engine_build_step) name params inner_frame
  let inner := t'1
  if unknown = Gen.engine.UnknownKeys.Refuse then
    let t'2 ← (Gen.engine.check_keys (α := α)) name params
  let inner'3 := (Gen.engine.framed.wrap (α := α)) name inner inner_frame
  if wrapped = true then
    ((rec' ()).part0.engine_legacy_wrap) name inner'3 params frame
  else
    return inner'3

@[nospecialize] def Gen.engine.prepare_params.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (params : Gen.engine.Params) : (Except Gen.engine.CreateError Gen.engine.Params) := do
  let mut params := params
  let t'2 ← (rec' ()).part0.engine_expand_init params
  params := t'2
  let t'4 ← Gen.engine.expand_datum (α := α) params
  params := t'4
  return params

@[nospecialize] def Gen.engine.legacy.datum_cart.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.legacy.DatumCart α))) := do
  let t'1 ← (Gen.engine.datum_ops.towgs84_values (α := α)) ((Gen.engine.Params.text (α := α) params "towgs84").getD "")
  let packed := t'1
  let zero := packed.all (fun (value : α) => decide (Num.eq value (0.0 : α)))
  if (zero = true) ∧ (((Gen.engine.legacy.wgs84_earth (α := α)) frame.earth) = true) then
    return none
  let mut t'2 : (Option (Gen.engine.Step α)) := default
  if zero = true then
    t'2 := none
  else
    let text := (Gen.engine.Params.text (α := α) params "towgs84").getD ""
    let t'3 ← ((rec' ()).part0.engine_legacy_open') ("+proj=helmert +exact +towgs84=" ++ text ++ " +convention=position_vector")
    t'2 := some t'3
  let helmert := t'2
  let t'4 ← ((rec' ()).part0.engine_legacy_open') "+proj=cart +ellps=WGS84"
  let t'5 ← ((rec' ()).part0.engine_legacy_open') ("+proj=cart +a=" ++ (Num.disp (Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth)) ++ " +es=" ++ (Num.disp (Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth)))
  return some ({ wgs84 := t'4, local' := t'5, helmert := helmert } : (Gen.engine.legacy.DatumCart α))

@[nospecialize] def Gen.engine.legacy.open'.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (definition : String) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  let t'1 ← ((rec' ()).part0.engine_Operation_create) (definition ++ " +break_cs2cs_recursion")
  return t'1.step

@[nospecialize] def Gen.engine.legacy.wrap.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (name : String) (inner : (Gen.engine.Step α)) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  let mut t'1 : (Option (Gen.engine.Step α)) := default
  if (Gen.engine.Params.flag (α := α) params "nadgrids") = true then
    let grids := (Gen.engine.Params.text (α := α) params "nadgrids").getD ""
    if grids.isEmpty = true then
      throw (Gen.engine.CreateError.IllegalValue "nadgrids")
    let t'2 ← ((rec' ()).part0.engine_legacy_open') ("+proj=hgridshift +grids=" ++ ((Gen.engine.legacy.quoted (α := α)) grids))
    t'1 := some t'2
  else
    t'1 := none
  let horizontal := t'1
  let mut t'3 : (Option (Gen.engine.legacy.DatumCart α)) := default
  if ((horizontal.isNone = true) ∧ ((Gen.engine.Params.flag (α := α) params "towgs84") = true)) ∧ (name ≠ "geocent") then
    let t'4 ← ((rec' ()).part0.engine_legacy_datum_cart) params frame
    t'3 := t'4
  else
    t'3 := none
  let datum := t'3
  let mut t'5 : (Option (Gen.engine.Step α)) := default
  if (Gen.engine.Params.flag (α := α) params "geoidgrids") = true then
    let grids := (Gen.engine.Params.text (α := α) params "geoidgrids").getD ""
    if grids.isEmpty = true then
      throw (Gen.engine.CreateError.IllegalValue "geoidgrids")
    let t'6 ← ((rec' ()).part0.engine_legacy_open') ("+proj=vgridshift +grids=" ++ ((Gen.engine.legacy.quoted (α := α)) grids))
    t'5 := some t'6
  else
    t'5 := none
  let vertical := t'5
  let mut t'7 : (Option (Gen.engine.Step α)) := default
  match Gen.engine.Params.text (α := α) params "axis" with
  | some text =>
    if text = "enu" then
      t'7 := none
    else
      let t'8 ← ((rec' ()).part0.engine_legacy_open') ("+proj=axisswap +axis=" ++ text)
      t'7 := some t'8
  | _ =>
    t'7 := none
  let axis := t'7
  if name = "axisswap" then
    return inner
  let in_kind := inner.input_kind
  let out_kind := inner.output_kind
  let (a, es) := inner.distance_ellipsoid
  return Gen.engine.legacy.Legacy.toStep (α := α) ({ inner := inner, horizontal := horizontal, datum := datum, vertical := vertical, axis := axis, prepare := if name = "unitconvert" then Gen.engine.Prepare.Skip else Gen.engine.Prepare.Run, entry := ({ frame with lam0 := (0.0 : α), from_greenwich := (0.0 : α) } : (Gen.engine.Frame α)), in_kind := in_kind, out_kind := out_kind, a := a, es := es } : (Gen.engine.legacy.Legacy α))

@[nospecialize] def Gen.engine.nkg.bake.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (link : (Gen.engine.nkg.Link α)) : (Except Gen.engine.CreateError (Gen.engine.nkg.Baked α)) := do
  match link with
  | Gen.engine.nkg.Link.Helmert sense shift =>
    return Gen.engine.nkg.Baked.Helmert sense shift
  | Gen.engine.nkg.Link.Proj sense text =>
    if (((Gen.engine.nkg.urn_code (α := α)) text).isSome = true) ∨ (((Gen.engine.nkg.is_proj_nkg (α := α)) text) = true) then
      throw (Gen.engine.CreateError.Unsupported "authority string")
    let t'3 ← ((rec' ()).part0.engine_Operation_create) text
    let operation := t'3
    return Gen.engine.nkg.Baked.Other sense operation

@[nospecialize] def Gen.engine.nkg.build.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (name : String) (params : Gen.engine.Params) (u_frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "nkg" then
    return none
  let allowed := ((Gen.engine.nkg.extra_keys (α := α)) name).getD #[]
  for (key, _) in Gen.engine.Params.entries (α := α) params do
    if (key ≠ "proj") ∧ (¬ ((allowed.contains key) = true)) then
      throw (Gen.engine.CreateError.UnknownParameter key)
  let t'1 := Gen.engine.Params.text (α := α) params "code"
  match t'1 with
  | some code =>
    if (¬ (code.isEmpty = true)) then
      Except.map some (((rec' ()).part0.engine_nkg_from_code) code)
    else
      match t'1 with
      | some _ =>
        throw (Gen.engine.CreateError.IllegalValue "code")
      | none =>
        throw (Gen.engine.CreateError.MissingArgument "code")
      | _ =>
        throw default
  | _ =>
    match t'1 with
    | some _ =>
      throw (Gen.engine.CreateError.IllegalValue "code")
    | none =>
      throw (Gen.engine.CreateError.MissingArgument "code")
    | _ =>
      throw default

@[nospecialize] def Gen.engine.nkg.chain_from.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (links : (Array (Gen.engine.nkg.Link α))) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  if links.isEmpty = true then
    throw (Gen.engine.CreateError.IllegalValue "nkg")
  let mut built : (Array (Gen.engine.nkg.Baked α)) := #[]
  for link in links do
    let t'1 ← ((rec' ()).part0.engine_nkg_bake) link
    built := built.push t'1
  let earth := Gen.ellipsoid.Ellipsoid.grs80 (α := α)
  return Gen.engine.nkg.Chain.toStep (α := α) ({ links := built, a := Gen.ellipsoid.Ellipsoid.a' (α := α) earth, es := Gen.ellipsoid.Ellipsoid.es' (α := α) earth } : (Gen.engine.nkg.Chain α))

@[nospecialize] def Gen.engine.nkg.from_code.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (code : String) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  if code.isEmpty = true then
    throw (Gen.engine.CreateError.IllegalValue "code")
  let t'1 ← (Gen.engine.nkg.load (α := α)) code
  match t'1 with
  | Gen.engine.nkg.Found.Missing =>
    throw (Gen.engine.CreateError.Unsupported "authority string")
  | Gen.engine.nkg.Found.Grid =>
    throw (Gen.engine.CreateError.Unsupported "grid")
  | Gen.engine.nkg.Found.Unsupported reason =>
    throw (Gen.engine.CreateError.Unsupported reason)
  | Gen.engine.nkg.Found.Ready links =>
    ((rec' ()).part0.engine_nkg_chain_from) links

@[nospecialize] def Gen.engine.nkg.from_definition.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (definition : String) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  match (Gen.engine.nkg.urn_code (α := α)) definition with
  | some code =>
    return (← Except.map some (((rec' ()).part0.engine_nkg_from_code) code))
  | _ =>
    pure ()
  if ¬ (((Gen.engine.nkg.is_proj_nkg (α := α)) definition) = true) then
    return none
  let t'1 ← (Gen.engine.Params.parse (α := α)) definition
  let params := t'1
  if (Gen.engine.Params.text (α := α) params "proj") ≠ (some "nkg") then
    return none
  ((rec' ()).part0.engine_nkg_build) "nkg" params (Gen.engine.nkg.unused_frame (α := α))

@[nospecialize] def Gen.iso19111.bound.candidate_operations.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (db : (Gen.iso19111.factory.DatabaseContext α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (authority : String) (area : (Option (Gen.iso19111.model.ObjectDomain α))) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let mut context := (Gen.iso19111.factory.CoordinateOperationContext.create (α := α)) db authority
  let (t'1, t'2) := Gen.iso19111.factory.CoordinateOperationContext.set_area_of_interest (α := α) context area
  context := t'2
  (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_operations (Gen.iso19111.factory.CoordinateOperationFactory.create (α := α)) source target context

@[nospecialize] def Gen.iso19111.bound.compound_bound.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (compound : (Gen.iso19111.model.CompoundCRS α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Crs α))) := do
  let components := Gen.iso19111.model.CompoundCRS.components' (α := α) compound
  if (Int.ofNat components.size) ≠ (2 : Int) then
    return none
  let horizontal := (rec' ()).part2.iso19111_model_Crs_create_bound_crs_to_wgs84_if_possible (Rs.idx components (0 : Int)) db
  let vertical := (rec' ()).part2.iso19111_model_Crs_create_bound_crs_to_wgs84_if_possible (Rs.idx components (1 : Int)) db
  if ((Gen.iso19111.model.Crs.is_equivalent_to (α := α) horizontal (Rs.idx components (0 : Int))) = true) ∧ ((Gen.iso19111.model.Crs.is_equivalent_to (α := α) vertical (Rs.idx components (1 : Int))) = true) then
    return none
  let t'1 ← (Gen.iso19111.model.CompoundCRS.create (α := α)) (Gen.iso19111.model.CompoundCRS.name (α := α) compound) #[horizontal, vertical]
  let mut created := t'1
  created := ({ created with identified := ({ created.identified with identifiers := compound.identified.identifiers } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.CompoundCRS α))
  created := ({ created with identified := ({ created.identified with deprecated := compound.identified.deprecated } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.CompoundCRS α))
  return some (Gen.iso19111.model.Crs.Compound created)

@[nospecialize] def Gen.iso19111.bound.geodetic_extent.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (crs : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Option (Gen.iso19111.model.ObjectDomain α)) := Id.run do
  if (Gen.iso19111.model.Crs.domains (α := α) crs).isEmpty = true then
    return (((rec' ()).part0.iso19111_bound_resolved_domains) crs db).bind (fun (domains : (Array (Gen.iso19111.model.ObjectDomain α))) => Rs.getO domains 0)
  return (Gen.iso19111.bound.bound_extent (α := α)) crs

@[nospecialize] def Gen.iso19111.bound.horizontal_bound.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (crs : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (authority : String) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Crs α))) := do
  match crs with
  | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric _) =>
    let hub := Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.epsg_4978 (α := α))
    if (((Gen.iso19111.bound.has_known_datum (α := α)) crs) = true) ∧ ((Gen.iso19111.model.Crs.is_equivalent_to_with (α := α) crs hub Gen.iso19111.equiv.Equivalence.Equivalent) = true) then
      return none
    let t'2 ← ((rec' ()).part0.iso19111_bound_candidate_operations) db crs hub authority (((rec' ()).part0.iso19111_bound_geodetic_extent) crs db)
    let operations := t'2
    return Option.map (fun (transformation : (Gen.iso19111.model.Transformation α)) => (Gen.iso19111.bound.bind' (α := α)) crs hub transformation) ((Gen.iso19111.bound.single_towgs84_candidate (α := α)) operations)
  | _ =>
    pure ()
  let some geographic := (Gen.iso19111.bound.extract_geographic (α := α)) crs
    | return none
  let known_datum := (Option.map (fun (datum : (Gen.iso19111.model.GeodeticReferenceFrame α)) => decide ((Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) datum) ≠ "unknown")) (Gen.iso19111.model.GeographicCRS.datum' (α := α) geographic)).getD false
  if (known_datum = true) ∧ ((Gen.iso19111.model.GeographicCRS.is_equivalent_to_with (α := α) geographic (Gen.iso19111.model.GeographicCRS.epsg_4326 (α := α)) Gen.iso19111.equiv.Equivalence.Equivalent) = true) then
    return none
  let hub := Gen.iso19111.model.Crs.Geographic (Gen.iso19111.model.GeographicCRS.epsg_4326 (α := α))
  let source := Gen.iso19111.model.Crs.Geographic geographic
  let t'4 ← ((rec' ()).part0.iso19111_bound_candidate_operations) db source hub authority (((rec' ()).part0.iso19111_bound_geodetic_extent) crs db)
  let operations := t'4
  return Option.map (fun (transformation : (Gen.iso19111.model.Transformation α)) => (Gen.iso19111.bound.bind' (α := α)) crs hub transformation) ((Gen.iso19111.bound.single_towgs84_candidate (α := α)) operations)

@[nospecialize] def Gen.iso19111.bound.resolved_domains.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (crs : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Option (Array (Gen.iso19111.model.ObjectDomain α))) := do
  let t'1 ← Rs.getO (Gen.iso19111.model.Crs.identifiers (α := α) crs) 0
  let identifier := t'1
  let factory := (Gen.iso19111.factory.AuthorityFactory.create (α := α)) db (Gen.iso19111.model.Identifier.code_space' (α := α) identifier)
  let t'2 ← ((rec' ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_reference_system factory (Gen.iso19111.model.Identifier.code' (α := α) identifier)).toOption
  let resolved := t'2
  some (Gen.iso19111.model.Crs.domains (α := α) resolved)

@[nospecialize] def Gen.iso19111.bound.vertical_bound.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (vertical : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (authority : String) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Crs α))) := do
  let hub := Gen.iso19111.model.Crs.Geographic (Gen.iso19111.model.GeographicCRS.epsg_4979 (α := α))
  let t'1 ← ((rec' ()).part0.iso19111_bound_candidate_operations) db hub vertical authority ((Gen.iso19111.bound.bound_extent (α := α)) vertical)
  let operations := t'1
  let mut candidate : (Option (Gen.iso19111.model.Transformation α)) := none
  for operation in operations do
    let Gen.iso19111.model.CoordinateOperation.Transformation transformation := operation
      | continue
    let t'3 ← Gen.iso19111.model.Transformation.with_proj_grid_names (α := α) transformation db
    let transformation'4 := t'3
    let t'5 ← Gen.iso19111.model.Transformation.grids_known (α := α) transformation'4 db
    if ¬ (t'5 = true) then
      continue
    if candidate.isSome = true then
      return none
    candidate := some transformation'4
  return Option.map (fun (transformation : (Gen.iso19111.model.Transformation α)) => (Gen.iso19111.bound.bind' (α := α)) vertical hub transformation) candidate

@[nospecialize] def Gen.iso19111.bound_ops.bound_candidates.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Array (Gen.iso19111.model.CoordinateOperation α)))) := do
  let t'1 := (source, target)
  match t'1 with
  | (Gen.iso19111.model.Crs.Bound bound, Gen.iso19111.model.Crs.Bound target_bound) =>
    Except.map some (((rec' ()).part0.iso19111_bound_ops_bound_to_bound) factory source bound target target_bound context)
  | (Gen.iso19111.model.Crs.Bound bound, Gen.iso19111.model.Crs.Compound compound) =>
    Except.map some (((rec' ()).part0.iso19111_bound_ops_bound_to_compound) factory source bound target compound context)
  | (Gen.iso19111.model.Crs.Bound bound, _) =>
    if (((Gen.iso19111.factory.geographic_of (α := α)) target).isSome = true) then
      Except.map some (((rec' ()).part0.iso19111_bound_ops_bound_to_geog) factory source bound target context)
    else
      match t'1 with
      | (Gen.iso19111.model.Crs.Bound _, Gen.iso19111.model.Crs.Geodetic geodetic) =>
        Except.map some (((rec' ()).part0.iso19111_bound_ops_bound_to_geod) factory source geodetic target context)
      | (Gen.iso19111.model.Crs.Bound bound, Gen.iso19111.model.Crs.Vertical _) =>
        Except.map some (((rec' ()).part0.iso19111_bound_ops_bound_to_vertical) factory bound target context)
      | (_, Gen.iso19111.model.Crs.Bound _) =>
        if ((((Gen.iso19111.factory.geographic_of (α := α)) source).isSome = true) ∨ ((match source with | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric _) | Gen.iso19111.model.Crs.Vertical _ => true | _ => false) = true)) then
          let t'2 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory target source context
          let forward := t'2
          return some (forward.map (Gen.iso19111.model.CoordinateOperation.inverse (α := α)))
        else
          match t'1 with
          | _ =>
            return none
      | _ =>
        match t'1 with
        | _ =>
          return none
  | _ =>
    match t'1 with
    | (Gen.iso19111.model.Crs.Bound _, Gen.iso19111.model.Crs.Geodetic geodetic) =>
      Except.map some (((rec' ()).part0.iso19111_bound_ops_bound_to_geod) factory source geodetic target context)
    | (Gen.iso19111.model.Crs.Bound bound, Gen.iso19111.model.Crs.Vertical _) =>
      Except.map some (((rec' ()).part0.iso19111_bound_ops_bound_to_vertical) factory bound target context)
    | (_, Gen.iso19111.model.Crs.Bound _) =>
      if ((((Gen.iso19111.factory.geographic_of (α := α)) source).isSome = true) ∨ ((match source with | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric _) | Gen.iso19111.model.Crs.Vertical _ => true | _ => false) = true)) then
        let t'3 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory target source context
        let forward := t'3
        return some (forward.map (Gen.iso19111.model.CoordinateOperation.inverse (α := α)))
      else
        match t'1 with
        | _ =>
          return none
    | _ =>
      match t'1 with
      | _ =>
        return none

@[nospecialize] def Gen.iso19111.bound_ops.bound_of_spherical_planetocentric.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (bound : (Gen.iso19111.model.BoundCRS α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let base := Gen.iso19111.model.BoundCRS.source_crs (α := α) bound
  let Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Spherical spherical) := base
    | return #[]
  let t'1 ← (Gen.iso19111.model.GeographicCRS.create (α := α)) (spherical.identified.name ++ " (geographic)") spherical.datum spherical.ensemble ((Gen.iso19111.model.EllipsoidalCS.create_latitude_longitude (α := α)) (Gen.iso19111.model.UnitOfMeasure.degree (α := α)))
  let intermediate := Gen.iso19111.model.Crs.Geographic t'1
  let hub := Gen.iso19111.model.BoundCRS.target_crs (α := α) bound
  let mut transformation := Gen.iso19111.model.BoundCRS.transformation' (α := α) bound
  let transformation_target := ((Gen.iso19111.bound_ops.operation_target (α := α)) transformation).getD hub
  let t'3 := Gen.iso19111.bound_ops.set_endpoints (α := α) transformation intermediate transformation_target
  transformation := t'3
  let intermediate_bound := Gen.iso19111.model.Crs.Bound ((Gen.iso19111.model.BoundCRS.create (α := α)) intermediate hub transformation)
  let t'4 ← (Gen.iso19111.geodetic_ops.geographic_geocentric_conversion (α := α)) base intermediate
  let mut first := Gen.iso19111.model.CoordinateOperation.Conversion t'4
  let t'6 := Gen.iso19111.bound_ops.set_endpoints (α := α) first source intermediate_bound
  first := t'6
  let mut found : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  let t'7 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory intermediate_bound target context
  for second in t'7 do
    let mut second := second
    let t'9 := Gen.iso19111.bound_ops.set_endpoints (α := α) second intermediate_bound target
    second := t'9
    found := found ++ (((rec' ()).part0.iso19111_compound_compute_metadata) #[first, second] context).toArray
  return found

@[nospecialize] def Gen.iso19111.bound_ops.bound_to_bound.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (source_bound : (Gen.iso19111.model.BoundCRS α)) (target : (Gen.iso19111.model.Crs α)) (target_bound : (Gen.iso19111.model.BoundCRS α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let hub_src := Gen.iso19111.model.BoundCRS.target_crs (α := α) source_bound
  let hub_dst := Gen.iso19111.model.BoundCRS.target_crs (α := α) target_bound
  match ((Gen.iso19111.factory.geographic_of (α := α)) hub_src, (Gen.iso19111.factory.geographic_of (α := α)) hub_dst) with
  | (some hub_src_geog, some hub_dst_geog) =>
    if (Gen.iso19111.model.GeographicCRS.is_equivalent_to_with (α := α) hub_src_geog hub_dst_geog Gen.iso19111.equiv.Equivalence.Equivalent) = true then
      let t'1 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory source hub_src context
      let firsts := t'1
      let t'2 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory hub_src target context
      let lasts := t'2
      let mut found : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
      for first in firsts do
        for last in lasts do
          found := found ++ (((rec' ()).part0.iso19111_compound_compute_metadata) #[first, last] context).toArray
      if ¬ (found.isEmpty = true) then
        return found
  | _ =>
    pure ()
  (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory (Gen.iso19111.model.BoundCRS.source_crs (α := α) source_bound) (Gen.iso19111.model.BoundCRS.source_crs (α := α) target_bound) context

@[nospecialize] def Gen.iso19111.bound_ops.bound_to_compound.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (bound_src : (Gen.iso19111.model.BoundCRS α)) (target : (Gen.iso19111.model.Crs α)) (compound_dst : (Gen.iso19111.model.CompoundCRS α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let components := Gen.iso19111.model.CompoundCRS.components' (α := α) compound_dst
  let mut res : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  let t'1 := components
  let part__2 := t'1
  if ((2 ≤ part__2.size) ∧ ((match Rs.idx part__2 0 with | Gen.iso19111.model.Crs.Bound comp0 => true | _ => false) = true) ∧ ((match Rs.idx part__2 1 with | Gen.iso19111.model.Crs.Bound comp1 => true | _ => false) = true)) then
    let (comp0) := (match Rs.idx part__2 0 with | Gen.iso19111.model.Crs.Bound comp0 => (comp0) | _ => default : (Gen.iso19111.model.BoundCRS α))
    let (comp1) := (match Rs.idx part__2 1 with | Gen.iso19111.model.Crs.Bound comp1 => (comp1) | _ => default : (Gen.iso19111.model.BoundCRS α))
    let hub1 := Gen.iso19111.model.BoundCRS.target_crs (α := α) comp1
    match ((Gen.iso19111.bound_ops.extract_geodetic (α := α)) (Gen.iso19111.model.BoundCRS.source_crs (α := α) bound_src), (Gen.iso19111.bound.extract_geographic (α := α)) (Rs.idx components (0 : Int)), match Gen.iso19111.model.BoundCRS.source_crs (α := α) comp1 with | Gen.iso19111.model.Crs.Vertical _ => true | _ => false, ((Gen.iso19111.factory.geographic_of (α := α)) hub1).isSome) with
    | (some src_geodetic, some comp0_geog, true, true) =>
      let comp0_geog'3 := Gen.iso19111.model.Crs.Geographic comp0_geog
      if (((Gen.iso19111.bound_ops.datums_equivalent (α := α)) src_geodetic hub1) = true) ∧ (((Gen.iso19111.bound_ops.datums_equivalent (α := α)) comp0_geog'3 hub1) = true) then
        let src_new := Gen.iso19111.model.BoundCRS.source_crs (α := α) bound_src
        let name := (Gen.iso19111.model.BoundCRS.name (α := α) comp0) ++ " + " ++ (Gen.iso19111.model.Crs.name (α := α) (Rs.idx components (1 : Int)))
        let t'4 ← (Gen.iso19111.model.CompoundCRS.create (α := α)) name #[Rs.idx components (0 : Int), Rs.idx components (1 : Int)]
        let dst_new := Gen.iso19111.model.Crs.Compound t'4
        let t'5 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory src_new dst_new context
        for operation in t'5 do
          let mut operation := operation
          let t'7 := Gen.iso19111.bound_ops.set_endpoints (α := α) operation source target
          operation := t'7
          res := res.push operation
        return res
    | _ =>
      pure ()
  else
    match t'1 with
    | _ =>
      pure ()
  match Rs.getO components 0 with
  | some first =>
    match first with
    | Gen.iso19111.model.Crs.Bound comp0 =>
      match ((Gen.iso19111.factory.geographic_of (α := α)) (Gen.iso19111.model.BoundCRS.target_crs (α := α) bound_src), (Gen.iso19111.factory.geographic_of (α := α)) (Gen.iso19111.model.BoundCRS.target_crs (α := α) comp0)) with
      | (some src_hub, some _) =>
        if ((Gen.iso19111.bound_ops.datums_equivalent (α := α)) (Gen.iso19111.model.BoundCRS.target_crs (α := α) bound_src) (Gen.iso19111.model.BoundCRS.target_crs (α := α) comp0)) = true then
          let t'11 ← (Gen.iso19111.model.GeographicCRS.create (α := α)) (Gen.iso19111.model.GeographicCRS.name (α := α) src_hub) (Gen.iso19111.model.GeographicCRS.datum' (α := α) src_hub) (Gen.iso19111.model.GeographicCRS.datum_ensemble (α := α) src_hub) ((Gen.iso19111.model.EllipsoidalCS.create_latitude_longitude_height (α := α)) (Gen.iso19111.model.UnitOfMeasure.degree (α := α)) (Gen.iso19111.model.UnitOfMeasure.metre (α := α)))
          let interm := Gen.iso19111.model.Crs.Geographic t'11
          let t'12 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory source interm context
          let source_to_interm := t'12
          let t'13 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory interm target context
          let interm_to_target := t'13
          for op_src in source_to_interm do
            for op_dst in interm_to_target do
              let mut t'14 : (Option (Array (Gen.iso19111.model.CoordinateOperation α))) := default
              let t'15 := (Gen.iso19111.model.CoordinateOperation.target_crs (α := α) op_src, Gen.iso19111.model.CoordinateOperation.source_crs (α := α) op_dst)
              match t'15 with
              | (some mid, some next) =>
                if (¬ (((Gen.iso19111.bound_ops.crs_equivalent (α := α)) mid next) = true)) then
                  let t'16 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory mid next context
                  t'14 := Option.map (fun (adapter : (Gen.iso19111.model.CoordinateOperation α)) => #[op_src, adapter, op_dst]) (Rs.getO t'16 0)
                else
                  match t'15 with
                  | _ =>
                    t'14 := some #[op_src, op_dst]
              | _ =>
                match t'15 with
                | _ =>
                  t'14 := some #[op_src, op_dst]
              let steps := t'14
              match steps.bind (fun (steps'17 : (Array (Gen.iso19111.model.CoordinateOperation α))) => ((rec' ()).part0.iso19111_compound_compute_metadata) steps'17 context) with
              | some operation =>
                res := res.push operation
              | _ =>
                pure ()
          return res
      | _ =>
        pure ()
    | _ =>
      pure ()
    let src_geog := (Gen.iso19111.bound.extract_geographic (α := α)) (Gen.iso19111.model.BoundCRS.source_crs (α := α) bound_src)
    let hub_geog := (Gen.iso19111.factory.geographic_of (α := α)) (Gen.iso19111.model.BoundCRS.target_crs (α := α) bound_src)
    let comp0_geog := (Gen.iso19111.bound.extract_geographic (α := α)) first
    match (src_geog, hub_geog, comp0_geog) with
    | (some src_geog'19, some hub_geog'20, some comp0_geog'21) =>
      let src_geog'22 := Gen.iso19111.model.Crs.Geographic src_geog'19
      let comp0_geog'23 := Gen.iso19111.model.Crs.Geographic comp0_geog'21
      if (((((Gen.iso19111.bound_ops.single_axis_count (α := α)) (Gen.iso19111.model.BoundCRS.source_crs (α := α) bound_src)) = (some (3 : Int))) ∧ ((Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) hub_geog'20)).size) = (3 : Int))) ∧ (¬ (((Gen.iso19111.bound_ops.datums_equivalent (α := α)) src_geog'22 comp0_geog'23) = true))) ∧ (((Gen.iso19111.bound_ops.datums_equivalent (α := α)) (Gen.iso19111.model.Crs.Geographic hub_geog'20) comp0_geog'23) = true) then
        let t'24 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory source (Gen.iso19111.model.BoundCRS.target_crs (α := α) bound_src) context
        let ops1 := t'24
        let t'25 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory (Gen.iso19111.model.BoundCRS.target_crs (α := α) bound_src) target context
        let ops2 := t'25
        for op1 in ops1 do
          for op2 in ops2 do
            match ((rec' ()).part0.iso19111_compound_compute_metadata) #[op1, op2] context with
            | some operation =>
              res := res.push operation
            | _ =>
              pure ()
        if ¬ (res.isEmpty = true) then
          return res
    | _ =>
      pure ()
  | _ =>
    pure ()
  (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory (Gen.iso19111.model.BoundCRS.source_crs (α := α) bound_src) target context

@[nospecialize] def Gen.iso19111.bound_ops.bound_to_geod.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (geodetic : (Gen.iso19111.model.GeodeticCRS α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let t'1 ← (Gen.iso19111.model.GeographicCRS.create (α := α)) (Gen.iso19111.model.GeodeticCRS.name (α := α) geodetic) (Gen.iso19111.model.GeodeticCRS.datum (α := α) geodetic) (Gen.iso19111.model.GeodeticCRS.datum_ensemble (α := α) geodetic) ((Gen.iso19111.model.EllipsoidalCS.create_latitude_longitude_height (α := α)) (Gen.iso19111.model.UnitOfMeasure.degree (α := α)) (Gen.iso19111.model.UnitOfMeasure.metre (α := α)))
  let intermediate := Gen.iso19111.model.Crs.Geographic t'1
  let t'2 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory source intermediate context
  let firsts := t'2
  let t'3 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory intermediate target context
  let lasts := t'3
  let some last := Rs.getO lasts 0
    | return #[]
  return (firsts.filterMap (fun (first : (Gen.iso19111.model.CoordinateOperation α)) => (Id.run do
          let mut first'4 := first
          let t'6 := Gen.iso19111.bound_ops.set_endpoints (α := α) first'4 source intermediate
          first'4 := t'6
          return ((rec' ()).part0.iso19111_compound_compute_metadata) #[first'4, last] context)))

@[nospecialize] def Gen.iso19111.bound_ops.bound_to_geog.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (bound : (Gen.iso19111.model.BoundCRS α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let some geog_dst := (Gen.iso19111.factory.geographic_of (α := α)) target
    | return #[]
  let base := Gen.iso19111.model.BoundCRS.source_crs (α := α) bound
  let hub := Gen.iso19111.model.BoundCRS.target_crs (α := α) bound
  let hub_geog := (Gen.iso19111.factory.geographic_of (α := α)) hub
  let base_geog := (let t'1 := base; match t'1 with | Gen.iso19111.model.Crs.Derived derived => (if ((Gen.iso19111.niche.DerivedCRS.kind (α := α) derived) = Gen.iso19111.niche.DerivedKind.Geographic) then ((some (Gen.iso19111.niche.DerivedCRS.base_crs (α := α) derived)).filter (fun (crs : (Gen.iso19111.model.Crs α)) => ((Gen.iso19111.factory.geographic_of (α := α)) crs).isSome)) else (match t'1 with | _ => Option.map (fun (geog : (Gen.iso19111.model.GeographicCRS α)) => Gen.iso19111.model.Crs.Geographic geog) ((Gen.iso19111.bound.extract_geographic (α := α)) base))) | _ => (match t'1 with | _ => Option.map (fun (geog : (Gen.iso19111.model.GeographicCRS α)) => Gen.iso19111.model.Crs.Geographic geog) ((Gen.iso19111.bound.extract_geographic (α := α)) base)))
  let bound_transformation := (Gen.iso19111.bound_ops.with_endpoints (α := α)) bound
  let transformation := bound_transformation
  match base_geog with
  | some base_geog'2 =>
    if ((Gen.iso19111.equiv.same_geodetic_datum (α := α)) base_geog'2 target) = true then
      let t'4 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory base target context
      let mut found := t'4
      if found.isEmpty = true then
        found := found ++ ((Gen.iso19111.compound.null_offset (α := α)) base target).toArray
      return found
  | _ =>
    pure ()
  let mut tried_hub_is_target := false
  match (hub_geog, base_geog) with
  | (some hub_geog'6, some base_geog'7) =>
    let t'8 ← ((rec' ()).part0.iso19111_bound_ops_intermediate_operation) factory base_geog'7 transformation context
    let intermediate := t'8
    if ((Gen.iso19111.model.GeographicCRS.is_equivalent_to_with (α := α) hub_geog'6 geog_dst Gen.iso19111.equiv.Equivalence.Equivalent) = true) ∨ ((Gen.iso19111.model.GeographicCRS.is_2d_part_of_3d (α := α) hub_geog'6 geog_dst) = true) then
      tried_hub_is_target := true
      if (match base with | Gen.iso19111.model.Crs.Geographic _ | Gen.iso19111.model.Crs.Geodetic _ => true | _ => false) = true then
        return match intermediate with | some first => (((rec' ()).part0.iso19111_bound_ops_concatenate) #[first, transformation] context).toArray | none => #[transformation]
      let mut found : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
      let t'9 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory base base_geog'7 context
      for first in t'9 do
        let mut steps := #[first]
        steps := steps ++ intermediate.toArray
        steps := steps.push transformation
        found := found ++ (((rec' ()).part0.iso19111_bound_ops_concatenate) steps context).toArray
      if ¬ (found.isEmpty = true) then
        return found
    else
      if ((Gen.iso19111.equiv.same_geodetic_datum (α := α)) hub target) = true then
        let t'10 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory base base_geog'7 context
        let firsts := t'10
        let t'11 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory hub target context
        let lasts := t'11
        let mut found : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
        if (¬ (firsts.isEmpty = true)) ∧ (¬ (lasts.isEmpty = true)) then
          for first in firsts do
            for last in lasts do
              let mut steps := #[first]
              steps := steps ++ intermediate.toArray
              steps := steps.push transformation
              steps := steps.push last
              found := found ++ (((rec' ()).part0.iso19111_bound_ops_concatenate) steps context).toArray
        if ¬ (found.isEmpty = true) then
          return found
      else
        if ((Gen.iso19111.bound_ops.is_clarke_66_nad27_to_nad83 (α := α)) base_geog'7 hub target) = true then
          if (Gen.iso19111.model.Crs.is_equivalent_to (α := α) base base_geog'7) = true then
            return #[(Gen.iso19111.bound_ops.clarke_66_transformation (α := α)) transformation base target]
          let t'12 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory base base_geog'7 context
          let found := t'12.filterMap (fun (first : (Gen.iso19111.model.CoordinateOperation α)) => (let transf := (Gen.iso19111.bound_ops.clarke_66_transformation (α := α)) transformation base_geog'7 target; ((rec' ()).part0.iso19111_bound_ops_concatenate) #[first, transf] context))
          if ¬ (found.isEmpty = true) then
            return found
  | _ =>
    pure ()
  match (hub_geog, base) with
  | (some hub_geog'13, Gen.iso19111.model.Crs.Vertical _) =>
    if (Gen.iso19111.model.GeographicCRS.is_equivalent_to_with (α := α) hub_geog'13 geog_dst Gen.iso19111.equiv.Equivalence.Equivalent) = true then
      let some vertical_source := (Gen.iso19111.bound_ops.operation_source (α := α)) transformation
        | return #[transformation]
      if ((match vertical_source with | Gen.iso19111.model.Crs.Vertical _ => true | _ => false) = true) ∧ (¬ ((Gen.iso19111.model.Crs.is_equivalent_to (α := α) base vertical_source) = true)) then
        let t'14 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory base vertical_source context
        return t'14.filterMap (fun (first : (Gen.iso19111.model.CoordinateOperation α)) => ((rec' ()).part0.iso19111_bound_ops_concatenate) #[first, transformation] context)
      return #[transformation]
  | _ =>
    pure ()
  match (tried_hub_is_target, hub_geog, base_geog) with
  | (false, some _, some _) =>
    let t'15 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory source hub context
    let firsts := t'15
    let t'16 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory hub target context
    let lasts := t'16
    let mut found : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
    for first in firsts do
      for last in lasts do
        if ((Int.ofNat lasts.size) > (1 : Int)) ∨ (¬ ((Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) last) = true)) then
          found := found ++ (((rec' ()).part0.iso19111_bound_ops_concatenate) #[first, last] context).toArray
    if ¬ (found.isEmpty = true) then
      return found
  | _ =>
    pure ()
  match (base, hub_geog) with
  | (Gen.iso19111.model.Crs.Vertical _, some hub_geog'17) =>
    let t'18 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory source hub context
    let firsts := t'18
    if (Gen.iso19111.factory.CoordinateOperationContext.has_guard (α := α) context (Gen.iso19111.factory.GUARD_SKIP_HORIZONTAL (α := α) : Int)) = true then
      return (← ((rec' ()).part0.iso19111_bound_ops_skip_horizontal_transformation) firsts hub hub_geog'17 geog_dst context)
    let t'19 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory hub target context
    let lasts := t'19
    let mut found : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
    for first in firsts do
      for last in lasts do
        if ¬ ((Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) last) = true) then
          found := found ++ (((rec' ()).part0.iso19111_bound_ops_concatenate) #[first, last] context).toArray
    if ¬ (found.isEmpty = true) then
      return found
  | _ =>
    pure ()
  (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory base target context

@[nospecialize] def Gen.iso19111.bound_ops.bound_to_vertical.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (factory : Gen.iso19111.factory.CoordinateOperationFactory) (bound : (Gen.iso19111.model.BoundCRS α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let hub_is_target := ((match Gen.iso19111.model.BoundCRS.source_crs (α := α) bound with | Gen.iso19111.model.Crs.Vertical _ => true | _ => false) && (match Gen.iso19111.model.BoundCRS.target_crs (α := α) bound with | Gen.iso19111.model.Crs.Vertical _ => true | _ => false)) && (Gen.iso19111.model.Crs.is_equivalent_to_with (α := α) (Gen.iso19111.model.BoundCRS.target_crs (α := α) bound) target Gen.iso19111.equiv.Equivalence.Equivalent)
  if hub_is_target = true then
    return #[(Gen.iso19111.bound_ops.with_endpoints (α := α)) bound]
  (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory (Gen.iso19111.model.BoundCRS.source_crs (α := α) bound) target context

@[nospecialize] def Gen.iso19111.bound_ops.concatenate.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Option (Gen.iso19111.model.CoordinateOperation α)) :=
  ((rec' ()).part0.iso19111_compound_compute_metadata) operations context

@[nospecialize] def Gen.iso19111.bound_ops.intermediate_operation.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (factory : Gen.iso19111.factory.CoordinateOperationFactory) (base_geog : (Gen.iso19111.model.Crs α)) (transformation : (Gen.iso19111.model.CoordinateOperation α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.CoordinateOperation α))) := do
  let some transformation_source := (Gen.iso19111.bound_ops.operation_source (α := α)) transformation
    | return none
  if ((Gen.iso19111.bound_ops.crs_equivalent (α := α)) base_geog transformation_source) = true then
    return none
  let t'1 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory base_geog transformation_source context
  return Rs.getO t'1 0

@[nospecialize] def Gen.iso19111.bound_ops.skip_horizontal_transformation.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (firsts : (Array (Gen.iso19111.model.CoordinateOperation α))) (hub : (Gen.iso19111.model.Crs α)) (hub_geog : (Gen.iso19111.model.GeographicCRS α)) (geog_dst : (Gen.iso19111.model.GeographicCRS α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  if firsts.isEmpty = true then
    return firsts
  let (hub_axes, target_axes) := (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) hub_geog), Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geog_dst))
  let (some src_axis, some dst_axis) := (Rs.getO hub_axes (2 : Int), Rs.getO target_axes (2 : Int))
    | return firsts
  if (((Int.ofNat hub_axes.size) ≠ (3 : Int)) ∨ ((Int.ofNat target_axes.size) ≠ (3 : Int))) ∨ (((Gen.iso19111.model.Axis.direction' (α := α) src_axis) = (Gen.iso19111.model.Axis.direction' (α := α) dst_axis)) ∧ (Num.eq (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) src_axis)) (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) dst_axis)))) then
    return firsts
  let conv_src := Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) src_axis)
  let conv_dst := Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) dst_axis)
  if Num.eq conv_dst (0.0 : α) then
    throw (Gen.iso19111.model.FactoryError.Invalid "Conversion factor of target unit is 0")
  let up := fun (axis : (Gen.iso19111.model.Axis α)) => Rs.eqIgnoreCase (Gen.iso19111.model.Axis.direction' (α := α) axis) "up"
  let down := fun (axis : (Gen.iso19111.model.Axis α)) => Rs.eqIgnoreCase (Gen.iso19111.model.Axis.direction' (α := α) axis) "down"
  let reversal := ((up src_axis) && (down dst_axis)) || ((down src_axis) && (up dst_axis))
  let factor := conv_src / conv_dst
  let hub_3d := Gen.iso19111.model.Crs.Geographic (((rec' ()).part0.iso19111_compound_promote_with_axis) hub_geog (some dst_axis))
  let t'1 ← (Gen.iso19111.model.Conversion.create_change_vertical_unit (α := α)) (Gen.iso19111.buildop.OpProps.name' (α := α) (Gen.iso19111.buildop.OpProps.new (α := α)) "Change of vertical unit") (if reversal = true then (-factor) else factor)
  let conversion := Gen.iso19111.model.Conversion.with_endpoints (α := α) t'1 hub hub_3d
  return firsts.filterMap (fun (first : (Gen.iso19111.model.CoordinateOperation α)) => ((rec' ()).part0.iso19111_bound_ops_concatenate) #[first, Gen.iso19111.model.CoordinateOperation.Conversion conversion] context)

@[nospecialize] def Gen.iso19111.compound.bound_cancels.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (horizontal : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (interpolation : (Gen.iso19111.model.GeographicCRS α)) : Bool := Id.run do
  let Gen.iso19111.model.Crs.Bound bound := horizontal
    | return false
  let (some base, some target'2) := ((Gen.iso19111.factory.geographic_of (α := α)) (Gen.iso19111.model.BoundCRS.source_crs (α := α) bound), (Gen.iso19111.factory.geographic_of (α := α)) target)
    | return false
  let some hub := (Gen.iso19111.factory.geographic_of (α := α)) (Gen.iso19111.model.BoundCRS.target_crs (α := α) bound)
    | return false
  return (Gen.iso19111.model.GeographicCRS.is_equivalent_to_with (α := α) base ((rec' ()).part2.iso19111_model_GeographicCRS_demote_to_2d target'2 none) Gen.iso19111.equiv.Equivalence.Equivalent) && (Gen.iso19111.model.GeographicCRS.is_equivalent_to_with (α := α) ((rec' ()).part2.iso19111_model_GeographicCRS_demote_to_2d hub none) ((rec' ()).part2.iso19111_model_GeographicCRS_demote_to_2d interpolation none) Gen.iso19111.equiv.Equivalence.Equivalent)

@[nospecialize] def Gen.iso19111.compound.bound_compound_to_geog3d.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let Gen.iso19111.model.Crs.Compound compound := source
    | return #[]
  let t'2 := Gen.iso19111.model.CompoundCRS.components' (α := α) compound
  if ¬ ((t'2.size = 2)) then
    return #[]
  let horizontal := Rs.idx t'2 0
  let vertical := Rs.idx t'2 1
  let some geog_dst := (Gen.iso19111.factory.geographic_of (α := α)) target
    | return #[]
  let t'3 ← ((rec' ()).part0.iso19111_compound_bound_horizontal_and_vertical_to_other_datum) factory source target context
  match t'3 with
  | some found =>
    return found
  | _ =>
    pure ()
  let t'4 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory horizontal target context
  let mut horizontal_ops := t'4
  if horizontal_ops.isEmpty = true then
    horizontal_ops := horizontal_ops ++ ((Gen.iso19111.compound.null_offset (α := α)) horizontal target).toArray
  let t'5 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory vertical target ((Gen.iso19111.compound.skip_horizontal_context (α := α)) context)
  let vertical_ops := t'5
  if (horizontal_ops.isEmpty = true) ∨ (vertical_ops.isEmpty = true) then
    return horizontal_ops
  let mut found : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  let mut has_interpolated := false
  for vertical_op in vertical_ops do
    let some interpolation := ((rec' ()).part0.iso19111_compound_interpolation_geographic_2d) vertical_op
      | continue
    let interpolation_crs := Gen.iso19111.model.Crs.Geographic interpolation
    let t'6 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory horizontal interpolation_crs context
    let mut to_interpolation := t'6
    if to_interpolation.isEmpty = true then
      to_interpolation := to_interpolation ++ ((Gen.iso19111.compound.null_offset (α := α)) horizontal interpolation_crs).toArray
    let height_axis := Rs.getO (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geog_dst)) (2 : Int)
    let interpolation_3d := Gen.iso19111.model.Crs.Geographic (((rec' ()).part0.iso19111_compound_promote_with_axis) interpolation height_axis)
    let mut t'7 : (Array (Gen.iso19111.model.CoordinateOperation α)) := default
    if (((rec' ()).part0.iso19111_compound_bound_cancels) horizontal target interpolation) = true then
      t'7 := to_interpolation.map (Gen.iso19111.model.CoordinateOperation.inverse (α := α))
    else
      let t'8 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory interpolation_3d target context
      let mut candidates := t'8
      if candidates.isEmpty = true then
        candidates := candidates ++ ((Gen.iso19111.compound.null_offset (α := α)) interpolation_3d target).toArray
      t'7 := candidates
    let from_interpolation := t'7
    for first in to_interpolation do
      for last in from_interpolation do
        found := found ++ (((rec' ()).part0.iso19111_compound_proj_based_horiz_vertical_horiz) source target first vertical_op last (Gen.iso19111.model.Crs.Geographic interpolation)).toArray
        has_interpolated := true
  for vertical_op in vertical_ops do
    if ((((rec' ()).part0.iso19111_compound_interpolation_geographic_2d) vertical_op).isNone = true) ∧ ((¬ (has_interpolated = true)) ∨ ((Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) vertical_op) = true)) then
      for horizontal_op in horizontal_ops do
        found := found ++ (((rec' ()).part0.iso19111_compound_proj_based_horiz_vertical) source target horizontal_op vertical_op geog_dst).toArray
  return found

@[nospecialize] def Gen.iso19111.compound.bound_horizontal_and_vertical_to_other_datum.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Array (Gen.iso19111.model.CoordinateOperation α)))) := do
  let Gen.iso19111.model.Crs.Compound compound := source
    | return none
  let t'2 := Gen.iso19111.model.CompoundCRS.components' (α := α) compound
  if ¬ ((t'2.size = 2) ∧ ((match Rs.idx t'2 0 with | Gen.iso19111.model.Crs.Bound horizontal => true | _ => false) = true) ∧ ((match Rs.idx t'2 1 with | Gen.iso19111.model.Crs.Bound vertical => true | _ => false) = true)) then
    return none
  let (horizontal) := (match Rs.idx t'2 0 with | Gen.iso19111.model.Crs.Bound horizontal => (horizontal) | _ => default : (Gen.iso19111.model.BoundCRS α))
  let (vertical) := (match Rs.idx t'2 1 with | Gen.iso19111.model.Crs.Bound vertical => (vertical) | _ => default : (Gen.iso19111.model.BoundCRS α))
  let some horizontal_geog := Gen.iso19111.model.Crs.extract_geographic_crs (α := α) (Gen.iso19111.model.BoundCRS.source_crs (α := α) horizontal)
    | return none
  let some target_geog := Gen.iso19111.model.Crs.extract_geographic_crs (α := α) target
    | return none
  let db := Gen.iso19111.factory.CoordinateOperationContext.database (α := α) context
  let horizontal_geog_crs := Gen.iso19111.model.Crs.Geographic horizontal_geog
  if (¬ ((Gen.iso19111.model.Crs.is_equivalent_to_with (α := α) ((rec' ()).part2.iso19111_model_Crs_demote_to_2d (Gen.iso19111.model.BoundCRS.target_crs (α := α) vertical) (some db)) horizontal_geog_crs Gen.iso19111.equiv.Equivalence.Equivalent) = true)) ∨ (((Gen.iso19111.equiv.same_geodetic_datum (α := α)) horizontal_geog_crs (Gen.iso19111.model.Crs.Geographic target_geog)) = true) then
    return none
  let vertical_dest := Gen.iso19111.model.BoundCRS.target_crs (α := α) vertical
  let t'4 ← (Gen.iso19111.model.CompoundCRS.create (α := α)) "" #[Gen.iso19111.model.BoundCRS.source_crs (α := α) horizontal, Gen.iso19111.model.Crs.Bound vertical]
  let first_source := t'4
  let t'5 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory (Gen.iso19111.model.Crs.Compound first_source) vertical_dest context
  let first := t'5
  let horizontal_dest := (rec' ()).part2.iso19111_model_Crs_promote_to_3d (Gen.iso19111.model.BoundCRS.target_crs (α := α) horizontal) (some db)
  let bound_geog := (rec' ()).part2.iso19111_model_Crs_promote_to_3d (Gen.iso19111.model.Crs.Bound ((Gen.iso19111.model.BoundCRS.create (α := α)) horizontal_geog_crs (Gen.iso19111.model.BoundCRS.target_crs (α := α) horizontal) (Gen.iso19111.model.BoundCRS.transformation' (α := α) horizontal))) (some db)
  let t'6 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory bound_geog horizontal_dest context
  let second := t'6
  let t'7 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory horizontal_dest target context
  let third := t'7
  let mut res : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  for op1 in first do
    let op1'8 := (Gen.iso19111.compound.with_endpoints (α := α)) op1 source vertical_dest
    for op2 in second do
      let op2'9 := (Gen.iso19111.compound.with_endpoints (α := α)) op2 vertical_dest horizontal_dest
      for op3 in third do
        res := res ++ (((rec' ()).part0.iso19111_compound_compute_metadata) #[op1'8, op2'9, op3] context).toArray
  return if res.isEmpty = true then none else (some res)

@[nospecialize] def Gen.iso19111.compound.chain.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (steps : (Array (Gen.iso19111.model.CoordinateOperation α))) (extent : (Option (Gen.iso19111.model.ObjectDomain α))) : (Gen.iso19111.model.CoordinateOperation α) := Id.run do
  let t'1 := steps
  let part__2 := t'1
  if ((part__2.size = 1)) then
    let only := Rs.idx part__2 0
    return only
  else
    match t'1 with
    | _ =>
      pure ()
  let accuracy := ((rec' ()).part0.iso19111_compound_get_accuracy_of_steps) steps
  let name := Rs.join (steps.map (Gen.iso19111.model.CoordinateOperation.name (α := α))) " + "
  let source := Option.map (fun x => x) ((Rs.getO steps 0).bind (Gen.iso19111.bound_ops.operation_source (α := α)))
  let target := Option.map (fun x => x) ((steps.back?).bind (Gen.iso19111.bound_ops.operation_target (α := α)))
  let mut identified := (Gen.iso19111.model.Identified.named (α := α)) name
  identified := ({ identified with domains := extent.toArray } : (Gen.iso19111.model.Identified α))
  let interpolation := Option.map (fun x => x) ((Gen.iso19111.buildop.concatenation_interpolation (α := α)) steps)
  return Gen.iso19111.model.CoordinateOperation.Concatenated ({ identified := identified, steps := steps.map (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => ({ operation := operation, reverse := false } : (Gen.iso19111.model.ConcatenatedStep α))), source := source, target := target, accuracy := if (decide (accuracy ≥ (0.0 : α))) then some ((Gen.iso19111.compound.stored_accuracy (α := α)) accuracy) else none, accuracy_text := none, version := none, computed_name := true, source_epoch := none, target_epoch := none, proj_based := none, interpolation := interpolation } : (Gen.iso19111.model.ConcatenatedOperation α))

@[nospecialize] def Gen.iso19111.compound.combine.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (horizontal : (Gen.iso19111.model.CoordinateOperation α)) (vertical : (Gen.iso19111.model.CoordinateOperation α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Option (Gen.iso19111.model.CoordinateOperation α)) := do
  let t'1 ← (Gen.iso19111.factory.geographic_of (α := α)) target
  let geog_dst := t'1
  if ((Gen.iso19111.compound.is_null_offset (α := α)) horizontal) = true then
    let t'2 ← ((rec' ()).part0.iso19111_compound_proj_based_horiz_vertical) source target horizontal vertical geog_dst
    let mut operation := t'2
    match operation with
    | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated =>
      let mut concatenated := concatenated
      concatenated := ({ concatenated with identified := ({ concatenated.identified with domains := ((Gen.iso19111.factory.operation_extent (α := α)) vertical).toArray } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.ConcatenatedOperation α))
      operation := Gen.iso19111.model.CoordinateOperation.Concatenated concatenated
    | _ =>
      pure ()
    return (← some operation)
  let steps := #[horizontal, vertical]
  let mut t'5 : (Option (Gen.iso19111.model.ObjectDomain α)) := default
  let t'6 := (Gen.iso19111.derived.joint_extent (α := α)) steps
  match t'6 with
  | some domain =>
    t'5 := domain
  | none =>
    if ((Gen.iso19111.factory.CoordinateOperationContext.disallows_empty_intersection (α := α) context) = true) then
      return (← none)
    else
      match t'6 with
      | none =>
        t'5 := none
      | _ =>
        return default
  | _ =>
    match t'6 with
    | none =>
      t'5 := none
    | _ =>
      return default
  let domain := t'5
  let t'7 ← ((rec' ()).part0.iso19111_compound_proj_based_horiz_vertical) source target horizontal vertical geog_dst
  let mut operation := t'7
  match operation with
  | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated =>
    let mut concatenated := concatenated
    concatenated := ({ concatenated with identified := ({ concatenated.identified with domains := domain.toArray } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.ConcatenatedOperation α))
    operation := Gen.iso19111.model.CoordinateOperation.Concatenated concatenated
  | _ =>
    pure ()
  some operation

@[nospecialize] def Gen.iso19111.compound.compound_horizontal_vertical.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (horizontal : (Gen.iso19111.model.Crs α)) (vertical : (Gen.iso19111.model.Crs α)) (geog_src : (Gen.iso19111.model.GeographicCRS α)) (geog_dst : (Gen.iso19111.model.GeographicCRS α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let db := Gen.iso19111.factory.CoordinateOperationContext.database (α := α) context
  let ignore_grids := decide (context.grid_availability = Gen.iso19111.factory.GridAvailabilityUse.IgnoreGridAvailability)
  let t'1 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory horizontal target context
  let horiz_transforms := t'1
  let has_all_grids := (fun (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) => (Id.run do
          let mut registered := false
          for operation in operations do
            if ¬ (((Gen.iso19111.compound.has_identifiers (α := α)) operation) = true) then
              continue
            registered := true
            if (ignore_grids = true) ∨ (((Option.map (fun (grids : (Array Gen.iso19111.factory.GridDescription)) => grids.all (fun (grid : Gen.iso19111.factory.GridDescription) => grid.info.available)) (Gen.iso19111.model.CoordinateOperation.grids_needed (α := α) operation db context.grid_availability).toOption).getD false) = true) then
              return (true, true)
          return (false, registered)))
  let mut res : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  let mut vertical_transforms : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  match Gen.iso19111.model.Crs.extract_vertical_crs (α := α) vertical with
  | some vertical_crs =>
    let skip_horizontal := (Gen.iso19111.compound.skip_horizontal_context (α := α)) context
    let t'3 ← ((rec' ()).part0.iso19111_compound_vertical_to_geog_candidates) factory vertical vertical_crs target geog_src skip_horizontal
    vertical_transforms := t'3
    let (found_with_all_grids, _) := has_all_grids vertical_transforms
    let src_geographic := Gen.iso19111.model.Crs.Geographic geog_src
    let dst_geographic := Gen.iso19111.model.Crs.Geographic geog_dst
    if (¬ ((Gen.iso19111.model.Crs.is_equivalent_to_with (α := α) src_geographic dst_geographic Gen.iso19111.equiv.Equivalence.Equivalent) = true)) ∧ (¬ ((Gen.iso19111.model.GeographicCRS.is_2d_part_of_3d (α := α) geog_src geog_dst) = true)) then
      let geog_tmp := Gen.iso19111.model.Crs.Geographic ((rec' ()).part2.iso19111_model_GeographicCRS_promote_to_3d_with_axis ((rec' ()).part2.iso19111_model_GeographicCRS_demote_to_2d geog_src (some db)) (some db) (Rs.getO (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geog_dst)) (2 : Int)))
      let t'4 ← ((rec' ()).part0.iso19111_compound_vertical_to_geog_candidates) factory vertical vertical_crs geog_tmp geog_src skip_horizontal
      let vertical_tmp := t'4
      let (found_with_all_grids_2, found_registered) := has_all_grids vertical_tmp
      if (found_with_all_grids_2 = true) ∧ (¬ (found_with_all_grids = true)) then
        vertical_transforms := vertical_tmp
      else
        if found_registered = true then
          vertical_transforms := vertical_transforms ++ vertical_tmp
    if (vertical_transforms.all (Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α))) = true then
      let mut candidates : (Array (String × (Gen.iso19111.model.Crs α))) := #[]
      for operation in horiz_transforms do
        if (Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) operation) = true then
          continue
        let Gen.iso19111.model.CoordinateOperation.Concatenated concatenated := operation
          | continue
        for step in Gen.iso19111.model.ConcatenatedOperation.steps' (α := α) concatenated do
          let some sub_target := (Gen.iso19111.bound_ops.operation_target (α := α)) (Gen.iso19111.model.ConcatenatedStep.operation' (α := α) step)
            | continue
          let tmp := (rec' ()).part2.iso19111_model_Crs_promote_to_3d sub_target (some db)
          if (¬ ((Gen.iso19111.model.Crs.identifiers (α := α) tmp).isEmpty = true)) ∧ (¬ ((Gen.iso19111.model.Crs.is_equivalent_to_with (α := α) tmp target Gen.iso19111.equiv.Equivalence.Equivalent) = true)) then
            let t'7 := Gen.iso19111.model.Crs.name (α := α) tmp
            if ¬ Rs.mapHas candidates t'7 then
              candidates := Rs.mapPut (some Rs.cmpS) candidates t'7 tmp
      for geog_tmp in candidates.map fun e => e.2 do
        let t'8 ← ((rec' ()).part0.iso19111_compound_vertical_to_geog_candidates) factory vertical vertical_crs geog_tmp geog_src context
        let vertical_tmp := t'8
        if (vertical_tmp.all (Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α))) = true then
          continue
        let t'9 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory source geog_tmp context
        let ops1 := t'9
        let t'10 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory geog_tmp target context
        let ops2 := t'10
        for op1 in ops1.filter (fun (op : (Gen.iso19111.model.CoordinateOperation α)) => !(Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) op)) do
          for op2 in ops2.filter (fun (op : (Gen.iso19111.model.CoordinateOperation α)) => !(Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) op)) do
            res := res ++ (((rec' ()).part0.iso19111_compound_compute_metadata) #[op1, op2] context).toArray
  | _ =>
    pure ()
  if (horiz_transforms.isEmpty = true) ∨ (vertical_transforms.isEmpty = true) then
    return horiz_transforms
  let target_2d := (rec' ()).part2.iso19111_model_Crs_demote_to_2d target (some db)
  let same_geog := Gen.iso19111.model.Crs.is_equivalent_to_with (α := α) horizontal target_2d Gen.iso19111.equiv.Equivalence.Equivalent
  let mut cache : (Array (String × ((Array (Gen.iso19111.model.CoordinateOperation α)) × (Array (Gen.iso19111.model.CoordinateOperation α))))) := #[]
  let mut with_interpolation := false
  for vertical_transform in vertical_transforms do
    let some interpolation_geog := ((rec' ()).part0.iso19111_compound_interpolation_geographic) vertical_transform (some db)
      | continue
    let key := Option.map (fun (identifier : Gen.iso19111.model.Identifier) => (Gen.iso19111.model.Identifier.code_space' (α := α) identifier) ++ ":" ++ (Gen.iso19111.model.Identifier.code' (α := α) identifier)) (Rs.getO (Gen.iso19111.model.GeographicCRS.identifiers (α := α) interpolation_geog) 0)
    let cached := key.bind (fun (key'12 : String) => Rs.mapGet cache key'12)
    let mut t'13 : ((Array (Gen.iso19111.model.CoordinateOperation α)) × (Array (Gen.iso19111.model.CoordinateOperation α))) := default
    match cached with
    | some pair =>
      t'13 := pair
    | none =>
      let t'16 ← ((rec' ()).part0.iso19111_compound_interpolation_legs) factory horizontal target interpolation_geog geog_dst context
      let pair := t'16
      match key with
      | some key'17 =>
        let t'19 := Rs.mapGet cache key'17
        cache := Rs.mapPut (some Rs.cmpS) cache key'17 pair
      | _ =>
        pure ()
      t'13 := pair
    let (src_to_interp, interp_to_target) := t'13
    let interpolation := Gen.iso19111.model.Crs.Geographic interpolation_geog
    let has_only_one_op := (decide ((Int.ofNat src_to_interp.size) = (1 : Int))) && (decide ((Int.ofNat interp_to_target.size) = (1 : Int)))
    for first in src_to_interp do
      for last in interp_to_target do
        if (¬ (has_only_one_op = true)) ∧ (((same_geog = true) ∧ (((Gen.iso19111.compound.datum_names_used (α := α)) first) ≠ ((Gen.iso19111.compound.datum_names_used (α := α)) last))) ∨ (¬ (((Gen.iso19111.compound.compatible_transformations (α := α)) first last) = true))) then
          continue
        match ((rec' ()).part0.iso19111_compound_horiz_vertical_horiz_checked) source target first vertical_transform last interpolation context with
        | some operation =>
          res := res.push operation
          with_interpolation := true
        | _ =>
          pure ()
  for vertical_transform in vertical_transforms do
    if ((((rec' ()).part0.iso19111_compound_interpolation_geographic) vertical_transform (some db)).isNone = true) ∧ ((¬ (with_interpolation = true)) ∨ ((Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) vertical_transform) = true)) then
      for horizontal_transform in horiz_transforms do
        res := res ++ (((rec' ()).part0.iso19111_compound_combine) source target horizontal_transform vertical_transform context).toArray
  return res

@[nospecialize] def Gen.iso19111.compound.compound_point_motion.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let (Gen.iso19111.model.Crs.Compound src, Gen.iso19111.model.Crs.Compound dst) := (source, target)
    | return #[]
  let some (source_epoch, target_epoch) := Gen.iso19111.factory.Epochs.differing (α := α) epochs
    | return #[]
  let (src_components, dst_components) := (Gen.iso19111.model.CompoundCRS.components' (α := α) src, Gen.iso19111.model.CompoundCRS.components' (α := α) dst)
  if (src_components.isEmpty = true) ∨ ((Int.ofNat src_components.size) ≠ (Int.ofNat dst_components.size)) then
    return #[]
  let (some src_geog, some dst_geog) := (Gen.iso19111.model.Crs.extract_geographic_crs (α := α) (Rs.idx src_components (0 : Int)), Gen.iso19111.model.Crs.extract_geographic_crs (α := α) (Rs.idx dst_components (0 : Int)))
    | return #[]
  if ¬ ((Gen.iso19111.model.GeographicCRS.is_equivalent_to_with (α := α) src_geog dst_geog Gen.iso19111.equiv.Equivalence.Equivalent) = true) then
    return #[]
  let src_geog'2 := Gen.iso19111.model.Crs.Geographic src_geog
  let t'3 ← ((rec' ()).part1.iso19111_factory_point_motion_candidates) src_geog'2 context
  if t'3.isEmpty = true then
    return #[]
  let geog3d := (rec' ()).part2.iso19111_model_Crs_promote_to_3d src_geog'2 (some (Gen.iso19111.factory.CoordinateOperationContext.database (α := α) context))
  let t'4 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_candidates_at_epochs factory source ({ source := some source_epoch, target := some source_epoch } : (Gen.iso19111.factory.Epochs α)) geog3d context
  let ops_first := t'4
  let t'5 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_candidates_at_epochs factory geog3d ({ source := some source_epoch, target := some target_epoch } : (Gen.iso19111.factory.Epochs α)) geog3d context
  let ops_middle := t'5
  let t'6 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_candidates_at_epochs factory geog3d ({ source := some target_epoch, target := some target_epoch } : (Gen.iso19111.factory.Epochs α)) target context
  let ops_last := t'6
  let mut res : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  for first in ops_first.filter (fun (op : (Gen.iso19111.model.CoordinateOperation α)) => !(Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) op)) do
    for middle in ops_middle.filter (fun (op : (Gen.iso19111.model.CoordinateOperation α)) => !(Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) op)) do
      for last in ops_last.filter (fun (op : (Gen.iso19111.model.CoordinateOperation α)) => !(Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) op)) do
        res := res ++ (((rec' ()).part0.iso19111_compound_compute_metadata) #[first, middle, last] context).toArray
  return res

@[nospecialize] def Gen.iso19111.compound.compound_to_compound.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let (Gen.iso19111.model.Crs.Compound src, Gen.iso19111.model.Crs.Compound dst) := (source, target)
    | return #[]
  let (src_components, dst_components) := (Gen.iso19111.model.CompoundCRS.components' (α := α) src, Gen.iso19111.model.CompoundCRS.components' (α := α) dst)
  if (src_components.isEmpty = true) ∨ ((Int.ofNat src_components.size) ≠ (Int.ofNat dst_components.size)) then
    return #[]
  let (some src_geog, some dst_geog) := (Gen.iso19111.model.Crs.extract_geographic_crs (α := α) (Rs.idx src_components (0 : Int)), Gen.iso19111.model.Crs.extract_geographic_crs (α := α) (Rs.idx dst_components (0 : Int)))
    | return #[]
  let db := Gen.iso19111.factory.CoordinateOperationContext.database (α := α) context
  let same_geog := Gen.iso19111.model.GeographicCRS.is_equivalent_to_with (α := α) src_geog dst_geog Gen.iso19111.equiv.Equivalence.Equivalent
  let inter_src := (rec' ()).part2.iso19111_model_Crs_promote_to_3d (Gen.iso19111.model.Crs.Geographic src_geog) (some db)
  let inter_dst := if same_geog = true then inter_src else ((rec' ()).part2.iso19111_model_Crs_promote_to_3d (Gen.iso19111.model.Crs.Geographic dst_geog) (some db))
  let t'1 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_candidates_at_epochs factory inter_src epochs inter_dst context
  let geog_ops := t'1
  let mut res : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  let t'2 := (src_components, dst_components)
  let (part__3, part__4) := t'2
  if ((part__3.size = 2) ∧ ((match Rs.idx part__3 0 with | Gen.iso19111.model.Crs.Bound src_horizontal => true | _ => false) = true) ∧ ((match Rs.idx part__3 1 with | Gen.iso19111.model.Crs.Bound src_vertical => true | _ => false) = true)) ∧ ((part__4.size = 2) ∧ ((match Rs.idx part__4 0 with | Gen.iso19111.model.Crs.Bound dst_horizontal => true | _ => false) = true) ∧ ((match Rs.idx part__4 1 with | Gen.iso19111.model.Crs.Bound dst_vertical => true | _ => false) = true)) then
    let (src_horizontal) := (match Rs.idx part__3 0 with | Gen.iso19111.model.Crs.Bound src_horizontal => (src_horizontal) | _ => default : (Gen.iso19111.model.BoundCRS α))
    let (src_vertical) := (match Rs.idx part__3 1 with | Gen.iso19111.model.Crs.Bound src_vertical => (src_vertical) | _ => default : (Gen.iso19111.model.BoundCRS α))
    let (dst_horizontal) := (match Rs.idx part__4 0 with | Gen.iso19111.model.Crs.Bound dst_horizontal => (dst_horizontal) | _ => default : (Gen.iso19111.model.BoundCRS α))
    let (dst_vertical) := (match Rs.idx part__4 1 with | Gen.iso19111.model.Crs.Bound dst_vertical => (dst_vertical) | _ => default : (Gen.iso19111.model.BoundCRS α))
    if ((Gen.iso19111.model.Crs.is_equivalent_to_with (α := α) (Gen.iso19111.model.BoundCRS.target_crs (α := α) src_horizontal) (Gen.iso19111.model.BoundCRS.target_crs (α := α) dst_horizontal) Gen.iso19111.equiv.Equivalence.Equivalent) = true) ∧ (¬ ((Gen.iso19111.model.Crs.is_equivalent_to_with (α := α) (Gen.iso19111.model.Crs.Bound src_vertical) (Gen.iso19111.model.Crs.Bound dst_vertical) Gen.iso19111.equiv.Equivalence.Equivalent) = true)) then
      let hub := (rec' ()).part2.iso19111_model_Crs_promote_to_3d (Gen.iso19111.model.BoundCRS.target_crs (α := α) src_horizontal) (some db)
      let t'5 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory source hub context
      let ops1 := t'5
      let t'6 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory hub target context
      let ops2 := t'6
      for op1 in ops1 do
        for op2 in ops2 do
          res := res ++ (((rec' ()).part0.iso19111_compound_compute_metadata) #[op1, op2] context).toArray
      return res
  else
    match t'2 with
    | _ =>
      pure ()
  let mut vertical_transforms : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  let mut tried_vertical := false
  let mut through_intermediate := false
  if (Int.ofNat src_components.size) ≥ (2 : Int) then
    match (Gen.iso19111.model.Crs.extract_vertical_crs (α := α) (Rs.idx src_components (1 : Int)), Gen.iso19111.model.Crs.extract_vertical_crs (α := α) (Rs.idx dst_components (1 : Int))) with
    | (some vert_src, some vert_dst) =>
      if ¬ ((Gen.iso19111.model.Crs.is_equivalent_to_with (α := α) (Rs.idx src_components (1 : Int)) (Rs.idx dst_components (1 : Int)) Gen.iso19111.equiv.Equivalence.Equivalent) = true) then
        let has_geoid := (!(Gen.iso19111.model.VerticalCRS.geoid_models' (α := α) vert_src).isEmpty) || (!(Gen.iso19111.model.VerticalCRS.geoid_models' (α := α) vert_dst).isEmpty)
        if ((has_geoid = true) ∧ (¬ (((Gen.iso19111.compound.cgvd_transition (α := α)) vert_src vert_dst) = true))) ∧ (¬ (((Gen.iso19111.compound.cgvd_transition (α := α)) vert_dst vert_src) = true)) then
          through_intermediate := true
        else
          tried_vertical := true
          let t'7 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory (Rs.idx src_components (1 : Int)) (Rs.idx dst_components (1 : Int)) context
          vertical_transforms := t'7
          through_intermediate := (!(Gen.iso19111.model.VerticalCRS.same_datum (α := α) vert_src vert_dst db)) && (((decide ((Int.ofNat vertical_transforms.size) = (1 : Int))) && (Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) (Rs.idx vertical_transforms (0 : Int)))) || (((((!same_geog) && (!(Gen.iso19111.model.Crs.identifiers (α := α) inter_src).isEmpty)) && (!(Gen.iso19111.model.Crs.identifiers (α := α) inter_dst).isEmpty)) && (!geog_ops.isEmpty)) && (!(Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) (Rs.idx geog_ops (0 : Int))))))
    | _ =>
      pure ()
  if through_intermediate = true then
    match Rs.idx src_components (0 : Int) with
    | Gen.iso19111.model.Crs.Bound bound =>
      if (¬ ((match Rs.idx dst_components (0 : Int) with | Gen.iso19111.model.Crs.Bound _ => true | _ => false) = true)) ∧ ((Gen.iso19111.model.Crs.is_equivalent_to_with (α := α) (Gen.iso19111.model.BoundCRS.target_crs (α := α) bound) (Rs.idx dst_components (0 : Int)) Gen.iso19111.equiv.Equivalence.Equivalent) = true) then
        let interm := (rec' ()).part2.iso19111_model_Crs_promote_to_3d (Rs.idx dst_components (0 : Int)) (some db)
        let t'10 ← (rec' ()).part0.iso19111_compound_through_crs factory source target interm context res
        res := t'10
        if ¬ (res.isEmpty = true) then
          return res
    | _ =>
      match Rs.idx dst_components (0 : Int) with
      | Gen.iso19111.model.Crs.Bound bound =>
        if (Gen.iso19111.model.Crs.is_equivalent_to_with (α := α) (Gen.iso19111.model.BoundCRS.target_crs (α := α) bound) (Rs.idx src_components (0 : Int)) Gen.iso19111.equiv.Equivalence.Equivalent) = true then
          let interm := (rec' ()).part2.iso19111_model_Crs_promote_to_3d (Rs.idx src_components (0 : Int)) (some db)
          let t'14 ← (rec' ()).part0.iso19111_compound_through_crs factory source target interm context res
          res := t'14
          if ¬ (res.isEmpty = true) then
            return res
      | _ =>
        pure ()
    let t'16 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory source inter_src context
    let ops_src_to_geog := t'16
    let t'17 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory inter_dst target context
    let ops_geog_to_target := t'17
    let has_nontrivial_src := (Gen.iso19111.compound.has_nontrivial_transformation (α := α)) db ops_src_to_geog
    let has_nontrivial_target := (Gen.iso19111.compound.has_nontrivial_transformation (α := α)) db ops_geog_to_target
    let mut best := ((-1.0 : α), (0 : Int))
    if (has_nontrivial_src = true) ∧ (has_nontrivial_target = true) then
      for pass in Rs.rangeI (0 : Int) ((1 : Int) + 1) do
        if ¬ (res.isEmpty = true) then
          break
        for op1 in ops_src_to_geog do
          if ((pass = (0 : Int)) ∧ ((Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) op1) = true)) ∨ (((Gen.iso19111.compound.is_ballpark_vertical (α := α)) op1) = true) then
            continue
          for op2 in geog_ops do
            for op3 in ops_geog_to_target do
              if ((pass = (0 : Int)) ∧ ((Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) op3) = true)) ∨ (((Gen.iso19111.compound.is_ballpark_vertical (α := α)) op3) = true) then
                continue
              let steps := if same_geog = true then #[op1, op3] else #[op1, op2, op3]
              match ((rec' ()).part0.iso19111_compound_compute_metadata) steps context with
              | some operation =>
                let accuracy := ((rec' ()).part0.iso19111_compound_get_accuracy) operation
                if ((Gen.iso19111.compound.improves (α := α)) accuracy ((Gen.iso19111.compound.get_step_count (α := α)) operation) best) = true then
                  best := (accuracy, (Gen.iso19111.compound.get_step_count (α := α)) operation)
                res := res.push operation
              | _ =>
                pure ()
    if ((res.isEmpty = true) ∨ ((Gen.iso19111.model.Crs.identifiers (α := α) inter_src).isEmpty = true)) ∨ ((Gen.iso19111.model.Crs.identifiers (α := α) inter_dst).isEmpty = true) then
      if ((¬ ((Gen.iso19111.model.GeographicCRS.identifiers (α := α) src_geog).isEmpty = true)) ∧ (¬ ((Gen.iso19111.model.Crs.identifiers (α := α) inter_dst).isEmpty = true))) ∧ (has_nontrivial_target = true) then
        let t'18 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory source inter_dst context
        let ops_src_to_inter_dst := t'18
        if ((Gen.iso19111.compound.has_nontrivial_transformation (α := α)) db ops_src_to_inter_dst) = true then
          let (t'20, t'21) := (rec' ()).part0.iso19111_compound_two_steps ops_src_to_inter_dst ops_geog_to_target context res best
          res := t'20
          best := t'21
      if ((¬ ((Gen.iso19111.model.GeographicCRS.identifiers (α := α) dst_geog).isEmpty = true)) ∧ (¬ ((Gen.iso19111.model.Crs.identifiers (α := α) inter_src).isEmpty = true))) ∧ (has_nontrivial_src = true) then
        let t'22 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory inter_src target context
        let ops_inter_src_to_target := t'22
        if ((Gen.iso19111.compound.has_nontrivial_transformation (α := α)) db ops_inter_src_to_target) = true then
          let (t'24, t'25) := (rec' ()).part0.iso19111_compound_two_steps ops_src_to_geog ops_inter_src_to_target context res best
          res := t'24
          best := t'25
    if ¬ (res.isEmpty = true) then
      return res
    if ¬ (tried_vertical = true) then
      let t'26 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory (Rs.idx src_components (1 : Int)) (Rs.idx dst_components (1 : Int)) context
      vertical_transforms := t'26
  let mut interpolation_names : (Array String) := #[]
  let mut vector_interpolation : (Array (Gen.iso19111.model.Crs α)) := #[]
  for vertical_transform in vertical_transforms do
    let mut interpolation := Gen.iso19111.model.Crs.Geographic src_geog
    match (Gen.iso19111.buildop.interpolation_crs_of (α := α)) vertical_transform with
    | some interpolation_crs =>
      if ¬ ((interpolation_names.any (fun (name : String) => decide (name = (Gen.iso19111.model.Crs.name (α := α) interpolation_crs)))) = true) then
        interpolation_names := interpolation_names.push (Gen.iso19111.model.Crs.name (α := α) interpolation_crs)
        let interpolation_3d := (rec' ()).part2.iso19111_model_Crs_promote_to_3d interpolation_crs (some db)
        if ¬ ((Gen.iso19111.model.Crs.identifiers (α := α) interpolation_3d).isEmpty = true) then
          vector_interpolation := vector_interpolation.push interpolation_3d
      interpolation := interpolation_crs
    | _ =>
      match (Rs.idx src_components (0 : Int), Rs.idx dst_components (0 : Int)) with
      | (Gen.iso19111.model.Crs.Bound src0, Gen.iso19111.model.Crs.Bound dst0) =>
        match Gen.iso19111.model.BoundCRS.target_crs (α := α) src0 with
        | Gen.iso19111.model.Crs.Geographic hub =>
          if (Gen.iso19111.model.Crs.is_equivalent_to_with (α := α) (Gen.iso19111.model.BoundCRS.target_crs (α := α) src0) (Gen.iso19111.model.BoundCRS.target_crs (α := α) dst0) Gen.iso19111.equiv.Equivalence.Equivalent) = true then
            interpolation := Gen.iso19111.model.Crs.Geographic hub
        | _ =>
          pure ()
      | _ =>
        match Rs.idx src_components (0 : Int) with
        | Gen.iso19111.model.Crs.Bound src0 =>
          if (Gen.iso19111.model.Crs.is_equivalent_to_with (α := α) (Gen.iso19111.model.BoundCRS.target_crs (α := α) src0) (Gen.iso19111.model.Crs.Geographic dst_geog) Gen.iso19111.equiv.Equivalence.Equivalent) = true then
            interpolation := Gen.iso19111.model.Crs.Geographic dst_geog
        | _ =>
          pure ()
    let t'31 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory (Rs.idx src_components (0 : Int)) interpolation context
    let ops_src := t'31
    let t'32 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory interpolation (Rs.idx dst_components (0 : Int)) context
    let ops_dst := t'32
    for op_src in ops_src do
      for op_dst in ops_dst do
        match ((rec' ()).part0.iso19111_compound_horiz_vertical_horiz_checked) source target op_src vertical_transform op_dst interpolation context with
        | some operation =>
          res := res.push operation
        | _ =>
          pure ()
    if (((((Int.ofNat vertical_transforms.size) = (1 : Int)) ∧ ((Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) vertical_transform) = true)) ∧ ((match Rs.idx src_components (0 : Int) with | Gen.iso19111.model.Crs.Projected _ => true | _ => false) = true)) ∧ ((match Rs.idx dst_components (0 : Int) with | Gen.iso19111.model.Crs.Projected _ => true | _ => false) = true)) ∧ ((Gen.iso19111.model.CoordinateOperation.name (α := α) vertical_transform) = ("Transformation from " ++ (Gen.iso19111.model.Crs.name (α := α) (Rs.idx src_components (1 : Int))) ++ " to " ++ (Gen.iso19111.model.Crs.name (α := α) (Rs.idx dst_components (1 : Int))) ++ " (ballpark vertical transformation)")) then
      let t'33 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_registry_operations factory (Rs.idx src_components (0 : Int)) (Rs.idx dst_components (0 : Int)) context
      for horizontal in t'33 do
        res := res ++ (((rec' ()).part0.iso19111_compound_horizontal_null_vertical) source target horizontal vertical_transform (Gen.iso19111.model.Crs.Geographic dst_geog)).toArray
  for interpolation in vector_interpolation do
    let t'34 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory source interpolation context
    let ops_src := t'34.filter (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => !(Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) operation))
    if ops_src.isEmpty = true then
      continue
    let t'35 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory interpolation target context
    let ops_dst := t'35.filter (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => !(Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) operation))
    for op1 in ops_src do
      for op2 in ops_dst do
        res := res ++ (((rec' ()).part0.iso19111_compound_compute_metadata) #[op1, op2] context).toArray
  if vertical_transforms.isEmpty = true then
    let t'36 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory (Rs.idx src_components (0 : Int)) (Rs.idx dst_components (0 : Int)) context
    for operation in t'36 do
      res := res.push ((Gen.iso19111.compound.with_endpoints (α := α)) operation source target)
  return res

@[nospecialize] def Gen.iso19111.compound.compound_to_geog3d.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let Gen.iso19111.model.Crs.Compound compound := source
    | return #[]
  let some geog_dst := (Gen.iso19111.factory.geographic_of (α := α)) target
    | return #[]
  let t'2 := Gen.iso19111.model.CompoundCRS.components' (α := α) compound
  if ¬ ((t'2.size = 2)) then
    return #[]
  let horizontal := Rs.idx t'2 0
  let vertical := Rs.idx t'2 1
  let inherited := Gen.iso19111.factory.CoordinateOperationContext.with_inherited_extents (α := α) context source target
  match (Gen.iso19111.derived.derived_base (α := α)) horizontal with
  | some base =>
    return (← ((rec' ()).part0.iso19111_compound_derived_horizontal_to_geog) factory source target base vertical epochs inherited)
  | _ =>
    pure ()
  let t'3 ← ((rec' ()).part0.iso19111_compound_nad83_csrs_v7_epoch_hack) factory source target horizontal vertical geog_dst epochs inherited
  match t'3 with
  | some found =>
    return found
  | _ =>
    pure ()
  match horizontal with
  | Gen.iso19111.model.Crs.Bound bound =>
    match (Gen.iso19111.derived.derived_base (α := α)) (Gen.iso19111.model.BoundCRS.source_crs (α := α) bound) with
    | some base =>
      let bound_base := Gen.iso19111.model.Crs.Bound ((Gen.iso19111.model.BoundCRS.create (α := α)) base (Gen.iso19111.model.BoundCRS.target_crs (α := α) bound) (Gen.iso19111.model.BoundCRS.transformation' (α := α) bound))
      return (← ((rec' ()).part0.iso19111_compound_derived_horizontal_to_geog) factory source target bound_base vertical epochs inherited)
    | _ =>
      pure ()
  | _ =>
    pure ()
  if (Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geog_dst)).size) ≠ (3 : Int) then
    return (← ((rec' ()).part0.iso19111_compound_horizontal_only) factory source target horizontal context)
  let t'6 := vertical
  match t'6 with
  | Gen.iso19111.model.Crs.Vertical _ =>
    pure ()
  | Gen.iso19111.model.Crs.Derived derived =>
    if ((Gen.iso19111.niche.DerivedCRS.kind (α := α) derived) = Gen.iso19111.niche.DerivedKind.Vertical) then
      pure ()
    else
      match t'6 with
      | Gen.iso19111.model.Crs.Bound bound =>
        if ((match Gen.iso19111.model.BoundCRS.source_crs (α := α) bound with | Gen.iso19111.model.Crs.Vertical _ => true | _ => false) = true) then
          pure ()
        else
          match t'6 with
          | _ =>
            return #[]
      | _ =>
        match t'6 with
        | _ =>
          return #[]
  | _ =>
    match t'6 with
    | Gen.iso19111.model.Crs.Bound bound =>
      if ((match Gen.iso19111.model.BoundCRS.source_crs (α := α) bound with | Gen.iso19111.model.Crs.Vertical _ => true | _ => false) = true) then
        pure ()
      else
        match t'6 with
        | _ =>
          return #[]
    | _ =>
      match t'6 with
      | _ =>
        return #[]
  if (match vertical with | Gen.iso19111.model.Crs.Bound _ => true | _ => false) = true then
    return (← ((rec' ()).part0.iso19111_compound_bound_compound_to_geog3d) factory source target context)
  let some geog_src := (Gen.iso19111.bound.extract_geographic (α := α)) horizontal
    | return #[]
  ((rec' ()).part0.iso19111_compound_compound_horizontal_vertical) factory source target horizontal vertical geog_src geog_dst inherited

@[nospecialize] def Gen.iso19111.compound.compute_metadata.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Option (Gen.iso19111.model.CoordinateOperation α)) := Id.run do
  let steps := (Gen.iso19111.compound.kept_steps (α := α)) operations
  let extent := (Gen.iso19111.derived.joint_extent (α := α)) steps
  if (extent.isNone = true) ∧ ((Gen.iso19111.factory.CoordinateOperationContext.disallows_empty_intersection (α := α) context) = true) then
    return none
  return some (((rec' ()).part0.iso19111_compound_chain) steps extent.join)

@[nospecialize] def Gen.iso19111.compound.compute_metadata_unchecked.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) : (Gen.iso19111.model.CoordinateOperation α) :=
  (let steps := (Gen.iso19111.compound.kept_steps (α := α)) operations; let extent := ((Gen.iso19111.derived.joint_extent (α := α)) steps).join; ((rec' ()).part0.iso19111_compound_chain) steps extent)

@[nospecialize] def Gen.iso19111.compound.concatenate_vertical_steps.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (steps : (Array (Gen.iso19111.model.CoordinateOperation α))) (vertical : (Gen.iso19111.model.Crs α)) (geog : (Gen.iso19111.model.GeographicCRS α)) : (Gen.iso19111.model.CoordinateOperation α) := Id.run do
  let mut operation := ((rec' ()).part0.iso19111_compound_compute_metadata_unchecked) steps
  match operation with
  | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated =>
    let mut concatenated := concatenated
    concatenated := ({ concatenated with source := some vertical } : (Gen.iso19111.model.ConcatenatedOperation α))
    operation := Gen.iso19111.model.CoordinateOperation.Concatenated concatenated
    concatenated := ({ concatenated with target := some (Gen.iso19111.model.Crs.Geographic geog) } : (Gen.iso19111.model.ConcatenatedOperation α))
    operation := Gen.iso19111.model.CoordinateOperation.Concatenated concatenated
  | _ =>
    pure ()
  return operation

@[nospecialize] def Gen.iso19111.compound.derived_horizontal_to_geog.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (base : (Gen.iso19111.model.Crs α)) (vertical : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let t'1 ← (Gen.iso19111.model.CompoundCRS.create (α := α)) ((Gen.iso19111.model.Crs.name (α := α) base) ++ " + " ++ (Gen.iso19111.model.Crs.name (α := α) vertical)) #[base, vertical]
  let interm := Gen.iso19111.model.Crs.Compound t'1
  let at_source := ({ source := epochs.source, target := epochs.source } : (Gen.iso19111.factory.Epochs α))
  let t'2 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_candidates_at_epochs factory source at_source interm context
  let ops_first := t'2
  let some first := Rs.getO ops_first 0
    | return #[]
  let t'3 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_candidates_at_epochs factory interm epochs target context
  let ops_last := t'3
  return ops_last.filterMap (fun (last : (Gen.iso19111.model.CoordinateOperation α)) => ((rec' ()).part0.iso19111_compound_compute_metadata) #[first, last] context)

@[nospecialize] def Gen.iso19111.compound.geog_to_compound.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  if (¬ ((match target with | Gen.iso19111.model.Crs.Compound _ => true | _ => false) = true)) ∨ (((Gen.iso19111.factory.geographic_of (α := α)) source).isNone = true) then
    return #[]
  let reversed := ({ source := epochs.target, target := epochs.source } : (Gen.iso19111.factory.Epochs α))
  let t'1 ← ((rec' ()).part0.iso19111_compound_compound_to_geog3d) factory target source reversed context
  return t'1.map (Gen.iso19111.model.CoordinateOperation.inverse (α := α))

@[nospecialize] def Gen.iso19111.compound.geog_to_vertical_alternative.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (factory : Gen.iso19111.factory.CoordinateOperationFactory) (geog : (Gen.iso19111.model.Crs α)) (vertical : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (extents : (Gen.iso19111.factory.SortExtents α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let some geographic := (Gen.iso19111.factory.geographic_of (α := α)) geog
    | return #[]
  let mut inner := context
  inner := ({ inner with guards := Rs.bitOr inner.guards (Gen.iso19111.factory.GUARD_ALTERNATIVE_GEOG (α := α) : Int) } : (Gen.iso19111.factory.CoordinateOperationContext α))
  let axes := Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)
  let mut res : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  let t'1 ← ((rec' ()).part1.iso19111_factory_find_ops_in_registry_direct_to) context vertical extents
  for operation in t'1 do
    let some op_source := Gen.iso19111.model.CoordinateOperation.source_crs (α := α) operation
      | continue
    if ((Gen.iso19111.factory.geographic_of (α := α)) op_source).isNone = true then
      continue
    if ((Int.ofNat axes.size) = (3 : Int)) ∧ (¬ Num.eq (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) (Rs.idx axes (2 : Int)))) (1.0 : α)) then
      let with_z := Gen.iso19111.model.Crs.Geographic (((rec' ()).part0.iso19111_compound_promote_with_axis) (((Gen.iso19111.factory.geographic_of (α := α)) op_source).getD geographic) (some (Rs.idx axes (2 : Int))))
      let t'3 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory with_z op_source inner
      let unit_change := t'3
      let some unit_change'4 := Rs.getO unit_change 0
        | continue
      match ((rec' ()).part0.iso19111_compound_compute_metadata) #[unit_change'4, operation] context with
      | some operation'5 =>
        res := res.push operation'5
      | _ =>
        pure ()
    else
      res := res.push operation
  return res

@[nospecialize] def Gen.iso19111.compound.geog_to_vertical_intermediate.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (factory : Gen.iso19111.factory.CoordinateOperationFactory) (geog : (Gen.iso19111.model.Crs α)) (vertical : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let Gen.iso19111.model.Crs.Vertical vertical_crs := vertical
    | return #[]
  let some datum := (Gen.iso19111.model.VerticalCRS.datum' (α := α) vertical_crs).bind (fun (datum : (Gen.iso19111.model.VerticalReferenceFrame α)) => Rs.getO (Gen.iso19111.model.VerticalReferenceFrame.identifiers (α := α) datum) 0)
    | return #[]
  let mut inner := context
  inner := ({ inner with guards := Rs.bitOr inner.guards (Gen.iso19111.factory.GUARD_VERTICAL_INTERMEDIATE (α := α) : Int) } : (Gen.iso19111.factory.CoordinateOperationContext α))
  let t'2 ← Gen.iso19111.factory.DatabaseContext.query (α := α) (Gen.iso19111.factory.CoordinateOperationContext.database (α := α) context) "SELECT auth_name, code FROM vertical_crs WHERE datum_auth_name = ? AND datum_code = ? AND deprecated = 0" #[Gen.iso19111.model.Identifier.code_space' (α := α) datum, Gen.iso19111.model.Identifier.code' (α := α) datum]
  let candidates := t'2
  let mut res : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  for row in candidates do
    let .ok candidate := (rec' ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_reference_system ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) (Gen.iso19111.factory.CoordinateOperationContext.database (α := α) context) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int)))
      | continue
    let t'3 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory geog candidate inner
    let first := t'3
    if first.isEmpty = true then
      continue
    let t'4 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory candidate vertical inner
    let second := t'4
    let some second'5 := Rs.getO second 0
      | continue
    for op_first in first do
      if ¬ (((Gen.iso19111.compound.has_identifiers (α := α)) op_first) = true) then
        continue
      if (Gen.iso19111.model.Crs.is_equivalent_to_with (α := α) candidate vertical Gen.iso19111.equiv.Equivalence.Equivalent) = true then
        res := res.push op_first
      else
        match ((rec' ()).part0.iso19111_compound_compute_metadata) #[op_first, second'5] context with
        | some operation =>
          res := res.push operation
        | _ =>
          pure ()
    if ¬ (res.isEmpty = true) then
      break
  return res

@[nospecialize] def Gen.iso19111.compound.geoid_vertical.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let mut t'1 : ((Gen.iso19111.model.VerticalCRS α) × (Gen.iso19111.model.Crs α) × Bool) := default
  match (source, target) with
  | (Gen.iso19111.model.Crs.Vertical vertical, geog) =>
    t'1 := (vertical, geog, true)
  | (geog, Gen.iso19111.model.Crs.Vertical vertical) =>
    t'1 := (vertical, geog, false)
  | _ =>
    return #[]
  let (vertical, geog, from_vertical) := t'1
  let some geog'2 := (Gen.iso19111.factory.geographic_of (α := α)) geog
    | return #[]
  let geog_axes := Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geog'2)
  let vertical_axis := Gen.iso19111.model.VerticalCS.axis' (α := α) (Gen.iso19111.model.VerticalCRS.coordinate_system' (α := α) vertical)
  if ((Int.ofNat geog_axes.size) ≠ (3 : Int)) ∨ ((Gen.iso19111.model.Axis.direction' (α := α) vertical_axis) ≠ "up") then
    return #[]
  if ¬ Num.eq (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) (Rs.idx geog_axes (2 : Int)))) (1.0 : α) then
    let t'3 ← ((rec' ()).part0.iso19111_compound_geoid_vertical_non_metre_geographic) vertical geog'2 context
    let operations := t'3
    if from_vertical = true then
      return operations
    return operations.map (Gen.iso19111.model.CoordinateOperation.inverse (α := α))
  if ¬ Num.eq (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) vertical_axis)) (1.0 : α) then
    let t'4 ← ((rec' ()).part0.iso19111_compound_geoid_vertical_non_metre) vertical geog'2 context
    let operations := t'4
    if from_vertical = true then
      return operations
    return operations.map (Gen.iso19111.model.CoordinateOperation.inverse (α := α))
  let mut operations : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  for model in Gen.iso19111.model.VerticalCRS.geoid_models' (α := α) vertical do
    let t'5 ← ((rec' ()).part0.iso19111_compound_model_operations) vertical geog'2 model context
    for operation in t'5 do
      let to_vertical := match (Gen.iso19111.model.CoordinateOperation.source_crs (α := α) operation, Gen.iso19111.model.CoordinateOperation.target_crs (α := α) operation) with | (some (Gen.iso19111.model.Crs.Vertical _), some (Gen.iso19111.model.Crs.Geographic _)) => some operation | (some (Gen.iso19111.model.Crs.Geographic _), some (Gen.iso19111.model.Crs.Vertical _)) => some (Gen.iso19111.model.CoordinateOperation.inverse (α := α) operation) | _ => none
      let some operation'6 := to_vertical
        | continue
      let kept := ((Option.map (fun (target'7 : (Gen.iso19111.model.Crs α)) => decide ((Gen.iso19111.model.Crs.name (α := α) target'7) = (Gen.iso19111.model.VerticalCRS.name (α := α) vertical))) (Gen.iso19111.model.CoordinateOperation.target_crs (α := α) operation'6)).getD false) || ((Option.map (fun (source'8 : (Gen.iso19111.model.Crs α)) => decide ((Gen.iso19111.model.Crs.name (α := α) source'8) = (Gen.iso19111.model.VerticalCRS.name (α := α) vertical))) (Gen.iso19111.model.CoordinateOperation.source_crs (α := α) operation'6)).getD false)
      if kept = true then
        operations := operations.push operation'6
  if from_vertical = true then
    return operations
  return operations.map (Gen.iso19111.model.CoordinateOperation.inverse (α := α))

@[nospecialize] def Gen.iso19111.compound.geoid_vertical_non_metre.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (vertical : (Gen.iso19111.model.VerticalCRS α)) (geog : (Gen.iso19111.model.GeographicCRS α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let vertical_crs := Gen.iso19111.model.Crs.Vertical vertical
  let vertical_metre := (Gen.iso19111.compound.vertical_metre_crs (α := α)) vertical
  let mut operations : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  for model in Gen.iso19111.model.VerticalCRS.geoid_models' (α := α) vertical do
    let t'1 ← ((rec' ()).part0.iso19111_compound_model_operations) vertical_metre geog model context
    for operation in t'1 do
      let to_vertical := match (Gen.iso19111.model.CoordinateOperation.source_crs (α := α) operation, Gen.iso19111.model.CoordinateOperation.target_crs (α := α) operation) with | (some (Gen.iso19111.model.Crs.Vertical _), some (Gen.iso19111.model.Crs.Geographic _)) => some operation | (some (Gen.iso19111.model.Crs.Geographic _), some (Gen.iso19111.model.Crs.Vertical _)) => some (Gen.iso19111.model.CoordinateOperation.inverse (α := α) operation) | _ => none
      let some operation'2 := to_vertical
        | continue
      let some (Gen.iso19111.model.Crs.Vertical operation_vertical) := Gen.iso19111.model.CoordinateOperation.source_crs (α := α) operation'2
        | continue
      if (Gen.iso19111.model.Crs.is_equivalent_to (α := α) (Gen.iso19111.model.Crs.Vertical operation_vertical) vertical_crs) = true then
        operations := operations.push operation'2
        continue
      let some conversion := (Gen.iso19111.compound.vertical_to_vertical (α := α)) vertical_crs (Gen.iso19111.model.Crs.Vertical operation_vertical) (Gen.iso19111.factory.CoordinateOperationContext.database (α := α) context)
        | continue
      let steps := #[conversion, operation'2]
      operations := operations.push (((rec' ()).part0.iso19111_compound_concatenate_vertical_steps) steps vertical_crs geog)
  return operations

@[nospecialize] def Gen.iso19111.compound.geoid_vertical_non_metre_geographic.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (vertical : (Gen.iso19111.model.VerticalCRS α)) (geog : (Gen.iso19111.model.GeographicCRS α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let height_axis := Rs.getO (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geog)) (2 : Int)
  let geog_metre := Gen.iso19111.model.Crs.Geographic (((rec' ()).part0.iso19111_compound_promote_with_axis) geog none)
  let vertical_crs := Gen.iso19111.model.Crs.Vertical vertical
  let t'1 ← ((rec' ()).part0.iso19111_compound_geoid_vertical) vertical_crs geog_metre context
  let metre_operations := t'1
  let mut operations : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  for operation in metre_operations do
    let some (Gen.iso19111.model.Crs.Geographic operation_geog) := Gen.iso19111.model.CoordinateOperation.target_crs (α := α) operation
      | continue
    let with_request_height := Gen.iso19111.model.Crs.Geographic (((rec' ()).part0.iso19111_compound_promote_with_axis) operation_geog height_axis)
    let some unit_change := (Gen.iso19111.compound.geographic_height_change (α := α)) (Gen.iso19111.model.Crs.Geographic operation_geog) with_request_height
      | continue
    match ((rec' ()).part0.iso19111_compound_compute_metadata) #[operation, unit_change] context with
    | some joined =>
      operations := operations.push joined
    | _ =>
      pure ()
  return operations

@[nospecialize] def Gen.iso19111.compound.get_accuracy.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (operation : (Gen.iso19111.model.CoordinateOperation α)) : α :=
  match operation with | Gen.iso19111.model.CoordinateOperation.Conversion _ => (0.0 : α) | _ => (match Gen.iso19111.model.CoordinateOperation.accuracy (α := α) operation with | some accuracy => accuracy | none => (match operation with | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated => (let steps := concatenated.steps.map (fun (step : (Gen.iso19111.model.ConcatenatedStep α)) => step.operation); ((rec' ()).part0.iso19111_compound_get_accuracy_of_steps) steps) | _ => (-1.0 : α)))

@[nospecialize] def Gen.iso19111.compound.get_accuracy_of_steps.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) : α := Id.run do
  let mut accuracy := (-1.0 : α)
  let mut index := (0 : Int)
  for _ in [0:Rs.loopFuel] do
    if ¬ (index < (Int.ofNat operations.size)) then break
    let subops_accuracy := ((rec' ()).part0.iso19111_compound_get_accuracy) (Rs.idx operations index)
    if subops_accuracy < (0.0 : α) then
      return (-1.0 : α)
    if accuracy < (0.0 : α) then
      accuracy := (0.0 : α)
    if (subops_accuracy > (0.0 : α)) ∧ ((index + (1 : Int)) < (Int.ofNat operations.size)) then
      let first := Rs.idx operations index
      let second := Rs.idx operations (index + (1 : Int))
      let next_accuracy := ((rec' ()).part0.iso19111_compound_get_accuracy) second
      let largest := Num.max subops_accuracy next_accuracy
      if ((next_accuracy > (0.0 : α)) ∧ (((Gen.iso19111.compound.is_etrs89_ensemble_pair (α := α)) first second largest) = true)) ∧ (((((rec' ()).part0.iso19111_compound_is_noop) first) = true) ∨ ((((rec' ()).part0.iso19111_compound_is_noop) second) = true)) then
        accuracy := accuracy + largest
        index := index + (2 : Int)
        continue
    accuracy := accuracy + subops_accuracy
    index := index + (1 : Int)
  return accuracy

@[nospecialize] def Gen.iso19111.compound.horiz_vertical_horiz_checked.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (first : (Gen.iso19111.model.CoordinateOperation α)) (vertical : (Gen.iso19111.model.CoordinateOperation α)) (last : (Gen.iso19111.model.CoordinateOperation α)) (interpolation : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Option (Gen.iso19111.model.CoordinateOperation α)) := Id.run do
  let mut steps : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  if ¬ (((Gen.iso19111.compound.is_null_offset (α := α)) first) = true) then
    steps := steps.push first
  steps := steps.push vertical
  if ¬ (((Gen.iso19111.compound.is_null_offset (α := α)) last) = true) then
    steps := steps.push last
  if ((Gen.iso19111.factory.CoordinateOperationContext.disallows_empty_intersection (α := α) context) = true) ∧ (((Gen.iso19111.derived.joint_extent (α := α)) steps).isNone = true) then
    return none
  return ((rec' ()).part0.iso19111_compound_proj_based_horiz_vertical_horiz) source target first vertical last interpolation

@[nospecialize] def Gen.iso19111.compound.horizontal_null_vertical.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (horizontal : (Gen.iso19111.model.CoordinateOperation α)) (vertical : (Gen.iso19111.model.CoordinateOperation α)) (interpolation : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.CoordinateOperation α)) := do
  let steps := #[horizontal, vertical]
  let t'1 ← ((rec' ()).part0.iso19111_compound_proj_based_operation) ((Gen.iso19111.model.CoordinateOperation.name (α := α) horizontal) ++ " + " ++ (Gen.iso19111.model.CoordinateOperation.name (α := α) vertical)) source target steps none ({ kind := Gen.iso19111.model.ProjBasedKind.HorizNullVertical, horizontal := horizontal, vertical := vertical, last := none, interpolation := interpolation, inverted := false } : (Gen.iso19111.model.ProjBased α))
  let mut operation := t'1
  match (Gen.iso19111.derived.joint_extent (α := α)) steps with
  | some (some domain) =>
    match operation with
    | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated =>
      let mut concatenated := concatenated
      concatenated := ({ concatenated with identified := ({ concatenated.identified with domains := #[domain] } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.ConcatenatedOperation α))
      operation := Gen.iso19111.model.CoordinateOperation.Concatenated concatenated
    | _ =>
      pure ()
  | _ =>
    pure ()
  some ((Gen.iso19111.compound.with_remarks (α := α)) operation #[horizontal, vertical])

@[nospecialize] def Gen.iso19111.compound.horizontal_only.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (horizontal : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  if ((Gen.iso19111.factory.geographic_of (α := α)) horizontal).isNone = true then
    return #[]
  let t'1 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory horizontal target context
  let mut operations := t'1
  if operations.isEmpty = true then
    operations := operations ++ ((Gen.iso19111.compound.null_offset (α := α)) horizontal target).toArray
  return operations.map (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => (Gen.iso19111.compound.with_endpoints (α := α)) operation source target)

@[nospecialize] def Gen.iso19111.compound.interpolation_geographic.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (operation : (Gen.iso19111.model.CoordinateOperation α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Option (Gen.iso19111.model.GeographicCRS α)) := do
  let mut t'1 : (Option (Gen.iso19111.model.Transformation α)) := default
  match operation with
  | Gen.iso19111.model.CoordinateOperation.Transformation transformation =>
    t'1 := some transformation
  | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated =>
    let mut transformations := (Gen.iso19111.model.ConcatenatedOperation.steps' (α := α) concatenated).filterMap (fun (step : (Gen.iso19111.model.ConcatenatedStep α)) => (let t'4 := Gen.iso19111.model.ConcatenatedStep.operation' (α := α) step; match t'4 with | Gen.iso19111.model.CoordinateOperation.Transformation transformation => (if (¬ (((Gen.iso19111.compound.is_same_datum_unit_change (α := α)) transformation) = true)) then (some transformation) else (match t'4 with | _ => none)) | _ => (match t'4 with | _ => none)))
    let t'5 := Rs.getO transformations 0
    transformations := Rs.slice transformations 1 (Int.ofNat transformations.size)
    let first := t'5
    let t'6 := Rs.getO transformations 0
    transformations := Rs.slice transformations 1 (Int.ofNat transformations.size)
    if t'6.isSome = true then
      t'1 := none
    else
      t'1 := first
  | Gen.iso19111.model.CoordinateOperation.Conversion _ =>
    t'1 := none
  let t'8 ← t'1
  let transformation := t'8
  if ((Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) operation) = true) ∨ ((Rs.contains (Rs.lower (Gen.iso19111.model.Transformation.name (α := α) transformation)) (Rs.pStr "ballpark")) = true) then
    return (← none)
  let mut t'9 : (Gen.iso19111.model.GeographicCRS α) := default
  match Gen.iso19111.model.Transformation.interpolation_crs (α := α) transformation with
  | some crs =>
    let t'11 ← (Gen.iso19111.factory.geographic_of (α := α)) crs
    t'9 := t'11
  | none =>
    let t'13 ← Gen.iso19111.model.Transformation.target_crs (α := α) transformation
    let t'14 ← (Gen.iso19111.factory.geographic_of (α := α)) t'13
    t'9 := t'14
  let interpolation := t'9
  some ((rec' ()).part2.iso19111_model_GeographicCRS_demote_to_2d interpolation db)

@[nospecialize] def Gen.iso19111.compound.interpolation_geographic_2d.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (operation : (Gen.iso19111.model.CoordinateOperation α)) : (Option (Gen.iso19111.model.GeographicCRS α)) :=
  ((rec' ()).part0.iso19111_compound_interpolation_geographic) operation none

@[nospecialize] def Gen.iso19111.compound.interpolation_legs.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (factory : Gen.iso19111.factory.CoordinateOperationFactory) (horizontal : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (interpolation : (Gen.iso19111.model.GeographicCRS α)) (geog_dst : (Gen.iso19111.model.GeographicCRS α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError ((Array (Gen.iso19111.model.CoordinateOperation α)) × (Array (Gen.iso19111.model.CoordinateOperation α)))) := do
  let db := Gen.iso19111.factory.CoordinateOperationContext.database (α := α) context
  let t'1 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory horizontal (Gen.iso19111.model.Crs.Geographic interpolation) context
  let src_to_interp := t'1
  let interp_3d := Gen.iso19111.model.Crs.Geographic ((rec' ()).part2.iso19111_model_GeographicCRS_promote_to_3d_with_axis ((rec' ()).part2.iso19111_model_GeographicCRS_demote_to_2d interpolation (some db)) (some db) (Rs.getO (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geog_dst)) (2 : Int)))
  let t'2 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory interp_3d target context
  let interp_to_target := t'2.filter (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => !((Gen.iso19111.compound.is_gtiff_shift (α := α)) operation context))
  return (src_to_interp, interp_to_target)

@[nospecialize] def Gen.iso19111.compound.is_noop.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (operation : (Gen.iso19111.model.CoordinateOperation α)) : Bool := Id.run do
  let mut t'1 : (Except Gen.iso19111.model.FactoryError String) := default
  match operation with
  | Gen.iso19111.model.CoordinateOperation.Conversion _ =>
    return false
  | Gen.iso19111.model.CoordinateOperation.Transformation transformation =>
    t'1 := (rec' ()).part2.iso19111_model_Transformation_export_to_proj_string transformation Gen.iso19111.pipeline.ProjLines.Single
  | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated =>
    t'1 := (rec' ()).part2.iso19111_model_ConcatenatedOperation_export_to_proj_string concatenated Gen.iso19111.pipeline.ProjLines.Single
  let exported := t'1
  return (Option.map (fun (text : String) => decide (text = "+proj=noop")) exported.toOption).getD false

@[nospecialize] def Gen.iso19111.compound.model_operations.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (vertical_metre : (Gen.iso19111.model.VerticalCRS α)) (geog : (Gen.iso19111.model.GeographicCRS α)) (model : (Gen.iso19111.model.GeoidModel α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let mut t'1 : (Array (Gen.iso19111.model.CoordinateOperation α)) := default
  match Rs.getO model.identifiers 0 with
  | some id' =>
    let t'3 ← ((rec' ()).part1.iso19111_factory_registered_operation) context (Gen.iso19111.model.Identifier.code_space' (α := α) id') (Gen.iso19111.model.Identifier.code' (α := α) id')
    t'1 := #[t'3]
  | none =>
    match Rs.stripPrefix (Gen.iso19111.model.GeoidModel.name' (α := α) model) (Rs.pStr "PROJ ") with
    | some grid =>
      let t'5 ← ((rec' ()).part0.iso19111_compound_proj_geoid_operation) vertical_metre geog model grid context
      t'1 := t'5.toArray
    | none =>
      let t'6 ← ((rec' ()).part1.iso19111_factory_geoid_model_operations) context (Gen.iso19111.model.GeoidModel.name' (α := α) model)
      t'1 := t'6
  return t'1

@[nospecialize] def Gen.iso19111.compound.nad83_csrs_v7_epoch_hack.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (horizontal : (Gen.iso19111.model.Crs α)) (vertical : (Gen.iso19111.model.Crs α)) (geog_dst : (Gen.iso19111.model.GeographicCRS α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Array (Gen.iso19111.model.CoordinateOperation α)))) := do
  let some geog_src := (Gen.iso19111.factory.geographic_of (α := α)) horizontal
    | return none
  let (some source_epoch, some target_epoch) := (epochs.source, epochs.target)
    | return none
  if ((((Gen.iso19111.model.GeographicCRS.name (α := α) geog_src) ≠ "NAD83(CSRS)v7") ∨ ((Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geog_dst)).size) ≠ (3 : Int))) ∨ ((Gen.iso19111.model.GeographicCRS.name (α := α) geog_dst) ≠ (Gen.iso19111.model.GeographicCRS.name (α := α) geog_src))) ∨ (¬ Num.eq source_epoch target_epoch) then
    return none
  let is_1997 := decide ((Num.abs (source_epoch - (1997.0 : α))) < (1.0e-10 : α))
  let is_2002 := decide ((Num.abs (source_epoch - (2002.0 : α))) < (1.0e-10 : α))
  let epsg := (Gen.iso19111.factory.AuthorityFactory.create (α := α)) (Gen.iso19111.factory.CoordinateOperationContext.database (α := α) context) "EPSG"
  let (.ok v7_2d, .ok v7_3d) := ((rec' ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_reference_system epsg "8255", (rec' ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_reference_system epsg "8254")
    | return none
  if ((¬ ((Gen.iso19111.model.Crs.is_equivalent_to_with (α := α) horizontal v7_2d Gen.iso19111.equiv.Equivalence.Equivalent) = true)) ∨ (¬ ((Gen.iso19111.model.Crs.is_equivalent_to_with (α := α) (Gen.iso19111.model.Crs.Geographic geog_dst) v7_3d Gen.iso19111.equiv.Equivalence.Equivalent) = true))) ∨ (¬ (((is_1997 = true) ∧ ((Gen.iso19111.model.Crs.name (α := α) vertical) = "CGVD2013a(1997) height")) ∨ ((is_2002 = true) ∧ ((Gen.iso19111.model.Crs.name (α := α) vertical) = "CGVD2013a(2002) height")))) then
    return none
  let (.ok interm_2d, .ok interm_3d) := ((rec' ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_reference_system epsg (if is_1997 = true then "8240" else "8246"), (rec' ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_reference_system epsg (if is_1997 = true then "8239" else "8244"))
    | return none
  let t'1 ← (Gen.iso19111.model.CompoundCRS.create (α := α)) ((Gen.iso19111.model.Crs.name (α := α) interm_2d) ++ " + " ++ (Gen.iso19111.model.Crs.name (α := α) vertical)) #[interm_2d, vertical]
  let new_compound := Gen.iso19111.model.Crs.Compound t'1
  let at_source := ({ source := some source_epoch, target := some source_epoch } : (Gen.iso19111.factory.Epochs α))
  let t'2 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_candidates_at_epochs factory new_compound at_source interm_3d context
  let ops := t'2
  return some (ops.map (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => (Gen.iso19111.compound.with_endpoints (α := α)) operation source target))

@[nospecialize] def Gen.iso19111.compound.proj_based_horiz_vertical.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (horizontal : (Gen.iso19111.model.CoordinateOperation α)) (vertical : (Gen.iso19111.model.CoordinateOperation α)) (geog_dst : (Gen.iso19111.model.GeographicCRS α)) : (Option (Gen.iso19111.model.CoordinateOperation α)) := do
  let (name, steps) := if ((Gen.iso19111.compound.is_null_offset (α := α)) horizontal) = true then (Gen.iso19111.model.CoordinateOperation.name (α := α) vertical, #[vertical]) else ((Gen.iso19111.model.CoordinateOperation.name (α := α) horizontal) ++ " + " ++ (Gen.iso19111.model.CoordinateOperation.name (α := α) vertical), #[horizontal, vertical])
  let accuracy := (Gen.iso19111.compound.accuracy_sum (α := α)) steps
  let remarks_of := steps
  let t'1 ← ((rec' ()).part0.iso19111_compound_proj_based_operation) name source target steps accuracy ({ kind := Gen.iso19111.model.ProjBasedKind.HorizVertical, horizontal := horizontal, vertical := vertical, last := none, interpolation := Gen.iso19111.model.Crs.Geographic geog_dst, inverted := false } : (Gen.iso19111.model.ProjBased α))
  some ((Gen.iso19111.compound.with_remarks (α := α)) t'1 remarks_of)

@[nospecialize] def Gen.iso19111.compound.proj_based_horiz_vertical_horiz.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (first : (Gen.iso19111.model.CoordinateOperation α)) (vertical : (Gen.iso19111.model.CoordinateOperation α)) (last : (Gen.iso19111.model.CoordinateOperation α)) (interpolation : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.CoordinateOperation α)) := do
  let mut steps : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  if ¬ (((Gen.iso19111.compound.is_null_offset (α := α)) first) = true) then
    steps := steps.push first
  steps := steps.push vertical
  if ¬ (((Gen.iso19111.compound.is_null_offset (α := α)) last) = true) then
    steps := steps.push last
  let cancels := (decide ((Int.ofNat steps.size) = (3 : Int))) && (Gen.iso19111.model.CoordinateOperation.is_equivalent_to_with (α := α) (Gen.iso19111.model.CoordinateOperation.inverse (α := α) last) first Gen.iso19111.equiv.Equivalence.Equivalent)
  let name := if cancels = true then (let helper := if (Rs.startsWith (Gen.iso19111.model.CoordinateOperation.name (α := α) first) (Rs.pStr "Inverse of")) = true then (Gen.iso19111.model.CoordinateOperation.name (α := α) last) else (Gen.iso19111.model.CoordinateOperation.name (α := α) first); (Gen.iso19111.model.CoordinateOperation.name (α := α) vertical) ++ " using " ++ helper) else (Rs.join (steps.map (Gen.iso19111.model.CoordinateOperation.name (α := α))) " + ")
  let accuracy := (Gen.iso19111.compound.accuracy_sum (α := α)) steps
  let remarks := if cancels = true then ((Gen.iso19111.compound.get_remarks (α := α)) #[first, vertical]) else ((Gen.iso19111.compound.get_remarks (α := α)) steps)
  let domain := ((Gen.iso19111.derived.joint_extent (α := α)) steps).join
  let t'1 ← ((rec' ()).part0.iso19111_compound_proj_based_operation) name source target steps accuracy ({ kind := Gen.iso19111.model.ProjBasedKind.HorizVerticalHoriz, horizontal := first, vertical := vertical, last := some last, interpolation := interpolation, inverted := false } : (Gen.iso19111.model.ProjBased α))
  let mut operation := t'1
  match operation with
  | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated =>
    let mut concatenated := concatenated
    concatenated := ({ concatenated with computed_name := !cancels } : (Gen.iso19111.model.ConcatenatedOperation α))
    operation := Gen.iso19111.model.CoordinateOperation.Concatenated concatenated
    concatenated := ({ concatenated with identified := ({ concatenated.identified with domains := domain.toArray } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.ConcatenatedOperation α))
    operation := Gen.iso19111.model.CoordinateOperation.Concatenated concatenated
    concatenated := ({ concatenated with identified := ({ concatenated.identified with remarks := remarks } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.ConcatenatedOperation α))
    operation := Gen.iso19111.model.CoordinateOperation.Concatenated concatenated
  | _ =>
    pure ()
  some operation

@[nospecialize] def Gen.iso19111.compound.proj_based_operation.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (name : String) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (steps : (Array (Gen.iso19111.model.CoordinateOperation α))) (accuracy : (Option α)) (proj_based : (Gen.iso19111.model.ProjBased α)) : (Option (Gen.iso19111.model.CoordinateOperation α)) := do
  let operation := ({ identified := (Gen.iso19111.model.Identified.named (α := α)) name, steps := steps.map (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => ({ operation := operation, reverse := false } : (Gen.iso19111.model.ConcatenatedStep α))), source := some source, target := some target, accuracy := Option.map (Gen.iso19111.compound.stored_accuracy (α := α)) accuracy, accuracy_text := none, version := none, computed_name := false, source_epoch := none, target_epoch := none, proj_based := some proj_based, interpolation := none } : (Gen.iso19111.model.ConcatenatedOperation α))
  let t'1 ← ((rec' ()).part2.iso19111_model_ConcatenatedOperation_export_to_proj_string operation Gen.iso19111.pipeline.ProjLines.Single).toOption
  some (Gen.iso19111.model.CoordinateOperation.Concatenated operation)

@[nospecialize] def Gen.iso19111.compound.proj_geoid_operation.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (vertical : (Gen.iso19111.model.VerticalCRS α)) (geog : (Gen.iso19111.model.GeographicCRS α)) (model : (Gen.iso19111.model.GeoidModel α)) (grid : String) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.CoordinateOperation α))) := do
  let t'1 ← ((rec' ()).part1.iso19111_factory_grid_name_operations) context grid
  let on_grid := t'1
  let vertical_datum := (Gen.iso19111.compound.vertical_datum_name (α := α)) vertical
  let same_datum := on_grid.filter (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => match Gen.iso19111.model.CoordinateOperation.target_crs (α := α) operation with | some (Gen.iso19111.model.Crs.Vertical target) => vertical_datum.isSome && (decide (((Gen.iso19111.compound.vertical_datum_name (α := α)) target) = vertical_datum)) | _ => false)
  let candidates := if same_datum.isEmpty = true then on_grid else same_datum
  let mut best : (Option Int) := none
  let mut accuracy := (-1.0 : α)
  if model.accuracy.isNone = true then
    for (index, operation) in candidates.mapIdx fun k x => ((k : Int), x) do
      let candidate := (Gen.iso19111.model.CoordinateOperation.accuracy (α := α) operation).getD (-1.0 : α)
      if (candidate - accuracy) > (1.0e-10 : α) then
        accuracy := candidate
        best := some index
  let domain := ((best.bind (fun (index : Int) => Rs.getO candidates index)).or (Rs.getO candidates 0)).bind (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => Rs.getO (Gen.iso19111.model.CoordinateOperation.domains (α := α) operation) 0)
  let interpolation := match model.interpolation_crs with | some (Gen.iso19111.model.Crs.Geographic interpolation) => interpolation | _ => geog
  let accuracy'2 := model.accuracy.or (if (decide (accuracy ≥ (0.0 : α))) then some accuracy else none)
  let mut identified := (Gen.iso19111.model.Identified.named (α := α)) ((Gen.iso19111.compound.op_name (α := α)) "Transformation" (Gen.iso19111.model.Crs.Vertical vertical) (Gen.iso19111.model.Crs.Geographic interpolation))
  identified := ({ identified with domains := domain.toArray } : (Gen.iso19111.model.Identified α))
  let transformation := ({ identified := identified, method := (Gen.iso19111.model.OperationMethod.create (α := α)) "GravityRelatedHeight to Geographic3D" #[], parameters := #[({ name := "Geoid (height correction) model file", code_space := "EPSG", code := "8666", value := (Gen.iso19111.model.ParameterValue.filename (α := α)) grid } : (Gen.iso19111.model.Parameter α))], source := some (Gen.iso19111.model.Crs.Vertical vertical), target := some (Gen.iso19111.model.Crs.Geographic interpolation), interpolation := none, accuracy := accuracy'2, accuracy_text := Option.map (fun (value : α) => Num.disp value) accuracy'2, version := none, point_motion := false, forward := none, ballpark := false, source_epoch := none, target_epoch := none, inverted := false } : (Gen.iso19111.model.Transformation α))
  return some (Gen.iso19111.model.CoordinateOperation.Transformation transformation)

@[nospecialize] def Gen.iso19111.compound.promote_with_axis.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (geographic : (Gen.iso19111.model.GeographicCRS α)) (height : (Option (Gen.iso19111.model.Axis α))) : (Gen.iso19111.model.GeographicCRS α) := Id.run do
  let mut promoted := Gen.iso19111.model.GeographicCRS.promote_to_3d (α := α) ((rec' ()).part2.iso19111_model_GeographicCRS_demote_to_2d geographic none)
  match height with
  | some height'1 =>
    let t'4 := (2 : Int)
    if 0 ≤ t'4 ∧ t'4 < Int.ofNat promoted.coordinate_system.axes.size then
      let t'7 := t'4
      promoted := ({ promoted with coordinate_system := ({ promoted.coordinate_system with axes := Rs.setIdx promoted.coordinate_system.axes t'7 height'1 } : (Gen.iso19111.model.EllipsoidalCS α)) } : (Gen.iso19111.model.GeographicCRS α))
  | _ =>
    pure ()
  return promoted

@[nospecialize] def Gen.iso19111.compound.through_crs.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (interm : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (res : (Array (Gen.iso19111.model.CoordinateOperation α))) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let mut res := res
  let t'1 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory source interm context
  let ops1 := t'1
  let t'2 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory interm target context
  let ops2 := t'2
  for op1 in ops1 do
    for op2 in ops2 do
      res := res ++ (((rec' ()).part0.iso19111_compound_compute_metadata) #[op1, op2] context).toArray
  return res

@[nospecialize] def Gen.iso19111.compound.two_steps.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (ops1 : (Array (Gen.iso19111.model.CoordinateOperation α))) (ops2 : (Array (Gen.iso19111.model.CoordinateOperation α))) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (res : (Array (Gen.iso19111.model.CoordinateOperation α))) (best : (α × Int)) : ((Array (Gen.iso19111.model.CoordinateOperation α)) × (α × Int)) := Id.run do
  let mut res := res
  let mut best := best
  let mut res2 : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  let mut best2 := ((-1.0 : α), (0 : Int))
  for pass in Rs.rangeI (0 : Int) ((1 : Int) + 1) do
    if ¬ (res2.isEmpty = true) then
      break
    for op1 in ops1 do
      if ((pass = (0 : Int)) ∧ ((Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) op1) = true)) ∨ (((Gen.iso19111.compound.is_ballpark_vertical (α := α)) op1) = true) then
        continue
      for op2 in ops2 do
        if ((pass = (0 : Int)) ∧ ((Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) op2) = true)) ∨ (((Gen.iso19111.compound.is_ballpark_vertical (α := α)) op2) = true) then
          continue
        match ((rec' ()).part0.iso19111_compound_compute_metadata) #[op1, op2] context with
        | some operation =>
          let accuracy := ((rec' ()).part0.iso19111_compound_get_accuracy) operation
          let steps := (Gen.iso19111.compound.get_step_count (α := α)) operation
          if ((Gen.iso19111.compound.improves (α := α)) accuracy steps best2) = true then
            best2 := (accuracy, steps)
          res2 := res2.push operation
        | _ =>
          pure ()
  if ((Gen.iso19111.compound.improves (α := α)) best2.1 best2.2 best) = true then
    best := best2
    res := res2
  return (res, best)

@[nospecialize] def Gen.iso19111.compound.vertical_geog_fallback.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let mut t'1 : ((Gen.iso19111.model.Crs α) × (Gen.iso19111.model.Crs α) × Bool) := default
  let t'2 := (source, target)
  match t'2 with
  | (Gen.iso19111.model.Crs.Vertical _, other) =>
    if (((Gen.iso19111.factory.geographic_of (α := α)) other).isSome = true) then
      t'1 := (other, source, true)
    else
      match t'2 with
      | (other, Gen.iso19111.model.Crs.Vertical _) =>
        if (((Gen.iso19111.factory.geographic_of (α := α)) other).isSome = true) then
          t'1 := (other, target, false)
        else
          match t'2 with
          | _ =>
            return #[]
      | _ =>
        match t'2 with
        | _ =>
          return #[]
  | _ =>
    match t'2 with
    | (other, Gen.iso19111.model.Crs.Vertical _) =>
      if (((Gen.iso19111.factory.geographic_of (α := α)) other).isSome = true) then
        t'1 := (other, target, false)
      else
        match t'2 with
        | _ =>
          return #[]
    | _ =>
      match t'2 with
      | _ =>
        return #[]
  let (geog, vertical, from_vertical) := t'1
  let mut res : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  if ¬ ((Gen.iso19111.factory.CoordinateOperationContext.has_guard (α := α) context (Gen.iso19111.factory.GUARD_VERTICAL_INTERMEDIATE (α := α) : Int)) = true) then
    let t'3 ← ((rec' ()).part0.iso19111_compound_geog_to_vertical_intermediate) factory geog vertical context
    res := t'3
  if (res.isEmpty = true) ∧ (¬ ((Gen.iso19111.factory.CoordinateOperationContext.has_guard (α := α) context (Gen.iso19111.factory.GUARD_ALTERNATIVE_GEOG (α := α) : Int)) = true)) then
    let extents := (Gen.iso19111.factory.sort_extents (α := α)) context source target
    let t'4 ← ((rec' ()).part0.iso19111_compound_geog_to_vertical_alternative) factory geog vertical context extents
    res := t'4
  if from_vertical = true then
    res := res.map (Gen.iso19111.model.CoordinateOperation.inverse (α := α))
  return res

@[nospecialize] def Gen.iso19111.compound.vertical_pivot.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let (Gen.iso19111.model.Crs.Vertical vsrc, Gen.iso19111.model.Crs.Vertical vdst) := (source, target)
    | return #[]
  if (Gen.iso19111.factory.CoordinateOperationContext.has_guard (α := α) context (Gen.iso19111.factory.GUARD_VERTICAL_PIVOT (α := α) : Int)) = true then
    return #[]
  let mut inner := context
  inner := ({ inner with guards := Rs.bitOr inner.guards (Gen.iso19111.factory.GUARD_VERTICAL_PIVOT (α := α) : Int) } : (Gen.iso19111.factory.CoordinateOperationContext α))
  let candidates := (fun (vertical : (Gen.iso19111.model.VerticalCRS α)) => (do
          let some datum := (Gen.iso19111.model.VerticalCRS.datum' (α := α) vertical).bind (fun (d : (Gen.iso19111.model.VerticalReferenceFrame α)) => Rs.getO (Gen.iso19111.model.VerticalReferenceFrame.identifiers (α := α) d) 0)
            | return #[]
          let t'1 ← Gen.iso19111.factory.DatabaseContext.query (α := α) (Gen.iso19111.factory.CoordinateOperationContext.database (α := α) context) "SELECT auth_name, code FROM vertical_crs WHERE datum_auth_name = ? AND datum_code = ? AND deprecated = 0" #[Gen.iso19111.model.Identifier.code_space' (α := α) datum, Gen.iso19111.model.Identifier.code' (α := α) datum]
          let rows := t'1
          return rows.filterMap (fun (row : (Array (Gen.iso19111.factory.Cell α))) => ((rec' ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_reference_system ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) (Gen.iso19111.factory.CoordinateOperationContext.database (α := α) context) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int)))).toOption)))
  let mut res : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  let t'2 ← candidates vdst
  for candidate in t'2 do
    if (Gen.iso19111.model.Crs.is_equivalent_to_with (α := α) candidate target Gen.iso19111.equiv.Equivalence.Equivalent) = true then
      continue
    let t'3 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_operations factory source candidate inner
    let first := t'3
    if first.isEmpty = true then
      continue
    let t'4 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_operations factory candidate target inner
    let second := t'4
    let some second'5 := Rs.getO second 0
      | continue
    for op in first.filter (fun (op : (Gen.iso19111.model.CoordinateOperation α)) => (Gen.iso19111.compound.has_identifiers (α := α)) op) do
      res := res ++ (((rec' ()).part0.iso19111_compound_compute_metadata) #[op, second'5] context).toArray
  if res.isEmpty = true then
    let t'6 ← candidates vsrc
    for candidate in t'6 do
      if (Gen.iso19111.model.Crs.is_equivalent_to_with (α := α) candidate source Gen.iso19111.equiv.Equivalence.Equivalent) = true then
        continue
      let t'7 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_operations factory candidate target inner
      let second := t'7
      if second.isEmpty = true then
        continue
      let t'8 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_operations factory source candidate inner
      let first := t'8
      let some first'9 := Rs.getO first 0
        | continue
      for op in second.filter (fun (op : (Gen.iso19111.model.CoordinateOperation α)) => (Gen.iso19111.compound.has_identifiers (α := α)) op) do
        res := res ++ (((rec' ()).part0.iso19111_compound_compute_metadata) #[first'9, op] context).toArray
  return res

@[nospecialize] def Gen.iso19111.compound.vertical_to_geog_candidates.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (factory : Gen.iso19111.factory.CoordinateOperationFactory) (vertical : (Gen.iso19111.model.Crs α)) (vertical_crs : (Gen.iso19111.model.VerticalCRS α)) (geographic : (Gen.iso19111.model.Crs α)) (horizontal : (Gen.iso19111.model.GeographicCRS α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let horizontal_datum := (Gen.iso19111.compound.geographic_datum_name (α := α)) horizontal
  let mut t'1 : (Array (Gen.iso19111.model.CoordinateOperation α)) := default
  match (Gen.iso19111.compound.same_datum_derived_vertical (α := α)) vertical geographic horizontal with
  | some first =>
    t'1 := #[first]
  | none =>
    let t'2 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory vertical geographic context
    t'1 := t'2
  let mut operations := t'1
  if (¬ ((operations.any (Gen.iso19111.compound.is_synthesized_ballpark (α := α))) = true)) ∧ (¬ ((((rec' ()).part1.iso19111_factory_ends_with_perfect_registry_result) operations vertical geographic context) = true)) then
    match (Gen.iso19111.factory.geographic_of (α := α)) geographic with
    | some geog =>
      operations := operations ++ ((Gen.iso19111.compound.vertical_ballpark (α := α)) vertical vertical_crs horizontal_datum ((Gen.iso19111.compound.geographic_datum_name (α := α)) geog) geog geographic).toArray
    | _ =>
      pure ()
  return operations

@[nospecialize] def Gen.iso19111.coordinate_metadata.CoordinateMetadata.checked.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (crs : (Gen.iso19111.model.Crs α)) (epoch : α) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.coordinate_metadata.CoordinateMetadata α)) := do
  if ¬ ((Gen.iso19111.model.Crs.is_dynamic_with (α := α) crs Gen.iso19111.crs_ops.Wgs84Dynamic.TreatAsDynamic) = true) then
    let mut t'1 : Bool := default
    match db with
    | some db'2 =>
      let t'4 ← ((rec' ()).part0.iso19111_coordinate_metadata_has_point_motion) crs db'2
      t'1 := t'4
    | none =>
      t'1 := false
    let point_motion := t'1
    if ¬ (point_motion = true) then
      throw (Gen.iso19111.model.FactoryError.Invalid "Coordinate epoch should not be provided for a static CRS")
  return ({ crs := crs, epoch := some epoch } : (Gen.iso19111.coordinate_metadata.CoordinateMetadata α))

@[nospecialize] def Gen.iso19111.coordinate_metadata.CoordinateMetadata.create.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (crs : (Gen.iso19111.model.Crs α)) (epoch : α) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.coordinate_metadata.CoordinateMetadata α)) :=
  ((rec' ()).part0.iso19111_coordinate_metadata_CoordinateMetadata_checked) crs epoch (some db)

@[nospecialize] def Gen.iso19111.coordinate_metadata.CoordinateMetadata.create_without_database.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (crs : (Gen.iso19111.model.Crs α)) (epoch : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.coordinate_metadata.CoordinateMetadata α)) :=
  ((rec' ()).part0.iso19111_coordinate_metadata_CoordinateMetadata_checked) crs epoch none

@[nospecialize] def Gen.iso19111.coordinate_metadata.has_point_motion.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (crs : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError Bool) := do
  let some geodetic := (Gen.iso19111.coordinate_metadata.extract_geodetic (α := α)) crs
    | return false
  let t'1 ← (rec' ()).part1.iso19111_factory_AuthorityFactory_get_point_motion_operations_for ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db "") geodetic Gen.iso19111.factory.AlternativeGridNames.Official
  let operations := t'1
  return !operations.isEmpty

@[nospecialize] def Gen.iso19111.crs_ops.demote_bound.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (crs : (Gen.iso19111.model.BoundCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Gen.iso19111.model.Crs α) := Id.run do
  let source := (rec' ()).part2.iso19111_model_Crs_demote_to_2d crs.source db
  if ((Gen.iso19111.crs_ops.operation_has_towgs84 (α := α)) crs.transformation) = true then
    return Gen.iso19111.model.Crs.Bound ((Gen.iso19111.model.BoundCRS.create (α := α)) source ((rec' ()).part2.iso19111_model_Crs_demote_to_2d crs.target db) (((rec' ()).part0.iso19111_crs_ops_demote_operation) crs.transformation db))
  else
    let mut bound := crs
    bound := ({ bound with source := source } : (Gen.iso19111.model.BoundCRS α))
    return Gen.iso19111.model.Crs.Bound bound

@[nospecialize] def Gen.iso19111.crs_ops.demote_derived_geographic.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (crs : (Gen.iso19111.niche.DerivedCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Gen.iso19111.model.Crs α) := Id.run do
  let Gen.iso19111.model.CoordinateSystem.Ellipsoidal cs := crs.coordinate_system
    | return Gen.iso19111.model.Crs.Derived crs
  if (Int.ofNat cs.axes.size) ≠ (3 : Int) then
    return Gen.iso19111.model.Crs.Derived crs
  let mut coordinate_system := cs
  coordinate_system := ({ coordinate_system with axes := Rs.slice coordinate_system.axes 0 (2 : Int) } : (Gen.iso19111.model.EllipsoidalCS α))
  return Gen.iso19111.model.Crs.Derived ({ identified := (Gen.iso19111.model.Identified.named (α := α)) (Gen.iso19111.niche.DerivedCRS.name (α := α) crs), base := (rec' ()).part2.iso19111_model_Crs_demote_to_2d (Gen.iso19111.niche.DerivedCRS.base_crs (α := α) crs) db, conversion := crs.conversion, coordinate_system := Gen.iso19111.model.CoordinateSystem.Ellipsoidal coordinate_system } : (Gen.iso19111.niche.DerivedCRS α))

@[nospecialize] def Gen.iso19111.crs_ops.demote_operation.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (operation : (Gen.iso19111.model.CoordinateOperation α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Gen.iso19111.model.CoordinateOperation α) := Id.run do
  let Gen.iso19111.model.CoordinateOperation.Transformation transformation := operation
    | return operation
  let mut transformation'2 := transformation
  let t'3 := transformation'2.source
  transformation'2 := ({ transformation'2 with source := none } : (Gen.iso19111.model.Transformation α))
  match t'3 with
  | some source =>
    transformation'2 := ({ transformation'2 with source := some ((rec' ()).part2.iso19111_model_Crs_demote_to_2d source db) } : (Gen.iso19111.model.Transformation α))
  | _ =>
    pure ()
  let t'6 := transformation'2.target
  transformation'2 := ({ transformation'2 with target := none } : (Gen.iso19111.model.Transformation α))
  match t'6 with
  | some target =>
    transformation'2 := ({ transformation'2 with target := some ((rec' ()).part2.iso19111_model_Crs_demote_to_2d target db) } : (Gen.iso19111.model.Transformation α))
  | _ =>
    pure ()
  return Gen.iso19111.model.CoordinateOperation.Transformation transformation'2

@[nospecialize] def Gen.iso19111.crs_ops.promote_bound.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (crs : (Gen.iso19111.model.BoundCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Gen.iso19111.model.Crs α) := Id.run do
  let source := (rec' ()).part2.iso19111_model_Crs_promote_to_3d crs.source db
  if ((Gen.iso19111.crs_ops.operation_has_towgs84 (α := α)) crs.transformation) = true then
    return Gen.iso19111.model.Crs.Bound ((Gen.iso19111.model.BoundCRS.create (α := α)) source ((rec' ()).part2.iso19111_model_Crs_promote_to_3d crs.target db) (((rec' ()).part0.iso19111_crs_ops_promote_operation) crs.transformation db))
  else
    let mut bound := crs
    bound := ({ bound with source := source } : (Gen.iso19111.model.BoundCRS α))
    return Gen.iso19111.model.Crs.Bound bound

@[nospecialize] def Gen.iso19111.crs_ops.promote_derived_geographic.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (crs : (Gen.iso19111.niche.DerivedCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Gen.iso19111.model.Crs α) := Id.run do
  let Gen.iso19111.model.CoordinateSystem.Ellipsoidal cs := crs.coordinate_system
    | return Gen.iso19111.model.Crs.Derived crs
  if (Int.ofNat cs.axes.size) ≠ (2 : Int) then
    return Gen.iso19111.model.Crs.Derived crs
  let mut coordinate_system := cs
  coordinate_system := ({ coordinate_system with axes := coordinate_system.axes.push ((Gen.iso19111.model.Axis.new (α := α)) "Ellipsoidal height" "h" "up" (Gen.iso19111.model.UnitOfMeasure.metre (α := α))) } : (Gen.iso19111.model.EllipsoidalCS α))
  return Gen.iso19111.model.Crs.Derived ({ identified := (Gen.iso19111.model.Identified.named (α := α)) (Gen.iso19111.niche.DerivedCRS.name (α := α) crs), base := (rec' ()).part2.iso19111_model_Crs_promote_to_3d (Gen.iso19111.niche.DerivedCRS.base_crs (α := α) crs) db, conversion := crs.conversion, coordinate_system := Gen.iso19111.model.CoordinateSystem.Ellipsoidal coordinate_system } : (Gen.iso19111.niche.DerivedCRS α))

@[nospecialize] def Gen.iso19111.crs_ops.promote_operation.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (operation : (Gen.iso19111.model.CoordinateOperation α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Gen.iso19111.model.CoordinateOperation α) := Id.run do
  let Gen.iso19111.model.CoordinateOperation.Transformation transformation := operation
    | return operation
  let mut transformation'2 := transformation
  let t'3 := transformation'2.source
  transformation'2 := ({ transformation'2 with source := none } : (Gen.iso19111.model.Transformation α))
  match t'3 with
  | some source =>
    transformation'2 := ({ transformation'2 with source := some ((rec' ()).part2.iso19111_model_Crs_promote_to_3d source db) } : (Gen.iso19111.model.Transformation α))
  | _ =>
    pure ()
  let t'6 := transformation'2.target
  transformation'2 := ({ transformation'2 with target := none } : (Gen.iso19111.model.Transformation α))
  match t'6 with
  | some target =>
    transformation'2 := ({ transformation'2 with target := some ((rec' ()).part2.iso19111_model_Crs_promote_to_3d target db) } : (Gen.iso19111.model.Transformation α))
  | _ =>
    pure ()
  return Gen.iso19111.model.CoordinateOperation.Transformation transformation'2

@[nospecialize] def Gen.iso19111.derived.derived_candidates.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Array (Gen.iso19111.model.CoordinateOperation α)))) := do
  match (Gen.iso19111.derived.derived_parts (α := α)) source with
  | some (conversion, base) =>
    return (← Except.map some (((rec' ()).part0.iso19111_derived_derived_to) factory conversion base target epochs context))
  | _ =>
    pure ()
  if ((Gen.iso19111.derived.derived_parts (α := α)) target).isNone = true then
    return none
  let t'1 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_candidates_at_epochs factory target (Gen.iso19111.factory.Epochs.swapped (α := α) epochs) source context
  let forward := t'1
  return some (forward.map (Gen.iso19111.model.CoordinateOperation.inverse (α := α)))

@[nospecialize] def Gen.iso19111.derived.derived_to.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (factory : Gen.iso19111.factory.CoordinateOperationFactory) (conversion : (Gen.iso19111.model.Conversion α)) (base : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let first := Gen.iso19111.model.CoordinateOperation.Conversion (Gen.iso19111.model.Conversion.inverse (α := α) conversion)
  if (Gen.iso19111.model.Crs.is_equivalent_to (α := α) base target) = true then
    return #[first]
  let mut found : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  let t'1 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_candidates_at_epochs factory base epochs target context
  let mut seconds := t'1
  let t'3 := (rec' ()).part1.iso19111_factory_append_vertical_ballpark seconds base target context
  seconds := t'3
  for second in seconds do
    match ((rec' ()).part0.iso19111_compound_compute_metadata) #[first, second] context with
    | some operation =>
      found := found.push operation
    | _ =>
      pure ()
  return found

@[nospecialize] def Gen.iso19111.engineering.engineering_operations.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (extents : (Gen.iso19111.factory.SortExtents α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let vertical := (match source with | Gen.iso19111.model.Crs.Vertical _ => true | _ => false) || (match target with | Gen.iso19111.model.Crs.Vertical _ => true | _ => false)
  if ((vertical = true) ∨ (context.intermediate_use = Gen.iso19111.factory.IntermediateCrsUse.Never)) ∨ ((Gen.iso19111.factory.CoordinateOperationContext.has_guard (α := α) context (Gen.iso19111.factory.GUARD_ENGINEERING_INTERMEDIATE (α := α) : Int)) = true) then
    return #[]
  if ((match source with | Gen.iso19111.model.Crs.Engineering _ => true | _ => false) = true) ∧ (¬ (((Gen.iso19111.derived.is_derived (α := α)) target) = true)) then
    let t'1 ← ((rec' ()).part0.iso19111_engineering_through_registered_crs) factory source target epochs context extents
    let found := t'1
    if ¬ (found.isEmpty = true) then
      return found
  if (match target with | Gen.iso19111.model.Crs.Engineering _ => true | _ => false) = true then
    let reversed := ({ source := epochs.target, target := epochs.source } : (Gen.iso19111.factory.Epochs α))
    let t'2 ← ((rec' ()).part0.iso19111_engineering_through_registered_crs) factory target source reversed context extents
    let found := t'2
    return found.map (Gen.iso19111.model.CoordinateOperation.inverse (α := α))
  return #[]

@[nospecialize] def Gen.iso19111.engineering.through_registered_crs.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (factory : Gen.iso19111.factory.CoordinateOperationFactory) (engineering : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (extents : (Gen.iso19111.factory.SortExtents α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let mut inner := context
  inner := ({ inner with guards := Rs.bitOr inner.guards (Gen.iso19111.factory.GUARD_ENGINEERING_INTERMEDIATE (α := α) : Int) } : (Gen.iso19111.factory.CoordinateOperationContext α))
  let mut found : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  let t'1 ← ((rec' ()).part1.iso19111_factory_find_ops_in_registry_direct_to) inner engineering extents
  for registered in t'1 do
    let first := Gen.iso19111.model.CoordinateOperation.inverse (α := α) registered
    let some intermediate := Gen.iso19111.model.CoordinateOperation.target_crs (α := α) first
      | continue
    if (Gen.iso19111.model.Crs.is_equivalent_to (α := α) intermediate target) = true then
      continue
    let t'2 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates_at factory intermediate target epochs inner
    for second in t'2 do
      found := found ++ (((rec' ()).part0.iso19111_compound_compute_metadata) #[first, second] inner).toArray
  return found

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.collect_geodetic_crs.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.factory.AuthorityFactory α)) (sql : String) (params : (Array String)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.GeodeticCRS α))) := do
  let t'1 ← Gen.iso19111.factory.DatabaseContext.query (α := α) self.db sql params
  let rows := t'1
  let mut found : (Array (Gen.iso19111.model.GeodeticCRS α)) := #[]
  for row in rows do
    match (rec' ()).part0.iso19111_factory_AuthorityFactory_create_geodetic_crs (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int))) with
    | .ok crs =>
      found := found.push crs
    | _ =>
      pure ()
  return found

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.concatenated.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) (grids : Gen.iso19111.factory.AlternativeGridNames) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.ConcatenatedOperation α)) := do
  let t'1 ← Gen.iso19111.factory.AuthorityFactory.one (α := α) self "SELECT name, description, source_crs_auth_name, source_crs_code, target_crs_auth_name, target_crs_code, accuracy, operation_version, deprecated FROM concatenated_operation WHERE auth_name = ? AND code = ?" code
  let row := t'1
  let t'2 ← Gen.iso19111.factory.DatabaseContext.query (α := α) self.db "SELECT step_auth_name, step_code, step_direction FROM concatenated_operation_step WHERE operation_auth_name = ? AND operation_code = ? ORDER BY step_number" #[self.authority, code]
  let steps_rows := t'2
  let mut steps : (Array (Gen.iso19111.model.ConcatenatedStep α)) := #[]
  let mut explicit_direction := (0 : Int)
  for step in steps_rows do
    let direction := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx step (2 : Int))
    if (direction = "forward") ∨ (direction = "reverse") then
      explicit_direction := explicit_direction + (1 : Int)
    let t'3 ← (rec' ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_operation (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx step (0 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx step (1 : Int))) grids
    let operation := t'3
    steps := steps.push ({ operation := operation, reverse := decide (direction = "reverse") } : (Gen.iso19111.model.ConcatenatedStep α))
  if (explicit_direction > (0 : Int)) ∧ (explicit_direction ≠ (Int.ofNat steps.size)) then
    throw (Gen.iso19111.model.FactoryError.Invalid ("not all steps have a defined direction for concatenated operation " ++ code))
  let t'4 ← (rec' ()).part1.iso19111_factory_AuthorityFactory_create_shared_crs (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (3 : Int)))
  let source := t'4
  let t'5 ← (rec' ()).part1.iso19111_factory_AuthorityFactory_create_shared_crs (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (4 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (5 : Int)))
  let target := t'5
  if explicit_direction = (0 : Int) then
    let t'7 := Gen.iso19111.factory.fix_unspecified_step_directions (α := α) steps source target
    steps := t'7
    for index in Rs.rangeI (0 : Int) (Int.ofNat steps.size) do
      let t'9 := Gen.iso19111.wkt_import.fix_transformation_direction (α := α) source steps index
      steps := t'9
  else
    let t'11 := Gen.iso19111.factory.assign_missing_conversion_crs (α := α) steps source target
    steps := t'11
  let t'13 := Gen.iso19111.factory.append_geographic_geocentric_tail (α := α) steps target
  steps := t'13
  let t'14 ← (Gen.iso19111.wkt_import.check_steps_chaining (α := α)) steps source target
  let first := (Rs.getO steps 0).bind (fun (step : (Gen.iso19111.model.ConcatenatedStep α)) => ((Gen.iso19111.factory.effective_endpoints (α := α)) step).1)
  let source'17 := (let t'15 := first; match t'15 with | some first'16 => (if (¬ (((Gen.iso19111.factory.same_registered_crs (α := α)) first'16 source) = true)) then first'16 else (match t'15 with | _ => source)) | _ => (match t'15 with | _ => source))
  let last := (steps.back?).bind (fun (step : (Gen.iso19111.model.ConcatenatedStep α)) => ((Gen.iso19111.factory.effective_endpoints (α := α)) step).2)
  let target'20 := (let t'18 := last; match t'18 with | some last'19 => (if (¬ (((Gen.iso19111.factory.same_registered_crs (α := α)) last'19 target) = true)) then last'19 else (match t'18 with | _ => target)) | _ => (match t'18 with | _ => target))
  let interpolation := (Gen.iso19111.buildop.concatenation_interpolation_of_steps (α := α)) steps
  let accuracy_text := ((Gen.iso19111.factory.accuracy_of (α := α)) (Rs.idx row (6 : Int))).bind (fun (_ : α) => (Gen.iso19111.factory.accuracy_text (α := α)) (Rs.idx row (6 : Int)))
  let accuracy := if (Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (6 : Int))) = true then ((Gen.iso19111.factory.steps_accuracy (α := α)) steps) else ((Gen.iso19111.factory.accuracy_of (α := α)) (Rs.idx row (6 : Int)))
  let t'21 ← Gen.iso19111.factory.AuthorityFactory.properties (α := α) self code (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))) (Rs.idx row (8 : Int)) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int))) "concatenated_operation"
  return ({ identified := t'21, steps := steps, source := some source'17, target := some target'20, accuracy := accuracy, accuracy_text := accuracy_text, version := (Gen.iso19111.factory.optional_text (α := α)) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (7 : Int))), computed_name := false, source_epoch := none, target_epoch := none, proj_based := none, interpolation := interpolation } : (Gen.iso19111.model.ConcatenatedOperation α))

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_compound_crs.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CompoundCRS α)) := do
  let t'1 ← Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.missing (α := α)) "compound CRS" self.authority code) (Gen.iso19111.factory.AuthorityFactory.one (α := α) self "SELECT name, horiz_crs_auth_name, horiz_crs_code, vertical_crs_auth_name, vertical_crs_code, deprecated FROM compound_crs WHERE auth_name = ? AND code = ?" code)
  let row := t'1
  let t'2 ← (rec' ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_reference_system (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int)))
  let horizontal := t'2
  let t'3 ← Gen.iso19111.factory.AuthorityFactory.create_vertical_crs (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (3 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (4 : Int)))
  let vertical := Gen.iso19111.model.Crs.Vertical t'3
  let t'4 ← (Gen.iso19111.model.CompoundCRS.create (α := α)) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))) #[horizontal, vertical]
  let mut crs := t'4
  let t'5 ← Gen.iso19111.factory.AuthorityFactory.properties (α := α) self code (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))) (Rs.idx row (5 : Int)) "" "compound_crs"
  crs := ({ crs with identified := t'5 } : (Gen.iso19111.model.CompoundCRS α))
  return crs

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_conversion.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) := do
  let t'1 ← Gen.iso19111.factory.DatabaseContext.query (α := α) self.db "SELECT name, description, method_auth_name, method_code, method_name, param1_auth_name, param1_code, param1_name, param1_value, param1_uom_auth_name, param1_uom_code, param2_auth_name, param2_code, param2_name, param2_value, param2_uom_auth_name, param2_uom_code, param3_auth_name, param3_code, param3_name, param3_value, param3_uom_auth_name, param3_uom_code, param4_auth_name, param4_code, param4_name, param4_value, param4_uom_auth_name, param4_uom_code, param5_auth_name, param5_code, param5_name, param5_value, param5_uom_auth_name, param5_uom_code, param6_auth_name, param6_code, param6_name, param6_value, param6_uom_auth_name, param6_uom_code, param7_auth_name, param7_code, param7_name, param7_value, param7_uom_auth_name, param7_uom_code, deprecated FROM conversion WHERE auth_name = ? AND code = ?" #[self.authority, code]
  let rows := t'1
  let some row := Rs.getO rows 0
    | match (rec' ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_operation_typed self code Gen.iso19111.factory.ConcatenatedSteps.Forbid Gen.iso19111.factory.AlternativeGridNames.Official "other_transformation" with
      | .ok (Gen.iso19111.model.CoordinateOperation.Conversion conversion) =>
        return conversion
      | _ =>
        pure ()
      throw ((Gen.iso19111.model.FactoryError.missing (α := α)) "conversion" self.authority code)
  let t'2 ← Gen.iso19111.factory.AuthorityFactory.parameter_block (α := α) self row (5 : Int) (7 : Int)
  let parameters := t'2
  let deprecated := Rs.idx row ((5 : Int) + ((7 : Int) * (6 : Int)))
  let t'3 ← Gen.iso19111.factory.AuthorityFactory.properties (α := α) self code (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))) deprecated (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int))) "conversion"
  let mut identified := t'3
  if identified.name.isEmpty = true then
    identified := ({ identified with name := "unnamed" } : (Gen.iso19111.model.Identified α))
  return ({ source_epoch := none, target_epoch := none, identified := identified, method := ({ name := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (4 : Int)), code_space := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int)), code := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (3 : Int)), parameters := #[] } : (Gen.iso19111.model.OperationMethod α)), parameters := parameters, source := none, target := none, version := none, inverted := false, interpolation := none } : (Gen.iso19111.model.Conversion α))

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_coordinate_metadata.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.coordinate_metadata.CoordinateMetadata α)) := do
  let t'1 ← Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.missing (α := α)) "CoordinateMetadata" self.authority code) (Gen.iso19111.factory.AuthorityFactory.one (α := α) self "SELECT crs_auth_name, crs_code, crs_text_definition, coordinate_epoch FROM coordinate_metadata WHERE auth_name = ? AND code = ?" code)
  let row := t'1
  let build : (Unit → (Except Gen.iso19111.model.FactoryError (Gen.iso19111.coordinate_metadata.CoordinateMetadata α))) := (fun (_ : Unit) => (do
          let mut t'2 : (Gen.iso19111.model.Crs α) := default
          if (Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (0 : Int))) = true then
            let t'3 ← ((rec' ()).part1.iso19111_json_create_from_user_input) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int))) self.db
            t'2 := t'3
          else
            let t'4 ← (rec' ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_reference_system ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) self.db (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int)))
            t'2 := t'4
          let crs := t'2
          if (Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (3 : Int))) = true then
            (Gen.iso19111.coordinate_metadata.CoordinateMetadata.create_without_epoch (α := α)) crs
          else
            let t'5 ← Gen.iso19111.factory.Cell.f64 (α := α) (Rs.idx row (3 : Int))
            ((rec' ()).part0.iso19111_coordinate_metadata_CoordinateMetadata_create) crs t'5 self.db))
  Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.wrap (α := α)) "CoordinateMetadata" self.authority code ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "")) (build ())

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_coordinate_operation.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) (grids : Gen.iso19111.factory.AlternativeGridNames) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateOperation α)) :=
  (let u_lookups := (Gen.iso19111.factory.SearchScope.lookups (α := α)) self.db; (rec' ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_operation_typed self code Gen.iso19111.factory.ConcatenatedSteps.Allow grids "")

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_coordinate_operation_typed.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) (concatenated : Gen.iso19111.factory.ConcatenatedSteps) (grids : Gen.iso19111.factory.AlternativeGridNames) (type_hint : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateOperation α)) := do
  let mut kind := type_hint
  if kind.isEmpty = true then
    let t'1 ← Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.missing (α := α)) "coordinate operation" self.authority code) (Gen.iso19111.factory.AuthorityFactory.one (α := α) self "SELECT type FROM coordinate_operation_with_conversion_view WHERE auth_name = ? AND code = ?" code)
    let row := t'1
    kind := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))
  let t'2 := kind
  match t'2 with
  | "conversion" =>
    let t'4 ← (rec' ()).part0.iso19111_factory_AuthorityFactory_create_conversion self code
    return Gen.iso19111.model.CoordinateOperation.Conversion t'4
  | "helmert_transformation" =>
    Except.map Gen.iso19111.model.CoordinateOperation.Transformation ((rec' ()).part1.iso19111_factory_AuthorityFactory_helmert self code)
  | "grid_transformation" =>
    Gen.iso19111.factory.AuthorityFactory.with_proj_grid_names (α := α) self grids (fun (names : Gen.iso19111.factory.AlternativeGridNames) => Except.map Gen.iso19111.model.CoordinateOperation.Transformation ((rec' ()).part1.iso19111_factory_AuthorityFactory_grid_transformation self code names))
  | "other_transformation" =>
    Gen.iso19111.factory.AuthorityFactory.with_proj_grid_names (α := α) self grids (fun (names : Gen.iso19111.factory.AlternativeGridNames) => (rec' ()).part1.iso19111_factory_AuthorityFactory_other_transformation self code names)
  | "concatenated_operation" =>
    if (concatenated = Gen.iso19111.factory.ConcatenatedSteps.Allow) then
      Except.map Gen.iso19111.model.CoordinateOperation.Concatenated ((rec' ()).part0.iso19111_factory_AuthorityFactory_concatenated self code grids)
    else
      match t'2 with
      | other =>
        throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "coordinate operation" self.authority code ("unhandled coordinate operation type " ++ other))
  | _ =>
    match t'2 with
    | other =>
      throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "coordinate operation" self.authority code ("unhandled coordinate operation type " ++ other))

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_coordinate_reference_system.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  if (self.authority = "OGC") ∧ (code = "84") then
    return (← (rec' ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_reference_system self "CRS84")
  if self.authority = "OGC" then
    match (Gen.iso19111.factory.ogc_temporal_crs (α := α)) code with
    | some temporal =>
      return Gen.iso19111.model.Crs.Temporal temporal
    | _ =>
      pure ()
  let t'1 ← Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.missing (α := α)) "CRS" self.authority code) (Gen.iso19111.factory.AuthorityFactory.one (α := α) self "SELECT type FROM crs_view WHERE auth_name = ? AND code = ?" code)
  let row := t'1
  match Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)) with
  | "geographic 2D" | "geographic 3D" | "geocentric" | "other" =>
    let t'3 ← (rec' ()).part0.iso19111_factory_AuthorityFactory_create_geodetic_crs self code
    return Gen.iso19111.model.Crs.from_GeodeticCRS (α := α) t'3
  | "vertical" =>
    let t'5 ← Gen.iso19111.factory.AuthorityFactory.create_vertical_crs (α := α) self code
    return Gen.iso19111.model.Crs.Vertical t'5
  | "projected" =>
    let t'7 ← (rec' ()).part1.iso19111_factory_AuthorityFactory_create_projected_crs self code
    return Gen.iso19111.model.Crs.Projected t'7
  | "derived projected" =>
    let t'9 ← (rec' ()).part0.iso19111_factory_AuthorityFactory_create_derived_projected_crs self code
    return Gen.iso19111.model.Crs.DerivedProjected t'9
  | "engineering" =>
    let t'11 ← Gen.iso19111.factory.AuthorityFactory.create_engineering_crs (α := α) self code
    return Gen.iso19111.model.Crs.Engineering t'11
  | "compound" =>
    let t'13 ← (rec' ()).part0.iso19111_factory_AuthorityFactory_create_compound_crs self code
    return Gen.iso19111.model.Crs.Compound t'13
  | other =>
    throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "CRS" self.authority code ("unhandled CRS type " ++ other))

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_derived_projected_crs.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.DerivedProjectedCRS α)) :=
  match (rec' ()).part0.iso19111_factory_AuthorityFactory_create_derived_projected_crs_from_columns self code with | .ok crs => .ok crs | .error error => Rs.orE ((rec' ()).part1.iso19111_factory_AuthorityFactory_derived_projected_crs_from_definition self code) (.error error)

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_derived_projected_crs_from_columns.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.DerivedProjectedCRS α)) := do
  let t'1 ← Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.missing (α := α)) "derived projected CRS" self.authority code) (Gen.iso19111.factory.AuthorityFactory.one (α := α) self "SELECT name, coordinate_system_auth_name, coordinate_system_code, base_crs_auth_name, base_crs_code, conversion_auth_name, conversion_code, text_definition, deprecated FROM derived_projected_crs WHERE auth_name = ? AND code = ?" code)
  let row := t'1
  if ¬ ((Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (7 : Int))) = true) then
    throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "derived projected CRS" self.authority code "text_definition is not expanded")
  let t'2 ← Gen.iso19111.factory.AuthorityFactory.create_coordinate_system (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int)))
  let coordinate_system := t'2
  let t'3 ← (rec' ()).part1.iso19111_factory_AuthorityFactory_create_projected_crs (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (3 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (4 : Int)))
  let base := t'3
  let t'4 ← (rec' ()).part0.iso19111_factory_AuthorityFactory_create_conversion (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (5 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (6 : Int)))
  let conversion := t'4
  let t'5 ← Gen.iso19111.factory.AuthorityFactory.properties (α := α) self code (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))) (Rs.idx row (8 : Int)) "" "derived_projected_crs"
  return ({ identified := t'5, base := base, conversion := conversion, coordinate_system := coordinate_system } : (Gen.iso19111.model.DerivedProjectedCRS α))

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_geodetic_crs.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.GeodeticCRS α)) :=
  (rec' ()).part1.iso19111_factory_AuthorityFactory_geodetic_crs self code Gen.iso19111.factory.GeodeticFilter.Any

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_geodetic_crs_from_datum.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.factory.AuthorityFactory α)) (datum_auth : String) (datum_code : String) (crs_type : String) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.GeodeticCRS α))) := do
  let mut sql := "SELECT auth_name, code FROM geodetic_crs WHERE datum_auth_name = ? AND datum_code = ? AND deprecated = 0"
  let mut params := #[datum_auth, datum_code]
  if ((Gen.iso19111.factory.authority_restricts (α := α)) self.authority) = true then
    sql := sql ++ " AND auth_name = ?"
    params := params.push self.authority
  if ¬ (crs_type.isEmpty = true) then
    sql := sql ++ " AND type = ?"
    params := params.push crs_type
  sql := sql ++ " ORDER BY auth_name, code"
  (rec' ()).part0.iso19111_factory_AuthorityFactory_collect_geodetic_crs self sql params

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_geographic_2d_crs_from_name.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.factory.AuthorityFactory α)) (name : String) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.GeographicCRS α))) :=
  (rec' ()).part1.iso19111_factory_AuthorityFactory_geographic_crs_from_name self name "geographic 2D"

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_geographic_3d_crs_from_name.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.factory.AuthorityFactory α)) (name : String) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.GeographicCRS α))) :=
  (rec' ()).part1.iso19111_factory_AuthorityFactory_geographic_crs_from_name self name "geographic 3D"

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_geographic_crs.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.GeographicCRS α)) := do
  let t'1 ← (rec' ()).part1.iso19111_factory_AuthorityFactory_geodetic_crs self code Gen.iso19111.factory.GeodeticFilter.GeographicOnly
  match t'1 with
  | Gen.iso19111.model.GeodeticCRS.Geographic crs =>
    return crs
  | _ =>
    throw ((Gen.iso19111.model.FactoryError.missing (α := α)) "geographic CRS" self.authority code)

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_objects_from_name.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.factory.AuthorityFactory α)) (name : String) (types : (Array Gen.iso19111.factory.ObjectType)) (mode : Gen.iso19111.factory.NameMatch) (limit : Int) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.factory.AuthorityObject α))) :=
  (let keys := (Gen.iso19111.factory.name_keys (α := α)) types name; Gen.iso19111.factory.AuthorityFactory.objects_from_name (α := α) self name keys mode limit (fun (factory : (Gen.iso19111.factory.AuthorityFactory α)) (row : Gen.iso19111.factory.NameRow) => ((rec' ()).part1.iso19111_factory_load_named) factory row types))

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_projected_crs.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.ProjectedCRS α)) :=
  match (rec' ()).part1.iso19111_factory_AuthorityFactory_create_projected_crs_from_columns self code with | .ok crs => .ok crs | .error error => Rs.orE ((rec' ()).part1.iso19111_factory_AuthorityFactory_projected_from_text self code) (.error error)

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_projected_crs_by_name_matched.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.factory.AuthorityFactory α)) (name : String) (mode : Gen.iso19111.factory.NameMatch) : (Except Gen.iso19111.model.FactoryError (Array ((Gen.iso19111.model.ProjectedCRS α) × String))) := do
  let t'1 ← Gen.iso19111.factory.AuthorityFactory.objects_from_name_matched (α := α) self name #["projected_crs"] mode (0 : Int) (fun (factory : (Gen.iso19111.factory.AuthorityFactory α)) (row : Gen.iso19111.factory.NameRow) => Except.map (fun (crs : (Gen.iso19111.model.ProjectedCRS α)) => Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.Projected crs)) ((rec' ()).part1.iso19111_factory_AuthorityFactory_create_projected_crs factory row.code))
  let found := t'1
  let mut out : (Array ((Gen.iso19111.model.ProjectedCRS α) × String)) := #[]
  for (object, matched) in found do
    match object with
    | Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.Projected crs) =>
      out := out.push (crs, matched)
    | _ =>
      pure ()
  return out

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_projected_crs_from_columns.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.ProjectedCRS α)) := do
  let t'1 ← Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.missing (α := α)) "projected CRS" self.authority code) (Gen.iso19111.factory.AuthorityFactory.one (α := α) self "SELECT name, coordinate_system_auth_name, coordinate_system_code, geodetic_crs_auth_name, geodetic_crs_code, conversion_auth_name, conversion_code, text_definition, deprecated FROM projected_crs WHERE auth_name = ? AND code = ?" code)
  let row := t'1
  if ¬ ((Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (7 : Int))) = true) then
    throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "projected CRS" self.authority code "text_definition is not expanded")
  let t'2 ← Gen.iso19111.factory.AuthorityFactory.create_coordinate_system (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int)))
  let cs := t'2
  let Gen.iso19111.model.CoordinateSystem.Cartesian coordinate_system := cs
    | throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "projected CRS" self.authority code "the coordinate system is not cartesian")
  let t'3 ← (rec' ()).part0.iso19111_factory_AuthorityFactory_create_geodetic_crs (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (3 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (4 : Int)))
  let base := t'3
  let t'4 ← (rec' ()).part0.iso19111_factory_AuthorityFactory_create_conversion (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (5 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (6 : Int)))
  let mut conversion := t'4
  if (Gen.iso19111.model.Conversion.name (α := α) conversion) = "unnamed" then
    conversion := ({ conversion with identified := ({ conversion.identified with name := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)) } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.Conversion α))
  let t'5 ← Gen.iso19111.factory.AuthorityFactory.properties (α := α) self code (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))) (Rs.idx row (8 : Int)) "" "projected_crs"
  return ({ identified := t'5, base := base, conversion := conversion, coordinate_system := coordinate_system, implicit_cs := false } : (Gen.iso19111.model.ProjectedCRS α))

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_shared_crs.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  let key := (self.authority, code)
  let cache := self.db.conn.search
  match Gen.iso19111.search_cache.SearchCache.crs (α := α) cache key with
  | some crs =>
    return crs
  | _ =>
    pure ()
  let ticket := Gen.iso19111.search_cache.SearchCache.ticket (α := α) cache
  let t'1 ← (rec' ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_reference_system self code
  let crs := t'1
  return crs

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.datum_by_name.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (db : (Gen.iso19111.factory.DatabaseContext α)) (name : String) : (Option (String × String)) := do
  if ((name = "unknown") ∨ (name = "unnamed")) ∨ (name.isEmpty = true) then
    return (← none)
  let t'1 ← ((rec' ()).part1.iso19111_factory_AuthorityFactory_create_objects_from_name ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db "") name #[Gen.iso19111.factory.ObjectType.GeodeticReferenceFrame] Gen.iso19111.factory.NameMatch.Exact (2 : Int)).toOption
  let matches' := t'1
  let t'2 := matches'
  if ¬ ((t'2.size = 1) ∧ ((match Rs.idx t'2 0 with | Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Geodetic found) => true | _ => false) = true)) then
    return (← none)
  let (found) := (match Rs.idx t'2 0 with | Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Geodetic found) => (found) | _ => default : (Gen.iso19111.model.GeodeticReferenceFrame α))
  Option.map (fun (id' : Gen.iso19111.model.Identifier) => (Gen.iso19111.model.Identifier.code_space' (α := α) id', Gen.iso19111.model.Identifier.code' (α := α) id')) (Rs.getO (Gen.iso19111.model.GeodeticReferenceFrame.identifiers (α := α) found) 0)

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.derived_projected_crs_from_definition.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.DerivedProjectedCRS α)) := do
  let t'1 ← Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.missing (α := α)) "derived projected CRS" self.authority code) (Gen.iso19111.factory.AuthorityFactory.one (α := α) self "SELECT name, text_definition, deprecated FROM derived_projected_crs WHERE auth_name = ? AND code = ?" code)
  let row := t'1
  if (Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (1 : Int))) = true then
    throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "derived projected CRS" self.authority code "text_definition is not expanded")
  let text := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int))
  let t'2 ← Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.wrap (α := α)) "derived projected CRS" self.authority code ("text_definition cannot be read: " ++ ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD ""))) (((rec' ()).part1.iso19111_json_create_from_user_input) text self.db)
  let parsed := t'2
  let Gen.iso19111.model.Crs.DerivedProjected crs := parsed
    | throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "derived projected CRS" self.authority code "text_definition is not a derived projected CRS")
  let { identified := identified, base := base, conversion := conversion, coordinate_system := coordinate_system } := crs
  let mut identified := identified
  identified := ({ identified with name := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)) } : (Gen.iso19111.model.Identified α))
  identified := ({ identified with deprecated := Gen.iso19111.factory.Cell.flag (α := α) (Rs.idx row (2 : Int)) } : (Gen.iso19111.model.Identified α))
  let t'3 ← Gen.iso19111.factory.AuthorityFactory.usages (α := α) self "derived_projected_crs" code
  identified := ({ identified with domains := t'3 } : (Gen.iso19111.model.Identified α))
  let already := identified.identifiers.any (fun (identifier : Gen.iso19111.model.Identifier) => (decide ((Gen.iso19111.model.Identifier.code_space' (α := α) identifier) = self.authority)) && (decide ((Gen.iso19111.model.Identifier.code' (α := α) identifier) = code)))
  if ¬ (already = true) then
    identified := ({ identified with identifiers := identified.identifiers.push ((Gen.iso19111.model.Identifier.new (α := α)) self.authority code) } : (Gen.iso19111.model.Identified α))
  return ({ identified := identified, base := base, conversion := conversion, coordinate_system := coordinate_system } : (Gen.iso19111.model.DerivedProjectedCRS α))

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.expand_geodetic_text.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) (text : String) (name : String) (deprecated : (Gen.iso19111.factory.Cell α)) (remarks : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.GeodeticCRS α)) := do
  let t'1 ← Gen.iso19111.factory.AuthorityFactory.properties (α := α) self code name deprecated remarks "geodetic_crs"
  let identified := t'1
  let not_geodetic := fun (_ : Unit) => (Gen.iso19111.model.FactoryError.wrap (α := α)) "geodetic CRS" self.authority code "text definition does not express a geodetic CRS"
  let t'2 ← ((rec' ()).part1.iso19111_json_create_from_user_input) ((Gen.iso19111.factory.add_type_crs_if_needed (α := α)) text) self.db
  let object := t'2
  match object with
  | Gen.iso19111.model.Crs.Bound bound =>
    let t'4 ← Rs.okOr ((Gen.iso19111.factory.as_geodetic (α := α)) (Gen.iso19111.model.BoundCRS.source_crs (α := α) bound)) (not_geodetic ())
    let base := t'4
    let base'5 := (Gen.iso19111.factory.with_identified (α := α)) base identified
    let bound'6 := (Gen.iso19111.model.BoundCRS.create (α := α)) (Gen.iso19111.model.Crs.Geodetic base'5) (Gen.iso19111.model.BoundCRS.target_crs (α := α) bound) (Gen.iso19111.model.BoundCRS.transformation' (α := α) bound)
    Rs.okOr ((Gen.iso19111.factory.as_geodetic (α := α)) (Gen.iso19111.model.BoundCRS.base_crs_with_canonical_bound_crs (α := α) bound'6)) (not_geodetic ())
  | other =>
    Rs.okOr (Option.map (fun (crs : (Gen.iso19111.model.GeodeticCRS α)) => (Gen.iso19111.factory.with_identified (α := α)) crs identified) ((Gen.iso19111.factory.as_geodetic (α := α)) other)) (not_geodetic ())

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.finish_transformation.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) (table : String) (name : String) (description : String) (method_auth : String) (method_code : String) (method_name : String) (source_auth : String) (source_code : String) (target_auth : String) (target_code : String) (accuracy : (Gen.iso19111.factory.Cell α)) (version : String) (deprecated : (Gen.iso19111.factory.Cell α)) (parameters : (Array (Gen.iso19111.model.Parameter α))) (interpolation : (Option (Gen.iso19111.model.Crs α))) (motion : Gen.iso19111.factory.PointMotion) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Transformation α)) := do
  let mut t'1 : (Option (Gen.iso19111.model.Crs α)) := default
  if source_auth.isEmpty = true then
    t'1 := none
  else
    let t'2 ← (rec' ()).part1.iso19111_factory_AuthorityFactory_create_shared_crs (Gen.iso19111.factory.AuthorityFactory.child (α := α) self source_auth) source_code
    t'1 := some t'2
  let source := t'1
  let mut t'3 : (Option (Gen.iso19111.model.Crs α)) := default
  if target_auth.isEmpty = true then
    t'3 := none
  else
    let t'4 ← (rec' ()).part1.iso19111_factory_AuthorityFactory_create_shared_crs (Gen.iso19111.factory.AuthorityFactory.child (α := α) self target_auth) target_code
    t'3 := some t'4
  let target := t'3
  let t'5 ← Gen.iso19111.factory.AuthorityFactory.properties (α := α) self code name deprecated description table
  let identified := t'5
  let method := if (method_auth = "PROJ") ∧ (method_code = "PROJString") then ((Gen.iso19111.model.OperationMethod.proj_based (α := α)) method_name) else ({ name := method_name, code_space := method_auth, code := method_code, parameters := #[] } : (Gen.iso19111.model.OperationMethod α))
  return ({ identified := identified, method := method, parameters := parameters, source := source, target := target, interpolation := interpolation, accuracy := (Gen.iso19111.factory.accuracy_of (α := α)) accuracy, accuracy_text := ((Gen.iso19111.factory.accuracy_of (α := α)) accuracy).bind (fun (_ : α) => (Gen.iso19111.factory.accuracy_text (α := α)) accuracy), version := (Gen.iso19111.factory.optional_text (α := α)) version, point_motion := decide (motion = Gen.iso19111.factory.PointMotion.Yes), forward := none, ballpark := false, source_epoch := none, target_epoch := none, inverted := false } : (Gen.iso19111.model.Transformation α))

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.geodetic_crs.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) (filter : Gen.iso19111.factory.GeodeticFilter) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.GeodeticCRS α)) := do
  let mut sql := "SELECT name, type, coordinate_system_auth_name, coordinate_system_code, datum_auth_name, datum_code, text_definition, deprecated, description FROM geodetic_crs WHERE auth_name = ? AND code = ?"
  if filter = Gen.iso19111.factory.GeodeticFilter.GeographicOnly then
    sql := sql ++ " AND type IN ('geographic 2D', 'geographic 3D')"
  let t'1 ← Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.missing (α := α)) "geodetic CRS" self.authority code) (Gen.iso19111.factory.AuthorityFactory.one (α := α) self sql code)
  let row := t'1
  if ¬ ((Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (6 : Int))) = true) then
    return (← (rec' ()).part1.iso19111_factory_AuthorityFactory_geodetic_crs_from_text self code (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (6 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))) (Rs.idx row (7 : Int)) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (8 : Int))))
  let t'2 ← Gen.iso19111.factory.AuthorityFactory.create_coordinate_system (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (3 : Int)))
  let cs := t'2
  let mut t'3 : ((Option (Gen.iso19111.model.GeodeticReferenceFrame α)) × (Option (Gen.iso19111.model.DatumEnsemble α))) := default
  let t'4 ← Gen.iso19111.factory.AuthorityFactory.geodetic_datum (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (4 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (5 : Int))) Gen.iso19111.factory.EnsembleHandling.Keep
  match t'4 with
  | Gen.iso19111.factory.DatumOrEnsemble.Datum datum =>
    t'3 := (some datum, none)
  | Gen.iso19111.factory.DatumOrEnsemble.Ensemble ensemble =>
    t'3 := (none, some ensemble)
  let (datum, ensemble) := t'3
  let t'5 ← Gen.iso19111.factory.AuthorityFactory.properties (α := α) self code (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))) (Rs.idx row (7 : Int)) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (8 : Int))) "geodetic_crs"
  let identified := t'5
  let mut t'6 : (Gen.iso19111.model.GeodeticCRS α) := default
  match (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int)), cs) with
  | ("geographic 2D", Gen.iso19111.model.CoordinateSystem.Ellipsoidal coordinate_system) | ("geographic 3D", Gen.iso19111.model.CoordinateSystem.Ellipsoidal coordinate_system) =>
    t'6 := Gen.iso19111.model.GeodeticCRS.Geographic ({ identified := identified, datum := datum, ensemble := ensemble, coordinate_system := coordinate_system, implicit_cs := false } : (Gen.iso19111.model.GeographicCRS α))
  | ("geocentric", Gen.iso19111.model.CoordinateSystem.Cartesian coordinate_system) =>
    t'6 := Gen.iso19111.model.GeodeticCRS.Geocentric ({ identified := identified, datum := datum, ensemble := ensemble, coordinate_system := coordinate_system } : (Gen.iso19111.model.GeocentricCRS α))
  | ("other", Gen.iso19111.model.CoordinateSystem.Spherical coordinate_system) =>
    t'6 := Gen.iso19111.model.GeodeticCRS.Spherical ({ identified := identified, datum := datum, ensemble := ensemble, coordinate_system := coordinate_system } : (Gen.iso19111.model.SphericalGeodeticCRS α))
  | (kind, cs'7) =>
    throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "geodetic CRS" self.authority code ("unsupported type " ++ kind ++ " with " ++ (Gen.iso19111.model.CoordinateSystem.wkt2_type (α := α) cs'7)))
  let crs := t'6
  return crs

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.geodetic_crs_from_text.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) (text : String) (name : String) (deprecated : (Gen.iso19111.factory.Cell α)) (remarks : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.GeodeticCRS α)) := do
  let key := (self.authority, code)
  if ((fun (stack : (Array (String × String))) => stack.contains key) (Gen.iso19111.factory.EXPANDING (α := α) : (Array (String × String)))) = true then
    throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "geodetic CRS" self.authority code "recursive text definition")
  let expanded := (rec' ()).part1.iso19111_factory_AuthorityFactory_expand_geodetic_text self code text name deprecated remarks
  expanded

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.geographic_crs_from_name.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.factory.AuthorityFactory α)) (name : String) (crs_type : String) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.GeographicCRS α))) := do
  let sql := "SELECT code FROM (SELECT code, name, deprecated, 0 AS is_alias FROM geodetic_crs WHERE type = '" ++ crs_type ++ "' AND name = ? COLLATE NOCASE AND auth_name = ? UNION SELECT ov.code, a.alt_name AS name, ov.deprecated, 1 AS is_alias FROM geodetic_crs ov JOIN alias_name a ON ov.auth_name = a.auth_name AND ov.code = a.code WHERE a.source != 'EPSG_OLD' AND a.table_name = 'geodetic_crs' AND ov.type = '" ++ crs_type ++ "' AND a.alt_name = ? COLLATE NOCASE AND ov.auth_name = ?) ORDER BY deprecated, is_alias, length(name), name, code"
  let t'1 ← Gen.iso19111.factory.DatabaseContext.query (α := α) self.db sql #[name, self.authority, name, self.authority]
  let rows := t'1
  for row in rows do
    match (rec' ()).part1.iso19111_factory_AuthorityFactory_create_geographic_crs self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))) with
    | .ok crs =>
      return some crs
    | _ =>
      pure ()
  return none

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.get_point_motion_operations_for.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.factory.AuthorityFactory α)) (crs : (Gen.iso19111.model.GeodeticCRS α)) (grids : Gen.iso19111.factory.AlternativeGridNames) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.Transformation α))) := do
  let datum_id := ((Gen.iso19111.model.GeodeticCRS.datum (α := α) crs).bind (fun (datum : (Gen.iso19111.model.GeodeticReferenceFrame α)) => Rs.getO (Gen.iso19111.model.GeodeticReferenceFrame.identifiers (α := α) datum) 0)).or ((Gen.iso19111.model.GeodeticCRS.datum_ensemble (α := α) crs).bind (fun (ensemble : (Gen.iso19111.model.DatumEnsemble α)) => Rs.getO (Gen.iso19111.model.DatumEnsemble.identifiers (α := α) ensemble) 0))
  let by_name := match (datum_id, Gen.iso19111.model.GeodeticCRS.datum (α := α) crs) with | (none, some frame) => ((rec' ()).part1.iso19111_factory_AuthorityFactory_datum_by_name) self.db (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) frame) | _ => none
  let mut t'1 : (String × String) := default
  match (datum_id, by_name) with
  | (some id', _) =>
    t'1 := (Gen.iso19111.model.Identifier.code_space' (α := α) id', Gen.iso19111.model.Identifier.code' (α := α) id')
  | (none, some found) =>
    t'1 := found
  | (none, none) =>
    return #[]
  let datum_id'2 := t'1
  let t'3 ← (rec' ()).part0.iso19111_factory_AuthorityFactory_create_geodetic_crs_from_datum ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) self.db "") datum_id'2.1 datum_id'2.2 ""
  let candidates := t'3
  let mut clauses : (Array String) := #[]
  let mut params : (Array String) := #[]
  for candidate in candidates do
    let some id' := Rs.getO (Gen.iso19111.model.GeodeticCRS.identifiers (α := α) candidate) 0
      | continue
    clauses := clauses.push "(source_crs_auth_name = ? AND source_crs_code = ?)"
    params := params.push (Gen.iso19111.model.Identifier.code_space' (α := α) id')
    params := params.push (Gen.iso19111.model.Identifier.code' (α := α) id')
  if clauses.isEmpty = true then
    return #[]
  let mut sql := "SELECT auth_name, code FROM coordinate_operation_view WHERE source_crs_auth_name = target_crs_auth_name AND source_crs_code = target_crs_code AND deprecated = 0 AND (" ++ (Rs.join clauses " OR ") ++ ")"
  if ((Gen.iso19111.factory.authority_restricts (α := α)) self.authority) = true then
    sql := sql ++ " AND auth_name = ?"
    params := params.push self.authority
  let mut operations : (Array (Gen.iso19111.model.Transformation α)) := #[]
  let t'5 ← Gen.iso19111.factory.DatabaseContext.query (α := α) self.db sql params
  for row in t'5 do
    let factory := (Gen.iso19111.factory.AuthorityFactory.create (α := α)) self.db (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)))
    let t'6 ← (rec' ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_operation factory (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int))) grids
    match t'6 with
    | Gen.iso19111.model.CoordinateOperation.Transformation transformation =>
      if (Gen.iso19111.model.Transformation.is_point_motion (α := α) transformation) = true then
        operations := operations.push transformation
    | _ =>
      pure ()
  return operations

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.grid_transformation.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) (grids : Gen.iso19111.factory.AlternativeGridNames) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Transformation α)) := do
  let t'1 ← Gen.iso19111.factory.AuthorityFactory.one (α := α) self "SELECT name, description, method_auth_name, method_code, method_name, source_crs_auth_name, source_crs_code, target_crs_auth_name, target_crs_code, accuracy, grid_param_auth_name, grid_param_code, grid_param_name, grid_name, grid2_param_auth_name, grid2_param_code, grid2_param_name, grid2_name, interpolation_crs_auth_name, interpolation_crs_code, operation_version, deprecated, param1_auth_name, param1_code, param1_name, param1_value, param1_uom_auth_name, param1_uom_code, param2_auth_name, param2_code, param2_name, param2_value, param2_uom_auth_name, param2_uom_code FROM grid_transformation WHERE auth_name = ? AND code = ?" code
  let row := t'1
  let t'2 ← Gen.iso19111.factory.AuthorityFactory.grid_parameter (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (10 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (11 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (12 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (13 : Int))) grids
  let mut parameters := #[t'2]
  if ¬ ((Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (17 : Int))) = true) then
    let t'3 ← Gen.iso19111.factory.AuthorityFactory.grid_parameter (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (14 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (15 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (16 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (17 : Int))) grids
    parameters := parameters.push t'3
  let t'4 ← Gen.iso19111.factory.AuthorityFactory.parameter_block (α := α) self row (22 : Int) (2 : Int)
  parameters := parameters ++ t'4
  let mut t'5 : (Option (Gen.iso19111.model.Crs α)) := default
  if (Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (18 : Int))) = true then
    t'5 := none
  else
    let t'6 ← (rec' ()).part1.iso19111_factory_AuthorityFactory_create_shared_crs (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (18 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (19 : Int)))
    t'5 := some t'6
  let interpolation := t'5
  (rec' ()).part1.iso19111_factory_AuthorityFactory_finish_transformation self code "grid_transformation" (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (3 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (4 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (5 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (6 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (7 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (8 : Int))) (Rs.idx row (9 : Int)) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (20 : Int))) (Rs.idx row (21 : Int)) parameters interpolation (if (Rs.startsWith (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (4 : Int))) (Rs.pStr "Point motion")) = true then Gen.iso19111.factory.PointMotion.Yes else Gen.iso19111.factory.PointMotion.No)

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.helmert.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Transformation α)) := do
  let t'1 ← Gen.iso19111.factory.AuthorityFactory.one (α := α) self "SELECT name, description, method_auth_name, method_code, method_name, source_crs_auth_name, source_crs_code, target_crs_auth_name, target_crs_code, accuracy, tx, ty, tz, translation_uom_auth_name, translation_uom_code, rx, ry, rz, rotation_uom_auth_name, rotation_uom_code, scale_difference, scale_difference_uom_auth_name, scale_difference_uom_code, rate_tx, rate_ty, rate_tz, rate_translation_uom_auth_name, rate_translation_uom_code, rate_rx, rate_ry, rate_rz, rate_rotation_uom_auth_name, rate_rotation_uom_code, rate_scale_difference, rate_scale_difference_uom_auth_name, rate_scale_difference_uom_code, epoch, epoch_uom_auth_name, epoch_uom_code, px, py, pz, pivot_uom_auth_name, pivot_uom_code, operation_version, deprecated FROM helmert_transformation WHERE auth_name = ? AND code = ?" code
  let row := t'1
  let t'2 ← Gen.iso19111.factory.AuthorityFactory.create_unit_of_measure (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (13 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (14 : Int)))
  let translation := t'2
  let t'3 ← (Gen.iso19111.factory.helmert_parameter (α := α)) "X-axis translation" "8605" (Rs.idx row (10 : Int)) translation
  let t'4 ← (Gen.iso19111.factory.helmert_parameter (α := α)) "Y-axis translation" "8606" (Rs.idx row (11 : Int)) translation
  let t'5 ← (Gen.iso19111.factory.helmert_parameter (α := α)) "Z-axis translation" "8607" (Rs.idx row (12 : Int)) translation
  let mut parameters := #[t'3, t'4, t'5]
  if ¬ ((Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (15 : Int))) = true) then
    let t'6 ← Gen.iso19111.factory.AuthorityFactory.create_unit_of_measure (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (18 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (19 : Int)))
    let rotation := t'6
    let t'7 ← (Gen.iso19111.factory.helmert_parameter (α := α)) "X-axis rotation" "8608" (Rs.idx row (15 : Int)) rotation
    parameters := parameters.push t'7
    let t'8 ← (Gen.iso19111.factory.helmert_parameter (α := α)) "Y-axis rotation" "8609" (Rs.idx row (16 : Int)) rotation
    parameters := parameters.push t'8
    let t'9 ← (Gen.iso19111.factory.helmert_parameter (α := α)) "Z-axis rotation" "8610" (Rs.idx row (17 : Int)) rotation
    parameters := parameters.push t'9
    let mut t'10 : (Gen.iso19111.model.UnitOfMeasure α) := default
    if (Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (21 : Int))) = true then
      t'10 := ({ name := "", factor := (0.0 : α), kind := Gen.iso19111.model.UnitKind.None, code_space := "", code := "" } : (Gen.iso19111.model.UnitOfMeasure α))
    else
      let t'11 ← Gen.iso19111.factory.AuthorityFactory.create_unit_of_measure (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (21 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (22 : Int)))
      t'10 := t'11
    let scale_unit := t'10
    let t'12 ← (Gen.iso19111.factory.helmert_parameter (α := α)) "Scale difference" "8611" (Rs.idx row (20 : Int)) scale_unit
    parameters := parameters.push t'12
  let mut t'13 : (Option (Gen.iso19111.model.UnitOfMeasure α)) := default
  if (Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (37 : Int))) = true then
    t'13 := none
  else
    let t'14 ← Gen.iso19111.factory.AuthorityFactory.create_unit_of_measure (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (37 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (38 : Int)))
    t'13 := some t'14
  let epoch_unit := t'13
  let has_rates := ((((((!(Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (23 : Int)))) || (!(Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (24 : Int))))) || (!(Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (25 : Int))))) || (!(Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (28 : Int))))) || (!(Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (29 : Int))))) || (!(Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (30 : Int))))) || (!(Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (33 : Int))))
  if has_rates = true then
    let t'15 ← Gen.iso19111.factory.AuthorityFactory.create_unit_of_measure (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (26 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (27 : Int)))
    let rate_translation := t'15
    let t'16 ← Gen.iso19111.factory.AuthorityFactory.create_unit_of_measure (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (31 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (32 : Int)))
    let rate_rotation := t'16
    let t'17 ← Gen.iso19111.factory.AuthorityFactory.create_unit_of_measure (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (34 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (35 : Int)))
    let rate_scale := t'17
    let t'18 ← (Gen.iso19111.factory.helmert_parameter (α := α)) "Rate of change of X-axis translation" "1040" (Rs.idx row (23 : Int)) rate_translation
    parameters := parameters.push t'18
    let t'19 ← (Gen.iso19111.factory.helmert_parameter (α := α)) "Rate of change of Y-axis translation" "1041" (Rs.idx row (24 : Int)) rate_translation
    parameters := parameters.push t'19
    let t'20 ← (Gen.iso19111.factory.helmert_parameter (α := α)) "Rate of change of Z-axis translation" "1042" (Rs.idx row (25 : Int)) rate_translation
    parameters := parameters.push t'20
    let t'21 ← (Gen.iso19111.factory.helmert_parameter (α := α)) "Rate of change of X-axis rotation" "1043" (Rs.idx row (28 : Int)) rate_rotation
    parameters := parameters.push t'21
    let t'22 ← (Gen.iso19111.factory.helmert_parameter (α := α)) "Rate of change of Y-axis rotation" "1044" (Rs.idx row (29 : Int)) rate_rotation
    parameters := parameters.push t'22
    let t'23 ← (Gen.iso19111.factory.helmert_parameter (α := α)) "Rate of change of Z-axis rotation" "1045" (Rs.idx row (30 : Int)) rate_rotation
    parameters := parameters.push t'23
    let t'24 ← (Gen.iso19111.factory.helmert_parameter (α := α)) "Rate of change of Scale difference" "1046" (Rs.idx row (33 : Int)) rate_scale
    parameters := parameters.push t'24
    match epoch_unit with
    | some unit =>
      let t'26 ← (Gen.iso19111.factory.helmert_parameter (α := α)) "Parameter reference epoch" "1047" (Rs.idx row (36 : Int)) unit
      parameters := parameters.push t'26
    | _ =>
      pure ()
  else
    match epoch_unit with
    | some unit =>
      let t'29 ← (Gen.iso19111.factory.helmert_parameter (α := α)) "Transformation reference epoch" "1049" (Rs.idx row (36 : Int)) unit
      parameters := parameters.push t'29
    | _ =>
      if ¬ ((Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (39 : Int))) = true) then
        let t'31 ← Gen.iso19111.factory.AuthorityFactory.create_unit_of_measure (α := α) (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (42 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (43 : Int)))
        let pivot := t'31
        let t'32 ← (Gen.iso19111.factory.helmert_parameter (α := α)) "Ordinate 1 of evaluation point" "8617" (Rs.idx row (39 : Int)) pivot
        parameters := parameters.push t'32
        let t'33 ← (Gen.iso19111.factory.helmert_parameter (α := α)) "Ordinate 2 of evaluation point" "8618" (Rs.idx row (40 : Int)) pivot
        parameters := parameters.push t'33
        let t'34 ← (Gen.iso19111.factory.helmert_parameter (α := α)) "Ordinate 3 of evaluation point" "8667" (Rs.idx row (41 : Int)) pivot
        parameters := parameters.push t'34
  (rec' ()).part1.iso19111_factory_AuthorityFactory_finish_transformation self code "helmert_transformation" (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (3 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (4 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (5 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (6 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (7 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (8 : Int))) (Rs.idx row (9 : Int)) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (44 : Int))) (Rs.idx row (45 : Int)) parameters none Gen.iso19111.factory.PointMotion.No

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.other_transformation.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) (grids : Gen.iso19111.factory.AlternativeGridNames) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateOperation α)) := do
  let sql := "SELECT name, description, method_auth_name, method_code, method_name, source_crs_auth_name, source_crs_code, target_crs_auth_name, target_crs_code, grid_param_auth_name, grid_param_code, grid_param_name, grid_name, interpolation_crs_auth_name, interpolation_crs_code, operation_version, accuracy, deprecated, param1_auth_name, param1_code, param1_name, param1_value, param1_uom_auth_name, param1_uom_code, param2_auth_name, param2_code, param2_name, param2_value, param2_uom_auth_name, param2_uom_code, param3_auth_name, param3_code, param3_name, param3_value, param3_uom_auth_name, param3_uom_code, param4_auth_name, param4_code, param4_name, param4_value, param4_uom_auth_name, param4_uom_code, param5_auth_name, param5_code, param5_name, param5_value, param5_uom_auth_name, param5_uom_code, param6_auth_name, param6_code, param6_name, param6_value, param6_uom_auth_name, param6_uom_code, param7_auth_name, param7_code, param7_name, param7_value, param7_uom_auth_name, param7_uom_code, param8_auth_name, param8_code, param8_name, param8_value, param8_uom_auth_name, param8_uom_code, param9_auth_name, param9_code, param9_name, param9_value, param9_uom_auth_name, param9_uom_code FROM other_transformation WHERE auth_name = ? AND code = ?"
  let t'1 ← Gen.iso19111.factory.AuthorityFactory.one (α := α) self sql code
  let row := t'1
  if ((Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int))) = "PROJ") ∧ ((Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (3 : Int))) = "WKT") then
    return (← (rec' ()).part1.iso19111_factory_AuthorityFactory_proj_method_operation self row)
  let t'2 ← Gen.iso19111.factory.AuthorityFactory.parameter_block (α := α) self row (18 : Int) (9 : Int)
  let mut parameters := t'2
  if ¬ ((Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (12 : Int))) = true) then
    let t'3 ← Gen.iso19111.factory.AuthorityFactory.grid_parameter (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (9 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (10 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (11 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (12 : Int))) grids
    parameters := parameters.push t'3
  let mut t'4 : (Option (Gen.iso19111.model.Crs α)) := default
  if (Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (13 : Int))) = true then
    t'4 := none
  else
    let t'5 ← (rec' ()).part1.iso19111_factory_AuthorityFactory_create_shared_crs (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (13 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (14 : Int)))
    t'4 := some t'5
  let interpolation := t'4
  let t'6 ← (rec' ()).part1.iso19111_factory_AuthorityFactory_finish_transformation self code "other_transformation" (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (3 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (4 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (5 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (6 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (7 : Int))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (8 : Int))) (Rs.idx row (16 : Int)) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (15 : Int))) (Rs.idx row (17 : Int)) parameters interpolation Gen.iso19111.factory.PointMotion.No
  let transformation := t'6
  if (transformation.method.code_space = "EPSG") ∧ ((match transformation.method.code with | "9843" | "9844" | "1068" | "1069" | "1104" => true | _ => false) = true) then
    return Gen.iso19111.model.CoordinateOperation.Conversion ({ source_epoch := none, target_epoch := none, identified := transformation.identified, method := transformation.method, parameters := transformation.parameters, source := transformation.source, target := transformation.target, version := transformation.version, inverted := false, interpolation := none } : (Gen.iso19111.model.Conversion α))
  return Gen.iso19111.model.CoordinateOperation.Transformation transformation

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.proj_method_operation.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.factory.AuthorityFactory α)) (row : (Array (Gen.iso19111.factory.Cell α))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateOperation α)) := do
  let t'1 ← (rec' ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_reference_system (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (5 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (6 : Int)))
  let source := t'1
  let t'2 ← (rec' ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_reference_system (Gen.iso19111.factory.AuthorityFactory.child (α := α) self (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (7 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (8 : Int)))
  let target := t'2
  let mut parser := Gen.iso19111.wkt_import.WktParser.new (α := α)
  let mut t'3 : (Gen.iso19111.model.CoordinateOperation α) := default
  let (t'4, t'5) ← (rec' ()).part2.iso19111_wkt_import_WktParser_create_from_wkt parser (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (4 : Int)))
  parser := t'5
  match t'4 with
  | Gen.iso19111.wkt_import.WktObject.Transformation transformation =>
    t'3 := Gen.iso19111.model.CoordinateOperation.Transformation transformation
  | Gen.iso19111.wkt_import.WktObject.Conversion conversion =>
    t'3 := Gen.iso19111.model.CoordinateOperation.Conversion conversion
  | Gen.iso19111.wkt_import.WktObject.Concatenated concatenated =>
    t'3 := Gen.iso19111.model.CoordinateOperation.Concatenated concatenated
  | _ =>
    throw (Gen.iso19111.model.FactoryError.Invalid "WKT string does not express a coordinate operation")
  let operation := t'3
  return (Gen.iso19111.factory.with_endpoints_of (α := α)) operation source target

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.projected_crs_from_definition.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.ProjectedCRS α)) := do
  let t'1 ← Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.missing (α := α)) "projected CRS" self.authority code) (Gen.iso19111.factory.AuthorityFactory.one (α := α) self "SELECT name, text_definition, deprecated FROM projected_crs WHERE auth_name = ? AND code = ?" code)
  let row := t'1
  if (Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (1 : Int))) = true then
    throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "projected CRS" self.authority code "text_definition is not expanded")
  let mut text := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int))
  if ((Rs.startsWith (Rs.trimStart text) (Rs.pChar '+')) = true) ∧ (¬ ((Rs.contains text (Rs.pStr "+type=")) = true)) then
    text := text ++ " +type=crs"
  let t'2 ← Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => (Gen.iso19111.model.FactoryError.wrap (α := α)) "projected CRS" self.authority code ("text_definition cannot be read: " ++ ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD ""))) (((rec' ()).part1.iso19111_json_create_from_user_input) text self.db)
  let parsed := t'2
  let mut t'3 : ((Gen.iso19111.model.ProjectedCRS α) × (Option (Gen.iso19111.model.BoundCRS α))) := default
  match parsed with
  | Gen.iso19111.model.Crs.Projected crs =>
    t'3 := (crs, none)
  | Gen.iso19111.model.Crs.Bound bound =>
    match bound.source with
    | Gen.iso19111.model.Crs.Projected crs =>
      t'3 := (crs, some bound)
    | _ =>
      throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "projected CRS" self.authority code "text_definition is not a projected CRS")
  | _ =>
    throw ((Gen.iso19111.model.FactoryError.wrap (α := α)) "projected CRS" self.authority code "text_definition is not a projected CRS")
  let (crs, canonical) := t'3
  let { identified := identified, base := base, conversion := conversion, coordinate_system := coordinate_system, implicit_cs := implicit_cs } := crs
  let mut identified := identified
  identified := ({ identified with name := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)) } : (Gen.iso19111.model.Identified α))
  identified := ({ identified with deprecated := Gen.iso19111.factory.Cell.flag (α := α) (Rs.idx row (2 : Int)) } : (Gen.iso19111.model.Identified α))
  let t'9 ← Gen.iso19111.factory.AuthorityFactory.usages (α := α) self "projected_crs" code
  identified := ({ identified with domains := t'9 } : (Gen.iso19111.model.Identified α))
  let already := identified.identifiers.any (fun (identifier : Gen.iso19111.model.Identifier) => (decide ((Gen.iso19111.model.Identifier.code_space' (α := α) identifier) = self.authority)) && (decide ((Gen.iso19111.model.Identifier.code' (α := α) identifier) = code)))
  if ¬ (already = true) then
    identified := ({ identified with identifiers := identified.identifiers.push ((Gen.iso19111.model.Identifier.new (α := α)) self.authority code) } : (Gen.iso19111.model.Identified α))
  match canonical with
  | some bound =>
    identified := ({ identified with canonical_bound := some bound } : (Gen.iso19111.model.Identified α))
  | _ =>
    pure ()
  return ({ identified := identified, base := base, conversion := conversion, coordinate_system := coordinate_system, implicit_cs := implicit_cs } : (Gen.iso19111.model.ProjectedCRS α))

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.projected_from_text.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.ProjectedCRS α)) :=
  (rec' ()).part1.iso19111_factory_AuthorityFactory_projected_crs_from_definition self code

@[nospecialize] def Gen.iso19111.factory.CoordinateOperationFactory.candidates_at_epochs.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  match Gen.iso19111.factory.Epochs.differing (α := α) epochs with
  | some (source_epoch, target_epoch) =>
    let t'2 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_point_motion_from_database self source source_epoch target target_epoch context
    match t'2 with
    | some found =>
      return found
    | _ =>
      pure ()
  | _ =>
    pure ()
  (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates_at self source target epochs context

@[nospecialize] def Gen.iso19111.factory.CoordinateOperationFactory.create_candidates.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates_at self source target (default : (Gen.iso19111.factory.Epochs α)) context

@[nospecialize] def Gen.iso19111.factory.CoordinateOperationFactory.create_candidates_at.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let t'1 ← (Gen.iso19111.projstring.operation_from_proj_extensions (α := α)) source target
  match t'1 with
  | some operation =>
    return #[operation]
  | _ =>
    pure ()
  if ((Gen.iso19111.geodetic_ops.is_spherical_planetocentric (α := α)) source) = true then
    return (← ((rec' ()).part1.iso19111_geodetic_ops_spherical_planetocentric_operations) self source target context)
  if ((Gen.iso19111.geodetic_ops.is_spherical_planetocentric (α := α)) target) = true then
    let t'2 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates self target source context
    return t'2.map (Gen.iso19111.model.CoordinateOperation.inverse (α := α))
  match source with
  | Gen.iso19111.model.Crs.Bound bound =>
    if ((Gen.iso19111.geodetic_ops.is_spherical_planetocentric (α := α)) (Gen.iso19111.model.BoundCRS.source_crs (α := α) bound)) = true then
      return (← ((rec' ()).part0.iso19111_bound_ops_bound_of_spherical_planetocentric) self source bound target context)
  | _ =>
    match target with
    | Gen.iso19111.model.Crs.Bound bound =>
      if ((Gen.iso19111.geodetic_ops.is_spherical_planetocentric (α := α)) (Gen.iso19111.model.BoundCRS.source_crs (α := α) bound)) = true then
        let t'6 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates self target source context
        return t'6.map (Gen.iso19111.model.CoordinateOperation.inverse (α := α))
    | _ =>
      pure ()
  let t'8 ← ((rec' ()).part0.iso19111_bound_ops_bound_candidates) self source target context
  match t'8 with
  | some bound =>
    return bound
  | _ =>
    pure ()
  if context.registry = Gen.iso19111.factory.RegistryUse.Database then
    let t'9 ← ((rec' ()).part0.iso19111_compound_geoid_vertical) source target context
    let geoid := t'9
    if ¬ (geoid.isEmpty = true) then
      let mut operations := geoid
      operations := operations ++ ((Gen.iso19111.compound.vertical_geog_synthesized (α := α)) source target).toArray
      return operations
  let mut found : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  let mut direct_empty := true
  let mut direct_unfiltered_empty := true
  match target with
  | Gen.iso19111.model.Crs.Projected projected =>
    if ((Gen.iso19111.factory.projection_uses_source (α := α)) source projected context.registry) = true then
      found := found.push (Gen.iso19111.model.CoordinateOperation.Conversion (Gen.iso19111.model.Conversion.with_endpoints (α := α) (Gen.iso19111.model.ProjectedCRS.deriving_conversion (α := α) projected) source target))
  | _ =>
    pure ()
  let (source_extent, target_extent) := (Gen.iso19111.factory.crs_extents_of (α := α)) context source target
  let boxes := (source_extent.bind (Gen.iso19111.model.ObjectDomain.bounding_box (α := α)), target_extent.bind (Gen.iso19111.model.ObjectDomain.bounding_box (α := α)))
  let registry := decide (context.registry = Gen.iso19111.factory.RegistryUse.Database)
  let source_identity := if registry = true then (((rec' ()).part1.iso19111_factory_registry_identity) source context) else none
  let target_identity := if registry = true then (((rec' ()).part1.iso19111_factory_registry_identity) target context) else none
  match (registry, source_identity, target_identity) with
  | (true, some source_id, some target_id) =>
    let t'12 ← ((rec' ()).part1.iso19111_factory_direct_registry_operations) context (source_id.1, source_id.2) (target_id.1, target_id.2) boxes
    let direct := t'12
    direct_unfiltered_empty := direct.isEmpty
    let direct'13 := (((rec' ()).part1.iso19111_factory_filter_and_sort) direct context ((Gen.iso19111.factory.sort_extents (α := α)) context source target)).operations
    direct_empty := direct'13.isEmpty
    let perfect := (!direct_empty) && (((rec' ()).part1.iso19111_factory_has_perfect_accuracy_result) direct'13 context source_extent target_extent)
    found := found ++ direct'13
    if perfect = true then
      return found
    let pivots_used := match context.intermediate_use with | Gen.iso19111.factory.IntermediateCrsUse.Never => false | Gen.iso19111.factory.IntermediateCrsUse.Allow => direct_empty | Gen.iso19111.factory.IntermediateCrsUse.Always => true
    if (pivots_used = true) ∧ (¬ (context.intermediates.isEmpty = true)) then
      let t'14 ← ((rec' ()).part1.iso19111_factory_crs_codes_intermediate_operations) source target context Gen.iso19111.factory.PivotScope.Operations
      let codes := t'14
      found := found ++ (((rec' ()).part1.iso19111_factory_filter_only) codes source target context)
  | _ =>
    pure ()
  if (registry = true) ∧ (found.isEmpty = true) then
    let extents := (Gen.iso19111.factory.sort_extents (α := α)) context source target
    let t'15 ← ((rec' ()).part0.iso19111_engineering_engineering_operations) self source target epochs context extents
    found := found ++ t'15
  if (((Gen.iso19111.derived.is_derived (α := α)) source) = true) ∧ (¬ ((((rec' ()).part1.iso19111_factory_has_perfect_accuracy_result) found context source_extent target_extent) = true)) then
    let t'16 ← ((rec' ()).part0.iso19111_derived_derived_candidates) self source target epochs context
    match t'16 with
    | some derived =>
      found := found ++ derived
      return found
    | _ =>
      pure ()
  if found.isEmpty = true then
    let t'17 ← ((rec' ()).part0.iso19111_derived_derived_candidates) self source target epochs context
    match t'17 with
    | some derived =>
      return derived
    | _ =>
      pure ()
  let pivot_barred := ((decide (context.intermediate_use = Gen.iso19111.factory.IntermediateCrsUse.Never)) && (!(Gen.iso19111.model.Crs.identifiers (α := α) source).isEmpty)) && (!(Gen.iso19111.model.Crs.identifiers (α := α) target).isEmpty)
  let mut tried_through_intermediate := false
  if ((((registry = true) ∧ (¬ (pivot_barred = true))) ∧ (context.intermediates.isEmpty = true)) ∧ (((Gen.iso19111.factory.is_geodetic (α := α)) source) = true)) ∧ (((Gen.iso19111.factory.is_geodetic (α := α)) target) = true) then
    let same_datum := (Gen.iso19111.equiv.same_geodetic_datum_with_database (α := α)) source target context.db
    let mut pivot := if (direct_empty = true) ∧ (¬ ((Gen.iso19111.factory.CoordinateOperationContext.has_guard (α := α) context (Gen.iso19111.factory.GUARD_DATUM_PIVOT (α := α) : Int)) = true)) then (((rec' ()).part1.iso19111_factory_datum_pivot_operations) source target epochs context) else #[]
    let crs_codes_needed := ((((decide (context.intermediate_use ≠ Gen.iso19111.factory.IntermediateCrsUse.Never)) && ((decide (context.intermediate_use = Gen.iso19111.factory.IntermediateCrsUse.Always)) || (direct_unfiltered_empty && pivot.isEmpty))) && context.intermediates.isEmpty) && (!(Gen.iso19111.factory.CoordinateOperationContext.has_guard (α := α) context (Gen.iso19111.factory.GUARD_DATUM_INTERMEDIATE (α := α) : Int)))) && (!same_datum)
    if crs_codes_needed = true then
      let t'18 ← ((rec' ()).part1.iso19111_factory_crs_codes_intermediate_operations) source target context Gen.iso19111.factory.PivotScope.Operations
      let codes := t'18
      pivot := pivot ++ (((rec' ()).part1.iso19111_factory_filter_only) codes source target context)
    let t'19 := found
    found := default
    let mut res := t'19
    res := res ++ pivot
    pivot := #[]
    let intermediate_tried := (((!(Gen.iso19111.factory.CoordinateOperationContext.has_guard (α := α) context (Gen.iso19111.factory.GUARD_DATUM_PIVOT (α := α) : Int))) && (!(Gen.iso19111.factory.CoordinateOperationContext.has_guard (α := α) context (Gen.iso19111.factory.GUARD_DATUM_INTERMEDIATE (α := α) : Int)))) && (decide (context.intermediate_use ≠ Gen.iso19111.factory.IntermediateCrsUse.Never))) && (!same_datum)
    let replaced := (!direct_unfiltered_empty) && ((Gen.iso19111.factory.use_only_replaced_operations (α := α)) res)
    if (intermediate_tried = true) ∧ ((direct_unfiltered_empty = true) ∨ (replaced = true)) then
      let too_small := (Gen.iso19111.factory.has_too_small_areas (α := α)) res source target context
      let all_time_dependent := res.all ((rec' ()).part2.iso19111_model_CoordinateOperation_requires_per_coordinate_input_time)
      if ((((res.isEmpty = true) ∨ (replaced = true)) ∨ (too_small = true)) ∨ (((all_time_dependent = true) ∧ (¬ ((Gen.iso19111.model.Crs.is_dynamic (α := α) source) = true))) ∧ (¬ ((Gen.iso19111.model.Crs.is_dynamic (α := α) target) = true)))) ∨ (((Gen.iso19111.factory.only_ensemble_null_operations (α := α)) res) = true) then
        tried_through_intermediate := true
        let t'20 ← ((rec' ()).part1.iso19111_factory_datum_based_intermediate_operations) source target context
        let with_intermediate := t'20
        if (too_small = true) ∧ (¬ (res.isEmpty = true)) then
          let names := (res.map (Gen.iso19111.model.CoordinateOperation.name (α := α))).foldl (fun m x => Rs.setPut (some Rs.cmpS) m x) #[]
          let new_ones := with_intermediate.filter (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => !(names.contains (Gen.iso19111.model.CoordinateOperation.name (α := α) operation)))
          pivot := pivot ++ new_ones
        else
          pivot := pivot ++ with_intermediate
    found := res
    found := found ++ pivot
  if (match (source, target) with | (Gen.iso19111.model.Crs.Compound _, Gen.iso19111.model.Crs.Compound _) => true | _ => false) = true then
    let t'21 ← ((rec' ()).part0.iso19111_compound_compound_point_motion) self source target epochs context
    let point_motion := t'21
    if ¬ (point_motion.isEmpty = true) then
      found := found ++ point_motion
      return found
  if ((((registry = true) ∧ (¬ (tried_through_intermediate = true))) ∧ (((Gen.iso19111.factory.is_geodetic (α := α)) source) = true)) ∧ (((Gen.iso19111.factory.is_geodetic (α := α)) target) = true)) ∧ (((Gen.iso19111.factory.ensemble_step_applies (α := α)) source target context) = true) then
    if (((Gen.iso19111.factory.ensemble_of (α := α)) source).isSome = true) ∧ (¬ ((Gen.iso19111.model.Crs.domains (α := α) target).isEmpty = true)) then
      let t'22 ← ((rec' ()).part1.iso19111_factory_ensemble_to_other_geodetic) source target context
      found := found ++ t'22
    else
      if (((Gen.iso19111.factory.ensemble_of (α := α)) target).isSome = true) ∧ (¬ ((Gen.iso19111.model.Crs.domains (α := α) source).isEmpty = true)) then
        let t'23 ← ((rec' ()).part1.iso19111_factory_ensemble_to_other_geodetic) target source context
        for operation in t'23 do
          found := found.push (Gen.iso19111.model.CoordinateOperation.inverse (α := α) operation)
  if (registry = true) ∧ (found.isEmpty = true) then
    let t'24 ← ((rec' ()).part1.iso19111_factory_promoted_registry_vertical) source target boxes context
    found := found ++ t'24
  if (registry = true) ∧ (found.isEmpty = true) then
    let t'25 ← ((rec' ()).part0.iso19111_compound_vertical_geog_fallback) self source target context
    found := found ++ t'25
  if (registry = true) ∧ (found.isEmpty = true) then
    let t'26 ← ((rec' ()).part0.iso19111_compound_vertical_pivot) self source target context
    found := found ++ t'26
  let vertical_pair := match (source, target) with | (Gen.iso19111.model.Crs.Vertical _, Gen.iso19111.model.Crs.Vertical _) => true | _ => false
  let vertical_geographic := match (source, target) with | (Gen.iso19111.model.Crs.Vertical _, other) | (other, Gen.iso19111.model.Crs.Vertical _) => (if (((Gen.iso19111.factory.geographic_of (α := α)) other).isSome = true) then true else (match (source, target) with | _ => false)) | _ => (match (source, target) with | _ => false)
  if ((((((registry = true) ∧ ((vertical_pair = true) ∨ (vertical_geographic = true))) ∧ (found.isEmpty = true)) ∧ (direct_unfiltered_empty = true)) ∧ (context.intermediate_use ≠ Gen.iso19111.factory.IntermediateCrsUse.Never)) ∧ (context.intermediates.isEmpty = true)) ∧ (¬ ((Gen.iso19111.factory.CoordinateOperationContext.has_guard (α := α) context (Gen.iso19111.factory.GUARD_DATUM_INTERMEDIATE (α := α) : Int)) = true)) then
    let t'27 ← ((rec' ()).part1.iso19111_factory_crs_codes_intermediate_operations) source target context Gen.iso19111.factory.PivotScope.Operations
    let codes := t'27
    found := found ++ (((rec' ()).part1.iso19111_factory_select_candidates) codes source target context)
  if (found.isEmpty = true) ∨ ((vertical_pair = true) ∧ (¬ ((((rec' ()).part1.iso19111_factory_has_perfect_accuracy_result) found context source_extent target_extent) = true))) then
    found := found ++ ((Gen.iso19111.compound.vertical_to_vertical (α := α)) source target context.db).toArray
  if found.isEmpty = true then
    found := found ++ ((Gen.iso19111.compound.geographic_height_change (α := α)) source target).toArray
  let t'28 ← ((rec' ()).part0.iso19111_compound_compound_to_geog3d) self source target epochs context
  found := found ++ t'28
  match (source, target) with
  | (Gen.iso19111.model.Crs.Compound _, Gen.iso19111.model.Crs.Geodetic geodetic) =>
    if ((Gen.iso19111.factory.geographic_of (α := α)) target).isNone = true then
      let t'29 ← ((rec' ()).part0.iso19111_bound_ops_bound_to_geod) self source geodetic target context
      found := found ++ t'29
  | _ =>
    pure ()
  match (source, target) with
  | (Gen.iso19111.model.Crs.Geodetic _, Gen.iso19111.model.Crs.Compound _) =>
    if ((Gen.iso19111.factory.geographic_of (α := α)) source).isNone = true then
      let t'30 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates self target source context
      found := found ++ (t'30.map (Gen.iso19111.model.CoordinateOperation.inverse (α := α)))
  | _ =>
    pure ()
  let t'31 ← ((rec' ()).part0.iso19111_compound_geog_to_compound) self source target epochs context
  found := found ++ t'31
  let t'32 ← ((rec' ()).part0.iso19111_compound_compound_to_compound) self source target epochs context
  found := found ++ t'32
  match (source, target) with
  | (Gen.iso19111.model.Crs.Compound _, Gen.iso19111.model.Crs.Bound _) =>
    let t'33 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates self target source context
    found := found ++ (t'33.map (Gen.iso19111.model.CoordinateOperation.inverse (α := α)))
  | _ =>
    pure ()
  if ((((Gen.iso19111.factory.is_geodetic (α := α)) source) = true) ∧ (((Gen.iso19111.factory.is_geodetic (α := α)) target) = true)) ∧ (¬ ((((rec' ()).part1.iso19111_factory_has_perfect_accuracy_result) found context source_extent target_extent) = true)) then
    let rule := Gen.iso19111.geodetic_ops.BallparkRule.ByDatum ((Gen.iso19111.equiv.same_geodetic_datum_with_database (α := α)) source target context.db)
    if ((registry = true) ∧ (¬ (found.isEmpty = true))) ∧ (¬ ((Gen.iso19111.geodetic_ops.BallparkRule.same_datum (α := α) rule) = true)) then
      found := found ++ (((rec' ()).part1.iso19111_factory_ballpark_operations) source target rule)
      let t'34 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_geographic_geocentric_pivot self source target rule context
      match t'34 with
      | some operations =>
        found := found ++ operations
      | _ =>
        pure ()
    else
      let t'35 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_geographic_geocentric_pivot self source target rule context
      match t'35 with
      | some operations =>
        found := found ++ operations
      | _ =>
        let t'36 ← ((rec' ()).part1.iso19111_geodetic_ops_geodetic_operations) source target rule
        found := found ++ t'36
  match source with
  | Gen.iso19111.model.Crs.Engineering _ =>
    if (Gen.iso19111.model.Crs.is_equivalent_to (α := α) source target) = true then
      let t'38 ← (Gen.iso19111.model.Transformation.create_from_code (α := α)) (Gen.iso19111.buildop.OpProps.name' (α := α) (Gen.iso19111.buildop.OpProps.new (α := α)) ("Identity transformation from " ++ (Gen.iso19111.model.Crs.name (α := α) source) ++ " to " ++ (Gen.iso19111.model.Crs.name (α := α) target))) source target (9656 : Int) (Array.replicate (Int.toNat (2 : Int)) ((Gen.iso19111.model.ParameterValue.length (α := α)) (0.0 : α))) (Gen.iso19111.factory.world_extent (α := α))
      let mut operation := t'38
      operation := ({ operation with accuracy := some (0.0 : α) } : (Gen.iso19111.model.Transformation α))
      found := found.push (Gen.iso19111.model.CoordinateOperation.Transformation operation)
  | _ =>
    pure ()
  return found

@[nospecialize] def Gen.iso19111.factory.CoordinateOperationFactory.create_operation.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.CoordinateOperation α))) := do
  let t'1 ← Gen.iso19111.factory.DatabaseContext.create (α := α)
  let db := t'1
  let mut context := (Gen.iso19111.factory.CoordinateOperationContext.create (α := α)) db ""
  context := ({ context with registry := Gen.iso19111.factory.RegistryUse.None } : (Gen.iso19111.factory.CoordinateOperationContext α))
  let t'2 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_operations self source target context
  return Rs.getO t'2 0

@[nospecialize] def Gen.iso19111.factory.CoordinateOperationFactory.create_operations.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_operations_between_epochs self source target (default : (Gen.iso19111.factory.Epochs α)) context

@[nospecialize] def Gen.iso19111.factory.CoordinateOperationFactory.create_operations_between_epochs.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let source'1 := (Gen.iso19111.factory.canonical_or_self (α := α)) source
  let target'2 := (Gen.iso19111.factory.canonical_or_self (α := α)) target
  if ¬ (((Gen.iso19111.projstring.has_proj_extension (α := α)) source'1 target'2) = true) then
    let t'3 ← (Gen.iso19111.factory.check_same_celestial_body (α := α)) source'1 target'2
  let u_search := (Gen.iso19111.factory.SearchScope.begin (α := α)) (Gen.iso19111.factory.CoordinateOperationContext.database (α := α) context)
  let (source'4, source_extent, _) := ((rec' ()).part1.iso19111_factory_resolve_crs) source'1 context
  let (target'5, target_extent, _) := ((rec' ()).part1.iso19111_factory_resolve_crs) target'2 context
  let u_shared := (Gen.iso19111.shared.enter (α := α)) #[source'4, target'5]
  let mut resolved_context := context
  if resolved_context.inherited_extents.isNone = true then
    resolved_context := ({ resolved_context with inherited_extents := some (source_extent, target_extent) } : (Gen.iso19111.factory.CoordinateOperationContext α))
  let context'6 := resolved_context
  if context'6.crs_extent_use = Gen.iso19111.factory.CrsExtentUse.Intersection then
    match ((Gen.iso19111.factory.crs_extent (α := α)) source'4, (Gen.iso19111.factory.crs_extent (α := α)) target'5) with
    | (some left, some right) =>
      if ¬ (((Gen.iso19111.factory.extent_intersects (α := α)) left right) = true) then
        return #[]
    | _ =>
      pure ()
  let t'7 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_candidates_at_epochs self source'4 epochs target'5 context'6
  let mut found := t'7
  let t'9 := (rec' ()).part1.iso19111_factory_append_vertical_ballpark found source'4 target'5 context'6
  found := t'9
  return ((rec' ()).part1.iso19111_factory_select_candidates) found source'4 target'5 context'6

@[nospecialize] def Gen.iso19111.factory.CoordinateOperationFactory.forced_geodetic_operations.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let source_geocentric := match source with | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric _) => true | _ => false
  let target_geocentric := match target with | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric _) => true | _ => false
  let (source_geographic, target_geographic) := (((Gen.iso19111.factory.geographic_of (α := α)) source).isSome, ((Gen.iso19111.factory.geographic_of (α := α)) target).isSome)
  if (source_geographic = true) ∧ (target_geographic = true) then
    return ((rec' ()).part1.iso19111_factory_forced_ballpark_operations) source target
  if ¬ (((source_geocentric = true) ∧ (target_geographic = true)) ∨ ((source_geographic = true) ∧ (target_geocentric = true))) then
    return ((rec' ()).part1.iso19111_factory_forced_ballpark_operations) source target
  if ((Gen.iso19111.equiv.same_geodetic_datum (α := α)) source target) = true then
    let t'1 ← (Gen.iso19111.geodetic_ops.forced_geographic_geocentric (α := α)) source target
    return #[t'1]
  if ¬ (source_geocentric = true) then
    let t'2 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_forced_geodetic_operations self target source context
    return t'2.map (Gen.iso19111.model.CoordinateOperation.inverse (α := α))
  let t'3 ← (Gen.iso19111.geodetic_ops.geocentric_intermediate (α := α)) source
  let intermediate := t'3
  let t'4 ← (Gen.iso19111.geodetic_ops.geographic_geocentric_conversion (α := α)) source intermediate
  let first := Gen.iso19111.model.CoordinateOperation.Conversion t'4
  let mut found : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  let t'5 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates self intermediate target context
  for second in t'5 do
    match ((rec' ()).part0.iso19111_compound_compute_metadata) #[first, second] context with
    | some operation =>
      found := found.push operation
    | _ =>
      pure ()
  return found

@[nospecialize] def Gen.iso19111.factory.CoordinateOperationFactory.geographic_geocentric_pivot.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (rule : Gen.iso19111.geodetic_ops.BallparkRule) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Array (Gen.iso19111.model.CoordinateOperation α)))) := do
  if (Gen.iso19111.geodetic_ops.BallparkRule.same_datum (α := α) rule) = true then
    return none
  let source_geocentric := match source with | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric _) => true | _ => false
  let target_geocentric := match target with | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric _) => true | _ => false
  let source_geographic := ((Gen.iso19111.factory.geographic_of (α := α)) source).isSome
  let target_geographic := ((Gen.iso19111.factory.geographic_of (α := α)) target).isSome
  if ¬ (((source_geocentric = true) ∧ (target_geographic = true)) ∨ ((source_geographic = true) ∧ (target_geocentric = true))) then
    return none
  if ¬ (source_geocentric = true) then
    let t'1 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_geographic_geocentric_pivot self target source rule context
    let reverse : (Array (Gen.iso19111.model.CoordinateOperation α)) := t'1.getD default
    return some (reverse.map (Gen.iso19111.model.CoordinateOperation.inverse (α := α)))
  let t'2 ← (Gen.iso19111.geodetic_ops.geocentric_intermediate (α := α)) source
  let intermediate := t'2
  let t'3 ← (Gen.iso19111.geodetic_ops.geographic_geocentric_conversion (α := α)) source intermediate
  let first := Gen.iso19111.model.CoordinateOperation.Conversion t'3
  let mut found : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  let t'4 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates self intermediate target context
  for second in t'4 do
    match ((rec' ()).part0.iso19111_compound_compute_metadata) #[first, second] context with
    | some operation =>
      found := found.push operation
    | _ =>
      pure ()
  return some found

@[nospecialize] def Gen.iso19111.factory.CoordinateOperationFactory.point_motion_from_database.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (source_epoch : α) (target : (Gen.iso19111.model.Crs α)) (target_epoch : α) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Array (Gen.iso19111.model.CoordinateOperation α)))) := do
  if Num.eq source_epoch target_epoch then
    return none
  let (some source_geodetic, some target_geodetic) := ((Gen.iso19111.factory.geodetic_of_crs (α := α)) source, (Gen.iso19111.factory.geodetic_of_crs (α := α)) target)
    | return none
  let factory := (Gen.iso19111.factory.AuthorityFactory.create (α := α)) context.db context.authority
  let t'1 ← (rec' ()).part1.iso19111_factory_AuthorityFactory_get_point_motion_operations_for factory source_geodetic Gen.iso19111.factory.AlternativeGridNames.Proj
  let source_list := t'1
  if source_list.isEmpty = true then
    return none
  let t'2 ← (rec' ()).part1.iso19111_factory_AuthorityFactory_get_point_motion_operations_for factory target_geodetic Gen.iso19111.factory.AlternativeGridNames.Proj
  let target_list := t'2
  if (Int.ofNat target_list.size) ≠ (Int.ofNat source_list.size) then
    return none
  let mut res : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  for (from', to) in source_list.zip target_list do
    if ¬ ((Gen.iso19111.model.Transformation.is_equivalent_to_with (α := α) from' to Gen.iso19111.equiv.Equivalence.Equivalent) = true) then
      return none
    let some point_motion_crs := Gen.iso19111.model.Transformation.source_crs (α := α) from'
      | return none
    let point_motion := (Gen.iso19111.factory.point_motion_with_epochs (α := α)) from' source_epoch target_epoch
    let mut ops : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
    if ¬ ((Gen.iso19111.model.Crs.is_equivalent_to_with (α := α) point_motion_crs source Gen.iso19111.equiv.Equivalence.Equivalent) = true) then
      let t'4 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates self source point_motion_crs context
      let first := t'4
      let some first'5 := Rs.getO first 0
        | return none
      ops := ops.push first'5
    ops := ops.push (Gen.iso19111.model.CoordinateOperation.Transformation point_motion)
    if ¬ ((Gen.iso19111.model.Crs.is_equivalent_to_with (α := α) point_motion_crs target Gen.iso19111.equiv.Equivalence.Equivalent) = true) then
      let t'6 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates self point_motion_crs target context
      let last := t'6
      let some last'7 := Rs.getO last 0
        | return none
      ops := ops.push last'7
    match ((rec' ()).part0.iso19111_compound_compute_metadata) ops context with
    | some operation =>
      res := res.push operation
    | _ =>
      pure ()
  let t'8 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_forced_geodetic_operations self source target context
  res := res ++ t'8
  return some res

@[nospecialize] def Gen.iso19111.factory.CoordinateOperationFactory.registry_operations.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  if context.registry ≠ Gen.iso19111.factory.RegistryUse.Database then
    return #[]
  let (some source_id, some target_id) := (((rec' ()).part1.iso19111_factory_registry_identity) source context, ((rec' ()).part1.iso19111_factory_registry_identity) target context)
    | return #[]
  let (source_extent, target_extent) := (Gen.iso19111.factory.crs_extents_of (α := α)) context source target
  let boxes := (source_extent.bind (Gen.iso19111.model.ObjectDomain.bounding_box (α := α)), target_extent.bind (Gen.iso19111.model.ObjectDomain.bounding_box (α := α)))
  ((rec' ()).part1.iso19111_factory_direct_registry_operations) context (source_id.1, source_id.2) (target_id.1, target_id.2) boxes

@[nospecialize] def Gen.iso19111.factory.accuracy_allowed.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (operation : (Gen.iso19111.model.CoordinateOperation α)) (desired : α) : Bool := Id.run do
  if Num.eq desired (0.0 : α) then
    return true
  return decide ((0.0 : α) ≤ (((rec' ()).part0.iso19111_compound_get_accuracy) operation)) && decide ((((rec' ()).part0.iso19111_compound_get_accuracy) operation) ≤ desired)

@[nospecialize] def Gen.iso19111.factory.append_vertical_ballpark.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (found : (Array (Gen.iso19111.model.CoordinateOperation α))) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Array (Gen.iso19111.model.CoordinateOperation α)) := Id.run do
  let mut found := found
  if ((((match source with | Gen.iso19111.model.Crs.Vertical _ => true | _ => false) = true) ∨ (found.isEmpty = true)) ∧ (¬ ((found.any (Gen.iso19111.compound.is_synthesized_ballpark (α := α))) = true))) ∧ (¬ ((((rec' ()).part1.iso19111_factory_ends_with_perfect_registry_result) found source target context) = true)) then
    found := found ++ ((Gen.iso19111.compound.vertical_geog_synthesized (α := α)) source target).toArray
  return found

@[nospecialize] def Gen.iso19111.factory.ballpark_operations.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (rule : Gen.iso19111.geodetic_ops.BallparkRule) : (Array (Gen.iso19111.model.CoordinateOperation α)) := Id.run do
  if (Gen.iso19111.geodetic_ops.BallparkRule.same_datum (α := α) rule) = true then
    return #[]
  return ((rec' ()).part1.iso19111_factory_forced_ballpark_operations) source target

@[nospecialize] def Gen.iso19111.factory.candidate_geodetic_crs.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (db : (Gen.iso19111.factory.DatabaseContext α)) (context_authority : String) (datum : (String × String)) (crs : (Gen.iso19111.model.Crs α)) : (Array (Gen.iso19111.model.Crs α)) :=
  (let authority := (let t'1 := Gen.iso19111.model.Crs.identifiers (α := α) crs; (let part__2 := t'1; if ((part__2.size = 1)) ∧ (let only := Rs.idx part__2 0; ((Gen.iso19111.model.Identifier.code_space' (α := α) only) = datum.1)) then (let only := Rs.idx part__2 0; datum.1) else (match t'1 with | _ => context_authority))); (((rec' ()).part0.iso19111_factory_AuthorityFactory_create_geodetic_crs_from_datum ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db authority) datum.1 datum.2 "").toOption.getD default).map (Gen.iso19111.model.Crs.from_GeodeticCRS (α := α)))

@[nospecialize] def Gen.iso19111.factory.crs_codes_intermediate_operations.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (scope : Gen.iso19111.factory.PivotScope) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let (some source_id, some target_id) := (((rec' ()).part1.iso19111_factory_registry_identity) source context, ((rec' ()).part1.iso19111_factory_registry_identity) target context)
    | return #[]
  if source_id = target_id then
    return #[]
  let db := context.db
  let source_key := (source_id.1, source_id.2)
  let target_key := (target_id.1, target_id.2)
  let operations := match scope with | Gen.iso19111.factory.PivotScope.Operations => true | _ => false
  let listed := context.intermediates.map (fun ((auth, code) : (String × String)) => (auth, code))
  let pivots := match scope with | Gen.iso19111.factory.PivotScope.Operations => listed | Gen.iso19111.factory.PivotScope.Listed list => list
  let mut t'1 : (Array String) := default
  if operations = true then
    let t'2 ← (Gen.iso19111.factory.pivot_authorities (α := α)) context source_id.1 target_id.1
    t'1 := t'2
  else
    t'1 := #[]
  let allowed := t'1
  let both_geographic := ((Gen.iso19111.factory.geographic_of (α := α)) source).isSome && ((Gen.iso19111.factory.geographic_of (α := α)) target).isSome
  let geographic_intermediates := (operations && both_geographic) && context.intermediates.isEmpty
  let skip_intersection := operations && (decide (context.crs_extent_use = Gen.iso19111.factory.CrsExtentUse.Ignore))
  let (extent_source, extent_target) := (Gen.iso19111.factory.crs_extents_of (α := α)) context source target
  let extra := (let t'3 := context.crs_extent_use; match t'3 with | Gen.iso19111.factory.CrsExtentUse.Ignore => #[] | _ => (if (¬ (operations = true)) then #[] else (match t'3 with | _ => (#[extent_source, extent_target].filterMap fun x => x).filterMap (fun (extent : (Gen.iso19111.model.ObjectDomain α)) => Gen.iso19111.model.ObjectDomain.bounding_box (α := α) extent))))
  let date_of := fun (crs : (Gen.iso19111.model.Crs α)) => ((Gen.iso19111.equiv.geodetic_frame (α := α)) crs).bind (fun (frame : (Gen.iso19111.model.GeodeticReferenceFrame α)) => Option.map (fun (x__ : String) => x__) (Gen.iso19111.model.GeodeticReferenceFrame.publication_date (α := α) frame))
  let min_date := match (date_of source, date_of target) with | (some source_date, some target_date) => some (if target_date < source_date then target_date else source_date) | _ => none
  let criterion := (fun (role : String) => (Id.run do
          if ¬ (geographic_intermediates = true) then
            return ("", none)
          match min_date with
          | some date =>
            return ("AND EXISTS(SELECT 1 FROM geodetic_crs x JOIN geodetic_datum y ON y.auth_name = x.datum_auth_name AND y.code = x.datum_code WHERE x.auth_name = v1." ++ role ++ "_crs_auth_name AND x.code = v1." ++ role ++ "_crs_code AND x.type IN ('geographic 2D', 'geographic 3D') AND (y.publication_date IS NULL OR y.publication_date >= ?)) ", some date)
          | none =>
            return ("AND EXISTS(SELECT 1 FROM geodetic_crs x WHERE x.auth_name = v1." ++ role ++ "_crs_auth_name AND x.code = v1." ++ role ++ "_crs_code AND x.type IN ('geographic 2D', 'geographic 3D')) ", none)))
  let discard_superseded := decide (context.superseded = Gen.iso19111.factory.SupersededOperations.Discard)
  let joins := #[("v1.target_crs_auth_name = v2.source_crs_auth_name AND v1.target_crs_code = v2.source_crs_code", "v1.source_crs_auth_name = ? AND v1.source_crs_code = ? AND v2.target_crs_auth_name = ? AND v2.target_crs_code = ?", "target", (false, false)), ("v1.target_crs_auth_name = v2.target_crs_auth_name AND v1.target_crs_code = v2.target_crs_code", "v1.source_crs_auth_name = ? AND v1.source_crs_code = ? AND v2.source_crs_auth_name = ? AND v2.source_crs_code = ?", "target", (false, true)), ("v1.source_crs_auth_name = v2.source_crs_auth_name AND v1.source_crs_code = v2.source_crs_code", "v1.target_crs_auth_name = ? AND v1.target_crs_code = ? AND v2.target_crs_auth_name = ? AND v2.target_crs_code = ?", "source", (true, false)), ("v1.source_crs_auth_name = v2.target_crs_auth_name AND v1.source_crs_code = v2.target_crs_code", "v1.target_crs_auth_name = ? AND v1.target_crs_code = ? AND v2.source_crs_auth_name = ? AND v2.source_crs_code = ?", "source", (true, true))]
  let mut operations'6 : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  for (on, wher, role, (invert_first, invert_second)) in joins do
    let mut sql := "SELECT v1.table_name, v1.auth_name, v1.code, v1.accuracy, v2.table_name, v2.auth_name, v2.code, v2.accuracy, a1.south_lat, a1.west_lon, a1.north_lat, a1.east_lon, a2.south_lat, a2.west_lon, a2.north_lat, a2.east_lon, "
    if discard_superseded = true then
      sql := sql ++ "ss1.replacement_auth_name, ss1.replacement_code, ss2.replacement_auth_name, ss2.replacement_code FROM coordinate_operation_view v1 JOIN coordinate_operation_view v2 "
    else
      sql := sql ++ "NULL, NULL, NULL, NULL FROM coordinate_operation_view v1 JOIN coordinate_operation_view v2 "
    sql := sql ++ ("ON " ++ on ++ " ")
    if discard_superseded = true then
      for (alias, view) in #[("ss1", "v1"), ("ss2", "v2")] do
        sql := sql ++ ("LEFT JOIN supersession " ++ alias ++ " ON " ++ alias ++ ".superseded_table_name = " ++ view ++ ".table_name AND " ++ alias ++ ".superseded_auth_name = " ++ view ++ ".auth_name AND " ++ alias ++ ".superseded_code = " ++ view ++ ".code AND " ++ alias ++ ".superseded_table_name = " ++ alias ++ ".replacement_table_name AND " ++ alias ++ ".same_source_target_crs = 1 ")
    sql := sql ++ "JOIN usage u1 ON u1.object_table_name = v1.table_name AND u1.object_auth_name = v1.auth_name AND u1.object_code = v1.code JOIN extent a1 ON a1.auth_name = u1.extent_auth_name AND a1.code = u1.extent_code JOIN usage u2 ON u2.object_table_name = v2.table_name AND u2.object_auth_name = v2.auth_name AND u2.object_code = v2.code JOIN extent a2 ON a2.auth_name = u2.extent_auth_name AND a2.code = u2.extent_code WHERE "
    sql := sql ++ wher
    sql := sql.push ' '
    let mut params := #[source_id.1, source_id.2, target_id.1, target_id.2]
    sql := sql ++ "AND v1.deprecated = 0 AND v2.deprecated = 0 "
    let (clause, date) := criterion role
    sql := sql ++ clause
    params := params ++ date.toArray
    if ¬ (allowed.isEmpty = true) then
      let marks := Rs.join (Array.replicate (Int.toNat (Int.ofNat allowed.size)) "?") ","
      sql := sql ++ ("AND v1.auth_name IN (" ++ marks ++ ") AND v2.auth_name IN (" ++ marks ++ ") ")
      params := params ++ allowed
      params := params ++ allowed
    if ((Gen.iso19111.factory.authority_restricts (α := α)) context.authority) = true then
      sql := sql ++ "AND v1.auth_name = ? AND v2.auth_name = ? "
      params := params ++ #[context.authority, context.authority]
    if ¬ (pivots.isEmpty = true) then
      let pairs := Array.replicate (Int.toNat (Int.ofNat pivots.size)) ("(v1." ++ role ++ "_crs_auth_name = ? AND v1." ++ role ++ "_crs_code = ?)")
      sql := sql ++ ("AND (" ++ (Rs.join pairs " OR ") ++ ") ")
      for (authority, code) in pivots do
        params := params.push authority
        params := params.push code
    sql := sql ++ "ORDER BY (CASE WHEN v1.accuracy IS NULL THEN 1 ELSE 0 END) + (CASE WHEN v2.accuracy IS NULL THEN 1 ELSE 0 END), v1.accuracy + v2.accuracy"
    let t'7 ← Gen.iso19111.factory.DatabaseContext.query (α := α) db sql params
    let rows := t'7
    let mut kept : (Array (Array (Gen.iso19111.factory.Cell α))) := #[]
    for row in rows do
      let (some first_box, some second_box) := ((Gen.iso19111.factory.row_box (α := α)) (Rs.idx row (8 : Int)) (Rs.idx row (9 : Int)) (Rs.idx row (10 : Int)) (Rs.idx row (11 : Int)), (Gen.iso19111.factory.row_box (α := α)) (Rs.idx row (12 : Int)) (Rs.idx row (13 : Int)) (Rs.idx row (14 : Int)) (Rs.idx row (15 : Int)))
        | continue
      if ¬ ((extra.all (fun (area : (Gen.iso19111.model.BoundingBox α)) => (Gen.iso19111.model.BoundingBox.intersects (α := α) area first_box) && (Gen.iso19111.model.BoundingBox.intersects (α := α) area second_box))) = true) then
        continue
      if (¬ (skip_intersection = true)) ∧ (¬ ((Gen.iso19111.model.BoundingBox.intersects (α := α) first_box second_box) = true)) then
        continue
      kept := kept.push row
    if discard_superseded = true then
      let first_set := (kept.map (fun (row : (Array (Gen.iso19111.factory.Cell α))) => (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int)), Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int))))).foldl (fun m x => Rs.setPut (some (fun (a b : (String × String)) => Ordering.then (Rs.cmpS a.1 b.1) (Rs.cmpS a.2 b.2))) m x) #[]
      let second_set := (kept.map (fun (row : (Array (Gen.iso19111.factory.Cell α))) => (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (5 : Int)), Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (6 : Int))))).foldl (fun m x => Rs.setPut (some (fun (a b : (String × String)) => Ordering.then (Rs.cmpS a.1 b.1) (Rs.cmpS a.2 b.2))) m x) #[]
      kept := kept.filter (fun (row : (Array (Gen.iso19111.factory.Cell α))) => (let replaced_first := (!(Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (16 : Int)))) && (first_set.contains (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (16 : Int)), Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (17 : Int)))); let replaced_second := (!(Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (18 : Int)))) && (second_set.contains (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (18 : Int)), Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (19 : Int)))); (!replaced_first) && (!replaced_second)))
    for row in kept do
      let (some first, some second) := (((rec' ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_operation_typed ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int))) Gen.iso19111.factory.ConcatenatedSteps.Allow (Gen.iso19111.factory.CoordinateOperationContext.alternative_grid_names (α := α) context) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)))).toOption, ((rec' ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_operation_typed ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (5 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (6 : Int))) Gen.iso19111.factory.ConcatenatedSteps.Allow (Gen.iso19111.factory.CoordinateOperationContext.alternative_grid_names (α := α) context) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (4 : Int)))).toOption)
        | continue
      if (((Gen.iso19111.factory.useless_pivot (α := α)) first source_key target_key) = true) ∨ (((Gen.iso19111.factory.useless_pivot (α := α)) second source_key target_key) = true) then
        continue
      let pivot_crs := if role = "target" then (Gen.iso19111.model.CoordinateOperation.target_crs (α := α) first) else (Gen.iso19111.model.CoordinateOperation.source_crs (α := α) first)
      if ((Option.map (fun (pivot : (Gen.iso19111.model.Crs α)) => !((Gen.iso19111.factory.pivot_allowed (α := α)) source target pivot)) pivot_crs).getD false) = true then
        continue
      let first'8 := if invert_first = true then (Gen.iso19111.model.CoordinateOperation.inverse (α := α) first) else first
      let second'9 := if invert_second = true then (Gen.iso19111.model.CoordinateOperation.inverse (α := α) second) else second
      operations'6 := operations'6.push (((rec' ()).part0.iso19111_compound_compute_metadata_unchecked) #[first'8, second'9])
  (Gen.iso19111.factory.without_missing_grids (α := α)) operations'6 context

@[nospecialize] def Gen.iso19111.factory.crs_with_same_datum.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (db : (Gen.iso19111.factory.DatabaseContext α)) (crs : (Gen.iso19111.model.Crs α)) : (Except Gen.iso19111.model.FactoryError (Array (String × String))) := do
  let some (datum_auth, datum_code) := ((rec' ()).part1.iso19111_factory_datum_identity) crs db
    | return #[]
  let t'1 ← Gen.iso19111.factory.DatabaseContext.query (α := α) db "SELECT auth_name, code FROM geodetic_crs WHERE datum_auth_name = ? AND datum_code = ? AND deprecated = 0" #[datum_auth, datum_code]
  let mut list := t'1.map (fun (row : (Array (Gen.iso19111.factory.Cell α))) => (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)), Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int))))
  if list.isEmpty = true then
    let (auth, code) := (Gen.iso19111.factory.identity_of (α := α)) crs
    list := list.push (auth, code)
  return list

@[nospecialize] def Gen.iso19111.factory.datum_based_intermediate_operations.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  if ¬ ((Gen.iso19111.factory.CoordinateOperationContext.has_guard (α := α) context (Gen.iso19111.factory.GUARD_DATUM_INTERMEDIATE (α := α) : Int)) = true) then
    if (((rec' ()).part1.iso19111_factory_registry_identity) source context).isNone = true then
      return (← ((rec' ()).part1.iso19111_factory_intermediate_through_candidates) source target context)
    if (((rec' ()).part1.iso19111_factory_registry_identity) target context).isNone = true then
      let t'1 ← ((rec' ()).part1.iso19111_factory_datum_based_intermediate_operations) target source context
      return t'1.map (Gen.iso19111.model.CoordinateOperation.inverse (α := α))
  let source_ids := ((rec' ()).part1.iso19111_factory_registry_identity) source context
  let target_ids := ((rec' ()).part1.iso19111_factory_registry_identity) target context
  let source_id := (Option.map (fun (id' : (String × String)) => (id'.1, id'.2)) source_ids).getD ((Gen.iso19111.factory.identity_of (α := α)) source)
  let target_id := (Option.map (fun (id' : (String × String)) => (id'.1, id'.2)) target_ids).getD ((Gen.iso19111.factory.identity_of (α := α)) target)
  if ((source_id.1.isEmpty = true) ∨ (target_id.1.isEmpty = true)) ∨ (source_id = target_id) then
    return #[]
  if ((Gen.iso19111.equiv.same_geodetic_datum (α := α)) source target) = true then
    return #[]
  let db := context.db
  let t'2 ← ((rec' ()).part1.iso19111_factory_crs_with_same_datum) db source
  let source_list := t'2
  let t'3 ← ((rec' ()).part1.iso19111_factory_crs_with_same_datum) db target
  let target_list := t'3
  if (source_list.isEmpty = true) ∨ (target_list.isEmpty = true) then
    return #[]
  let nad83_csrs := (Rs.startsWith (Gen.iso19111.model.Crs.name (α := α) source) (Rs.pStr "NAD83(CSRS)")) && (Rs.startsWith (Gen.iso19111.model.Crs.name (α := α) target) (Rs.pStr "NAD83(CSRS)"))
  let t'4 ← (Gen.iso19111.factory.pivot_authorities (α := α)) context source_id.1 target_id.1
  let allowed_authorities := t'4
  let mut sql : String := ""
  let mut params : (Array String) := #[]
  for (is_source, select_on_target) in #[(true, true), (false, true), (true, false), (false, false)] do
    if ¬ (sql.isEmpty = true) then
      sql := sql ++ "UNION ALL "
    let situation := (if is_source = true then "src" else "tgt") ++ "_is_" ++ (if select_on_target = true then "tgt" else "src")
    let (prefix1, prefix2) := if select_on_target = true then ("source", "target") else ("target", "source")
    let list := if is_source = true then source_list else target_list
    sql := sql ++ ("SELECT '" ++ situation ++ "' as situation, v.table_name, v.auth_name, v.code, v.name, gcrs.datum_auth_name, gcrs.datum_code, a.west_lon, a.south_lat, a.east_lon, a.north_lat FROM coordinate_operation_view v JOIN geodetic_crs gcrs ON gcrs.auth_name = " ++ prefix1 ++ "_crs_auth_name AND gcrs.code = " ++ prefix1 ++ "_crs_code LEFT JOIN usage u ON u.object_table_name = v.table_name AND u.object_auth_name = v.auth_name AND u.object_code = v.code LEFT JOIN extent a ON a.auth_name = u.extent_auth_name AND a.code = u.extent_code WHERE v.deprecated = 0 AND (")
    let condition := Rs.join (list.map (fun (_ : (String × String)) => "(" ++ prefix2 ++ "_crs_auth_name = ? AND " ++ prefix2 ++ "_crs_code = ?)")) " OR "
    for (auth, code) in list do
      params := params.push auth
      params := params.push code
    sql := sql ++ condition
    sql := sql ++ ") "
    if ¬ (allowed_authorities.isEmpty = true) then
      let marks := Rs.join (Array.replicate (Int.toNat (Int.ofNat allowed_authorities.size)) "?") ","
      sql := sql ++ ("AND v.auth_name IN (" ++ marks ++ ") ")
      params := params ++ allowed_authorities
    else
      if ((Gen.iso19111.factory.authority_restricts (α := α)) context.authority) = true then
        sql := sql ++ "AND v.auth_name = ? "
        params := params.push context.authority
    if nad83_csrs = true then
      sql := sql ++ "AND gcrs.name NOT IN ('NAD83', 'WGS 84') "
  let mut from_source : (Array (String × (Array (Gen.iso19111.factory.DatumTrfm α)))) := #[]
  let mut from_target : (Array (String × (Array (Gen.iso19111.factory.DatumTrfm α)))) := #[]
  let t'5 ← Gen.iso19111.factory.DatabaseContext.query (α := α) db sql params
  for row in t'5 do
    let some bbox := (Gen.iso19111.factory.row_box (α := α)) (Rs.idx row (8 : Int)) (Rs.idx row (7 : Int)) (Rs.idx row (10 : Int)) (Rs.idx row (9 : Int))
      | continue
    let situation := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int))
    let trfm := ({ situation := situation, table := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int)), auth := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int)), code := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (3 : Int)), bbox := bbox } : (Gen.iso19111.factory.DatumTrfm α))
    let key := (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (5 : Int))) ++ ":" ++ (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (6 : Int)))
    if (situation = "src_is_tgt") ∨ (situation = "src_is_src") then
      let t'7 := key
      if ¬ Rs.mapHas from_source t'7 then
        from_source := Rs.mapPut (some Rs.cmpS) from_source t'7 default
      from_source := Rs.mapPut (some Rs.cmpS) from_source t'7 (((Rs.mapGet from_source t'7).getD default).push trfm)
    else
      let t'9 := key
      if ¬ Rs.mapHas from_target t'9 then
        from_target := Rs.mapPut (some Rs.cmpS) from_target t'9 default
      from_target := Rs.mapPut (some Rs.cmpS) from_target t'9 (((Rs.mapGet from_target t'9).getD default).push trfm)
  let (extent_source, extent_target) := (Gen.iso19111.factory.crs_extents_of (α := α)) context source target
  let extra := match context.crs_extent_use with | Gen.iso19111.factory.CrsExtentUse.Ignore => #[] | _ => (#[extent_source, extent_target].filterMap fun x => x).filterMap (fun (extent : (Gen.iso19111.model.ObjectDomain α)) => Gen.iso19111.model.ObjectDomain.bounding_box (α := α) extent)
  let skip_intermediate_intersection := decide (context.crs_extent_use = Gen.iso19111.factory.CrsExtentUse.Ignore)
  let mut candidates := #[]
  for (key, sources) in from_source do
    let some targets := Rs.mapGet from_target key
      | continue
    for first in sources do
      if ¬ ((extra.all (fun (area : (Gen.iso19111.model.BoundingBox α)) => Gen.iso19111.model.BoundingBox.intersects (α := α) area first.bbox)) = true) then
        continue
      for second in targets do
        if ¬ ((extra.all (fun (area : (Gen.iso19111.model.BoundingBox α)) => Gen.iso19111.model.BoundingBox.intersects (α := α) area second.bbox)) = true) then
          continue
        if (¬ (skip_intermediate_intersection = true)) ∧ (¬ ((Gen.iso19111.model.BoundingBox.intersects (α := α) first.bbox second.bbox) = true)) then
          continue
        candidates := candidates.push (first, second)
  let operation_of := (fun (trfm : (Gen.iso19111.factory.DatumTrfm α)) => (do
          let t'10 ← ((rec' ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_operation_typed ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db trfm.auth) trfm.code Gen.iso19111.factory.ConcatenatedSteps.Allow (Gen.iso19111.factory.CoordinateOperationContext.alternative_grid_names (α := α) context) trfm.table).toOption
          let operation := t'10
          let irrelevant := (Gen.iso19111.factory.useless_pivot (α := α)) operation source_id target_id
          if (!irrelevant) then some operation else none))
  let mut instantiable : (Array ((Gen.iso19111.factory.DatumTrfm α) × (Gen.iso19111.factory.DatumTrfm α) × (Gen.iso19111.model.CoordinateOperation α) × (Gen.iso19111.model.CoordinateOperation α))) := #[]
  for (first, second) in candidates do
    let (some op1, some op2) := (operation_of first, operation_of second)
      | continue
    instantiable := instantiable.push (first, second, op1, op2)
  let mut t'11 : (Array (String × String × String)) := default
  if context.superseded = Gen.iso19111.factory.SupersededOperations.Discard then
    let t'12 ← (Gen.iso19111.factory.superseded_by_listed (α := α)) db (instantiable.flatMap (fun ((first, second, _, _) : ((Gen.iso19111.factory.DatumTrfm α) × (Gen.iso19111.factory.DatumTrfm α) × (Gen.iso19111.model.CoordinateOperation α) × (Gen.iso19111.model.CoordinateOperation α))) => #[first, second]))
    t'11 := t'12
  else
    t'11 := #[]
  let superseded := t'11
  let mut pair_operations : (Array ((Gen.iso19111.model.CoordinateOperation α) × (Gen.iso19111.model.CoordinateOperation α))) := #[]
  for (first, second, op1, op2) in instantiable do
    let mut op1 := op1
    let mut op2 := op2
    if ((superseded.contains (Gen.iso19111.factory.DatumTrfm.key (α := α) first)) = true) ∨ ((superseded.contains (Gen.iso19111.factory.DatumTrfm.key (α := α) second)) = true) then
      continue
    if first.situation = "src_is_tgt" then
      op1 := Gen.iso19111.model.CoordinateOperation.inverse (α := α) op1
    if second.situation = "tgt_is_src" then
      op2 := Gen.iso19111.model.CoordinateOperation.inverse (α := α) op2
    pair_operations := pair_operations.push (op1, op2)
  let publication_of := fun (crs : (Gen.iso19111.model.Crs α)) => ((Gen.iso19111.equiv.geodetic_frame (α := α)) crs).bind (fun (frame : (Gen.iso19111.model.GeodeticReferenceFrame α)) => Option.map (fun (x__ : String) => x__) (Gen.iso19111.model.GeodeticReferenceFrame.publication_date (α := α) frame))
  let source_pub := publication_of source
  let target_pub := publication_of target
  let most_ancient : String := (let t'13 := (target_pub, source_pub); match t'13 with | (some target_date, some source_date) => (if (target_date < source_date) then target_pub else (match t'13 with | (some _, none) => target_pub | _ => source_pub)) | _ => (match t'13 with | (some _, none) => target_pub | _ => source_pub)).getD default
  let CUT_OFF_DATE : String := "1900-01-01"
  let is_older := fun (crs : (Gen.iso19111.model.Crs α)) => (decide (most_ancient > CUT_OFF_DATE)) && ((Option.map (fun (date : String) => decide (date < CUT_OFF_DATE)) (publication_of crs)).getD false)
  let mut result : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  for (op1, op2) in pair_operations do
    let (some op1_source, some op1_target, some op2_source, some op2_target) := (Gen.iso19111.model.CoordinateOperation.source_crs (α := α) op1, Gen.iso19111.model.CoordinateOperation.target_crs (α := α) op1, Gen.iso19111.model.CoordinateOperation.source_crs (α := α) op2, Gen.iso19111.model.CoordinateOperation.target_crs (α := α) op2)
      | continue
    if (#[op1_source, op1_target, op2_source, op2_target].any is_older) = true then
      continue
    let factory := Gen.iso19111.factory.CoordinateOperationFactory.create (α := α)
    let mut steps : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
    if ¬ ((Gen.iso19111.model.Crs.is_equivalent_to (α := α) source op1_source) = true) then
      let t'14 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_operation factory source op1_source
      let some step := t'14
        | continue
      steps := steps.push step
    steps := steps.push op1
    if ¬ ((Gen.iso19111.model.Crs.is_equivalent_to (α := α) op1_target op2_source) = true) then
      let t'15 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_operation factory op1_target op2_source
      let some step := t'15
        | continue
      steps := steps.push step
    steps := steps.push op2
    if ¬ ((Gen.iso19111.model.Crs.is_equivalent_to (α := α) op2_target target) = true) then
      let t'16 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_operation factory op2_target target
      let some step := t'16
        | continue
      steps := steps.push step
    result := result.push (((rec' ()).part0.iso19111_compound_compute_metadata_unchecked) steps)
  (Gen.iso19111.factory.without_missing_grids (α := α)) result context

@[nospecialize] def Gen.iso19111.factory.datum_identity.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (crs : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Option (String × String)) := do
  let ensemble := match crs with | Gen.iso19111.model.Crs.Geographic geographic => Gen.iso19111.model.GeographicCRS.datum_ensemble (α := α) geographic | Gen.iso19111.model.Crs.Geodetic geodetic => Gen.iso19111.model.GeodeticCRS.datum_ensemble (α := α) geodetic | _ => none
  match ensemble.bind (fun (ensemble'1 : (Gen.iso19111.model.DatumEnsemble α)) => Rs.getO ensemble'1.identified.identifiers 0) with
  | some identifier =>
    return (← some (Gen.iso19111.model.Identifier.code_space' (α := α) identifier, Gen.iso19111.model.Identifier.code' (α := α) identifier))
  | _ =>
    pure ()
  let t'2 ← (Gen.iso19111.equiv.geodetic_frame (α := α)) crs
  let frame := t'2
  match Rs.getO (Gen.iso19111.model.GeodeticReferenceFrame.identifiers (α := α) frame) 0 with
  | some identifier =>
    return (← some (Gen.iso19111.model.Identifier.code_space' (α := α) identifier, Gen.iso19111.model.Identifier.code' (α := α) identifier))
  | _ =>
    pure ()
  let name := Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) frame
  if ((name ≠ "unknown") ∧ (name ≠ "unnamed")) ∧ (¬ (name.isEmpty = true)) then
    match (rec' ()).part1.iso19111_factory_AuthorityFactory_create_objects_from_name ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db "") name #[Gen.iso19111.factory.ObjectType.GeodeticReferenceFrame] Gen.iso19111.factory.NameMatch.Exact (2 : Int) with
    | .ok matches' =>
      let t'5 := matches'
      let part__6 := t'5
      if ((part__6.size = 1) ∧ ((match Rs.idx part__6 0 with | Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Geodetic found) => true | _ => false) = true)) then
        let (found) := (match Rs.idx part__6 0 with | Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Geodetic found) => (found) | _ => default : (Gen.iso19111.model.GeodeticReferenceFrame α))
        if ((Gen.iso19111.equiv.frames_equivalent_with_database (α := α)) frame found db) = true then
          match Rs.getO (Gen.iso19111.model.GeodeticReferenceFrame.identifiers (α := α) found) 0 with
          | some identifier =>
            return (← some (Gen.iso19111.model.Identifier.code_space' (α := α) identifier, Gen.iso19111.model.Identifier.code' (α := α) identifier))
          | _ =>
            pure ()
      else
        match t'5 with
        | _ =>
          pure ()
    | _ =>
      pure ()
  let t'10 ← match crs with | Gen.iso19111.model.Crs.Geographic geographic => Gen.iso19111.model.GeographicCRS.datum_ensemble (α := α) geographic | Gen.iso19111.model.Crs.Geodetic geodetic => Gen.iso19111.model.GeodeticCRS.datum_ensemble (α := α) geodetic | _ => none
  let ensemble'11 := t'10
  let t'12 ← Rs.getO (Gen.iso19111.model.DatumEnsemble.identifiers (α := α) ensemble'11) 0
  let identifier := t'12
  some (Gen.iso19111.model.Identifier.code_space' (α := α) identifier, Gen.iso19111.model.Identifier.code' (α := α) identifier)

@[nospecialize] def Gen.iso19111.factory.datum_pivot_operations.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Array (Gen.iso19111.model.CoordinateOperation α)) := Id.run do
  let (some source_datum, some target_datum) := (((rec' ()).part1.iso19111_factory_datum_identity) source context.db, ((rec' ()).part1.iso19111_factory_datum_identity) target context.db)
    | return #[]
  if ((Gen.iso19111.equiv.same_geodetic_datum_with_database (α := α)) source target context.db) = true then
    return #[]
  let both_3d := (decide (((Gen.iso19111.factory.axis_count (α := α)) source) = (3 : Int))) && (decide (((Gen.iso19111.factory.axis_count (α := α)) target) = (3 : Int)))
  let candidates_source := ((rec' ()).part1.iso19111_factory_candidate_geodetic_crs) context.db context.authority source_datum source
  let candidates_target := ((rec' ()).part1.iso19111_factory_candidate_geodetic_crs) context.db context.authority target_datum target
  let factory := Gen.iso19111.factory.CoordinateOperationFactory.create (α := α)
  let single_pass := ((Gen.iso19111.factory.is_ignf (α := α)) source) && ((Gen.iso19111.factory.is_ignf (α := α)) target)
  let mut pairs := if single_pass = true then #[] else (candidates_source.flatMap (fun (left : (Gen.iso19111.model.Crs α)) => candidates_target.map (fun (right : (Gen.iso19111.model.Crs α)) => (left, right))))
  pairs := Rs.sortBy (fun x y => Rs.cmpI ((fun ((left, right) : ((Gen.iso19111.model.Crs α) × (Gen.iso19111.model.Crs α))) => if (!((decide ((Gen.iso19111.model.Crs.name (α := α) left) = (Gen.iso19111.model.Crs.name (α := α) source))) && (decide ((Gen.iso19111.model.Crs.name (α := α) right) = (Gen.iso19111.model.Crs.name (α := α) target))))) then (1 : Int) else 0) x) ((fun ((left, right) : ((Gen.iso19111.model.Crs α) × (Gen.iso19111.model.Crs α))) => if (!((decide ((Gen.iso19111.model.Crs.name (α := α) left) = (Gen.iso19111.model.Crs.name (α := α) source))) && (decide ((Gen.iso19111.model.Crs.name (α := α) right) = (Gen.iso19111.model.Crs.name (α := α) target))))) then (1 : Int) else 0) y)) pairs
  let mut res : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  for (left, right) in pairs do
    let (left_leg, right_leg) := if both_3d = true then (((rec' ()).part1.iso19111_factory_promote_crs_to_3d) left context.db, ((rec' ()).part1.iso19111_factory_promote_crs_to_3d) right context.db) else (left, right)
    let (some first, some third) := ((Gen.iso19111.factory.pivot_leg (α := α)) source left_leg, (Gen.iso19111.factory.pivot_leg (α := α)) right_leg target)
      | continue
    let boxes := (((Gen.iso19111.factory.crs_extent (α := α)) left).bind (Gen.iso19111.model.ObjectDomain.bounding_box (α := α)), ((Gen.iso19111.factory.crs_extent (α := α)) right).bind (Gen.iso19111.model.ObjectDomain.bounding_box (α := α)))
    let .ok (changes_src, changes_dst) := ((rec' ()).part1.iso19111_factory_pivot_epoch_changes) factory left right epochs context
      | continue
    let second : (Array (Gen.iso19111.model.CoordinateOperation α)) := (Except.map (fun (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) => (((rec' ()).part1.iso19111_factory_filter_and_sort) operations context ((Gen.iso19111.factory.sort_extents (α := α)) context source target)).operations) (((rec' ()).part1.iso19111_factory_direct_registry_operations) context ((Gen.iso19111.factory.identity_of (α := α)) left) ((Gen.iso19111.factory.identity_of (α := α)) right) boxes)).toOption.getD default
    let second'1 := second.filter (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => match operation with | Gen.iso19111.model.CoordinateOperation.Transformation _ | Gen.iso19111.model.CoordinateOperation.Concatenated _ => true | _ => false)
    let is_null_leg := first.isNone || third.isNone
    let linked := ((rec' ()).part1.iso19111_factory_pivot_chains) second'1 first third (changes_src, changes_dst) (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => (let operation'2 := if is_null_leg = true then ((Gen.iso19111.factory.derived_from_identifier (α := α)) operation) else operation; if both_3d = true then (((rec' ()).part1.iso19111_factory_promote_pivot_operation_to_3d) operation'2 context.db) else operation'2)) source target context
    res := res ++ linked
    if (¬ (res.isEmpty = true)) ∧ (¬ (((Gen.iso19111.factory.only_results_with_proj_step (α := α)) res) = true)) then
      return res
  if (Gen.iso19111.factory.CoordinateOperationContext.has_guard (α := α) context (Gen.iso19111.factory.GUARD_DATUM_PIVOT (α := α) : Int)) = true then
    return res
  let kind : ((Gen.iso19111.model.Crs α) → Int) := fun (crs : (Gen.iso19111.model.Crs α)) => (let t'3 := (Gen.iso19111.factory.geographic_of (α := α)) crs; match t'3 with | some geographic => (if ((Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)).size) = (3 : Int)) then (1 : Int) else (match t'3 with | some _ => (0 : Int) | none => (2 : Int) | _ => default)) | _ => (match t'3 with | some _ => (0 : Int) | none => (2 : Int) | _ => default))
  let mut inner := context
  inner := ({ inner with guards := Rs.bitOr inner.guards (Gen.iso19111.factory.GUARD_DATUM_PIVOT (α := α) : Int) } : (Gen.iso19111.factory.CoordinateOperationContext α))
  let linked_pair := (fun (left : (Gen.iso19111.model.Crs α)) (right : (Gen.iso19111.model.Crs α)) => (Id.run do
          let (left_leg, right_leg) := if both_3d = true then (((rec' ()).part1.iso19111_factory_promote_crs_to_3d) left context.db, ((rec' ()).part1.iso19111_factory_promote_crs_to_3d) right context.db) else (left, right)
          let (some first, some third) := ((Gen.iso19111.factory.pivot_leg (α := α)) source left_leg, (Gen.iso19111.factory.pivot_leg (α := α)) right_leg target)
            | return #[]
          let .ok (changes_src, changes_dst) := ((rec' ()).part1.iso19111_factory_pivot_epoch_changes) factory left right epochs inner
            | return #[]
          let .ok second := (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory left right inner
            | return #[]
          let second'4 := second.filter (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => !(Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) operation))
          return ((rec' ()).part1.iso19111_factory_pivot_chains) second'4 first third (changes_src, changes_dst) (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => if both_3d = true then (((rec' ()).part1.iso19111_factory_promote_pivot_operation_to_3d) operation context.db) else operation) source target context))
  let iterations := if single_pass = true then (Rs.rangeI (0 : Int) ((0 : Int) + 1)) else (Rs.rangeI (1 : Int) ((2 : Int) + 1))
  for iteration in iterations do
    for left in candidates_source do
      if (Gen.iso19111.model.Crs.name (α := α) left) ≠ (Gen.iso19111.model.Crs.name (α := α) source) then
        continue
      for right in candidates_target do
        if (Gen.iso19111.model.Crs.name (α := α) right) ≠ (Gen.iso19111.model.Crs.name (α := α) target) then
          continue
        if (iteration ≠ (0 : Int)) ∧ ((decide (iteration = (1 : Int))) ≠ (decide ((kind left) = (kind right)))) then
          continue
        res := res ++ (linked_pair left right)
        if (¬ (res.isEmpty = true)) ∧ (¬ (((Gen.iso19111.factory.only_results_with_proj_step (α := α)) res) = true)) then
          return res
    for left in candidates_source do
      let same_source_name := decide ((Gen.iso19111.model.Crs.name (α := α) left) = (Gen.iso19111.model.Crs.name (α := α) source))
      for right in candidates_target do
        if (same_source_name = true) ∧ ((Gen.iso19111.model.Crs.name (α := α) right) = (Gen.iso19111.model.Crs.name (α := α) target)) then
          continue
        res := res ++ (linked_pair left right)
        if (¬ (res.isEmpty = true)) ∧ (¬ (((Gen.iso19111.factory.only_results_with_proj_step (α := α)) res) = true)) then
          return res
  return res

@[nospecialize] def Gen.iso19111.factory.direct_registry_operations.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (source : (String × String)) (target : (String × String)) (crs_boxes : ((Option (Gen.iso19111.model.BoundingBox α)) × (Option (Gen.iso19111.model.BoundingBox α)))) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let mut found : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  let t'1 ← (Gen.iso19111.factory.candidate_authorities (α := α)) context.db context.authority source.1 target.1
  for authority in t'1 do
    let search := match context.superseded with | Gen.iso19111.factory.SupersededOperations.Discard => Gen.iso19111.factory.RegistrySearch.Both | Gen.iso19111.factory.SupersededOperations.Keep => Gen.iso19111.factory.RegistrySearch.BothKeepingSuperseded
    let t'2 ← ((rec' ()).part1.iso19111_factory_operations_between) context.db authority source target crs_boxes search (Gen.iso19111.factory.CoordinateOperationContext.alternative_grid_names (α := α) context)
    let mut operations := t'2
    if (Gen.iso19111.factory.CoordinateOperationContext.discards_missing_grids (α := α) context) = true then
      let t'3 ← (Gen.iso19111.factory.retain_available_grids (α := α)) context operations
      operations := t'3
    found := found ++ operations
    if (authority ≠ "PROJ") ∧ (¬ (found.isEmpty = true)) then
      break
  return found

@[nospecialize] def Gen.iso19111.factory.ends_with_perfect_registry_result.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : Bool :=
  (let (source_extent, target_extent) := (Gen.iso19111.factory.crs_extents_of (α := α)) context source target; ((rec' ()).part1.iso19111_factory_has_perfect_accuracy_result) operations context source_extent target_extent)

@[nospecialize] def Gen.iso19111.factory.ensemble_to_other_geodetic.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let some source_ensemble := (Gen.iso19111.factory.ensemble_of (α := α)) source
    | return #[]
  let some target_extent := (Rs.getO (Gen.iso19111.model.Crs.domains (α := α) target) 0).bind (Gen.iso19111.model.ObjectDomain.bounding_box (α := α))
    | return #[]
  let mut guarded := context
  guarded := ({ guarded with guards := Rs.bitOr guarded.guards (Rs.bitOr (Rs.bitOr (Gen.iso19111.factory.GUARD_GEOG_ALTERNATIVE (α := α) : Int) (Gen.iso19111.factory.GUARD_DATUM_INTERMEDIATE (α := α) : Int)) (Gen.iso19111.factory.GUARD_DATUM_PIVOT (α := α) : Int)) } : (Gen.iso19111.factory.CoordinateOperationContext α))
  let context'1 := guarded
  let authority := (Gen.iso19111.factory.AuthorityFactory.create (α := α)) context'1.db context'1.authority
  let factory := Gen.iso19111.factory.CoordinateOperationFactory.create (α := α)
  let is_3d := (decide (((Gen.iso19111.factory.axis_count (α := α)) source) = (3 : Int))) && (decide (((Gen.iso19111.factory.axis_count (α := α)) target) = (3 : Int)))
  let source_frame := (Gen.iso19111.equiv.geodetic_frame (α := α)) source
  let target_frame := (Gen.iso19111.equiv.geodetic_frame (α := α)) target
  let mut new_ops : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  for iteration in Rs.rangeI (0 : Int) (if is_3d = true then (2 : Int) else (1 : Int)) do
    let intermediate := if ¬ (is_3d = true) then Gen.iso19111.factory.GeodeticNature.Geographic2D else (if iteration = (0 : Int) then Gen.iso19111.factory.GeodeticNature.Geographic3D else Gen.iso19111.factory.GeodeticNature.Geocentric)
    for member in Gen.iso19111.model.DatumEnsemble.members' (α := α) source_ensemble do
      let Gen.iso19111.model.Datum.Geodetic member_frame := member
        | continue
      let some member_extent := (Rs.getO (Gen.iso19111.model.GeodeticReferenceFrame.domains (α := α) member_frame) 0).bind (Gen.iso19111.model.ObjectDomain.bounding_box (α := α))
        | continue
      if ¬ ((Gen.iso19111.model.BoundingBox.intersects (α := α) member_extent target_extent) = true) then
        continue
      match context'1.area_of_interest.bind (Gen.iso19111.model.ObjectDomain.bounding_box (α := α)) with
      | some area =>
        if ¬ ((Gen.iso19111.model.BoundingBox.intersects (α := α) member_extent area) = true) then
          continue
      | _ =>
        pure ()
      let some (member_auth, member_code) := (Gen.iso19111.factory.frame_identity (α := α)) member_frame
        | continue
      let t'3 ← (rec' ()).part0.iso19111_factory_AuthorityFactory_create_geodetic_crs_from_datum authority member_auth member_code (Gen.iso19111.factory.GeodeticNature.sql_type (α := α) intermediate)
      let member_crs := t'3
      for member_geog in member_crs.map (Gen.iso19111.model.Crs.from_GeodeticCRS (α := α)) do
        let mut ops : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
        let mut ops_last_conversion : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
        if (((Gen.iso19111.factory.geodetic_nature (α := α)) member_geog) = Gen.iso19111.factory.GeodeticNature.Geocentric) ∧ (((Gen.iso19111.factory.geodetic_nature (α := α)) target) = Gen.iso19111.factory.GeodeticNature.Geographic3D) then
          match target_frame.bind (Gen.iso19111.factory.frame_identity (α := α)) with
          | some (target_auth, target_code) =>
            let t'4 ← (rec' ()).part0.iso19111_factory_AuthorityFactory_create_geodetic_crs_from_datum authority target_auth target_code (Gen.iso19111.factory.GeodeticNature.sql_type (α := α) Gen.iso19111.factory.GeodeticNature.Geocentric)
            let geocentric := t'4
            match Rs.getO geocentric 0 with
            | some first =>
              let first'6 := Gen.iso19111.model.Crs.from_GeodeticCRS (α := α) first
              let t'7 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_operations factory member_geog first'6 context'1
              ops := t'7
              let t'8 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_operations factory first'6 target context'1
              ops_last_conversion := t'8
            | _ =>
              pure ()
          | _ =>
            pure ()
        if ops.isEmpty = true then
          ops_last_conversion := #[]
          let t'10 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_operations factory member_geog target context'1
          ops := t'10
        if (((Gen.iso19111.factory.geodetic_nature (α := α)) member_geog) = ((Gen.iso19111.factory.geodetic_nature (α := α)) source)) ∧ (((Gen.iso19111.factory.same_coordinate_system (α := α)) member_geog source) = true) then
          for op in ops.filter (fun (op : (Gen.iso19111.model.CoordinateOperation α)) => !(Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) op)) do
            let mut new_op := op
            if ((Option.map (fun (interpolation : (Gen.iso19111.model.Crs α)) => Gen.iso19111.model.Crs.is_equivalent_to_with (α := α) interpolation member_geog Gen.iso19111.equiv.Equivalence.Equivalent) ((Gen.iso19111.factory.interpolation_of (α := α)) new_op)).getD false) = true then
              let t'12 := Gen.iso19111.factory.set_interpolation_of (α := α) new_op source
              new_op := t'12
            match Rs.getO ops_last_conversion 0 with
            | some last =>
              let some joined := ((rec' ()).part0.iso19111_compound_compute_metadata) #[new_op, last] context'1
                | continue
              new_op := joined
            | _ =>
              pure ()
            new_ops := new_ops.push ((Gen.iso19111.factory.with_endpoints_of (α := α)) new_op source target)
        else
          let mut ops_first_conversion : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
          let mut ops_first : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
          if (((Gen.iso19111.factory.geodetic_nature (α := α)) member_geog) = Gen.iso19111.factory.GeodeticNature.Geocentric) ∧ (((Gen.iso19111.factory.geodetic_nature (α := α)) source) = Gen.iso19111.factory.GeodeticNature.Geographic3D) then
            match source_frame.bind (Gen.iso19111.factory.frame_identity (α := α)) with
            | some (source_auth, source_code) =>
              let t'15 ← (rec' ()).part0.iso19111_factory_AuthorityFactory_create_geodetic_crs_from_datum authority source_auth source_code (Gen.iso19111.factory.GeodeticNature.sql_type (α := α) Gen.iso19111.factory.GeodeticNature.Geocentric)
              let geocentric := t'15
              match Rs.getO geocentric 0 with
              | some first =>
                let first'17 := Gen.iso19111.model.Crs.from_GeodeticCRS (α := α) first
                let t'18 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_operations factory source first'17 context'1
                ops_first_conversion := t'18
                let mut without_pivot := context'1
                without_pivot := ({ without_pivot with guards := Rs.bitAnd without_pivot.guards (2 ^ 8 - 1 - (Gen.iso19111.factory.GUARD_DATUM_PIVOT (α := α) : Int)) } : (Gen.iso19111.factory.CoordinateOperationContext α))
                let t'19 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_operations factory first'17 member_geog without_pivot
                ops_first := t'19
              | _ =>
                pure ()
            | _ =>
              pure ()
          if ops_first.isEmpty = true then
            ops_first_conversion := #[]
            let t'21 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_operations factory source member_geog context'1
            ops_first := t'21
          match (Rs.getO ops_first 0).filter (fun (op : (Gen.iso19111.model.CoordinateOperation α)) => !(Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) op)) with
          | some op_first =>
            for op in ops.filter (fun (op : (Gen.iso19111.model.CoordinateOperation α)) => !(Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) op)) do
              let mut steps : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
              steps := steps ++ (Rs.getO ops_first_conversion 0).toArray
              steps := steps.push op_first
              steps := steps.push op
              steps := steps ++ (Rs.getO ops_last_conversion 0).toArray
              match ((rec' ()).part0.iso19111_compound_compute_metadata) steps context'1 with
              | some joined =>
                new_ops := new_ops.push joined
              | _ =>
                pure ()
          | _ =>
            pure ()
  return new_ops

@[nospecialize] def Gen.iso19111.factory.filter_and_sort.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (extents : (Gen.iso19111.factory.SortExtents α)) : (Gen.iso19111.factory.Filtered α) := Id.run do
  let (kept, contains_area_without_grid) := ((rec' ()).part1.iso19111_factory_filtered_indices) operations context extents
  let mut uses := Array.replicate (Int.toNat (Int.ofNat operations.size)) (0 : Int)
  for index in kept do
    uses := Rs.setIdx uses index ((Rs.idx uses index) + (1 : Int))
  let mut slots := operations.map some
  let mut result : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  for index in kept do
    uses := Rs.setIdx uses index ((Rs.idx uses index) - (1 : Int))
    let mut t'1 : (Option (Gen.iso19111.model.CoordinateOperation α)) := default
    if (Rs.idx uses index) = (0 : Int) then
      let t'2 := Rs.idx slots index
      slots := Rs.setIdx slots index none
      t'1 := t'2
    else
      t'1 := Rs.idx slots index
    let operation := t'1
    result := result ++ operation.toArray
  return ({ operations := result, contains_area_without_grid := contains_area_without_grid } : (Gen.iso19111.factory.Filtered α))

@[nospecialize] def Gen.iso19111.factory.filter_only.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Array (Gen.iso19111.model.CoordinateOperation α)) :=
  (let extents := (Gen.iso19111.factory.sort_extents (α := α)) context source target; (((rec' ()).part1.iso19111_factory_filter_and_sort) operations context extents).operations)

@[nospecialize] def Gen.iso19111.factory.filtered_indices.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (extents : (Gen.iso19111.factory.SortExtents α)) : ((Array Int) × Bool) := Id.run do
  let area := extents.area
  let (extent1, extent2) := (extents.source, extents.target)
  let text := match context.area_of_interest with | some area'1 => Gen.iso19111.model.ObjectDomain.description (α := α) area'1 | none => none
  let mut described : (Option String) := none
  for operation in operations do
    match (Gen.iso19111.factory.operation_extent (α := α)) operation with
    | some extent =>
      if (text.isSome = true) ∧ ((Gen.iso19111.model.ObjectDomain.description (α := α) extent) = text) then
        described := text
    | _ =>
      pure ()
  let mut kept : (Array Int) := #[]
  let mut only_ballpark := true
  let mut non_ballpark_with_extent := false
  let mut non_ballpark_without_extent := false
  let mut contains_area_without_grid := false
  let no_grid := fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => (!(Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) operation)) && ((Gen.iso19111.select.grid_names (α := α)) operation).isEmpty
  for (index, operation) in operations.mapIdx fun k x => ((k : Int), x) do
    if ¬ ((((rec' ()).part1.iso19111_factory_accuracy_allowed) operation context.desired_accuracy) = true) then
      continue
    if (context.ballpark = Gen.iso19111.factory.BallparkUse.Forbid) ∧ ((Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) operation) = true) then
      continue
    let ballpark := Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) operation
    match area with
    | some area'2 =>
      let some extent := (Gen.iso19111.factory.operation_extent (α := α)) operation
        | non_ballpark_without_extent := non_ballpark_without_extent || (!ballpark)
          continue
      match described with
      | some expected =>
        if (Gen.iso19111.model.ObjectDomain.description (α := α) extent) ≠ (some expected) then
          continue
      | _ =>
        pure ()
      non_ballpark_with_extent := non_ballpark_with_extent || (!ballpark)
      let contains := (Gen.iso19111.factory.extent_contains (α := α)) extent area'2
      if (contains = true) ∧ ((no_grid operation) = true) then
        contains_area_without_grid := true
      let t'6 := context.spatial_criterion
      match t'6 with
      | Gen.iso19111.factory.SpatialCriterion.StrictContainment =>
        if (¬ (contains = true)) then
          continue
        else
          match t'6 with
          | Gen.iso19111.factory.SpatialCriterion.PartialIntersection =>
            if (¬ (((Gen.iso19111.factory.extent_intersects (α := α)) extent area'2) = true)) then
              continue
            else
              match t'6 with
              | _ =>
                pure ()
          | _ =>
            match t'6 with
            | _ =>
              pure ()
      | _ =>
        match t'6 with
        | Gen.iso19111.factory.SpatialCriterion.PartialIntersection =>
          if (¬ (((Gen.iso19111.factory.extent_intersects (α := α)) extent area'2) = true)) then
            continue
          else
            match t'6 with
            | _ =>
              pure ()
        | _ =>
          match t'6 with
          | _ =>
            pure ()
    | _ =>
      if context.crs_extent_use = Gen.iso19111.factory.CrsExtentUse.Both then
        let some extent := (Gen.iso19111.factory.operation_extent (α := α)) operation
          | non_ballpark_without_extent := non_ballpark_without_extent || (!ballpark)
            continue
        non_ballpark_with_extent := non_ballpark_with_extent || (!ballpark)
        let contains_source := (Option.map (fun (source : (Gen.iso19111.model.ObjectDomain α)) => (Gen.iso19111.factory.extent_contains (α := α)) extent source) extent1).getD true
        let contains_target := (Option.map (fun (target : (Gen.iso19111.model.ObjectDomain α)) => (Gen.iso19111.factory.extent_contains (α := α)) extent target) extent2).getD true
        if ((contains_source = true) ∧ (contains_target = true)) ∧ ((no_grid operation) = true) then
          contains_area_without_grid := true
        let t'15 := context.spatial_criterion
        match t'15 with
        | Gen.iso19111.factory.SpatialCriterion.StrictContainment =>
          if (¬ ((contains_source = true) ∧ (contains_target = true))) then
            continue
          else
            match t'15 with
            | Gen.iso19111.factory.SpatialCriterion.PartialIntersection =>
              let meets_source := (Option.map (fun (source : (Gen.iso19111.model.ObjectDomain α)) => (Gen.iso19111.factory.extent_intersects (α := α)) extent source) extent1).getD true
              let meets_target := (Option.map (fun (target : (Gen.iso19111.model.ObjectDomain α)) => (Gen.iso19111.factory.extent_intersects (α := α)) extent target) extent2).getD false
              if ¬ ((meets_source = true) ∧ (meets_target = true)) then
                continue
            | _ =>
              pure ()
        | _ =>
          match t'15 with
          | Gen.iso19111.factory.SpatialCriterion.PartialIntersection =>
            let meets_source := (Option.map (fun (source : (Gen.iso19111.model.ObjectDomain α)) => (Gen.iso19111.factory.extent_intersects (α := α)) extent source) extent1).getD true
            let meets_target := (Option.map (fun (target : (Gen.iso19111.model.ObjectDomain α)) => (Gen.iso19111.factory.extent_intersects (α := α)) extent target) extent2).getD false
            if ¬ ((meets_source = true) ∧ (meets_target = true)) then
              continue
          | _ =>
            pure ()
    only_ballpark := only_ballpark && ballpark
    kept := kept.push index
  if ((kept.isEmpty = true) ∧ (¬ (non_ballpark_with_extent = true))) ∨ ((only_ballpark = true) ∧ (non_ballpark_without_extent = true)) then
    kept := kept ++ ((((operations.mapIdx fun k x => ((k : Int), x)).filter (fun ((_, operation) : (Int × (Gen.iso19111.model.CoordinateOperation α))) => ((rec' ()).part1.iso19111_factory_accuracy_allowed) operation context.desired_accuracy)).filter (fun ((_, operation) : (Int × (Gen.iso19111.model.CoordinateOperation α))) => (decide (context.ballpark = Gen.iso19111.factory.BallparkUse.Allow)) || (!(Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) operation)))).map (fun ((index, _) : (Int × (Gen.iso19111.model.CoordinateOperation α))) => index))
  return (kept, contains_area_without_grid)

@[nospecialize] def Gen.iso19111.factory.find_ops_in_registry_direct_to.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (target : (Gen.iso19111.model.Crs α)) (extents : (Gen.iso19111.factory.SortExtents α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let boxes := (extents.source.bind (Gen.iso19111.model.ObjectDomain.bounding_box (α := α)), extents.target.bind (Gen.iso19111.model.ObjectDomain.bounding_box (α := α)))
  let mut ids := (Gen.iso19111.model.Crs.identifiers (α := α) target).map (fun (identifier : Gen.iso19111.model.Identifier) => (Gen.iso19111.model.Identifier.code_space' (α := α) identifier, Gen.iso19111.model.Identifier.code' (α := α) identifier))
  if ids.isEmpty = true then
    ids := ids ++ (((rec' ()).part1.iso19111_factory_registry_identity) target context).toArray
  for (target_auth, target_code) in ids do
    let (target_auth'1, target_code'2) := (target_auth, target_code)
    if target_auth'1.isEmpty = true then
      continue
    let mut res : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
    let t'3 ← (Gen.iso19111.factory.candidate_authorities (α := α)) context.db context.authority target_auth'1 target_auth'1
    for authority in t'3 do
      let search := match context.superseded with | Gen.iso19111.factory.SupersededOperations.Discard => Gen.iso19111.factory.RegistrySearch.IntoTarget | Gen.iso19111.factory.SupersededOperations.Keep => Gen.iso19111.factory.RegistrySearch.IntoTargetKeepingSuperseded
      let t'4 ← ((rec' ()).part1.iso19111_factory_operations_between) context.db authority ("", "") (target_auth'1, target_code'2) boxes search (Gen.iso19111.factory.CoordinateOperationContext.alternative_grid_names (α := α) context)
      let mut found := t'4
      if (Gen.iso19111.factory.CoordinateOperationContext.discards_missing_grids (α := α) context) = true then
        let t'5 ← (Gen.iso19111.factory.retain_available_grids (α := α)) context found
        found := t'5
      res := res ++ found
      if authority = "PROJ" then
        continue
      if ¬ (res.isEmpty = true) then
        return (((rec' ()).part1.iso19111_factory_filter_and_sort) res context extents).operations
  return #[]

@[nospecialize] def Gen.iso19111.factory.forced_ballpark_operations.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Array (Gen.iso19111.model.CoordinateOperation α)) := Id.run do
  match ((Gen.iso19111.factory.geographic_of (α := α)) source, (Gen.iso19111.factory.geographic_of (α := α)) target) with
  | (some left, some right) =>
    return (((rec' ()).part1.iso19111_geodetic_ops_geographic_to_geographic) source target left right Gen.iso19111.geodetic_ops.BallparkRule.Forced).toOption.getD default
  | _ =>
    pure ()
  let mut t'1 : (String × Int × (Array (Gen.iso19111.model.ParameterValue α)) × (Gen.iso19111.model.ObjectDomain α)) := default
  match (source, target) with
  | (Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric _), Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric _)) =>
    t'1 := ("Ballpark geocentric translation from " ++ (Gen.iso19111.model.Crs.name (α := α) source) ++ " to " ++ (Gen.iso19111.model.Crs.name (α := α) target), (1031 : Int), Array.replicate (Int.toNat (3 : Int)) ((Gen.iso19111.model.ParameterValue.length (α := α)) (0.0 : α)), Gen.iso19111.factory.world_extent (α := α))
  | _ =>
    return #[]
  let (name, code, values, domain) := t'1
  return (Except.map (fun (operation : (Gen.iso19111.model.Transformation α)) => #[Gen.iso19111.model.CoordinateOperation.Transformation operation]) ((Gen.iso19111.model.Transformation.create_from_code (α := α)) (Gen.iso19111.buildop.OpProps.name' (α := α) (Gen.iso19111.buildop.OpProps.new (α := α)) name) source target code values domain)).toOption.getD default

@[nospecialize] def Gen.iso19111.factory.geoid_model_operations.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (name : String) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let t'1 ← Gen.iso19111.factory.DatabaseContext.query (α := α) context.db "SELECT operation_auth_name, operation_code FROM geoid_model WHERE name = ?" #[name]
  let rows := t'1
  Rs.sequence (rows.map (fun (row : (Array (Gen.iso19111.factory.Cell α))) => (rec' ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_operation ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) context.db (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int))) Gen.iso19111.factory.AlternativeGridNames.Proj))

@[nospecialize] def Gen.iso19111.factory.grid_name_operations.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (grid : String) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let t'1 ← Gen.iso19111.factory.DatabaseContext.query (α := α) context.db "SELECT auth_name, code FROM grid_transformation WHERE grid_name = ? OR grid_name IN (SELECT original_grid_name FROM grid_alternatives WHERE proj_grid_name = ?) ORDER BY auth_name, code" #[grid, grid]
  let rows := t'1
  Rs.sequence (rows.map (fun (row : (Array (Gen.iso19111.factory.Cell α))) => (rec' ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_operation ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) context.db (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)))) (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int))) Gen.iso19111.factory.AlternativeGridNames.Proj))

@[nospecialize] def Gen.iso19111.factory.has_perfect_accuracy_result.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (extent1 : (Option (Gen.iso19111.model.ObjectDomain α))) (extent2 : (Option (Gen.iso19111.model.ObjectDomain α))) : Bool := Id.run do
  let mut strict := context
  strict := ({ strict with spatial_criterion := Gen.iso19111.factory.SpatialCriterion.StrictContainment } : (Gen.iso19111.factory.CoordinateOperationContext α))
  let extents := (Gen.iso19111.factory.SortExtents.new (α := α)) strict extent1 extent2
  return (((rec' ()).part1.iso19111_factory_filtered_indices) operations strict extents).1.any (fun (index : Int) => decide (Num.eq (((rec' ()).part0.iso19111_compound_get_accuracy) (Rs.idx operations index)) (0.0 : α)))

@[nospecialize] def Gen.iso19111.factory.intermediate_through_candidates.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let some frame := (Gen.iso19111.equiv.geodetic_frame (α := α)) source
    | return #[]
  if ((Gen.iso19111.model.GeodeticReferenceFrame.identifiers (α := α) frame).isEmpty = true) ∧ (((Rs.eqIgnoreCase (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) frame) "unknown") = true) ∨ ((Rs.startsWith (Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) frame) (Rs.pStr "Unknown based on ")) = true)) then
    return #[]
  let some datum := ((rec' ()).part1.iso19111_factory_datum_identity) source context.db
    | return #[]
  let originating := ((Rs.stripPrefix (Gen.iso19111.model.Crs.remarks (α := α) source) (Rs.pStr "Promoted to 3D from ")).bind (fun (rest : String) => Rs.getO (Rs.split rest (Rs.pChar ':')) 0)).getD ""
  let source_axes := (Gen.iso19111.factory.axis_count (α := α)) source
  let mut inner := context
  inner := ({ inner with guards := Rs.bitOr inner.guards (Gen.iso19111.factory.GUARD_DATUM_INTERMEDIATE (α := α) : Int) } : (Gen.iso19111.factory.CoordinateOperationContext α))
  for candidate in ((rec' ()).part1.iso19111_factory_candidate_geodetic_crs) context.db context.authority datum source do
    let ids := Gen.iso19111.model.Crs.identifiers (α := α) candidate
    let same_authority := (originating.isEmpty || ((decide ((Int.ofNat ids.size) = (1 : Int))) && (decide ((Gen.iso19111.model.Identifier.code_space' (α := α) (Rs.idx ids (0 : Int))) = originating)))) || (decide ((Int.ofNat ids.size) > (1 : Int)))
    if ((¬ (same_authority = true)) ∨ (((Gen.iso19111.factory.axis_count (α := α)) candidate) ≠ source_axes)) ∨ (((Gen.iso19111.factory.geographic_of (α := α)) source).isSome ≠ ((Gen.iso19111.factory.geographic_of (α := α)) candidate).isSome) then
      continue
    if ((Gen.iso19111.equiv.same_geodetic_datum (α := α)) candidate target) = true then
      continue
    let t'1 ← ((rec' ()).part1.iso19111_factory_datum_based_intermediate_operations) candidate target inner
    let with_intermediate := t'1
    if with_intermediate.isEmpty = true then
      continue
    let mut res : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
    let t'2 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates (Gen.iso19111.factory.CoordinateOperationFactory.create (α := α)) source candidate inner
    for first in t'2 do
      for second in with_intermediate do
        res := res.push (((rec' ()).part0.iso19111_compound_compute_metadata_unchecked) #[first, second])
    if ¬ (res.isEmpty = true) then
      return res
  return #[]

@[nospecialize] def Gen.iso19111.factory.load_named.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (factory : (Gen.iso19111.factory.AuthorityFactory α)) (row : Gen.iso19111.factory.NameRow) (types : (Array Gen.iso19111.factory.ObjectType)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.factory.AuthorityObject α)) := do
  let (table, filter) := (Rs.splitOnce row.table (Rs.pChar ':')).getD (row.table, "")
  let code := row.code
  let ensemble_allowed := types.isEmpty || (types.contains Gen.iso19111.factory.ObjectType.DatumEnsemble)
  let mut t'1 : (Gen.iso19111.factory.AuthorityObject α) := default
  let t'2 := (table, filter)
  match t'2 with
  | ("prime_meridian", _) =>
    let t'3 ← Gen.iso19111.factory.AuthorityFactory.create_prime_meridian (α := α) factory code
    t'1 := Gen.iso19111.factory.AuthorityObject.PrimeMeridian t'3
  | ("conversion", _) =>
    let t'4 ← (rec' ()).part0.iso19111_factory_AuthorityFactory_create_conversion factory code
    t'1 := Gen.iso19111.factory.AuthorityObject.Operation (Gen.iso19111.model.CoordinateOperation.Conversion t'4)
  | ("helmert_transformation", _) | ("grid_transformation", _) | ("other_transformation", _) | ("concatenated_operation", _) =>
    let t'5 ← (rec' ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_operation factory code Gen.iso19111.factory.AlternativeGridNames.Proj
    t'1 := Gen.iso19111.factory.AuthorityObject.Operation t'5
  | ("ellipsoid", _) =>
    let t'6 ← Gen.iso19111.factory.AuthorityFactory.create_ellipsoid (α := α) factory code
    t'1 := Gen.iso19111.factory.AuthorityObject.Ellipsoid t'6
  | ("geodetic_datum", "ensemble") | ("vertical_datum", "ensemble") =>
    let t'7 ← Gen.iso19111.factory.AuthorityFactory.create_datum_ensemble (α := α) factory code
    t'1 := Gen.iso19111.factory.AuthorityObject.DatumEnsemble t'7
  | ("geodetic_datum", "") =>
    if (ensemble_allowed = true) then
      match Gen.iso19111.factory.AuthorityFactory.create_datum_ensemble (α := α) factory code with
      | .ok ensemble =>
        t'1 := Gen.iso19111.factory.AuthorityObject.DatumEnsemble ensemble
      | .error _ =>
        let t'8 ← Gen.iso19111.factory.AuthorityFactory.create_geodetic_datum (α := α) factory code
        t'1 := Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Geodetic t'8)
    else
      match t'2 with
      | ("geodetic_datum", _) =>
        let t'9 ← Gen.iso19111.factory.AuthorityFactory.create_geodetic_datum (α := α) factory code
        t'1 := Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Geodetic t'9)
      | ("vertical_datum", _) =>
        let t'10 ← Gen.iso19111.factory.AuthorityFactory.create_vertical_datum (α := α) factory code
        t'1 := Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Vertical t'10)
      | ("engineering_datum", _) =>
        let t'11 ← Gen.iso19111.factory.AuthorityFactory.create_engineering_datum (α := α) factory code
        t'1 := Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Engineering t'11)
      | ("geodetic_crs", _) | ("projected_crs", _) | ("vertical_crs", _) | ("compound_crs", _) | ("engineering_crs", _) | ("derived_projected_crs", _) =>
        let t'12 ← (rec' ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_reference_system factory code
        t'1 := Gen.iso19111.factory.AuthorityObject.Crs t'12
      | _ =>
        throw ((Gen.iso19111.model.FactoryError.missing (α := α)) "object" row.authority code)
  | _ =>
    match t'2 with
    | ("geodetic_datum", _) =>
      let t'13 ← Gen.iso19111.factory.AuthorityFactory.create_geodetic_datum (α := α) factory code
      t'1 := Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Geodetic t'13)
    | ("vertical_datum", _) =>
      let t'14 ← Gen.iso19111.factory.AuthorityFactory.create_vertical_datum (α := α) factory code
      t'1 := Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Vertical t'14)
    | ("engineering_datum", _) =>
      let t'15 ← Gen.iso19111.factory.AuthorityFactory.create_engineering_datum (α := α) factory code
      t'1 := Gen.iso19111.factory.AuthorityObject.Datum (Gen.iso19111.model.Datum.Engineering t'15)
    | ("geodetic_crs", _) | ("projected_crs", _) | ("vertical_crs", _) | ("compound_crs", _) | ("engineering_crs", _) | ("derived_projected_crs", _) =>
      let t'16 ← (rec' ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_reference_system factory code
      t'1 := Gen.iso19111.factory.AuthorityObject.Crs t'16
    | _ =>
      throw ((Gen.iso19111.model.FactoryError.missing (α := α)) "object" row.authority code)
  return t'1

@[nospecialize] def Gen.iso19111.factory.operations_between.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (db : (Gen.iso19111.factory.DatabaseContext α)) (authority : String) (source : (String × String)) (target : (String × String)) (crs_boxes : ((Option (Gen.iso19111.model.BoundingBox α)) × (Option (Gen.iso19111.model.BoundingBox α)))) (search : Gen.iso19111.factory.RegistrySearch) (grids : Gen.iso19111.factory.AlternativeGridNames) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let mut sql := "SELECT cov.source_crs_auth_name, cov.source_crs_code, cov.target_crs_auth_name, cov.target_crs_code, cov.auth_name, cov.code, cov.table_name, extent.south_lat, extent.west_lon, extent.north_lat, extent.east_lon, cov.accuracy, ss.replacement_auth_name, ss.replacement_code, (gt.auth_name IS NOT NULL) AS replacement_is_grid_transform, (ga.proj_grid_name IS NOT NULL) AS replacement_is_known_grid FROM coordinate_operation_view cov JOIN usage ON usage.object_table_name = cov.table_name AND usage.object_auth_name = cov.auth_name AND usage.object_code = cov.code JOIN extent ON extent.auth_name = usage.extent_auth_name AND extent.code = usage.extent_code LEFT JOIN supersession ss ON ss.superseded_table_name = cov.table_name AND ss.superseded_auth_name = cov.auth_name AND ss.superseded_code = cov.code AND ss.superseded_table_name = ss.replacement_table_name AND ss.same_source_target_crs = 1 LEFT JOIN grid_transformation gt ON gt.auth_name = ss.replacement_auth_name AND gt.code = ss.replacement_code LEFT JOIN grid_alternatives ga ON ga.original_grid_name = gt.grid_name WHERE "
  let forward := "cov.source_crs_auth_name = ? AND cov.source_crs_code = ? AND cov.target_crs_auth_name = ? AND cov.target_crs_code = ?"
  let reverse := "cov.source_crs_auth_name = ? AND cov.source_crs_code = ? AND cov.target_crs_auth_name = ? AND cov.target_crs_code = ?"
  let into_target := match search with | Gen.iso19111.factory.RegistrySearch.IntoTarget | Gen.iso19111.factory.RegistrySearch.IntoTargetKeepingSuperseded => true | _ => false
  let mut params := #[source.1, source.2, target.1, target.2]
  if into_target = true then
    sql := sql ++ "((cov.source_crs_auth_name = ? AND cov.source_crs_code = ?) OR (cov.target_crs_auth_name = ? AND cov.target_crs_code = ?))"
    params := #[target.1, target.2, target.1, target.2]
  else
    if (match search with | Gen.iso19111.factory.RegistrySearch.Both | Gen.iso19111.factory.RegistrySearch.BothKeepingSuperseded => true | _ => false) = true then
      sql := sql ++ ("((" ++ forward ++ ") OR (" ++ reverse ++ "))")
      params := params ++ #[target.1, target.2, source.1, source.2]
    else
      sql := sql ++ ("(" ++ forward ++ ")")
  sql := sql ++ " AND cov.deprecated = 0"
  if ((Gen.iso19111.factory.authority_restricts (α := α)) authority) = true then
    sql := sql ++ " AND cov.auth_name = ?"
    params := params.push authority
  let t'1 ← Gen.iso19111.factory.DatabaseContext.query (α := α) db sql params
  let rows := t'1
  let mut parsed : (Array (Gen.iso19111.factory.OperationRow α)) := #[]
  for row in rows do
    let area := (Gen.iso19111.factory.pseudo_area (α := α)) (Rs.idx row (7 : Int)) (Rs.idx row (8 : Int)) (Rs.idx row (9 : Int)) (Rs.idx row (10 : Int))
    let accuracy_missing := Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (11 : Int))
    let accuracy := if accuracy_missing = true then (1.7976931348623157e308 : α) else ((Gen.iso19111.factory.Cell.f64 (α := α) (Rs.idx row (11 : Int))).toOption.getD (1.7976931348623157e308 : α))
    let replacement := if (!(Gen.iso19111.factory.Cell.empty (α := α) (Rs.idx row (12 : Int)))) then some (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (12 : Int)), Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (13 : Int))) else none
    parsed := parsed.push ({ source := (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (0 : Int)), Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (1 : Int))), target := (Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (2 : Int)), Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (3 : Int))), auth := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (4 : Int)), code := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (5 : Int)), table := Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (6 : Int)), bbox := (Gen.iso19111.factory.row_box (α := α)) (Rs.idx row (7 : Int)) (Rs.idx row (8 : Int)) (Rs.idx row (9 : Int)) (Rs.idx row (10 : Int)), area := area, accuracy_missing := accuracy_missing, accuracy := accuracy, replacement := replacement, replacement_is_unknown_grid := (decide ((Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (14 : Int))) = "1")) && (decide ((Gen.iso19111.factory.Cell.text (α := α) (Rs.idx row (15 : Int))) ≠ "1")) } : (Gen.iso19111.factory.OperationRow α))
  parsed := Rs.sortBy (fun (left : (Gen.iso19111.factory.OperationRow α)) (right : (Gen.iso19111.factory.OperationRow α)) => Ordering.then (Ordering.then ((Rs.cmpF right.area left.area).getD Ordering.eq) (Rs.cmpB left.accuracy_missing right.accuracy_missing)) ((Rs.cmpF left.accuracy right.accuracy).getD Ordering.eq)) parsed
  let listed := (parsed.map (fun (row : (Gen.iso19111.factory.OperationRow α)) => (row.auth, row.code))).foldl (fun m x => Rs.setPut (some (fun (a b : (String × String)) => Ordering.then (Rs.cmpS a.1 b.1) (Rs.cmpS a.2 b.2))) m x) #[]
  let superseded := fun (row : (Gen.iso19111.factory.OperationRow α)) => (!(match search with | Gen.iso19111.factory.RegistrySearch.Forward | Gen.iso19111.factory.RegistrySearch.BothKeepingSuperseded | Gen.iso19111.factory.RegistrySearch.IntoTargetKeepingSuperseded => true | _ => false)) && ((Option.map (fun (key : (String × String)) => (!row.replacement_is_unknown_grid) && (listed.contains key)) row.replacement).getD false)
  let kept := parsed.filter (fun (row : (Gen.iso19111.factory.OperationRow α)) => !(superseded row))
  let intersects_crs := fun (bbox : (Option (Gen.iso19111.model.BoundingBox α))) => (#[crs_boxes.1, crs_boxes.2].filterMap fun x => x).all (fun (extent : (Gen.iso19111.model.BoundingBox α)) => (Option.map (fun (bbox'2 : (Gen.iso19111.model.BoundingBox α)) => Gen.iso19111.model.BoundingBox.intersects (α := α) bbox'2 extent) bbox).getD true)
  let intersecting := kept.any (fun (row : (Gen.iso19111.factory.OperationRow α)) => intersects_crs row.bbox)
  let report_only_intersecting := into_target
  let mut seen : (Array (String × String)) := #[]
  let mut operations : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  for row in kept do
    if ((intersecting = true) ∨ (report_only_intersecting = true)) ∧ (¬ ((intersects_crs row.bbox) = true)) then
      continue
    let t'3 := !(seen.contains (row.auth, row.code))
    seen := Rs.setPut (some (fun (a b : (String × String)) => Ordering.then (Rs.cmpS a.1 b.1) (Rs.cmpS a.2 b.2))) seen (row.auth, row.code)
    if ¬ (t'3 = true) then
      continue
    let factory := (Gen.iso19111.factory.AuthorityFactory.create (α := α)) db row.auth
    let t'4 ← (rec' ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_operation_typed factory row.code Gen.iso19111.factory.ConcatenatedSteps.Allow grids row.table
    let operation := t'4
    let kept_as_registered := if into_target = true then ((decide (row.target.1 = target.1)) && (decide (row.target.2 = target.2))) else ((decide (row.source.1 = source.1)) && (decide (row.source.2 = source.2)))
    if kept_as_registered = true then
      operations := operations.push operation
    else
      operations := operations.push (Gen.iso19111.model.CoordinateOperation.inverse (α := α) operation)
  return operations

@[nospecialize] def Gen.iso19111.factory.pivot_chains.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (second : (Array (Gen.iso19111.model.CoordinateOperation α))) (first : (Option (Gen.iso19111.model.CoordinateOperation α))) (third : (Option (Gen.iso19111.model.CoordinateOperation α))) (epoch_changes : ((Array (Gen.iso19111.model.CoordinateOperation α)) × (Array (Gen.iso19111.model.CoordinateOperation α)))) (prepare : ((Gen.iso19111.model.CoordinateOperation α) → (Gen.iso19111.model.CoordinateOperation α))) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Array (Gen.iso19111.model.CoordinateOperation α)) := Id.run do
  let (changes_src, changes_dst) := epoch_changes
  let iterations := Rs.imax (Rs.imax (Int.ofNat changes_src.size) (Int.ofNat changes_dst.size)) (1 : Int)
  let mut res : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  for index in Rs.rangeI (0 : Int) iterations do
    for operation in second do
      let mut steps : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
      steps := steps ++ first.toArray
      steps := steps ++ (Rs.getO changes_src index).toArray
      steps := steps.push (prepare operation)
      steps := steps ++ (Rs.getO changes_dst index).toArray
      steps := steps ++ third.toArray
      let t'2 := Gen.iso19111.factory.pivot_endpoints (α := α) steps source target
      steps := t'2
      res := res ++ (((rec' ()).part0.iso19111_compound_compute_metadata) steps context).toArray
  return res

@[nospecialize] def Gen.iso19111.factory.pivot_epoch_changes.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (factory : Gen.iso19111.factory.CoordinateOperationFactory) (left : (Gen.iso19111.model.Crs α)) (right : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError ((Array (Gen.iso19111.model.CoordinateOperation α)) × (Array (Gen.iso19111.model.CoordinateOperation α)))) := do
  if (Gen.iso19111.factory.Epochs.differing (α := α) epochs).isNone = true then
    return (#[], #[])
  let t'1 ← ((rec' ()).part1.iso19111_factory_point_motion_candidates) left context
  if ¬ (t'1.isEmpty = true) then
    let t'2 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_candidates_at_epochs factory left epochs left context
    let changes := t'2
    return (changes, #[])
  let t'3 ← ((rec' ()).part1.iso19111_factory_point_motion_candidates) right context
  if ¬ (t'3.isEmpty = true) then
    let t'4 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_candidates_at_epochs factory right epochs right context
    let changes := t'4
    return (#[], changes)
  return (#[], #[])

@[nospecialize] def Gen.iso19111.factory.point_motion_candidates.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (crs : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.Transformation α))) := do
  let some geodetic := (Gen.iso19111.factory.geodetic_of_crs (α := α)) crs
    | return #[]
  (rec' ()).part1.iso19111_factory_AuthorityFactory_get_point_motion_operations_for ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) context.db context.authority) geodetic Gen.iso19111.factory.AlternativeGridNames.Proj

@[nospecialize] def Gen.iso19111.factory.promote_crs_to_3d.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (crs : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Gen.iso19111.model.Crs α) :=
  match crs with | Gen.iso19111.model.Crs.Geographic geographic => Gen.iso19111.model.Crs.Geographic ((rec' ()).part2.iso19111_model_GeographicCRS_promote_to_3d_with_db geographic (some db)) | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic geographic) => Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic ((rec' ()).part2.iso19111_model_GeographicCRS_promote_to_3d_with_db geographic (some db))) | other => other

@[nospecialize] def Gen.iso19111.factory.promote_operation_to_3d.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (operation : (Gen.iso19111.model.CoordinateOperation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Gen.iso19111.model.CoordinateOperation α) := Id.run do
  let promote := fun (crs : (Option (Gen.iso19111.model.Crs α))) => Option.map (fun (crs'1 : (Gen.iso19111.model.Crs α)) => ((rec' ()).part1.iso19111_factory_promote_crs_to_3d) crs'1 db) crs
  let t'2 := operation
  match t'2 with
  | Gen.iso19111.model.CoordinateOperation.Transformation transformation =>
    let mut transformation := transformation
    transformation := ({ transformation with source := promote transformation.source } : (Gen.iso19111.model.Transformation α))
    transformation := ({ transformation with target := promote transformation.target } : (Gen.iso19111.model.Transformation α))
    return Gen.iso19111.model.CoordinateOperation.Transformation transformation
  | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated =>
    let mut concatenated := concatenated
    concatenated := ({ concatenated with steps := concatenated.steps.map (fun (step : (Gen.iso19111.model.ConcatenatedStep α)) => ({ operation := ((rec' ()).part1.iso19111_factory_promote_operation_to_3d) step.operation db, reverse := step.reverse } : (Gen.iso19111.model.ConcatenatedStep α))) } : (Gen.iso19111.model.ConcatenatedOperation α))
    return Gen.iso19111.model.CoordinateOperation.Concatenated concatenated
  | _ =>
    let part__6 := t'2
    if ((match part__6 with | Gen.iso19111.model.CoordinateOperation.Conversion _ => true | _ => false) = true) then
      let other := part__6
      return other
    else
      return default

@[nospecialize] def Gen.iso19111.factory.promote_pivot_operation_to_3d.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (operation : (Gen.iso19111.model.CoordinateOperation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Gen.iso19111.model.CoordinateOperation α) :=
  (let t'1 := operation; match t'1 with | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated => (if (concatenated.proj_based.isNone = true) then (let steps := concatenated.steps.map (fun (step : (Gen.iso19111.model.ConcatenatedStep α)) => ((rec' ()).part1.iso19111_factory_promote_operation_to_3d) (Gen.iso19111.model.ConcatenatedStep.oriented_operation (α := α) step) db); ((rec' ()).part0.iso19111_compound_compute_metadata_unchecked) steps) else (match t'1 with | other => ((rec' ()).part1.iso19111_factory_promote_operation_to_3d) other db)) | _ => (match t'1 with | other => ((rec' ()).part1.iso19111_factory_promote_operation_to_3d) other db))

@[nospecialize] def Gen.iso19111.factory.promoted_registry_vertical.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (boxes : ((Option (Gen.iso19111.model.BoundingBox α)) × (Option (Gen.iso19111.model.BoundingBox α)))) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let is_geographic_2d := fun (crs : (Gen.iso19111.model.Crs α)) => (Option.map (fun (geographic : (Gen.iso19111.model.GeographicCRS α)) => decide ((Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)).size) = (2 : Int))) ((Gen.iso19111.factory.geographic_of (α := α)) crs)).getD false
  let mut t'1 : ((Gen.iso19111.model.Crs α) × (Gen.iso19111.model.Crs α)) := default
  if ((is_geographic_2d source) = true) ∧ ((match target with | Gen.iso19111.model.Crs.Vertical _ => true | _ => false) = true) then
    t'1 := (((rec' ()).part1.iso19111_factory_promote_crs_to_3d) source context.db, target)
  else
    if ((is_geographic_2d target) = true) ∧ ((match source with | Gen.iso19111.model.Crs.Vertical _ => true | _ => false) = true) then
      t'1 := (source, ((rec' ()).part1.iso19111_factory_promote_crs_to_3d) target context.db)
    else
      return #[]
  let (promoted_source, promoted_target) := t'1
  let (some source_id, some target_id) := (((rec' ()).part1.iso19111_factory_registry_identity) promoted_source context, ((rec' ()).part1.iso19111_factory_registry_identity) promoted_target context)
    | return #[]
  let t'2 ← ((rec' ()).part1.iso19111_factory_direct_registry_operations) context (source_id.1, source_id.2) (target_id.1, target_id.2) boxes
  let found := t'2
  return (found.map (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => (Id.run do
          let mut operation'3 := operation
          let t'5 := Gen.iso19111.bound_ops.set_endpoints (α := α) operation'3 source target
          operation'3 := t'5
          return operation'3)))

@[nospecialize] def Gen.iso19111.factory.registered_operation.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (authority : String) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateOperation α)) :=
  (rec' ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_operation ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) context.db authority) code Gen.iso19111.factory.AlternativeGridNames.Proj

@[nospecialize] def Gen.iso19111.factory.registry_identity.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (crs : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Option (String × String)) := do
  match (Gen.iso19111.model.Crs.authority_code (α := α) crs "EPSG").or (Rs.getO (Gen.iso19111.model.Crs.identifiers (α := α) crs) 0) with
  | some id' =>
    return (← some (Gen.iso19111.model.Identifier.code_space' (α := α) id', Gen.iso19111.model.Identifier.code' (α := α) id'))
  | _ =>
    pure ()
  let name := Gen.iso19111.model.Crs.name (α := α) crs
  if (Rs.eqIgnoreCase name "unknown") = true then
    return (← none)
  let mut t'1 : Gen.iso19111.factory.ObjectType := default
  match crs with
  | Gen.iso19111.model.Crs.Geographic geographic | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic geographic) =>
    if ((Option.map (fun (frame : (Gen.iso19111.model.GeodeticReferenceFrame α)) => decide ((Gen.iso19111.model.GeodeticReferenceFrame.name (α := α) frame) = "unknown")) ((Gen.iso19111.equiv.geodetic_frame (α := α)) crs)).getD false) = true then
      return (← none)
    if (Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)).size) = (2 : Int) then
      t'1 := Gen.iso19111.factory.ObjectType.Geographic2dCrs
    else
      t'1 := Gen.iso19111.factory.ObjectType.Geographic3dCrs
  | Gen.iso19111.model.Crs.Projected _ =>
    t'1 := Gen.iso19111.factory.ObjectType.ProjectedCrs
  | Gen.iso19111.model.Crs.Vertical _ =>
    t'1 := Gen.iso19111.factory.ObjectType.VerticalCrs
  | _ =>
    return (← none)
  let object_type := t'1
  let authority := if context.authority = "any" then "" else context.authority
  let t'6 ← ((rec' ()).part1.iso19111_factory_AuthorityFactory_create_objects_from_name ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) context.db authority) name #[object_type] Gen.iso19111.factory.NameMatch.Exact (2 : Int)).toOption
  let matches' := t'6
  let t'7 := matches'
  if ¬ ((t'7.size = 1) ∧ ((match Rs.idx t'7 0 with | Gen.iso19111.factory.AuthorityObject.Crs found => true | _ => false) = true)) then
    return (← none)
  let (found) := (match Rs.idx t'7 0 with | Gen.iso19111.factory.AuthorityObject.Crs found => (found) | _ => default : (Gen.iso19111.model.Crs α))
  if (¬ ((Gen.iso19111.model.Crs.is_equivalent_to_with (α := α) crs found Gen.iso19111.equiv.Equivalence.Equivalent) = true)) ∧ (¬ ((Gen.iso19111.model.Crs.is_equivalent_to_db (α := α) crs found context.db) = true)) then
    return (← none)
  Option.map (fun (id' : Gen.iso19111.model.Identifier) => (Gen.iso19111.model.Identifier.code_space' (α := α) id', Gen.iso19111.model.Identifier.code' (α := α) id')) (Rs.getO (Gen.iso19111.model.Crs.identifiers (α := α) found) 0)

@[nospecialize] def Gen.iso19111.factory.remove_duplicate_ops.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Array (Gen.iso19111.model.CoordinateOperation α)) := Id.run do
  if (Int.ofNat operations.size) ≤ (1 : Int) then
    return operations
  let mut seen : (Array (String × (Option (Gen.iso19111.model.BoundingBox α)))) := #[]
  let mut kept : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  for operation in operations do
    let .ok text := (rec' ()).part2.iso19111_model_CoordinateOperation_export_to_proj_string_with_database operation db Gen.iso19111.pipeline.ProjLines.Single
      | kept := kept.push operation
        continue
    let bbox := ((Gen.iso19111.factory.operation_extent (α := α)) operation).bind (fun (extent : (Gen.iso19111.model.ObjectDomain α)) => Gen.iso19111.model.ObjectDomain.bounding_box (α := α) extent)
    let mut twice := false
    for (other, other_box) in seen do
      if (other = text) ∧ ((match other_box, bbox with | some x, some y => (Gen.iso19111.model.BoundingBox.beq (α := α) x y) | none, none => true | _, _ => false) = true) then
        twice := true
    if ¬ (twice = true) then
      seen := seen.push (text, bbox)
      kept := kept.push operation
  return kept

@[nospecialize] def Gen.iso19111.factory.remove_uninteresting_ops.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) : (Array (Gen.iso19111.model.CoordinateOperation α)) := Id.run do
  let mut keep : (Array Bool) := #[]
  let mut last : (Option ((Gen.iso19111.model.CoordinateOperation α) × (Option (Gen.iso19111.model.ObjectDomain α)) × α × Int)) := none
  for operation in operations do
    let accuracy := ((rec' ()).part0.iso19111_compound_get_accuracy) operation
    let extent := (Gen.iso19111.factory.operation_extent (α := α)) operation
    let steps := if (Gen.iso19111.model.CoordinateOperation.identifiers (α := α) operation).isEmpty = true then ((Gen.iso19111.factory.transformation_step_count (α := α)) operation) else (1 : Int)
    match last with
    | some (last_operation, last_extent, last_accuracy, last_steps) =>
      if (Gen.iso19111.model.CoordinateOperation.is_equivalent_to (α := α) last_operation operation) = true then
        keep := keep.push false
        continue
      let same_extent := match (extent, last_extent) with | (none, none) => true | (some current, some previous) => ((Gen.iso19111.factory.extent_contains (α := α)) current previous) && ((Gen.iso19111.factory.extent_contains (α := α)) previous current) | _ => false
      if ((((accuracy ≥ last_accuracy) ∧ (last_accuracy ≥ (0.0 : α))) ∨ ((accuracy < (0.0 : α)) ∧ (last_accuracy ≥ (0.0 : α)))) ∧ (same_extent = true)) ∧ (steps > last_steps) then
        keep := keep.push false
        continue
    | _ =>
      pure ()
    keep := keep.push true
    last := some (operation, extent, accuracy, steps)
  return (operations.zip keep).filterMap (fun ((operation, keep'3) : ((Gen.iso19111.model.CoordinateOperation α) × Bool)) => if keep'3 then some operation else none)

@[nospecialize] def Gen.iso19111.factory.resolve_crs.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (crs : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : ((Gen.iso19111.model.Crs α) × (Option (Gen.iso19111.model.ObjectDomain α)) × Bool) := Id.run do
  let mut extent := (Gen.iso19111.factory.crs_extent (α := α)) crs
  if context.registry ≠ Gen.iso19111.factory.RegistryUse.Database then
    return (Gen.iso19111.model.Crs.share (α := α) crs, extent, false)
  let original_has_extent := extent.isSome
  let approximate := extent.isNone || (match crs with | Gen.iso19111.model.Crs.Compound _ => true | _ => false)
  let mut t'1 : Gen.iso19111.factory.ObjectType := default
  match crs with
  | Gen.iso19111.model.Crs.Geographic geographic | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic geographic) =>
    if (Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)).size) = (2 : Int) then
      t'1 := Gen.iso19111.factory.ObjectType.Geographic2dCrs
    else
      t'1 := Gen.iso19111.factory.ObjectType.Geographic3dCrs
  | Gen.iso19111.model.Crs.Projected _ =>
    t'1 := Gen.iso19111.factory.ObjectType.ProjectedCrs
  | Gen.iso19111.model.Crs.Compound _ =>
    t'1 := Gen.iso19111.factory.ObjectType.CompoundCrs
  | _ =>
    return (Gen.iso19111.model.Crs.share (α := α) crs, extent, false)
  let object_type := t'1
  let axis_directions : ((Gen.iso19111.model.Crs α) → (Array String)) := fun (crs'6 : (Gen.iso19111.model.Crs α)) => (Option.map (fun (geographic : (Gen.iso19111.model.GeographicCRS α)) => (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic)).map (fun (axis : (Gen.iso19111.model.Axis α)) => Gen.iso19111.model.Axis.direction' (α := α) axis)) ((Gen.iso19111.factory.geographic_of (α := α)) crs'6)).getD default
  let equivalent := fun (left : (Gen.iso19111.model.Crs α)) (right : (Gen.iso19111.model.Crs α)) => (Gen.iso19111.model.Crs.is_equivalent_to_with (α := α) left right Gen.iso19111.equiv.Equivalence.Equivalent) || ((Gen.iso19111.model.Crs.is_equivalent_to_db (α := α) left right context.db) && (decide ((axis_directions left) = (axis_directions right))))
  let has_geoid : Bool := match crs with | Gen.iso19111.model.Crs.Compound compound => (if ((let part__7 := Gen.iso19111.model.CompoundCRS.components' (α := α) compound; if ((part__7.size = 2) ∧ ((match Rs.idx part__7 1 with | Gen.iso19111.model.Crs.Vertical vertical => true | _ => false) = true)) ∧ (let (vertical) := (match Rs.idx part__7 1 with | Gen.iso19111.model.Crs.Vertical vertical => (vertical) | _ => default : (Gen.iso19111.model.VerticalCRS α)); (¬ ((Gen.iso19111.model.VerticalCRS.geoid_models' (α := α) vertical).isEmpty = true))) then (let (vertical) := (match Rs.idx part__7 1 with | Gen.iso19111.model.Crs.Vertical vertical => (vertical) | _ => default : (Gen.iso19111.model.VerticalCRS α)); true) else (match Gen.iso19111.model.CompoundCRS.components' (α := α) compound with | _ => false)) = true) then true else (match crs with | _ => false)) | _ => (match crs with | _ => false)
  match Rs.getO (Gen.iso19111.model.Crs.identifiers (α := α) crs) 0 with
  | some id' =>
    let factory := (Gen.iso19111.factory.AuthorityFactory.create (α := α)) context.db (Gen.iso19111.model.Identifier.code_space' (α := α) id')
    match (rec' ()).part1.iso19111_factory_AuthorityFactory_create_shared_crs factory (Gen.iso19111.model.Identifier.code' (α := α) id') with
    | .ok resolved =>
      let mut changed := false
      if approximate = true then
        match (Gen.iso19111.factory.crs_extent (α := α)) resolved with
        | some registered =>
          extent := some registered
          changed := !original_has_extent
        | _ =>
          pure ()
      if ((equivalent resolved crs) = true) ∧ (¬ (has_geoid = true)) then
        return (resolved, extent, true)
      return (Gen.iso19111.model.Crs.share (α := α) crs, extent, changed)
    | _ =>
      pure ()
    return (Gen.iso19111.model.Crs.share (α := α) crs, extent, false)
  | _ =>
    pure ()
  let name := Gen.iso19111.model.Crs.name (α := α) crs
  if (name ≠ "unknown") ∧ (name ≠ "unnamed") then
    let authority := if context.authority = "any" then "" else context.authority
    match (rec' ()).part1.iso19111_factory_AuthorityFactory_create_objects_from_name ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) context.db authority) name #[object_type] Gen.iso19111.factory.NameMatch.Exact (2 : Int) with
    | .ok matches' =>
      let t'10 := matches'
      let part__11 := t'10
      if ((part__11.size = 1) ∧ ((match Rs.idx part__11 0 with | Gen.iso19111.factory.AuthorityObject.Crs found => true | _ => false) = true)) then
        let (found) := (match Rs.idx part__11 0 with | Gen.iso19111.factory.AuthorityObject.Crs found => (found) | _ => default : (Gen.iso19111.model.Crs α))
        let mut changed := false
        if approximate = true then
          match (Gen.iso19111.factory.crs_extent (α := α)) found with
          | some registered =>
            extent := some registered
            changed := !original_has_extent
          | _ =>
            pure ()
        if ((equivalent found crs) = true) ∧ (¬ (has_geoid = true)) then
          return (found, extent, true)
        if ¬ ((match crs with | Gen.iso19111.model.Crs.Compound _ => true | _ => false) = true) then
          return (Gen.iso19111.model.Crs.share (α := α) crs, extent, changed)
      else
        match t'10 with
        | _ =>
          pure ()
    | _ =>
      pure ()
  match crs with
  | Gen.iso19111.model.Crs.Compound compound =>
    if approximate = true then
      let mut resolved : (Option (Gen.iso19111.model.ObjectDomain α)) := none
      for component in Gen.iso19111.model.CompoundCRS.components' (α := α) compound do
        let (_, component_extent, _) := ((rec' ()).part1.iso19111_factory_resolve_crs) component context
        resolved := match (resolved, component_extent) with | (some sofar, some part) => (Gen.iso19111.factory.intersect_extents (α := α)) sofar part | (none, some part) => some part | (sofar, none) => sofar
      let changed := decide ((match resolved, extent with | some x, some y => (Gen.iso19111.model.ObjectDomain.beq (α := α) x y) | none, none => true | _, _ => false) = false)
      return (Gen.iso19111.model.Crs.share (α := α) crs, resolved, changed)
  | _ =>
    pure ()
  return (Gen.iso19111.model.Crs.share (α := α) crs, extent, false)

@[nospecialize] def Gen.iso19111.factory.select_candidates.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (found : (Array (Gen.iso19111.model.CoordinateOperation α))) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Array (Gen.iso19111.model.CoordinateOperation α)) := Id.run do
  let extents := (Gen.iso19111.factory.sort_extents (α := α)) context source target
  let mut filtered := ((rec' ()).part1.iso19111_factory_filter_and_sort) found context extents
  let t'1 := filtered.operations
  filtered := ({ filtered with operations := default } : (Gen.iso19111.factory.Filtered α))
  let sorted := ((rec' ()).part2.iso19111_select_sort_candidates) t'1 context.db source target context.grid_availability (Gen.iso19111.factory.CoordinateOperationContext.alternative_grid_names (α := α) context) extents
  let sorted'2 := (Gen.iso19111.factory.remove_synthetic_null_transforms (α := α)) sorted filtered
  let sorted'3 := ((rec' ()).part1.iso19111_factory_remove_uninteresting_ops) sorted'2
  let sorted'4 := ((rec' ()).part1.iso19111_factory_remove_duplicate_ops) sorted'3 context.db
  return (Gen.iso19111.factory.remove_synthetic_null_transforms (α := α)) sorted'4 filtered

@[nospecialize] def Gen.iso19111.geodetic_ops.geodetic_operations.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (rule : Gen.iso19111.geodetic_ops.BallparkRule) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let source_geographic := (Gen.iso19111.factory.geographic_of (α := α)) source
  let target_geographic := (Gen.iso19111.factory.geographic_of (α := α)) target
  match (source_geographic, target_geographic) with
  | (some left, some right) =>
    return (← ((rec' ()).part1.iso19111_geodetic_ops_geographic_to_geographic) source target left right rule)
  | _ =>
    pure ()
  let same_datum := Gen.iso19111.geodetic_ops.BallparkRule.same_datum (α := α) rule
  match ((Gen.iso19111.geodetic_ops.is_geocentric (α := α)) source, (Gen.iso19111.geodetic_ops.is_geocentric (α := α)) target, source_geographic.isSome, target_geographic.isSome) with
  | (true, false, _, true) | (false, true, true, _) =>
    if (same_datum = true) ∨ ((rule = Gen.iso19111.geodetic_ops.BallparkRule.Forced) ∧ (((Gen.iso19111.equiv.same_geodetic_datum (α := α)) source target) = true)) then
      let t'1 ← (Gen.iso19111.geodetic_ops.geographic_geocentric_conversion (α := α)) source target
      let operation := t'1
      return #[Gen.iso19111.model.CoordinateOperation.Conversion operation]
    ((rec' ()).part1.iso19111_geodetic_ops_geographic_geocentric_different_datum) source target rule
  | (true, true, _, _) =>
    let t'2 ← (Gen.iso19111.geodetic_ops.geocentric_translation (α := α)) source target rule
    return #[Gen.iso19111.model.CoordinateOperation.Transformation t'2]
  | _ =>
    return #[]

@[nospecialize] def Gen.iso19111.geodetic_ops.geographic_geocentric_different_datum.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (rule : Gen.iso19111.geodetic_ops.BallparkRule) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  if ¬ (((Gen.iso19111.geodetic_ops.is_geocentric (α := α)) source) = true) then
    let t'1 ← ((rec' ()).part1.iso19111_geodetic_ops_geographic_geocentric_different_datum) target source rule
    let reverse := t'1
    return reverse.map (Gen.iso19111.model.CoordinateOperation.inverse (α := α))
  let t'2 ← (Gen.iso19111.geodetic_ops.geocentric_intermediate (α := α)) source
  let intermediate := t'2
  let t'3 ← (Gen.iso19111.geodetic_ops.geographic_geocentric_conversion (α := α)) source intermediate
  let first := Gen.iso19111.model.CoordinateOperation.Conversion t'3
  let mut found : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  let t'4 ← ((rec' ()).part1.iso19111_geodetic_ops_geodetic_operations) intermediate target rule
  for second in t'4 do
    found := found.push (((rec' ()).part0.iso19111_compound_compute_metadata_unchecked) #[first, second])
  return found

@[nospecialize] def Gen.iso19111.geodetic_ops.geographic_to_geographic.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (left : (Gen.iso19111.model.GeographicCRS α)) (right : (Gen.iso19111.model.GeographicCRS α)) (rule : Gen.iso19111.geodetic_ops.BallparkRule) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let some offset := (Gen.iso19111.geodetic_ops.prime_meridian_offset (α := α)) source target
    | return #[]
  let name := (Gen.iso19111.geodetic_ops.transformation_name (α := α)) (Gen.iso19111.model.Crs.name (α := α) source) (Gen.iso19111.model.Crs.name (α := α) target)
  let same_datum := Gen.iso19111.geodetic_ops.BallparkRule.same_datum (α := α) rule
  let (source_height, target_height) := ((Gen.iso19111.geodetic_ops.vertical_unit (α := α)) left, (Gen.iso19111.geodetic_ops.vertical_unit (α := α)) right)
  let axis_reversal := (Gen.iso19111.geodetic_ops.axis_reversal_between (α := α)) left right
  if ((Num.abs (source_height - target_height)) > (Num.epsilon : α)) ∧ (((Gen.iso19111.geodetic_ops.same_ellipsoid (α := α)) source target) = true) then
    if (Num.eq (Gen.iso19111.model.Measure.value' (α := α) offset) (0.0 : α)) ∧ (¬ (axis_reversal = true)) then
      if Num.eq target_height (0.0 : α) then
        throw (Gen.iso19111.model.FactoryError.Invalid "Conversion factor of target unit is 0")
      let t'1 ← (Gen.iso19111.model.Conversion.create_change_vertical_unit (α := α)) (Gen.iso19111.buildop.OpProps.name' (α := α) (Gen.iso19111.buildop.OpProps.new (α := α)) name) (source_height / target_height)
      let conversion := Gen.iso19111.model.Conversion.with_endpoints (α := α) t'1 source target
      return #[Gen.iso19111.model.CoordinateOperation.Conversion conversion]
    let t'2 ← (Gen.iso19111.geodetic_ops.geodetic_proj_based (α := α)) source target
    return #[Gen.iso19111.model.CoordinateOperation.Transformation t'2]
  if (same_datum = true) ∧ (axis_reversal = true) then
    let t'3 ← (Gen.iso19111.geodetic_ops.axis_order_change (α := α)) source target left right
    return #[t'3]
  let (source_pm, target_pm) := ((Gen.iso19111.geodetic_ops.prime_meridian_si (α := α)) source, (Gen.iso19111.geodetic_ops.prime_meridian_si (α := α)) target)
  let mut t'4 : (Array (Gen.iso19111.model.CoordinateOperation α)) := default
  if (((Gen.iso19111.geodetic_ops.same_ellipsoid (α := α)) source target) = true) ∧ (¬ Num.eq source_pm target_pm) then
    let t'5 ← (Gen.iso19111.geodetic_ops.longitude_rotation (α := α)) name source target offset
    t'4 := #[Gen.iso19111.model.CoordinateOperation.Transformation t'5]
  else
    if (Num.eq source_pm (0.0 : α)) ∧ (¬ Num.eq target_pm (0.0 : α)) then
      let t'6 ← (Gen.iso19111.geodetic_ops.altered_prime_meridian (α := α)) target source right
      let mut altered := t'6
      altered := ({ altered with identified := ({ altered.identified with domains := #[Gen.iso19111.factory.world_extent (α := α)] } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.GeographicCRS α))
      let intermediate := Gen.iso19111.model.Crs.Geographic altered
      let intermediate_name := Gen.iso19111.model.Crs.name (α := α) intermediate
      let t'7 ← (Gen.iso19111.geodetic_ops.geographic_offset (α := α)) source intermediate rule
      let t'8 ← (Gen.iso19111.geodetic_ops.longitude_rotation (α := α)) ((Gen.iso19111.geodetic_ops.transformation_name (α := α)) (Gen.iso19111.model.Crs.name (α := α) source) intermediate_name) intermediate target offset
      t'4 := #[Gen.iso19111.model.CoordinateOperation.Transformation t'7, Gen.iso19111.model.CoordinateOperation.Transformation t'8]
    else
      if ¬ Num.eq source_pm target_pm then
        let t'9 ← (Gen.iso19111.geodetic_ops.altered_prime_meridian (α := α)) source target left
        let intermediate := Gen.iso19111.model.Crs.Geographic t'9
        let intermediate_name := Gen.iso19111.model.Crs.name (α := α) intermediate
        let t'10 ← (Gen.iso19111.geodetic_ops.longitude_rotation (α := α)) ((Gen.iso19111.geodetic_ops.transformation_name (α := α)) (Gen.iso19111.model.Crs.name (α := α) source) intermediate_name) source intermediate offset
        let t'11 ← (Gen.iso19111.geodetic_ops.geographic_offset (α := α)) intermediate target rule
        t'4 := #[Gen.iso19111.model.CoordinateOperation.Transformation t'10, Gen.iso19111.model.CoordinateOperation.Transformation t'11]
      else
        let t'12 ← (Gen.iso19111.geodetic_ops.geographic_offset (α := α)) source target rule
        t'4 := #[Gen.iso19111.model.CoordinateOperation.Transformation t'12]
  let steps := t'4
  if (Int.ofNat steps.size) = (1 : Int) then
    return steps
  return #[((rec' ()).part0.iso19111_compound_compute_metadata_unchecked) steps]

@[nospecialize] def Gen.iso19111.geodetic_ops.spherical_planetocentric_operations.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) := do
  let Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Spherical spherical) := source
    | return #[]
  if (((Gen.iso19111.factory.geographic_of (α := α)) target).isSome = true) ∧ (((Gen.iso19111.equiv.same_geodetic_datum (α := α)) source target) = true) then
    let t'2 ← (Gen.iso19111.geodetic_ops.geographic_geocentric_conversion (α := α)) source target
    return #[Gen.iso19111.model.CoordinateOperation.Conversion t'2]
  let t'3 ← (Gen.iso19111.model.GeographicCRS.create (α := α)) (spherical.identified.name ++ " (geographic)") spherical.datum spherical.ensemble ((Gen.iso19111.model.EllipsoidalCS.create_latitude_longitude (α := α)) (Gen.iso19111.model.UnitOfMeasure.degree (α := α)))
  let intermediate := Gen.iso19111.model.Crs.Geographic t'3
  let t'4 ← (Gen.iso19111.geodetic_ops.geographic_geocentric_conversion (α := α)) source intermediate
  let first := Gen.iso19111.model.CoordinateOperation.Conversion t'4
  let mut t'5 : (Array (Gen.iso19111.model.CoordinateOperation α)) := default
  let t'6 := target
  match t'6 with
  | Gen.iso19111.model.Crs.Projected projected =>
    if ((Gen.iso19111.model.Crs.is_equivalent_to (α := α) source (Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) projected))) = true) then
      t'5 := #[Gen.iso19111.model.CoordinateOperation.Conversion (Gen.iso19111.model.Conversion.with_endpoints (α := α) (Gen.iso19111.model.ProjectedCRS.deriving_conversion (α := α) projected) intermediate target)]
    else
      match t'6 with
      | _ =>
        let t'9 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory intermediate target context
        t'5 := t'9
  | _ =>
    match t'6 with
    | _ =>
      let t'11 ← (rec' ()).part1.iso19111_factory_CoordinateOperationFactory_create_candidates factory intermediate target context
      t'5 := t'11
  let seconds := t'5
  return seconds.map (fun (second : (Gen.iso19111.model.CoordinateOperation α)) => ((rec' ()).part0.iso19111_compound_compute_metadata_unchecked) #[first, second])

@[nospecialize] def Gen.iso19111.json.authority_crs.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (db : (Gen.iso19111.factory.DatabaseContext α)) (authority : String) (version : String) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  match (rec' ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_reference_system ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db authority) code with
  | .ok crs =>
    return crs
  | .error error =>
    if (version.isEmpty = true) ∨ (version = "0") then
      for versioned in Gen.iso19111.factory.DatabaseContext.versioned_authorities_from_name (α := α) db authority do
        match (rec' ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_reference_system ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db versioned) code with
        | .ok crs =>
          return crs
        | _ =>
          pure ()
      throw error
    let some versioned := Gen.iso19111.factory.DatabaseContext.versioned_authority (α := α) db authority version
      | throw error
    (rec' ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_reference_system ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db versioned) code

@[nospecialize] def Gen.iso19111.json.compound_of_names.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Option (Gen.iso19111.model.Crs α)) := do
  let parts := Rs.split text (Rs.pStr " + ")
  let t'1 := parts
  if ¬ ((t'1.size = 2)) then
    return (← none)
  let left := Rs.idx t'1 0
  let right := Rs.idx t'1 1
  let t'2 ← (((rec' ()).part1.iso19111_json_crs_of_compound_name) left db).toOption.join
  let first := t'2
  let t'3 ← (((rec' ()).part1.iso19111_json_crs_of_compound_name) right db).toOption.join
  let second := t'3
  let name := (Gen.iso19111.model.Crs.name (α := α) first) ++ " + " ++ (Gen.iso19111.model.Crs.name (α := α) second)
  Option.map Gen.iso19111.model.Crs.Compound ((Gen.iso19111.model.CompoundCRS.of_text (α := α)) name #[first, second]).toOption

@[nospecialize] def Gen.iso19111.json.concatenated_operation_from_urn.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateOperation α)) := do
  let items : (Array String) := Rs.split ((Rs.stripPrefix text (Rs.pStr "urn:ogc:def:coordinateOperation,")).getD default) (Rs.pChar ',')
  let mut operations : (Array (Gen.iso19111.model.CoordinateOperation α)) := #[]
  for item in items do
    let parts := Rs.split item (Rs.pChar ':')
    let t'1 := parts
    if ¬ ((t'1.size = 4)) then
      throw (Gen.iso19111.model.FactoryError.Format (item ++ ": not a coordinateOperation URN item"))
    let kind := Rs.idx t'1 0
    let authority := Rs.idx t'1 1
    let version := Rs.idx t'1 2
    let code := Rs.idx t'1 3
    if (kind ≠ "coordinateOperation") ∨ (¬ (version.isEmpty = true)) then
      throw (Gen.iso19111.model.FactoryError.Format (item ++ ": not a coordinateOperation URN item"))
    let t'2 ← ((Gen.iso19111.json.read_urn_object (α := α)) db authority "" (fun (factory : (Gen.iso19111.factory.AuthorityFactory α)) => (rec' ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_operation factory code Gen.iso19111.factory.AlternativeGridNames.Proj) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateOperation α)))
    operations := operations.push t'2
  for pair in Rs.windowsA operations (2 : Int) do
    match (Gen.iso19111.model.CoordinateOperation.target_crs (α := α) (Rs.idx pair (0 : Int)), Gen.iso19111.model.CoordinateOperation.source_crs (α := α) (Rs.idx pair (1 : Int))) with
    | (some reached, some left) =>
      if ¬ (((Gen.iso19111.wkt_import.are_more_or_less_equivalent (α := α)) left reached) = true) then
        throw (Gen.iso19111.model.FactoryError.Format "Inconsistent chaining of CRS in operations")
    | _ =>
      pure ()
  let context := (Gen.iso19111.factory.CoordinateOperationContext.create (α := α)) db ""
  Rs.okOr (((rec' ()).part0.iso19111_compound_compute_metadata) operations context) (Gen.iso19111.model.FactoryError.Format "the operations of the URN do not meet")

@[nospecialize] def Gen.iso19111.json.create_from_user_input.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) :=
  ((rec' ()).part1.iso19111_json_create_from_user_input_with_init_rules) text db Gen.iso19111.json.InitRules.Iso19111

@[nospecialize] def Gen.iso19111.json.create_from_user_input_with_init_rules.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)) (rules : Gen.iso19111.json.InitRules) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) :=
  ((rec' ()).part1.iso19111_json_create_from_user_input_with_optional_database) text (some db) rules

@[nospecialize] def Gen.iso19111.json.create_from_user_input_with_optional_database.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (text : String) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) (rules : Gen.iso19111.json.InitRules) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  let t'1 ← ((rec' ()).part2.iso19111_json_read_user_object) text db rules
  match t'1 with
  | Gen.iso19111.json.UserObject.Crs crs =>
    return crs
  | _ =>
    throw (Gen.iso19111.model.FactoryError.Invalid (text ++ ": not a coordinate reference system"))

@[nospecialize] def Gen.iso19111.json.crs_from_authority_code.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Crs α))) := do
  if (Rs.contains text (Rs.pAny #[' ', '\t'])) = true then
    return none
  let tokens := Rs.split text (Rs.pChar ':')
  if (Int.ofNat tokens.size) = (2 : Int) then
    let factory := (Gen.iso19111.factory.AuthorityFactory.create (α := α)) db (Rs.idx tokens (0 : Int))
    match (rec' ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_reference_system factory (Rs.idx tokens (1 : Int)) with
    | .ok crs =>
      return some crs
    | _ =>
      pure ()
    if ((Rs.eqIgnoreCase (Rs.idx tokens (0 : Int)) "EPSG") = true) ∧ ((Rs.idx tokens (1 : Int)) = "102100") then
      match (rec' ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_reference_system ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db "ESRI") "102100" with
      | .ok crs =>
        return some crs
      | _ =>
        pure ()
    for versioned in Gen.iso19111.factory.DatabaseContext.versioned_authorities_from_name (α := α) db (Rs.idx tokens (0 : Int)) do
      let versioned_factory := (Gen.iso19111.factory.AuthorityFactory.create (α := α)) db versioned
      match (rec' ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_reference_system versioned_factory (Rs.idx tokens (1 : Int)) with
      | .ok crs =>
        return some crs
      | _ =>
        pure ()
    let t'1 ← Gen.iso19111.factory.DatabaseContext.authorities (α := α) db
    for candidate in t'1 do
      if ¬ ((Rs.eqIgnoreCase candidate (Rs.idx tokens (0 : Int))) = true) then
        continue
      let candidate_factory := (Gen.iso19111.factory.AuthorityFactory.create (α := α)) db candidate
      match (rec' ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_reference_system candidate_factory (Rs.idx tokens (1 : Int)) with
      | .ok crs =>
        return some crs
      | .error error =>
        let parts := Rs.split (Rs.idx tokens (1 : Int)) (Rs.pChar '+')
        let t'2 := parts
        let part__3 := t'2
        if ((part__3.size = 2)) then
          let first := Rs.idx part__3 0
          let second := Rs.idx part__3 1
          let t'4 ← ((rec' ()).part1.iso19111_json_implicit_compound) db candidate_factory first candidate_factory second
          return some t'4
        else
          match t'2 with
          | _ =>
            throw error
    let parts := Rs.split (Rs.idx tokens (1 : Int)) (Rs.pChar '+')
    if (Int.ofNat parts.size) = (2 : Int) then
      let t'6 ← ((rec' ()).part1.iso19111_json_implicit_compound) db factory (Rs.idx parts (0 : Int)) factory (Rs.idx parts (1 : Int))
      return some t'6
    throw ((Gen.iso19111.model.FactoryError.missing (α := α)) "CRS" (Rs.idx tokens (0 : Int)) (Rs.idx tokens (1 : Int)))
  if (Int.ofNat tokens.size) = (3 : Int) then
    let center := Rs.split (Rs.idx tokens (1 : Int)) (Rs.pChar '+')
    if (Int.ofNat center.size) = (2 : Int) then
      let first := (Gen.iso19111.factory.AuthorityFactory.create (α := α)) db (Rs.idx tokens (0 : Int))
      let second := (Gen.iso19111.factory.AuthorityFactory.create (α := α)) db (Rs.idx center (1 : Int))
      let t'7 ← ((rec' ()).part1.iso19111_json_implicit_compound) db first (Rs.idx center (0 : Int)) second (Rs.idx tokens (2 : Int))
      return some t'7
  return none

@[nospecialize] def Gen.iso19111.json.crs_from_init_text.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (text : String) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) (rules : Gen.iso19111.json.InitRules) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  let (title, rest) := (Gen.iso19111.json.split_title (α := α)) text
  let text'1 := rest
  let mut init' : (Option String) := none
  let mut over := false
  let mut significant := false
  for word in Rs.words text'1 do
    let word'2 := (Rs.stripPrefix word (Rs.pChar '+')).getD word
    match Rs.stripPrefix word'2 (Rs.pStr "init=") with
    | some name =>
      init' := some name
    | _ =>
      if word'2 = "over" then
        over := true
      else
        if ¬ ((match word'2 with | "no_defs" | "wktext" | "type=crs" => true | _ => false) = true) then
          significant := true
  let t'3 ← Rs.okOr init' (Gen.iso19111.model.FactoryError.Format (text'1 ++ ": no init= step"))
  let name := t'3
  let t'4 ← Rs.okOr (Rs.splitOnce name (Rs.pChar ':')) (Gen.iso19111.model.FactoryError.Format ("init=" ++ name ++ ": no authority"))
  let (authority, code) := t'4
  let authority'5 := Rs.upper authority
  if ¬ ((match authority'5 with | "EPSG" | "IGNF" => true | _ => false) = true) then
    throw (Gen.iso19111.model.FactoryError.Unsupported ("init=" ++ name ++ ": only the EPSG and IGNF codes are read (no init file)"))
  if rules = Gen.iso19111.json.InitRules.Iso19111 then
    throw (Gen.iso19111.model.FactoryError.Format "init=epsg:/init=IGNF: syntax not supported in non-PROJ4 emulation mode")
  let t'6 ← (Gen.iso19111.json.require_database (α := α)) db
  let t'7 ← ((rec' ()).part1.iso19111_json_create_from_user_input) (authority'5 ++ ":" ++ code) t'6
  let crs := t'7
  if significant = true then
    let t'8 ← (Gen.iso19111.json.require_database (α := α)) db
    return (← ((rec' ()).part1.iso19111_json_crs_from_init_with_parameters) text'1 title crs t'8)
  match crs with
  | Gen.iso19111.model.Crs.Geographic geographic =>
    let cs := (let t'10 := Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic); (let part__11 := t'10; if ((part__11.size = 3)) then (let height := Rs.idx part__11 2; (Gen.iso19111.model.EllipsoidalCS.create_longitude_latitude_height (α := α)) (Gen.iso19111.model.UnitOfMeasure.degree (α := α)) (Gen.iso19111.model.Axis.unit' (α := α) height)) else (match t'10 with | _ => (Gen.iso19111.model.EllipsoidalCS.create_longitude_latitude (α := α)) (Gen.iso19111.model.UnitOfMeasure.degree (α := α)))))
    let name'12 := title.getD geographic.identified.name
    let t'13 ← (Gen.iso19111.model.GeographicCRS.create (α := α)) name'12 (Gen.iso19111.model.GeographicCRS.datum' (α := α) geographic) (Gen.iso19111.model.GeographicCRS.datum_ensemble (α := α) geographic) cs
    let mut rebuilt := t'13
    rebuilt := ({ rebuilt with identified := ({ rebuilt.identified with domains := geographic.identified.domains } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.GeographicCRS α))
    rebuilt := ({ rebuilt with identified := ({ rebuilt.identified with over := over } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.GeographicCRS α))
    return Gen.iso19111.model.Crs.Geographic rebuilt
  | Gen.iso19111.model.Crs.Projected projected =>
    let south_oriented := decide ((Gen.iso19111.model.OperationMethod.name' (α := α) (Gen.iso19111.model.Conversion.method' (α := α) (Gen.iso19111.model.ProjectedCRS.deriving_conversion (α := α) projected))) = "Transverse Mercator (South Orientated)")
    let some first := Rs.getO (Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.ProjectedCRS.coordinate_system' (α := α) projected)) 0
      | return Gen.iso19111.model.Crs.Projected projected
    if south_oriented = true then
      return Gen.iso19111.model.Crs.Projected projected
    let name'16 := title.getD projected.identified.name
    let mut rebuilt := (Gen.iso19111.model.ProjectedCRS.create (α := α)) name'16 (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) projected) (Gen.iso19111.model.ProjectedCRS.deriving_conversion (α := α) projected) ((Gen.iso19111.model.CartesianCS.create_easting_northing (α := α)) (Gen.iso19111.model.Axis.unit' (α := α) first))
    rebuilt := ({ rebuilt with identified := ({ rebuilt.identified with domains := projected.identified.domains } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.ProjectedCRS α))
    rebuilt := ({ rebuilt with identified := ({ rebuilt.identified with over := over } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.ProjectedCRS α))
    return Gen.iso19111.model.Crs.Projected rebuilt
  | other =>
    return other

@[nospecialize] def Gen.iso19111.json.crs_from_init_with_parameters.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (text : String) (title : (Option String)) (crs : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  let mut expanded := (Option.map (fun (title'1 : String) => "+title=" ++ title'1) title).getD ((fun (_ : Unit) => "") ())
  for word in Rs.words text do
    let word'2 := (Rs.stripPrefix word (Rs.pChar '+')).getD word
    if ((Rs.startsWith word'2 (Rs.pStr "init=")) = true) ∨ ((Rs.startsWith word'2 (Rs.pStr "title=")) = true) then
      continue
    if ¬ (expanded.isEmpty = true) then
      expanded := expanded.push ' '
    expanded := expanded.push '+'
    expanded := expanded ++ word'2
  expanded := expanded.push ' '
  let t'3 ← Gen.iso19111.model.Crs.export_to_proj_string (α := α) crs
  expanded := expanded ++ t'3
  ((rec' ()).part2.iso19111_projstring_create_crs_from_proj_string_with_database) expanded db

@[nospecialize] def Gen.iso19111.json.crs_from_urn.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Crs α))) := do
  if (Rs.startsWith text (Rs.pStr "urn:ogc:def:crs,")) = true then
    return (← Except.map some (((rec' ()).part1.iso19111_json_crs_from_urn_combination) text db))
  if (Rs.contains text (Rs.pChar ' ')) = true then
    return none
  let tokens := Rs.split text (Rs.pChar ':')
  if ((Int.ofNat tokens.size) = (7 : Int)) ∧ ((Rs.eqIgnoreCase (Rs.idx tokens (0 : Int)) "urn") = true) then
    let kind := if (Rs.idx tokens (3 : Int)) = "CRS" then "crs" else (Rs.idx tokens (3 : Int))
    return (← Except.map some (((rec' ()).part1.iso19111_json_crs_from_urn_part) db kind (Rs.idx tokens (4 : Int)) (Rs.idx tokens (5 : Int)) (Rs.idx tokens (6 : Int))))
  if (((Int.ofNat tokens.size) = (6 : Int)) ∧ ((Rs.idx tokens (0 : Int)) = "urn")) ∧ ((Rs.idx tokens (2 : Int)) ≠ "def") then
    return (← Except.map some (((rec' ()).part1.iso19111_json_crs_from_urn_part) db (Rs.idx tokens (2 : Int)) (Rs.idx tokens (3 : Int)) (Rs.idx tokens (4 : Int)) (Rs.idx tokens (5 : Int))))
  if ((Int.ofNat tokens.size) = (6 : Int)) ∧ ((Rs.idx tokens (0 : Int)) = "urn") then
    return (← Except.map some (((rec' ()).part1.iso19111_json_crs_from_urn_part) db (Rs.idx tokens (3 : Int)) (Rs.idx tokens (4 : Int)) "" (Rs.idx tokens (5 : Int))))
  return none

@[nospecialize] def Gen.iso19111.json.crs_from_urn_combination.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  let parts := Rs.split text (Rs.pChar ',')
  if ((((Int.ofNat parts.size) = (4 : Int)) ∧ ((Rs.startsWith (Rs.idx parts (1 : Int)) (Rs.pStr "crs:")) = true)) ∧ ((Rs.startsWith (Rs.idx parts (2 : Int)) (Rs.pStr "cs:")) = true)) ∧ ((Rs.startsWith (Rs.idx parts (3 : Int)) (Rs.pStr "coordinateOperation:")) = true) then
    return (← ((rec' ()).part1.iso19111_json_crs_from_urn_derived) parts db)
  let mut components : (Array (Gen.iso19111.model.Crs α)) := #[]
  let mut name : String := ""
  for part in Rs.slice parts (1 : Int) (Int.ofNat parts.size) do
    let tokens := Rs.split part (Rs.pChar ':')
    if (Int.ofNat tokens.size) ≠ (4 : Int) then
      throw (Gen.iso19111.model.FactoryError.Format ("invalid crs component: " ++ part))
    if (Rs.idx tokens (0 : Int)) ≠ "crs" then
      throw (Gen.iso19111.model.FactoryError.Format ("unexpected object type: " ++ (Rs.idx tokens (0 : Int))))
    let t'1 ← (rec' ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_reference_system ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db (Rs.idx tokens (1 : Int))) (Rs.idx tokens (3 : Int))
    let crs := t'1
    if ¬ (name.isEmpty = true) then
      name := name ++ " + "
    name := name ++ (Gen.iso19111.model.Crs.name (α := α) crs)
    components := components.push crs
  let t'2 ← (Gen.iso19111.model.CompoundCRS.of_text (α := α)) name components
  return Gen.iso19111.model.Crs.Compound t'2

@[nospecialize] def Gen.iso19111.json.crs_from_urn_derived.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (parts : (Array String)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  let crs_tokens := Rs.split (Rs.idx parts (1 : Int)) (Rs.pChar ':')
  let cs_tokens := Rs.split (Rs.idx parts (2 : Int)) (Rs.pChar ':')
  let op_tokens := Rs.split (Rs.idx parts (3 : Int)) (Rs.pChar ':')
  if (Int.ofNat crs_tokens.size) ≠ (4 : Int) then
    throw (Gen.iso19111.model.FactoryError.Format ("invalid crs component: " ++ (Rs.idx parts (1 : Int))))
  if (Int.ofNat cs_tokens.size) ≠ (4 : Int) then
    throw (Gen.iso19111.model.FactoryError.Format ("invalid cs component: " ++ (Rs.idx parts (2 : Int))))
  if (Int.ofNat op_tokens.size) ≠ (4 : Int) then
    throw (Gen.iso19111.model.FactoryError.Format ("invalid coordinateOperation component: " ++ (Rs.idx parts (3 : Int))))
  let t'1 ← (rec' ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_reference_system ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db (Rs.idx crs_tokens (1 : Int))) (Rs.idx crs_tokens (3 : Int))
  let base := t'1
  let t'2 ← Gen.iso19111.factory.AuthorityFactory.create_coordinate_system (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db (Rs.idx cs_tokens (1 : Int))) (Rs.idx cs_tokens (3 : Int))
  let cs := t'2
  let t'3 ← (rec' ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_operation ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db (Rs.idx op_tokens (1 : Int))) (Rs.idx op_tokens (3 : Int)) Gen.iso19111.factory.AlternativeGridNames.Proj
  let operation := t'3
  let unsupported := fun (_ : Unit) => Gen.iso19111.model.FactoryError.Format "unsupported combination of baseCRS, CS and coordinateOperation for a DerivedCRS"
  let Gen.iso19111.model.CoordinateOperation.Conversion conversion := operation
    | throw (unsupported ())
  let base_name := Gen.iso19111.model.Crs.name (α := α) base
  let geographic := match base with | Gen.iso19111.model.Crs.Geographic geographic | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic geographic) => some geographic | _ => none
  let mut name := base_name
  match geographic with
  | some geographic'4 =>
    if ((Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) geographic'4)).size) = (3 : Int)) ∧ (¬ ((Rs.contains base_name (Rs.pStr "3D")) = true)) then
      name := name ++ " (3D)"
  | _ =>
    pure ()
  name := name ++ " / "
  name := name ++ (Gen.iso19111.model.Conversion.name (α := α) conversion)
  match geographic with
  | some geographic'7 =>
    match cs with
    | Gen.iso19111.model.CoordinateSystem.Cartesian cartesian =>
      return Gen.iso19111.model.Crs.Projected ((Gen.iso19111.model.ProjectedCRS.create (α := α)) name (Gen.iso19111.model.GeodeticCRS.Geographic geographic'7) conversion cartesian)
    | Gen.iso19111.model.CoordinateSystem.Ellipsoidal _ =>
      let t'11 ← (Gen.iso19111.niche.DerivedCRS.create (α := α)) name base conversion cs
      return Gen.iso19111.model.Crs.Derived t'11
    | _ =>
      throw (unsupported ())
  | _ =>
    pure ()
  if ((match base with | Gen.iso19111.model.Crs.Geodetic _ => true | _ => false) = true) ∧ ((match cs with | Gen.iso19111.model.CoordinateSystem.Cartesian _ => true | _ => false) = true) then
    let t'14 ← (Gen.iso19111.niche.DerivedCRS.create (α := α)) name base conversion cs
    return Gen.iso19111.model.Crs.Derived t'14
  match base with
  | Gen.iso19111.model.Crs.Projected projected =>
    return Gen.iso19111.model.Crs.DerivedProjected ((Gen.iso19111.model.DerivedProjectedCRS.create (α := α)) name projected conversion cs)
  | _ =>
    pure ()
  if ((match base with | Gen.iso19111.model.Crs.Vertical _ => true | _ => false) = true) ∧ ((match cs with | Gen.iso19111.model.CoordinateSystem.Vertical _ => true | _ => false) = true) then
    let unit_name : String := (Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => Gen.iso19111.model.UnitOfMeasure.name' (α := α) (Gen.iso19111.model.Axis.unit' (α := α) axis)) (Rs.getO (Gen.iso19111.model.CoordinateSystem.axes (α := α) cs) 0)).getD default
    let name'17 := ((Gen.iso19111.json.vertical_renamed (α := α)) base_name (Gen.iso19111.model.Conversion.method' (α := α) conversion) unit_name).getD name
    let t'18 ← (Gen.iso19111.niche.DerivedCRS.create (α := α)) name'17 base conversion cs
    return Gen.iso19111.model.Crs.Derived t'18
  throw (unsupported ())

@[nospecialize] def Gen.iso19111.json.crs_from_urn_part.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (db : (Gen.iso19111.factory.DatabaseContext α)) (kind : String) (authority : String) (version : String) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  if kind ≠ "crs" then
    throw (Gen.iso19111.model.FactoryError.Format ("unhandled object type: " ++ kind))
  let mut t'1 : Gen.iso19111.model.FactoryError := default
  match (rec' ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_reference_system ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db authority) code with
  | .ok crs =>
    return crs
  | .error error =>
    t'1 := error
  let error := t'1
  if version.isEmpty = true then
    for versioned in Gen.iso19111.factory.DatabaseContext.versioned_authorities_from_name (α := α) db authority do
      match ((rec' ()).part1.iso19111_json_crs_from_urn_part) db kind versioned "" code with
      | .ok crs =>
        return crs
      | _ =>
        pure ()
    throw error
  match Gen.iso19111.factory.DatabaseContext.versioned_authority (α := α) db authority version with
  | some versioned =>
    ((rec' ()).part1.iso19111_json_crs_from_urn_part) db kind versioned "" code
  | none =>
    throw error

@[nospecialize] def Gen.iso19111.json.crs_of_compound_name.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (name : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Crs α))) := do
  for mode in #[Gen.iso19111.factory.NameMatch.Exact, Gen.iso19111.factory.NameMatch.Approximate] do
    let t'1 ← ((rec' ()).part2.iso19111_json_search_object) db name mode #[Gen.iso19111.factory.ObjectType.Crs]
    match t'1 with
    | some (Gen.iso19111.factory.AuthorityObject.Crs crs) =>
      return some crs
    | _ =>
      pure ()
  return none

@[nospecialize] def Gen.iso19111.json.datum_by_name.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (db : (Gen.iso19111.factory.DatabaseContext α)) (name : String) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Datum α))) := do
  let t'1 ← (rec' ()).part1.iso19111_factory_AuthorityFactory_create_objects_from_name ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db "") name #[Gen.iso19111.factory.ObjectType.Datum] Gen.iso19111.factory.NameMatch.Exact (1 : Int)
  let found := t'1
  return found.findSome? (fun (object : (Gen.iso19111.factory.AuthorityObject α)) => match object with | Gen.iso19111.factory.AuthorityObject.Datum datum => some datum | _ => none)

@[nospecialize] def Gen.iso19111.json.ensemble_members_by_name.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (db : (Gen.iso19111.factory.DatabaseContext α)) (name : String) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.Datum α))) := do
  let t'1 ← (rec' ()).part1.iso19111_factory_AuthorityFactory_create_objects_from_name ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db "") name #[Gen.iso19111.factory.ObjectType.DatumEnsemble] Gen.iso19111.factory.NameMatch.Approximate (1 : Int)
  let found := t'1
  return match Rs.getO found 0 with | some (Gen.iso19111.factory.AuthorityObject.DatumEnsemble ensemble) => Gen.iso19111.model.DatumEnsemble.members' (α := α) ensemble | _ => #[]

@[nospecialize] def Gen.iso19111.json.implicit_compound.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (db : (Gen.iso19111.factory.DatabaseContext α)) (first_factory : (Gen.iso19111.factory.AuthorityFactory α)) (first_code : String) (second_factory : (Gen.iso19111.factory.AuthorityFactory α)) (second_code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  let component := (fun (factory : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) => (do
          let t'1 ← (rec' ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_reference_system factory code
          let crs := t'1
          if (match crs with | Gen.iso19111.model.Crs.Compound _ => true | _ => false) = true then
            throw (Gen.iso19111.model.FactoryError.Format "unhandled CRS type: compound")
          return crs))
  let t'2 ← component first_factory first_code
  let horizontal := t'2
  let t'3 ← component second_factory second_code
  let vertical := t'3
  let name := (Gen.iso19111.model.Crs.name (α := α) horizontal) ++ " + " ++ (Gen.iso19111.model.Crs.name (α := α) vertical)
  let is_allowed := (Gen.iso19111.model.may_be_joined (α := α)) horizontal vertical
  let t'4 ← ((rec' ()).part2.iso19111_model_CompoundCRS_create_lax_with_database) name #[horizontal, vertical] (some db)
  let t'5 := t'4
  match t'5 with
  | Gen.iso19111.model.Crs.Compound _ =>
    if (¬ (is_allowed = true)) then
      throw (Gen.iso19111.model.FactoryError.Invalid (Gen.iso19111.model.NOT_ALLOWED_PARTS (α := α) : String))
    else
      match t'5 with
      | crs =>
        return crs
  | _ =>
    match t'5 with
    | crs =>
      return crs

@[nospecialize] def Gen.iso19111.json.import_json_object.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.json.UserObject α)) := do
  let mut t'1 : (Gen.iso19111.json.UserObject α) := default
  match ((rec' ()).part2.iso19111_json_read_create_object_from_json) text (some db) with
  | .ok (Gen.iso19111.json_read.JsonObject.Ellipsoid ellipsoid) =>
    t'1 := Gen.iso19111.json.UserObject.Ellipsoid ellipsoid
  | .ok (Gen.iso19111.json_read.JsonObject.PrimeMeridian meridian) =>
    t'1 := Gen.iso19111.json.UserObject.PrimeMeridian meridian
  | .ok (Gen.iso19111.json_read.JsonObject.GeodeticReferenceFrame datum) =>
    t'1 := Gen.iso19111.json.UserObject.GeodeticDatum datum
  | .ok (Gen.iso19111.json_read.JsonObject.VerticalReferenceFrame datum) =>
    t'1 := Gen.iso19111.json.UserObject.VerticalDatum datum
  | .ok (Gen.iso19111.json_read.JsonObject.DatumEnsemble ensemble) =>
    t'1 := Gen.iso19111.json.UserObject.Ensemble ensemble
  | .ok (Gen.iso19111.json_read.JsonObject.Conversion conversion) =>
    t'1 := Gen.iso19111.json.UserObject.Operation (Gen.iso19111.model.CoordinateOperation.Conversion conversion)
  | .ok (Gen.iso19111.json_read.JsonObject.Transformation transformation) =>
    t'1 := Gen.iso19111.json.UserObject.Operation (Gen.iso19111.model.CoordinateOperation.Transformation transformation)
  | .ok (Gen.iso19111.json_read.JsonObject.Concatenated concatenated) =>
    t'1 := Gen.iso19111.json.UserObject.Operation (Gen.iso19111.model.CoordinateOperation.Concatenated concatenated)
  | .ok (Gen.iso19111.json_read.JsonObject.Crs crs) =>
    t'1 := Gen.iso19111.json.UserObject.Crs crs
  | .ok (Gen.iso19111.json_read.JsonObject.Axis _) | .error _ =>
    match ((rec' ()).part1.iso19111_json_import_user_object) text db with
    | .ok object =>
      t'1 := object
    | .error error =>
      let t'2 ← Except.mapError (fun (_ : Gen.iso19111.model.FactoryError) => error) ((Gen.iso19111.json.lenient_projected_json (α := α)) text db)
      t'1 := Gen.iso19111.json.UserObject.Crs t'2
  let object := t'1
  return object

@[nospecialize] def Gen.iso19111.json.import_ogc_crs_url.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  let some prefix' := (Gen.iso19111.json.OGC_CRS_URL_PREFIXES (α := α) : (Array String)).find? (fun (prefix' : String) => Rs.startsWith text (Rs.pStr prefix'))
    | throw (Gen.iso19111.model.FactoryError.Invalid "invalid OGC CRS URL")
  let rest := Rs.sliceStr text (Rs.slen prefix') (Rs.slen text)
  let parts := Rs.split rest (Rs.pChar '/')
  if ((Option.map (fun (part : String) => Rs.startsWith part (Rs.pStr "-compound?")) (Rs.getO parts 0)).getD false) = true then
    let query := (Option.map (fun ((_, query) : (String × String)) => query) (Rs.splitOnce text (Rs.pChar '?'))).getD ""
    let mut keyed : (Array (Int × String)) := #[]
    for part in Rs.split query (Rs.pChar '&') do
      let some (index, url) := Rs.splitOnce part (Rs.pChar '=')
        | throw (Gen.iso19111.model.FactoryError.Invalid "invalid OGC CRS URL")
      let t'1 ← Except.mapError (fun (_ : Unit) => Gen.iso19111.model.FactoryError.Invalid "invalid OGC CRS URL") (Rs.parseInt 0 (2 ^ 64 - 1) index)
      let index'2 := t'1
      let t'3 := Rs.mapGet keyed index'2
      keyed := Rs.mapPut (some Rs.cmpI) keyed index'2 url
    let mut components : (Array (Gen.iso19111.model.Crs α)) := #[]
    let mut name : String := ""
    for index in Rs.rangeI (1 : Int) ((Int.ofNat keyed.size) + 1) do
      let some url := Rs.mapGet keyed index
        | throw (Gen.iso19111.model.FactoryError.Invalid "invalid OGC CRS URL")
      let t'4 ← ((rec' ()).part1.iso19111_json_import_ogc_crs_url) url db
      let component := t'4
      if ¬ (name.isEmpty = true) then
        name := name ++ " + "
      name := name ++ (Gen.iso19111.model.Crs.name (α := α) component)
      components := components.push component
    let t'5 ← (Gen.iso19111.model.CompoundCRS.of_text (α := α)) name components
    return Gen.iso19111.model.Crs.Compound t'5
  if (Int.ofNat parts.size) < (4 : Int) then
    throw (Gen.iso19111.model.FactoryError.Invalid "invalid OGC CRS URL")
  ((rec' ()).part1.iso19111_json_authority_crs) db (Rs.idx parts (1 : Int)) (Rs.idx parts (2 : Int)) (Rs.idx parts (3 : Int))

@[nospecialize] def Gen.iso19111.json.import_user_object.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.json.UserObject α)) := do
  let t'1 ← Except.mapError Gen.iso19111.model.FactoryError.Invalid ((Gen.crs_text.parse_json (α := α)) text)
  let value := t'1
  let some object := Gen.crs_text.Value.as_object (α := α) value
    | throw ((Gen.iso19111.json.invalid (α := α)) "PROJJSON value is not an object")
  let t'2 ← (Gen.iso19111.json.required_str (α := α)) object "type"
  let type_name := t'2
  let t'3 ← ((rec' ()).part1.iso19111_json_read_crs_of_type) type_name object db
  match t'3 with
  | some crs =>
    return Gen.iso19111.json.UserObject.Crs crs
  | _ =>
    pure ()
  match type_name with
  | "GeodeticReferenceFrame" | "DynamicGeodeticReferenceFrame" =>
    let t'5 ← (Gen.iso19111.json.read_datum (α := α)) object db
    return Gen.iso19111.json.UserObject.GeodeticDatum t'5
  | "ParametricDatum" =>
    let t'7 ← (Gen.iso19111.json.read_parametric_datum (α := α)) object db
    return Gen.iso19111.json.UserObject.ParametricDatum t'7
  | "EngineeringDatum" =>
    let t'9 ← (Gen.iso19111.json.read_engineering_datum (α := α)) object db
    return Gen.iso19111.json.UserObject.EngineeringDatum t'9
  | "TemporalDatum" =>
    let t'11 ← (Gen.iso19111.json.read_temporal_datum (α := α)) object db
    return Gen.iso19111.json.UserObject.TemporalDatum t'11
  | "CoordinateMetadata" =>
    let t'13 ← ((rec' ()).part1.iso19111_json_read_coordinate_metadata) object db
    return Gen.iso19111.json.UserObject.CoordinateMetadata t'13
  | _ =>
    throw ((Gen.iso19111.json.invalid (α := α)) "Unsupported value of \"type\"")

@[nospecialize] def Gen.iso19111.json.object_from_name.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.json.UserObject α))) := do
  let compound := ((rec' ()).part1.iso19111_json_compound_of_names) text db
  let passes := if (Rs.slen text) ≤ (4 : Int) then (2 : Int) else (4 : Int)
  for pass in Rs.rangeI (0 : Int) passes do
    let approximate := decide (pass ≥ (2 : Int))
    let mode := if approximate = true then Gen.iso19111.factory.NameMatch.Approximate else Gen.iso19111.factory.NameMatch.Exact
    let types := if (pass = (0 : Int)) ∨ (pass = (2 : Int)) then #[Gen.iso19111.factory.ObjectType.Crs] else #[Gen.iso19111.factory.ObjectType.Ellipsoid, Gen.iso19111.factory.ObjectType.Datum, Gen.iso19111.factory.ObjectType.DatumEnsemble, Gen.iso19111.factory.ObjectType.CoordinateOperation]
    let t'1 ← ((rec' ()).part2.iso19111_json_search_object) db text mode types
    match t'1 with
    | some object =>
      if (¬ (approximate = true)) ∨ ((Rs.slen ((Gen.iso19111.json.authority_object_name (α := α)) object)) < ((2 : Int) * (Rs.slen text))) then
        return (← Except.map some ((Gen.iso19111.json.user_object_of (α := α)) object))
    | _ =>
      pure ()
    match compound with
    | some crs =>
      if (¬ (approximate = true)) ∨ ((Rs.slen (Gen.iso19111.model.Crs.name (α := α) crs)) < ((2 : Int) * (Rs.slen text))) then
        return some (Gen.iso19111.json.UserObject.Crs crs)
    | _ =>
      pure ()
  return none

@[nospecialize] def Gen.iso19111.json.object_from_urn.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.json.UserObject α))) := do
  if (Rs.startsWith text (Rs.pStr "urn:ogc:def:coordinateOperation,")) = true then
    return (← Except.map (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => some (Gen.iso19111.json.UserObject.Operation operation)) (((rec' ()).part1.iso19111_json_concatenated_operation_from_urn) text db))
  if (Rs.contains text (Rs.pChar ' ')) = true then
    return none
  let tokens := Rs.split text (Rs.pChar ':')
  if (((Int.ofNat tokens.size) ≠ (7 : Int)) ∨ (¬ ((Rs.eqIgnoreCase (Rs.idx tokens (0 : Int)) "urn") = true))) ∨ ((Rs.idx tokens (1 : Int)) ≠ "ogc") then
    return none
  let kind := Rs.idx tokens (3 : Int)
  if ¬ ((match kind with | "datum" | "ensemble" | "meridian" | "ellipsoid" | "coordinateOperation" | "coordinateMetadata" => true | _ => false) = true) then
    return none
  Except.map some ((Gen.iso19111.json.read_urn_object (α := α)) db (Rs.idx tokens (4 : Int)) (Rs.idx tokens (5 : Int)) (fun (factory : (Gen.iso19111.factory.AuthorityFactory α)) => ((rec' ()).part2.iso19111_json_typed_object) factory kind (Rs.idx tokens (6 : Int))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.json.UserObject α)))

@[nospecialize] def Gen.iso19111.json.read_coordinate_metadata.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.coordinate_metadata.CoordinateMetadata α)) := do
  let t'1 ← Rs.okOr (Gen.crs_text.Object.get (α := α) object "crs") ((Gen.iso19111.json.invalid (α := α)) "PROJJSON CoordinateMetadata is missing its crs")
  let crs_value := t'1
  let mut t'2 : (Gen.iso19111.model.Crs α) := default
  match ((rec' ()).part2.iso19111_json_read_read_crs_value) crs_value db with
  | some crs =>
    t'2 := crs
  | none =>
    let t'3 ← Rs.okOr (Gen.crs_text.Value.as_object (α := α) crs_value) ((Gen.iso19111.json.invalid (α := α)) "PROJJSON CoordinateMetadata crs is not an object")
    let crs := t'3
    let t'4 ← ((rec' ()).part1.iso19111_json_read_crs_object) crs db
    t'2 := t'4
  let crs := t'2
  match Gen.crs_text.Object.get (α := α) object "coordinateEpoch" with
  | none =>
    (Gen.iso19111.coordinate_metadata.CoordinateMetadata.create_without_epoch (α := α)) crs
  | some value =>
    let t'5 ← Rs.okOr (Gen.crs_text.Value.as_f64 (α := α) value) ((Gen.iso19111.json.invalid (α := α)) "PROJJSON coordinateEpoch is not a number")
    let epoch := t'5
    ((rec' ()).part0.iso19111_coordinate_metadata_CoordinateMetadata_create) crs epoch db

@[nospecialize] def Gen.iso19111.json.read_crs_object.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  let t'1 ← (Gen.iso19111.json.required_str (α := α)) object "type"
  let type_name := t'1
  let t'2 ← ((rec' ()).part1.iso19111_json_read_crs_of_type) type_name object db
  Rs.okOr t'2 ((Gen.iso19111.json.invalid (α := α)) ("PROJJSON type " ++ type_name ++ " is not a CRS"))

@[nospecialize] def Gen.iso19111.json.read_crs_of_type.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (type_name : String) (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Crs α))) := do
  let mut t'1 : (Gen.iso19111.model.Crs α) := default
  match type_name with
  | "GeographicCRS" =>
    let t'3 ← (Gen.iso19111.json.read_geographic (α := α)) object db
    t'1 := Gen.iso19111.model.Crs.Geographic t'3
  | "ProjectedCRS" =>
    let t'5 ← ((rec' ()).part1.iso19111_json_read_projected_crs) object db
    t'1 := Gen.iso19111.model.Crs.Projected t'5
  | "VerticalCRS" =>
    let t'7 ← (Gen.iso19111.json.read_vertical_crs (α := α)) object db
    t'1 := Gen.iso19111.model.Crs.Vertical t'7
  | "EngineeringCRS" =>
    let t'9 ← (Gen.iso19111.json.read_engineering_crs (α := α)) object db
    t'1 := Gen.iso19111.model.Crs.Engineering t'9
  | "ParametricCRS" =>
    let t'11 ← (Gen.iso19111.json.read_parametric_crs (α := α)) object db
    t'1 := Gen.iso19111.model.Crs.Parametric t'11
  | "TemporalCRS" =>
    let t'13 ← (Gen.iso19111.json.read_temporal_crs (α := α)) object db
    t'1 := Gen.iso19111.model.Crs.Temporal t'13
  | "DerivedProjectedCRS" =>
    let t'15 ← ((rec' ()).part1.iso19111_json_read_derived_projected) object db
    t'1 := Gen.iso19111.model.Crs.DerivedProjected t'15
  | "DerivedGeodeticCRS" | "DerivedGeographicCRS" | "DerivedVerticalCRS" | "DerivedEngineeringCRS" | "DerivedParametricCRS" | "DerivedTemporalCRS" =>
    let t'17 ← ((rec' ()).part1.iso19111_json_read_derived) object db
    t'1 := Gen.iso19111.model.Crs.Derived t'17
  | _ =>
    return none
  let crs := t'1
  return some crs

@[nospecialize] def Gen.iso19111.json.read_derived.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.niche.DerivedCRS α)) := do
  let t'1 ← (Gen.iso19111.json.read_name_id (α := α)) object db
  let t'2 ← (Gen.iso19111.json.child_object (α := α)) object "base_crs"
  let t'3 ← ((rec' ()).part1.iso19111_json_read_crs_object) t'2 db
  let t'4 ← (Gen.iso19111.json.child_object (α := α)) object "conversion"
  let t'5 ← ((rec' ()).part2.iso19111_json_read_user_conversion) t'4 db
  let t'6 ← (Gen.iso19111.json.read_cs_object (α := α)) object
  return ({ identified := t'1, base := t'3, conversion := t'5, coordinate_system := t'6 } : (Gen.iso19111.niche.DerivedCRS α))

@[nospecialize] def Gen.iso19111.json.read_derived_projected.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.DerivedProjectedCRS α)) := do
  let mut t'1 : (Gen.iso19111.model.ProjectedCRS α) := default
  let t'2 ← (Gen.iso19111.json.child_object (α := α)) object "base_crs"
  let t'3 ← ((rec' ()).part1.iso19111_json_read_crs_object) t'2 db
  match t'3 with
  | Gen.iso19111.model.Crs.Projected crs =>
    t'1 := crs
  | _ =>
    throw ((Gen.iso19111.json.invalid (α := α)) "PROJJSON derived projected CRS base is not projected")
  let base := t'1
  let t'4 ← (Gen.iso19111.json.read_name_id (α := α)) object db
  let t'5 ← (Gen.iso19111.json.child_object (α := α)) object "conversion"
  let t'6 ← ((rec' ()).part2.iso19111_json_read_user_conversion) t'5 db
  let t'7 ← (Gen.iso19111.json.read_cs_object (α := α)) object
  return ({ identified := t'4, base := base, conversion := t'6, coordinate_system := t'7 } : (Gen.iso19111.model.DerivedProjectedCRS α))

@[nospecialize] def Gen.iso19111.json.read_projected_crs.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.ProjectedCRS α)) := do
  let mut t'1 : (Gen.iso19111.model.GeodeticCRS α) := default
  let t'2 ← (Gen.iso19111.json.child_object (α := α)) object "base_crs"
  let t'3 ← ((rec' ()).part1.iso19111_json_read_crs_object) t'2 db
  match t'3 with
  | Gen.iso19111.model.Crs.Geographic crs =>
    t'1 := Gen.iso19111.model.GeodeticCRS.Geographic crs
  | Gen.iso19111.model.Crs.Geodetic crs =>
    t'1 := crs
  | _ =>
    throw ((Gen.iso19111.json.invalid (α := α)) "PROJJSON projected CRS base is not geodetic")
  let base := t'1
  let mut t'4 : (Gen.iso19111.model.CartesianCS α) := default
  let t'5 ← (Gen.iso19111.json.read_cs_object (α := α)) object
  match t'5 with
  | Gen.iso19111.model.CoordinateSystem.Cartesian system =>
    t'4 := system
  | _ =>
    throw ((Gen.iso19111.json.invalid (α := α)) "PROJJSON projected CRS coordinate system is not cartesian")
  let coordinate_system := t'4
  let t'6 ← (Gen.iso19111.json.read_name_id (α := α)) object db
  let t'7 ← (Gen.iso19111.json.child_object (α := α)) object "conversion"
  let t'8 ← ((rec' ()).part2.iso19111_json_read_user_conversion) t'7 db
  return ({ identified := t'6, base := base, conversion := t'8, coordinate_system := coordinate_system, implicit_cs := false } : (Gen.iso19111.model.ProjectedCRS α))

@[nospecialize] def Gen.iso19111.json.read_user_conversion.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) := do
  let t'1 ← (Gen.iso19111.json.child_object (α := α)) object "method"
  let method := t'1
  let t'2 ← (Gen.iso19111.json.id_parts (α := α)) method db
  let (code_space, code) := t'2
  let mut parameters : (Array (Gen.iso19111.model.Parameter α)) := #[]
  match (Gen.crs_text.Object.get (α := α) object "parameters").bind (Gen.crs_text.Value.as_array (α := α)) with
  | some items =>
    for item in items do
      let some item'3 := Gen.crs_text.Value.as_object (α := α) item
        | throw ((Gen.iso19111.json.invalid (α := α)) "PROJJSON parameter is not an object")
      let t'5 ← (Gen.iso19111.json.read_parameter (α := α)) item'3 db
      parameters := parameters.push t'5
  | _ =>
    pure ()
  let (t'6, t'7) := (rec' ()).part2.iso19111_json_take_json_interpolation parameters db
  parameters := t'7
  let interpolation := t'6
  let t'8 ← (Gen.iso19111.json.read_name_id (α := α)) object db
  let t'9 ← (Gen.iso19111.json.required_str (α := α)) method "name"
  return ({ source_epoch := none, target_epoch := none, identified := t'8, method := (Gen.iso19111.model.OperationMethod.named_code (α := α)) t'9 code_space code, parameters := parameters, source := none, target := none, version := none, inverted := false, interpolation := interpolation } : (Gen.iso19111.model.Conversion α))

@[nospecialize] def Gen.iso19111.json.read_user_object.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (text : String) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) (rules : Gen.iso19111.json.InitRules) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.json.UserObject α)) := do
  let text'1 := Rs.trim text
  if (Rs.startsWith text'1 (Rs.pChar '{')) = true then
    let t'2 ← (Gen.iso19111.json.require_database (α := α)) db
    return (← ((rec' ()).part1.iso19111_json_import_json_object) text'1 t'2)
  let t'3 ← (Gen.iso19111.json.crs_from_ogc_auto (α := α)) text'1
  match t'3 with
  | some crs =>
    return Gen.iso19111.json.UserObject.Crs crs
  | _ =>
    pure ()
  if ((Gen.iso19111.json.opens_as_wkt (α := α)) text'1) = true then
    return (← ((rec' ()).part2.iso19111_json_wkt_user_object) text'1 db)
  if ((((Gen.iso19111.json.is_proj_string_text (α := α)) text'1) = true) ∧ ((Rs.contains text'1 (Rs.pStr "init=")) = true)) ∧ (¬ (((Gen.iso19111.json.has_proj_step (α := α)) text'1) = true)) then
    return (← Except.map Gen.iso19111.json.UserObject.Crs (((rec' ()).part1.iso19111_json_crs_from_init_text) text'1 db rules))
  let bare := (Rs.stripPrefix text'1 (Rs.pChar '+')).getD text'1
  if (((Rs.startsWith bare (Rs.pStr "proj=")) = true) ∨ ((Rs.contains text'1 (Rs.pStr " +proj=")) = true)) ∨ ((Rs.contains text'1 (Rs.pStr " proj=")) = true) then
    return (← Except.map Gen.iso19111.json.UserObject.Crs (match db with | some db'4 => ((rec' ()).part2.iso19111_projstring_create_crs_from_proj_string_with_database) text'1 db'4 | none => ((rec' ()).part2.iso19111_projstring_create_crs_from_proj_string) text'1))
  match db with
  | some db'5 =>
    if ((Gen.iso19111.json.is_ogc_crs_url (α := α)) text'1) = true then
      return (← Except.map Gen.iso19111.json.UserObject.Crs (((rec' ()).part1.iso19111_json_import_ogc_crs_url) text'1 db'5))
    let t'7 ← ((rec' ()).part1.iso19111_json_crs_from_authority_code) text'1 db'5
    match t'7 with
    | some crs =>
      return Gen.iso19111.json.UserObject.Crs crs
    | _ =>
      pure ()
    let t'8 ← ((rec' ()).part1.iso19111_json_object_from_urn) text'1 db'5
    match t'8 with
    | some object =>
      return object
    | _ =>
      pure ()
    let t'9 ← ((rec' ()).part1.iso19111_json_crs_from_urn) text'1 db'5
    match t'9 with
    | some crs =>
      return Gen.iso19111.json.UserObject.Crs crs
    | _ =>
      pure ()
    if ¬ (((Gen.iso19111.json.opens_as_wkt (α := α)) (Rs.trimStart text'1)) = true) then
      let t'10 ← ((rec' ()).part1.iso19111_json_object_from_name) text'1 db'5
      match t'10 with
      | some object =>
        return object
      | _ =>
        pure ()
      throw (Gen.iso19111.model.FactoryError.Format (Gen.iso19111.json.UNRECOGNIZED_USER_INPUT (α := α) : String))
  | _ =>
    pure ()
  ((rec' ()).part2.iso19111_json_wkt_user_object) text'1 db

@[nospecialize] def Gen.iso19111.json.search_object.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (db : (Gen.iso19111.factory.DatabaseContext α)) (name : String) (mode : Gen.iso19111.factory.NameMatch) (types : (Array Gen.iso19111.factory.ObjectType)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.factory.AuthorityObject α))) := do
  let t'1 ← (rec' ()).part1.iso19111_factory_AuthorityFactory_create_objects_from_name ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db "") name types mode (10 : Int)
  let mut found := t'1
  if (Int.ofNat found.size) ≤ (1 : Int) then
    let t'2 := found.back?
    found := found.pop
    return t'2
  if (let part__3 := types; if ((part__3.size = 1) ∧ ((match Rs.idx part__3 0 with | Gen.iso19111.factory.ObjectType.Crs => true | _ => false) = true)) then true else (match types with | _ => false)) = true then
    for dimension in #[(2 : Int), (3 : Int)] do
      let geographic := (found.findIdx? (fun (object : (Gen.iso19111.factory.AuthorityObject α)) => match object with | Gen.iso19111.factory.AuthorityObject.Crs crs => (if (((Gen.iso19111.json.geographic_dimension (α := α)) crs) = (some dimension)) then true else (match object with | _ => false)) | _ => (match object with | _ => false))).map Int.ofNat
      match geographic with
      | some index =>
        let t'5 := index
        let t'6 := Rs.idx found t'5
        found := (Rs.setIdx found t'5 (Rs.idx found (Int.ofNat found.size - 1))).pop
        return some t'6
      | _ =>
        pure ()
  for comparison in #[Gen.iso19111.equiv.NameComparison.Exact, Gen.iso19111.equiv.NameComparison.BiggerDifferences] do
    let equivalent := ((found.mapIdx fun k x => ((k : Int), x)).filter (fun ((_, object) : (Int × (Gen.iso19111.factory.AuthorityObject α))) => (Gen.iso19111.equiv.equivalent_name_with (α := α)) ((Gen.iso19111.json.authority_object_name (α := α)) object) name comparison)).map (fun ((index, _) : (Int × (Gen.iso19111.factory.AuthorityObject α))) => index)
    let t'8 := equivalent
    let part__9 := t'8
    if ((part__9.size = 1)) then
      let only := Rs.idx part__9 0
      let t'10 := only
      let t'11 := Rs.idx found t'10
      found := (Rs.setIdx found t'10 (Rs.idx found (Int.ofNat found.size - 1))).pop
      return some t'11
    else
      match t'8 with
      | _ =>
        pure ()
  let names := found.map (Gen.iso19111.json.authority_object_name (α := α))
  throw (Gen.iso19111.model.FactoryError.Invalid ("several objects matching this name: " ++ (Rs.join names ", ")))

@[nospecialize] def Gen.iso19111.json.take_json_interpolation.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (parameters : (Array (Gen.iso19111.model.Parameter α))) (db : (Gen.iso19111.factory.DatabaseContext α)) : ((Option (Gen.iso19111.model.Crs α)) × (Array (Gen.iso19111.model.Parameter α))) := Id.run do
  let mut parameters := parameters
  let some t'1 := (parameters.findIdx? (fun (parameter : (Gen.iso19111.model.Parameter α)) => (let named := match Gen.iso19111.model.Parameter.name' (α := α) parameter with | "EPSG code for Interpolation CRS" | "EPSG code for Horizontal CRS" => true | _ => false; let coded := (decide ((Gen.iso19111.model.Parameter.code_space' (α := α) parameter) = "EPSG")) && (match Gen.iso19111.model.Parameter.code' (α := α) parameter with | "1048" | "1037" => true | _ => false); named || coded))).map Int.ofNat
    | return (none, parameters)
  let index := t'1
  let Gen.iso19111.model.ParameterValue.Integer code := Gen.iso19111.model.Parameter.value' (α := α) (Rs.idx parameters index)
    | return (none, parameters)
  let some t'3 := ((rec' ()).part1.iso19111_factory_AuthorityFactory_create_geographic_crs ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db "EPSG") (toString code)).toOption
    | return (none, parameters)
  let crs := t'3
  let t'4 := index
  let t'5 := Rs.idx parameters t'4
  parameters := parameters.eraseIdxIfInBounds t'4.toNat
  return (some (Gen.iso19111.model.Crs.Geographic crs), parameters)

@[nospecialize] def Gen.iso19111.json.typed_object.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (factory : (Gen.iso19111.factory.AuthorityFactory α)) (kind : String) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.json.UserObject α)) := do
  let mut t'1 : (Gen.iso19111.json.UserObject α) := default
  match kind with
  | "datum" =>
    let t'3 ← Gen.iso19111.factory.AuthorityFactory.create_datum (α := α) factory code
    match t'3 with
    | Gen.iso19111.model.Datum.Geodetic frame =>
      t'1 := Gen.iso19111.json.UserObject.GeodeticDatum frame
    | Gen.iso19111.model.Datum.Vertical frame =>
      t'1 := Gen.iso19111.json.UserObject.VerticalDatum frame
    | Gen.iso19111.model.Datum.Engineering datum =>
      t'1 := Gen.iso19111.json.UserObject.EngineeringDatum datum
  | "ensemble" =>
    let t'5 ← Gen.iso19111.factory.AuthorityFactory.create_datum_ensemble (α := α) factory code
    t'1 := Gen.iso19111.json.UserObject.Ensemble t'5
  | "meridian" =>
    let t'7 ← Gen.iso19111.factory.AuthorityFactory.create_prime_meridian (α := α) factory code
    t'1 := Gen.iso19111.json.UserObject.PrimeMeridian t'7
  | "ellipsoid" =>
    let t'9 ← Gen.iso19111.factory.AuthorityFactory.create_ellipsoid (α := α) factory code
    t'1 := Gen.iso19111.json.UserObject.Ellipsoid t'9
  | "coordinateMetadata" =>
    let t'11 ← (rec' ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_metadata factory code
    t'1 := Gen.iso19111.json.UserObject.CoordinateMetadata t'11
  | _ =>
    let t'13 ← (rec' ()).part0.iso19111_factory_AuthorityFactory_create_coordinate_operation factory code Gen.iso19111.factory.AlternativeGridNames.Proj
    t'1 := Gen.iso19111.json.UserObject.Operation t'13
  return t'1

@[nospecialize] def Gen.iso19111.json.wkt_user_object.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (text : String) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.json.UserObject α)) := do
  let mut parser := Gen.iso19111.wkt_import.WktParser.new (α := α)
  let (t'1, t'2) := Gen.iso19111.wkt_import.WktParser.set_strictness (α := α) parser Gen.iso19111.wkt.WktStrictness.Lenient
  parser := t'2
  match db with
  | some db'3 =>
    let (t'5, t'6) := Gen.iso19111.wkt_import.WktParser.attach_database (α := α) parser db'3
    parser := t'6
  | _ =>
    pure ()
  let (t'8, t'9) ← (rec' ()).part2.iso19111_wkt_import_WktParser_create_from_wkt parser text
  parser := t'9
  (Gen.iso19111.json.wkt_object (α := α)) t'8

@[nospecialize] def Gen.iso19111.json_read.Reader.build_bound_crs.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.BoundCRS α) × (Gen.iso19111.json_read.Reader α))) := do
  let mut self := self
  let t'1 ← (Gen.iso19111.json_read.get_object (α := α)) object "source_crs"
  let (t'2, t'3) ← (rec' ()).part2.iso19111_json_read_Reader_build_crs self (Gen.crs_text.Value.Object t'1)
  self := t'3
  let source := t'2
  let t'4 ← (Gen.iso19111.json_read.get_object (α := α)) object "target_crs"
  let (t'5, t'6) ← (rec' ()).part2.iso19111_json_read_Reader_build_crs self (Gen.crs_text.Value.Object t'4)
  self := t'6
  let target := t'5
  let t'7 ← (Gen.iso19111.json_read.get_object (α := α)) object "transformation"
  let transformation := t'7
  let t'8 ← (Gen.iso19111.json_read.get_object (α := α)) transformation "method"
  let method := t'8
  let mut parameters : (Array (Gen.iso19111.model.Parameter α)) := #[]
  let t'9 ← (Gen.iso19111.json_read.get_array (α := α)) transformation "parameters"
  for parameter in t'9 do
    let Gen.crs_text.Value.Object parameter'11 := parameter
      | let t'10 ← ((Gen.iso19111.json_read.invalid (α := α)) "Unexpected type for a \"parameters\" child" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.BoundCRS α)))
        return (t'10, self)
    let t'13 ← Gen.iso19111.json_read.Reader.build_parameter (α := α) self parameter'11
    parameters := parameters.push t'13
  let mut t'14 : (Option (Gen.iso19111.model.Crs α)) := default
  if ((Gen.iso19111.json_read.contains (α := α)) transformation "source_crs") = true then
    let t'15 ← (Gen.iso19111.json_read.get_object (α := α)) transformation "source_crs"
    let object'16 := t'15
    let (t'17, t'18) ← (rec' ()).part2.iso19111_json_read_Reader_build_crs self (Gen.crs_text.Value.Object object'16)
    self := t'18
    t'14 := some t'17
  else
    t'14 := none
  let operation_source := t'14
  let t'19 ← Gen.iso19111.json_read.Reader.properties (α := α) self transformation false
  let identified := t'19
  let t'20 ← Gen.iso19111.json_read.Reader.properties (α := α) self method false
  let method_properties := t'20
  let (code_space, code) := (Option.map (fun (id' : Gen.iso19111.model.Identifier) => (Gen.iso19111.model.Identifier.code_space' (α := α) id', Gen.iso19111.model.Identifier.code' (α := α) id')) (Rs.getO method_properties.identifiers 0)).getD default
  let mut conversion := (Gen.iso19111.model.Conversion.create_with_method (α := α)) method_properties.name code_space code parameters
  conversion := ({ conversion with identified := identified } : (Gen.iso19111.model.Conversion α))
  let operation := Gen.iso19111.model.CoordinateOperation.Transformation ({ identified := conversion.identified, method := conversion.method, parameters := conversion.parameters, source := operation_source, target := none, interpolation := none, accuracy := none, accuracy_text := none, version := none, point_motion := false, forward := none, ballpark := false, source_epoch := none, target_epoch := none, inverted := false } : (Gen.iso19111.model.Transformation α))
  let mut bound := (Gen.iso19111.model.BoundCRS.create (α := α)) source target operation
  let t'21 ← Gen.iso19111.json_read.Reader.properties (α := α) self object false
  bound := ({ bound with identified := t'21 } : (Gen.iso19111.model.BoundCRS α))
  return (bound, self)

@[nospecialize] def Gen.iso19111.json_read.Reader.build_compound_crs.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.CompoundCRS α) × (Gen.iso19111.json_read.Reader α))) := do
  let mut self := self
  let mut components : (Array (Gen.iso19111.model.Crs α)) := #[]
  let t'1 ← (Gen.iso19111.json_read.get_array (α := α)) object "components"
  for component in t'1 do
    if ¬ ((match component with | Gen.crs_text.Value.Object _ => true | _ => false) = true) then
      let t'2 ← ((Gen.iso19111.json_read.invalid (α := α)) "Unexpected type for a \"components\" child" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CompoundCRS α)))
      return (t'2, self)
    let (t'3, t'4) ← (rec' ()).part2.iso19111_json_read_Reader_build_crs self component
    self := t'4
    components := components.push t'3
  let t'5 ← Gen.iso19111.json_read.Reader.properties (α := α) self object false
  let identified := t'5
  let t'6 ← (Gen.iso19111.model.CompoundCRS.of_text (α := α)) identified.name components
  let mut crs := t'6
  crs := ({ crs with identified := identified } : (Gen.iso19111.model.CompoundCRS α))
  return (crs, self)

@[nospecialize] def Gen.iso19111.json_read.Reader.build_concatenated.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.ConcatenatedOperation α) × (Gen.iso19111.json_read.Reader α))) := do
  let mut self := self
  let t'1 ← (Gen.iso19111.json_read.get_object (α := α)) object "source_crs"
  let (t'2, t'3) ← (rec' ()).part2.iso19111_json_read_Reader_build_crs self (Gen.crs_text.Value.Object t'1)
  self := t'3
  let source := t'2
  let t'4 ← (Gen.iso19111.json_read.get_object (α := α)) object "target_crs"
  let (t'5, t'6) ← (rec' ()).part2.iso19111_json_read_Reader_build_crs self (Gen.crs_text.Value.Object t'4)
  self := t'6
  let target := t'5
  let mut steps : (Array (Gen.iso19111.model.ConcatenatedStep α)) := #[]
  let t'7 ← (Gen.iso19111.json_read.get_array (α := α)) object "steps"
  for step in t'7 do
    let Gen.crs_text.Value.Object step'9 := step
      | let t'8 ← ((Gen.iso19111.json_read.invalid (α := α)) "Unexpected type for a \"steps\" child" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.ConcatenatedOperation α)))
        return (t'8, self)
    let mut t'11 : (Gen.iso19111.model.CoordinateOperation α) := default
    let (t'12, t'13) ← (rec' ()).part2.iso19111_json_read_Reader_create self (Gen.crs_text.Value.Object step'9)
    self := t'13
    match t'12 with
    | Gen.iso19111.json_read.JsonObject.Conversion conversion =>
      t'11 := Gen.iso19111.model.CoordinateOperation.Conversion conversion
    | Gen.iso19111.json_read.JsonObject.Transformation transformation =>
      t'11 := Gen.iso19111.model.CoordinateOperation.Transformation transformation
    | Gen.iso19111.json_read.JsonObject.Concatenated operation =>
      t'11 := Gen.iso19111.model.CoordinateOperation.Concatenated operation
    | _ =>
      let t'14 ← ((Gen.iso19111.json_read.invalid (α := α)) "Invalid content in a \"steps\" child" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.ConcatenatedOperation α)))
      return (t'14, self)
    let operation := t'11
    steps := steps.push ({ operation := operation, reverse := false } : (Gen.iso19111.model.ConcatenatedStep α))
  if (Int.ofNat steps.size) < (2 : Int) then
    let t'15 ← ((Gen.iso19111.json_read.invalid (α := α)) "a concatenated operation needs at least two steps" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.ConcatenatedOperation α)))
    return (t'15, self)
  let t'17 := Gen.iso19111.wkt_import.fix_steps (α := α) source target steps
  steps := t'17
  let t'18 ← Gen.iso19111.json_read.Reader.properties (α := α) self object false
  let identified := t'18
  let t'19 ← (Gen.iso19111.json_read.accuracy_of (α := α)) object
  let (accuracy, accuracy_text) := t'19
  let interpolation := (Gen.iso19111.buildop.concatenation_interpolation_of_steps (α := α)) steps
  return (({ identified := identified, steps := steps, source := some source, target := some target, accuracy := accuracy, accuracy_text := accuracy_text, version := none, computed_name := false, source_epoch := none, target_epoch := none, proj_based := none, interpolation := interpolation } : (Gen.iso19111.model.ConcatenatedOperation α)), self)

@[nospecialize] def Gen.iso19111.json_read.Reader.build_crs.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.json_read.Reader α)) (value : (Gen.crs_text.Value α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.Crs α) × (Gen.iso19111.json_read.Reader α))) := do
  let mut self := self
  let (t'1, t'2) ← (rec' ()).part2.iso19111_json_read_Reader_create self value
  self := t'2
  match t'1 with
  | Gen.iso19111.json_read.JsonObject.Crs crs =>
    return (crs, self)
  | _ =>
    let t'3 ← ((Gen.iso19111.json_read.invalid (α := α)) "Object is not a CRS" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)))
    return (t'3, self)

@[nospecialize] def Gen.iso19111.json_read.Reader.build_derived_crs.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.niche.DerivedCRS α) × (Gen.iso19111.json_read.Reader α))) := do
  let mut self := self
  let t'1 ← (Gen.iso19111.json_read.get_object (α := α)) object "base_crs"
  let (t'2, t'3) ← (rec' ()).part2.iso19111_json_read_Reader_build_crs self (Gen.crs_text.Value.Object t'1)
  self := t'3
  let base := t'2
  let t'4 ← (Gen.iso19111.json_read.get_object (α := α)) object "coordinate_system"
  let t'5 ← Gen.iso19111.json_read.Reader.build_cs (α := α) self t'4
  let coordinate_system := t'5
  let t'6 ← (Gen.iso19111.json_read.get_object (α := α)) object "conversion"
  let t'7 ← Gen.iso19111.json_read.Reader.build_conversion (α := α) self t'6
  let conversion := t'7
  let t'8 ← Gen.iso19111.json_read.Reader.properties (α := α) self object false
  let identified := t'8
  let t'9 ← (Gen.iso19111.niche.DerivedCRS.create (α := α)) identified.name base conversion coordinate_system
  let mut crs := t'9
  crs := ({ crs with identified := identified } : (Gen.iso19111.niche.DerivedCRS α))
  return (crs, self)

@[nospecialize] def Gen.iso19111.json_read.Reader.build_derived_projected_crs.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.DerivedProjectedCRS α) × (Gen.iso19111.json_read.Reader α))) := do
  let mut self := self
  let t'1 ← (Gen.iso19111.json_read.get_object (α := α)) object "base_crs"
  let base_object := t'1
  let t'2 ← (Gen.iso19111.json_read.get_string (α := α)) base_object "type"
  if t'2 ≠ "ProjectedCRS" then
    let t'3 ← ((Gen.iso19111.json_read.invalid (α := α)) "base_crs of a DerivedProjectedCRS is not a ProjectedCRS" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.DerivedProjectedCRS α)))
    return (t'3, self)
  let (t'4, t'5) ← (rec' ()).part2.iso19111_json_read_Reader_build_projected_crs self base_object
  self := t'5
  let base := t'4
  let t'6 ← (Gen.iso19111.json_read.get_object (α := α)) object "coordinate_system"
  let t'7 ← Gen.iso19111.json_read.Reader.build_cs (α := α) self t'6
  let coordinate_system := t'7
  let t'8 ← (Gen.iso19111.json_read.get_object (α := α)) object "conversion"
  let t'9 ← Gen.iso19111.json_read.Reader.build_conversion (α := α) self t'8
  let conversion := t'9
  let t'10 ← Gen.iso19111.json_read.Reader.properties (α := α) self object false
  let identified := t'10
  let mut crs := (Gen.iso19111.model.DerivedProjectedCRS.create (α := α)) identified.name base conversion coordinate_system
  crs := ({ crs with identified := identified } : (Gen.iso19111.model.DerivedProjectedCRS α))
  return (crs, self)

@[nospecialize] def Gen.iso19111.json_read.Reader.build_ensemble.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.DatumEnsemble α)) := do
  let mut members : (Array (Gen.iso19111.model.Datum α)) := #[]
  if ((Gen.iso19111.json_read.contains (α := α)) object "members") = true then
    let has_ellipsoid := (Gen.iso19111.json_read.contains (α := α)) object "ellipsoid"
    let t'1 ← (Gen.iso19111.json_read.get_array (α := α)) object "members"
    for member in t'1 do
      let Gen.crs_text.Value.Object member'2 := member
        | return (← ((Gen.iso19111.json_read.invalid (α := α)) "Unexpected type for value of a \"members\" member" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.DatumEnsemble α))))
      let t'4 ← (rec' ()).part2.iso19111_json_read_Reader_build_ensemble_member self object member'2 has_ellipsoid
      members := members.push t'4
  else
    let t'5 ← (Gen.iso19111.json_read.get_string (α := α)) object "name"
    let name := t'5
    match self.db with
    | some db =>
      let t'7 ← ((rec' ()).part1.iso19111_json_ensemble_members_by_name) db name
      let found := t'7
      if found.isEmpty = true then
        return (← ((Gen.iso19111.json_read.invalid (α := α)) ("No entry for datum ensemble '" ++ name ++ "' in database, and no explicit member specified") : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.DatumEnsemble α))))
      members := found
    | none =>
      return (← ((Gen.iso19111.json_read.invalid (α := α)) ("Datum ensemble '" ++ name ++ "' has no explicit member specified and no connection to database") : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.DatumEnsemble α))))
  let t'9 ← (Gen.iso19111.json_read.get_string (α := α)) object "accuracy"
  let accuracy_text := t'9
  let accuracy := (Rs.parseF accuracy_text : Except Unit α).toOption.getD (0.0 : α)
  let t'10 ← Gen.iso19111.json_read.Reader.properties (α := α) self object false
  let identified := t'10
  let t'11 ← (Gen.iso19111.model.DatumEnsemble.create (α := α)) identified.name members accuracy
  let mut ensemble := t'11
  ensemble := ({ ensemble with identified := identified } : (Gen.iso19111.model.DatumEnsemble α))
  ensemble := ({ ensemble with accuracy_text := some accuracy_text } : (Gen.iso19111.model.DatumEnsemble α))
  return ensemble

@[nospecialize] def Gen.iso19111.json_read.Reader.build_ensemble_member.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.json_read.Reader α)) (parent : (Gen.crs_text.Object α)) (member : (Gen.crs_text.Object α)) (has_ellipsoid : Bool) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Datum α)) := do
  let t'1 ← (Gen.iso19111.json_read.get_string (α := α)) member "name"
  let name := t'1
  match self.db with
  | some db =>
    if ((Gen.iso19111.json_read.contains (α := α)) member "id") = true then
      let t'3 ← (Gen.iso19111.json_read.get_object (α := α)) member "id"
      let id' := t'3
      let t'4 ← (Gen.iso19111.json_read.get_string (α := α)) id' "authority"
      let authority := t'4
      let t'5 ← (Option.map .ok (Gen.crs_text.Object.get (α := α) id' "code")).getD ((fun (_ : Unit) => ((Gen.iso19111.json_read.invalid (α := α)) "Missing \"code\" key" : (Except Gen.iso19111.model.FactoryError (Gen.crs_text.Value α)))) ())
      let t'6 ← (Gen.iso19111.json_read.code_text (α := α)) t'5
      let code := t'6
      match Gen.iso19111.factory.AuthorityFactory.create_datum (α := α) ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db authority) code with
      | .ok datum =>
        return datum
      | _ =>
        pure ()
    let t'7 ← ((rec' ()).part1.iso19111_json_datum_by_name) db name
    match t'7 with
    | some datum =>
      return datum
    | _ =>
      pure ()
  | _ =>
    pure ()
  let t'9 ← Gen.iso19111.json_read.Reader.properties (α := α) self member false
  let identified := t'9
  if has_ellipsoid = true then
    let t'10 ← (Gen.iso19111.json_read.get_object (α := α)) parent "ellipsoid"
    let t'11 ← Gen.iso19111.json_read.Reader.build_ellipsoid (α := α) self t'10
    let ellipsoid := t'11
    return Gen.iso19111.model.Datum.Geodetic ({ identified := identified, ellipsoid := ellipsoid, prime_meridian := Gen.iso19111.model.PrimeMeridian.greenwich (α := α), frame_epoch := none, deformation_model := none } : (Gen.iso19111.model.GeodeticReferenceFrame α))
  else
    return Gen.iso19111.model.Datum.Vertical ({ realization_method := none, identified := identified, wkt1_type := "2005", frame_epoch := none, deformation_model := none } : (Gen.iso19111.model.VerticalReferenceFrame α))

@[nospecialize] def Gen.iso19111.json_read.Reader.build_geodetic_crs.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.GeodeticCRS α) × (Gen.iso19111.json_read.Reader α))) := do
  let mut self := self
  let (t'1, t'2) ← (rec' ()).part2.iso19111_json_read_Reader_build_geodetic_datum_or_ensemble self object
  self := t'2
  let (datum, ensemble) := t'1
  let t'3 ← (Gen.iso19111.json_read.get_object (α := α)) object "coordinate_system"
  let t'4 ← Gen.iso19111.json_read.Reader.build_cs (α := α) self t'3
  let cs := t'4
  let t'5 ← Gen.iso19111.json_read.Reader.properties (α := α) self object false
  let identified := t'5
  match cs with
  | Gen.iso19111.model.CoordinateSystem.Cartesian cartesian =>
    if (Int.ofNat (Gen.iso19111.model.CartesianCS.axes' (α := α) cartesian).size) ≠ (3 : Int) then
      let t'7 ← ((Gen.iso19111.json_read.invalid (α := α)) "Cartesian CS for a GeodeticCRS should have 3 axis" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.GeodeticCRS α)))
      return (t'7, self)
  | Gen.iso19111.model.CoordinateSystem.Spherical _ =>
    pure ()
  | _ =>
    let t'10 ← ((Gen.iso19111.json_read.invalid (α := α)) "expected a Cartesian or spherical CS" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.GeodeticCRS α)))
    return (t'10, self)
  let t'11 ← Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => Gen.iso19111.model.FactoryError.Invalid ("buildGeodeticCRS: " ++ ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD ""))) ((Gen.iso19111.model.GeodeticCRS.create (α := α)) identified.name datum ensemble cs)
  let mut crs := t'11
  let t'13 := Gen.iso19111.json_read.set_geodetic_identified (α := α) crs identified
  crs := t'13
  return (crs, self)

@[nospecialize] def Gen.iso19111.json_read.Reader.build_geodetic_datum_or_ensemble.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError (((Option (Gen.iso19111.model.GeodeticReferenceFrame α)) × (Option (Gen.iso19111.model.DatumEnsemble α))) × (Gen.iso19111.json_read.Reader α))) := do
  let mut self := self
  if ((Gen.iso19111.json_read.contains (α := α)) object "datum") = true then
    let t'1 ← (Gen.iso19111.json_read.get_object (α := α)) object "datum"
    let datum := t'1
    if ((Gen.iso19111.json_read.contains (α := α)) object "deformation_models") = true then
      let t'2 ← (Gen.iso19111.json_read.get_array (α := α)) object "deformation_models"
      match Rs.getO t'2 0 with
      | some (Gen.crs_text.Value.Object first) =>
        let t'3 ← (Gen.iso19111.json_read.get_string (α := α)) first "name"
        self := ({ self with deformation_model := some t'3 } : (Gen.iso19111.json_read.Reader α))
      | _ =>
        pure ()
    let (t'4, t'5) ← (rec' ()).part2.iso19111_json_read_Reader_create self (Gen.crs_text.Value.Object datum)
    self := t'5
    let built := t'4
    self := ({ self with deformation_model := none } : (Gen.iso19111.json_read.Reader α))
    match built with
    | Gen.iso19111.json_read.JsonObject.GeodeticReferenceFrame frame =>
      return ((some frame, none), self)
    | _ =>
      let t'8 ← ((Gen.iso19111.json_read.invalid (α := α)) "datum of wrong type" : (Except Gen.iso19111.model.FactoryError ((Option (Gen.iso19111.model.GeodeticReferenceFrame α)) × (Option (Gen.iso19111.model.DatumEnsemble α)))))
      return (t'8, self)
  else
    let t'9 ← (Gen.iso19111.json_read.get_object (α := α)) object "datum_ensemble"
    let t'10 ← (rec' ()).part2.iso19111_json_read_Reader_build_ensemble self t'9
    return ((none, some t'10), self)

@[nospecialize] def Gen.iso19111.json_read.Reader.build_geographic_crs.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.GeographicCRS α) × (Gen.iso19111.json_read.Reader α))) := do
  let mut self := self
  let (t'1, t'2) ← (rec' ()).part2.iso19111_json_read_Reader_build_geodetic_datum_or_ensemble self object
  self := t'2
  let (datum, ensemble) := t'1
  let t'3 ← (Gen.iso19111.json_read.get_object (α := α)) object "coordinate_system"
  let t'4 ← Gen.iso19111.json_read.Reader.build_cs (α := α) self t'3
  let Gen.iso19111.model.CoordinateSystem.Ellipsoidal coordinate_system := t'4
    | let t'5 ← ((Gen.iso19111.json_read.invalid (α := α)) "expected an ellipsoidal CS" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.GeographicCRS α)))
      return (t'5, self)
  let t'6 ← Gen.iso19111.json_read.Reader.properties (α := α) self object false
  let identified := t'6
  let t'7 ← (Gen.iso19111.model.GeographicCRS.create (α := α)) identified.name datum ensemble coordinate_system
  let mut crs := t'7
  crs := ({ crs with identified := identified } : (Gen.iso19111.model.GeographicCRS α))
  return (crs, self)

@[nospecialize] def Gen.iso19111.json_read.Reader.build_geoid_model.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.GeoidModel α) × (Gen.iso19111.json_read.Reader α))) := do
  let mut self := self
  let t'1 ← Gen.iso19111.json_read.Reader.properties (α := α) self object false
  let identified := t'1
  let mut t'2 : (Option (Gen.iso19111.model.Crs α)) := default
  if ((Gen.iso19111.json_read.contains (α := α)) object "interpolation_crs") = true then
    let t'3 ← (Gen.iso19111.json_read.get_object (α := α)) object "interpolation_crs"
    let crs := t'3
    let (t'4, t'5) ← (rec' ()).part2.iso19111_json_read_Reader_build_crs self (Gen.crs_text.Value.Object crs)
    self := t'5
    t'2 := some t'4
  else
    t'2 := none
  let interpolation_crs := t'2
  return (({ name := identified.name, identifiers := identified.identifiers, interpolation_crs := interpolation_crs, accuracy := none } : (Gen.iso19111.model.GeoidModel α)), self)

@[nospecialize] def Gen.iso19111.json_read.Reader.build_projected_crs.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.ProjectedCRS α) × (Gen.iso19111.json_read.Reader α))) := do
  let mut self := self
  let t'1 ← (Gen.iso19111.json_read.get_object (α := α)) object "base_crs"
  let base := t'1
  let t'2 ← (Gen.iso19111.json_read.get_object (α := α)) base "coordinate_system"
  let t'3 ← Gen.iso19111.json_read.Reader.build_cs (α := α) self t'2
  let base_cs := t'3
  let mut t'4 : (Gen.iso19111.model.GeodeticCRS α) := default
  if (match base_cs with | Gen.iso19111.model.CoordinateSystem.Ellipsoidal _ => true | _ => false) = true then
    let (t'5, t'6) ← (rec' ()).part2.iso19111_json_read_Reader_build_geographic_crs self base
    self := t'6
    t'4 := Gen.iso19111.model.GeodeticCRS.Geographic t'5
  else
    let (t'7, t'8) ← (rec' ()).part2.iso19111_json_read_Reader_build_geodetic_crs self base
    self := t'8
    t'4 := t'7
  let base_crs := t'4
  let t'9 ← (Gen.iso19111.json_read.get_object (α := α)) object "coordinate_system"
  let t'10 ← Gen.iso19111.json_read.Reader.build_cs (α := α) self t'9
  let Gen.iso19111.model.CoordinateSystem.Cartesian cartesian := t'10
    | let t'11 ← ((Gen.iso19111.json_read.invalid (α := α)) "expected a Cartesian CS" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.ProjectedCRS α)))
      return (t'11, self)
  let t'12 ← (Gen.iso19111.json_read.get_object (α := α)) object "conversion"
  let t'13 ← Gen.iso19111.json_read.Reader.build_conversion (α := α) self t'12
  let conversion := t'13
  let t'14 ← Gen.iso19111.json_read.Reader.properties (α := α) self object false
  let identified := t'14
  let mut crs := (Gen.iso19111.model.ProjectedCRS.create (α := α)) identified.name base_crs conversion cartesian
  crs := ({ crs with identified := identified } : (Gen.iso19111.model.ProjectedCRS α))
  return (crs, self)

@[nospecialize] def Gen.iso19111.json_read.Reader.build_transformation.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) (motion : Gen.iso19111.json_read.Motion) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.Transformation α) × (Gen.iso19111.json_read.Reader α))) := do
  let mut self := self
  let point_motion := decide (motion = Gen.iso19111.json_read.Motion.Point)
  let t'1 ← (Gen.iso19111.json_read.get_object (α := α)) object "source_crs"
  let (t'2, t'3) ← (rec' ()).part2.iso19111_json_read_Reader_build_crs self (Gen.crs_text.Value.Object t'1)
  self := t'3
  let source := t'2
  let mut t'4 : (Option (Gen.iso19111.model.Crs α)) := default
  if point_motion = true then
    t'4 := none
  else
    let t'5 ← (Gen.iso19111.json_read.get_object (α := α)) object "target_crs"
    let (t'6, t'7) ← (rec' ()).part2.iso19111_json_read_Reader_build_crs self (Gen.crs_text.Value.Object t'5)
    self := t'7
    t'4 := some t'6
  let target := t'4
  let mut t'8 : (Option (Gen.iso19111.model.Crs α)) := default
  if (¬ (point_motion = true)) ∧ (((Gen.iso19111.json_read.contains (α := α)) object "interpolation_crs") = true) then
    let t'9 ← (Gen.iso19111.json_read.get_object (α := α)) object "interpolation_crs"
    let (t'10, t'11) ← (rec' ()).part2.iso19111_json_read_Reader_build_crs self (Gen.crs_text.Value.Object t'9)
    self := t'11
    t'8 := some t'10
  else
    t'8 := none
  let interpolation := t'8
  let t'12 ← (Gen.iso19111.json_read.get_object (α := α)) object "method"
  let method := t'12
  let mut parameters : (Array (Gen.iso19111.model.Parameter α)) := #[]
  let t'13 ← (Gen.iso19111.json_read.get_array (α := α)) object "parameters"
  for parameter in t'13 do
    let Gen.crs_text.Value.Object parameter'15 := parameter
      | let t'14 ← ((Gen.iso19111.json_read.invalid (α := α)) "Unexpected type for a \"parameters\" child" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Transformation α)))
        return (t'14, self)
    let t'17 ← Gen.iso19111.json_read.Reader.build_parameter (α := α) self parameter'15
    parameters := parameters.push t'17
  let t'18 ← Gen.iso19111.json_read.Reader.properties (α := α) self object false
  let identified := t'18
  let t'19 ← Gen.iso19111.json_read.Reader.properties (α := α) self method false
  let method_properties := t'19
  let (code_space, code) := (Option.map (fun (id' : Gen.iso19111.model.Identifier) => (Gen.iso19111.model.Identifier.code_space' (α := α) id', Gen.iso19111.model.Identifier.code' (α := α) id')) (Rs.getO method_properties.identifiers 0)).getD default
  let mut conversion := (Gen.iso19111.model.Conversion.create_with_method (α := α)) method_properties.name code_space code parameters
  conversion := ({ conversion with identified := identified } : (Gen.iso19111.model.Conversion α))
  let t'20 ← (Gen.iso19111.json_read.accuracy_of (α := α)) object
  let (accuracy, accuracy_text) := t'20
  return (({ identified := conversion.identified, method := conversion.method, parameters := conversion.parameters, source := some source, target := target, interpolation := interpolation, accuracy := accuracy, accuracy_text := accuracy_text, version := none, point_motion := point_motion, forward := none, inverted := false, source_epoch := none, target_epoch := none, ballpark := false } : (Gen.iso19111.model.Transformation α)), self)

@[nospecialize] def Gen.iso19111.json_read.Reader.build_vertical_crs.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.VerticalCRS α) × (Gen.iso19111.json_read.Reader α))) := do
  let mut self := self
  let mut t'1 : ((Option (Gen.iso19111.model.VerticalReferenceFrame α)) × (Option (Gen.iso19111.model.DatumEnsemble α))) := default
  if ((Gen.iso19111.json_read.contains (α := α)) object "datum") = true then
    let t'2 ← (Gen.iso19111.json_read.get_object (α := α)) object "datum"
    let datum := t'2
    if ((Gen.iso19111.json_read.contains (α := α)) object "deformation_models") = true then
      let t'3 ← (Gen.iso19111.json_read.get_array (α := α)) object "deformation_models"
      match Rs.getO t'3 0 with
      | some (Gen.crs_text.Value.Object first) =>
        let t'4 ← (Gen.iso19111.json_read.get_string (α := α)) first "name"
        self := ({ self with deformation_model := some t'4 } : (Gen.iso19111.json_read.Reader α))
      | _ =>
        pure ()
    let (t'5, t'6) ← (rec' ()).part2.iso19111_json_read_Reader_create self (Gen.crs_text.Value.Object datum)
    self := t'6
    let built := t'5
    match built with
    | Gen.iso19111.json_read.JsonObject.VerticalReferenceFrame frame =>
      t'1 := (some frame, none)
    | _ =>
      let t'9 ← ((Gen.iso19111.json_read.invalid (α := α)) "datum of wrong type" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.VerticalCRS α)))
      return (t'9, self)
  else
    let t'10 ← (Gen.iso19111.json_read.get_object (α := α)) object "datum_ensemble"
    let t'11 ← (rec' ()).part2.iso19111_json_read_Reader_build_ensemble self t'10
    t'1 := (none, some t'11)
  let (datum, ensemble) := t'1
  let t'12 ← (Gen.iso19111.json_read.get_object (α := α)) object "coordinate_system"
  let t'13 ← Gen.iso19111.json_read.Reader.build_cs (α := α) self t'12
  let Gen.iso19111.model.CoordinateSystem.Vertical coordinate_system := t'13
    | let t'14 ← ((Gen.iso19111.json_read.invalid (α := α)) "expected a vertical CS" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.VerticalCRS α)))
      return (t'14, self)
  let mut geoid_models : (Array (Gen.iso19111.model.GeoidModel α)) := #[]
  if ((Gen.iso19111.json_read.contains (α := α)) object "geoid_model") = true then
    let t'15 ← (Gen.iso19111.json_read.get_object (α := α)) object "geoid_model"
    let (t'16, t'17) ← (rec' ()).part2.iso19111_json_read_Reader_build_geoid_model self t'15
    self := t'17
    geoid_models := geoid_models.push t'16
  else
    if ((Gen.iso19111.json_read.contains (α := α)) object "geoid_models") = true then
      let t'18 ← (Gen.iso19111.json_read.get_array (α := α)) object "geoid_models"
      for model in t'18 do
        let Gen.crs_text.Value.Object model'20 := model
          | let t'19 ← ((Gen.iso19111.json_read.invalid (α := α)) "Unexpected type for value of \"geoid_models\" child" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.VerticalCRS α)))
            return (t'19, self)
        let (t'22, t'23) ← (rec' ()).part2.iso19111_json_read_Reader_build_geoid_model self model'20
        self := t'23
        geoid_models := geoid_models.push t'22
  let t'24 ← Gen.iso19111.json_read.Reader.properties (α := α) self object false
  let identified := t'24
  return (({ identified := identified, datum := datum, ensemble := ensemble, coordinate_system := coordinate_system, geoid_models := geoid_models } : (Gen.iso19111.model.VerticalCRS α)), self)

@[nospecialize] def Gen.iso19111.json_read.Reader.create.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.json_read.Reader α)) (value : (Gen.crs_text.Value α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.json_read.JsonObject α) × (Gen.iso19111.json_read.Reader α))) := do
  let mut self := self
  let Gen.crs_text.Value.Object object := value
    | let t'1 ← ((Gen.iso19111.json_read.invalid (α := α)) "JSON object expected" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.json_read.JsonObject α)))
      return (t'1, self)
  let t'3 ← (Gen.iso19111.json_read.get_string (α := α)) object "type"
  let kind := t'3
  let mut t'4 : (Gen.iso19111.json_read.JsonObject α) := default
  match kind with
  | "GeographicCRS" =>
    let (t'6, t'7) ← (rec' ()).part2.iso19111_json_read_Reader_build_geographic_crs self object
    self := t'7
    t'4 := Gen.iso19111.json_read.JsonObject.Crs (Gen.iso19111.model.Crs.Geographic t'6)
  | "GeodeticCRS" =>
    let (t'9, t'10) ← (rec' ()).part2.iso19111_json_read_Reader_build_geodetic_crs self object
    self := t'10
    t'4 := Gen.iso19111.json_read.JsonObject.Crs (Gen.iso19111.model.Crs.Geodetic t'9)
  | "ProjectedCRS" =>
    let (t'12, t'13) ← (rec' ()).part2.iso19111_json_read_Reader_build_projected_crs self object
    self := t'13
    t'4 := Gen.iso19111.json_read.JsonObject.Crs (Gen.iso19111.model.Crs.Projected t'12)
  | "DerivedGeographicCRS" =>
    let (t'15, t'16) ← (rec' ()).part2.iso19111_json_read_Reader_build_derived_crs self object
    self := t'16
    t'4 := Gen.iso19111.json_read.JsonObject.Crs (Gen.iso19111.model.Crs.Derived t'15)
  | "DerivedProjectedCRS" =>
    let (t'18, t'19) ← (rec' ()).part2.iso19111_json_read_Reader_build_derived_projected_crs self object
    self := t'19
    t'4 := Gen.iso19111.json_read.JsonObject.Crs (Gen.iso19111.model.Crs.DerivedProjected t'18)
  | "VerticalCRS" =>
    let (t'21, t'22) ← (rec' ()).part2.iso19111_json_read_Reader_build_vertical_crs self object
    self := t'22
    t'4 := Gen.iso19111.json_read.JsonObject.Crs (Gen.iso19111.model.Crs.Vertical t'21)
  | "CompoundCRS" =>
    let (t'24, t'25) ← (rec' ()).part2.iso19111_json_read_Reader_build_compound_crs self object
    self := t'25
    t'4 := Gen.iso19111.json_read.JsonObject.Crs (Gen.iso19111.model.Crs.Compound t'24)
  | "BoundCRS" =>
    let (t'27, t'28) ← (rec' ()).part2.iso19111_json_read_Reader_build_bound_crs self object
    self := t'28
    t'4 := Gen.iso19111.json_read.JsonObject.Crs (Gen.iso19111.model.Crs.Bound t'27)
  | "EngineeringCRS" =>
    let some db := self.db
      | let t'30 ← ((Gen.iso19111.json_read.invalid (α := α)) "Unsupported value of \"type\"" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.json_read.JsonObject α)))
        return (t'30, self)
    let mut db := db
    let t'32 ← (Gen.iso19111.json.read_engineering_crs (α := α)) object db
    t'4 := Gen.iso19111.json_read.JsonObject.Crs (Gen.iso19111.model.Crs.Engineering t'32)
  | "DatumEnsemble" =>
    let t'34 ← (rec' ()).part2.iso19111_json_read_Reader_build_ensemble self object
    t'4 := Gen.iso19111.json_read.JsonObject.DatumEnsemble t'34
  | "GeodeticReferenceFrame" =>
    let t'36 ← Gen.iso19111.json_read.Reader.build_geodetic_frame (α := α) self object false
    t'4 := Gen.iso19111.json_read.JsonObject.GeodeticReferenceFrame t'36
  | "DynamicGeodeticReferenceFrame" =>
    let t'38 ← Gen.iso19111.json_read.Reader.build_geodetic_frame (α := α) self object true
    t'4 := Gen.iso19111.json_read.JsonObject.GeodeticReferenceFrame t'38
  | "VerticalReferenceFrame" =>
    let t'40 ← Gen.iso19111.json_read.Reader.build_vertical_frame (α := α) self object false
    t'4 := Gen.iso19111.json_read.JsonObject.VerticalReferenceFrame t'40
  | "DynamicVerticalReferenceFrame" =>
    let t'42 ← Gen.iso19111.json_read.Reader.build_vertical_frame (α := α) self object true
    t'4 := Gen.iso19111.json_read.JsonObject.VerticalReferenceFrame t'42
  | "Ellipsoid" =>
    let t'44 ← Gen.iso19111.json_read.Reader.build_ellipsoid (α := α) self object
    t'4 := Gen.iso19111.json_read.JsonObject.Ellipsoid t'44
  | "PrimeMeridian" =>
    let t'46 ← Gen.iso19111.json_read.Reader.build_prime_meridian (α := α) self object
    t'4 := Gen.iso19111.json_read.JsonObject.PrimeMeridian t'46
  | "Axis" =>
    let t'48 ← Gen.iso19111.json_read.Reader.build_axis (α := α) self object
    t'4 := Gen.iso19111.json_read.JsonObject.Axis t'48
  | "Conversion" =>
    let t'50 ← Gen.iso19111.json_read.Reader.build_conversion (α := α) self object
    t'4 := Gen.iso19111.json_read.JsonObject.Conversion t'50
  | "Transformation" =>
    let (t'52, t'53) ← (rec' ()).part2.iso19111_json_read_Reader_build_transformation self object Gen.iso19111.json_read.Motion.Stationary
    self := t'53
    t'4 := Gen.iso19111.json_read.JsonObject.Transformation t'52
  | "PointMotionOperation" =>
    let (t'55, t'56) ← (rec' ()).part2.iso19111_json_read_Reader_build_transformation self object Gen.iso19111.json_read.Motion.Point
    self := t'56
    t'4 := Gen.iso19111.json_read.JsonObject.Transformation t'55
  | "ConcatenatedOperation" =>
    let (t'58, t'59) ← (rec' ()).part2.iso19111_json_read_Reader_build_concatenated self object
    self := t'59
    t'4 := Gen.iso19111.json_read.JsonObject.Concatenated t'58
  | _ =>
    let t'61 ← ((Gen.iso19111.json_read.invalid (α := α)) "Unsupported value of \"type\"" : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.json_read.JsonObject α)))
    return (t'61, self)
  return (t'4, self)

@[nospecialize] def Gen.iso19111.json_read.create_object_from_json.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (text : String) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.json_read.JsonObject α)) := do
  let t'1 ← Except.mapError (fun (error : String) => Gen.iso19111.model.FactoryError.Invalid ("PROJJSON: " ++ error)) ((Gen.crs_text.parse_json (α := α)) text)
  let value := t'1
  let mut reader := ({ db := db, deformation_model := none } : (Gen.iso19111.json_read.Reader α))
  let t'4 := (rec' ()).part2.iso19111_json_read_Reader_create reader value
  match t'4 with
  | .ok (t'2, t'3) =>
    reader := t'3
  | .error _ => pure ()
  Except.map (fun x => x.1) t'4

@[nospecialize] def Gen.iso19111.json_read.read_crs_value.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (value : (Gen.crs_text.Value α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Option (Gen.iso19111.model.Crs α)) := Id.run do
  let mut reader := ({ db := some db, deformation_model := none } : (Gen.iso19111.json_read.Reader α))
  let t'3 := (rec' ()).part2.iso19111_json_read_Reader_create reader value
  match t'3 with
  | .ok (t'1, t'2) =>
    reader := t'2
  | .error _ => pure ()
  match Except.map (fun x => x.1) t'3 with
  | .ok (Gen.iso19111.json_read.JsonObject.Crs crs) =>
    return some crs
  | _ =>
    return none

@[nospecialize] def Gen.iso19111.model.CompoundCRS.create_lax_with_database.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (name : String) (components : (Array (Gen.iso19111.model.Crs α))) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  let t'1 := components
  let part__2 := t'1
  if ((part__2.size = 2)) then
    let horizontal := Rs.idx part__2 0
    let second := Rs.idx part__2 1
    let t'3 ← ((rec' ()).part2.iso19111_model_lax_geographic_pair) horizontal second db
    match t'3 with
    | some crs =>
      return crs
    | _ =>
      pure ()
  else
    match t'1 with
    | _ =>
      pure ()
  let t'5 := components
  let part__6 := t'5
  if ((part__6.size = 2) ∧ ((match Rs.idx part__6 1 with | Gen.iso19111.model.Crs.Vertical vertical => true | _ => false) = true)) then
    let horizontal := Rs.idx part__6 0
    let (vertical) := (match Rs.idx part__6 1 with | Gen.iso19111.model.Crs.Vertical vertical => (vertical) | _ => default : (Gen.iso19111.model.VerticalCRS α))
    if ((Option.map (fun (datum : (Gen.iso19111.model.VerticalReferenceFrame α)) => decide (datum.wkt1_type = "2002")) vertical.datum).getD false) = true then
      match horizontal with
      | Gen.iso19111.model.Crs.Geographic geographic =>
        if (Int.ofNat geographic.coordinate_system.axes.size) = (2 : Int) then
          return Gen.iso19111.model.Crs.Geographic ((Gen.iso19111.model.ellipsoidal_height_geographic (α := α)) geographic vertical)
      | _ =>
        pure ()
      match horizontal with
      | Gen.iso19111.model.Crs.Bound bound =>
        match Gen.iso19111.model.BoundCRS.source_crs (α := α) bound with
        | Gen.iso19111.model.Crs.Geographic geographic =>
          if (Int.ofNat geographic.coordinate_system.axes.size) = (2 : Int) then
            let mut promoted := bound
            promoted := ({ promoted with source := Gen.iso19111.model.Crs.Geographic ((Gen.iso19111.model.ellipsoidal_height_geographic (α := α)) geographic vertical) } : (Gen.iso19111.model.BoundCRS α))
            return Gen.iso19111.model.Crs.Bound promoted
        | _ =>
          pure ()
      | _ =>
        pure ()
  else
    match t'5 with
    | _ =>
      pure ()
  let t'14 ← (Gen.iso19111.model.CompoundCRS.create (α := α)) name components
  return Gen.iso19111.model.Crs.Compound t'14

@[nospecialize] def Gen.iso19111.model.ConcatenatedOperation.export_steps.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.model.ConcatenatedOperation α)) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  match self.proj_based with
  | some proj_based =>
    if proj_based.inverted = true then
      let t'3 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
      formatter := t'3
    if True then
      let years_c := (Gen.iso19111.transform_export.set_step_years (α := α)) self.source_epoch self.target_epoch
      match years_c.1 with
      | some year =>
        let t'6 := Gen.iso19111.transform_export.add_epoch_step (α := α) year formatter
        formatter := t'6
      | _ =>
        pure ()
      let t'9 ← (rec' ()).part2.iso19111_transform_export_export_proj_based proj_based formatter
      formatter := t'9
      match years_c.2 with
      | some year =>
        let t'12 := Gen.iso19111.transform_export.add_epoch_step (α := α) year formatter
        formatter := t'12
      | _ =>
        pure ()
    if proj_based.inverted = true then
      let t'15 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
      formatter := t'15
    return formatter
  | _ =>
    pure ()
  let (source_year, target_year) := (Gen.iso19111.transform_export.set_step_years (α := α)) self.source_epoch self.target_epoch
  match source_year with
  | some year =>
    let t'19 := Gen.iso19111.transform_export.add_epoch_step (α := α) year formatter
    formatter := t'19
  | _ =>
    pure ()
  for step in self.steps do
    if step.reverse = true then
      let t'22 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
      formatter := t'22
    match step.operation with
    | Gen.iso19111.model.CoordinateOperation.Transformation transformation =>
      let t'25 ← (rec' ()).part2.iso19111_model_Transformation_export_steps transformation formatter
      formatter := t'25
    | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated =>
      let t'28 ← (rec' ()).part2.iso19111_model_ConcatenatedOperation_export_steps concatenated formatter
      formatter := t'28
    | Gen.iso19111.model.CoordinateOperation.Conversion conversion =>
      let t'31 ← Gen.iso19111.model.Conversion.export_steps (α := α) conversion formatter
      formatter := t'31
    if step.reverse = true then
      let t'33 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
      formatter := t'33
  match target_year with
  | some year =>
    let t'36 := Gen.iso19111.transform_export.add_epoch_step (α := α) year formatter
    formatter := t'36
  | _ =>
    pure ()
  return formatter

@[nospecialize] def Gen.iso19111.model.ConcatenatedOperation.export_to_proj_string.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.model.ConcatenatedOperation α)) (lines : Gen.iso19111.pipeline.ProjLines) : (Except Gen.iso19111.model.FactoryError String) := do
  let mut formatter := Gen.iso19111.pipeline.PipelineFormatter.with_grid_steps (α := α) ((Gen.iso19111.pipeline.PipelineFormatter.with_grid_names (α := α)) #[])
  let t'2 ← (rec' ()).part2.iso19111_model_ConcatenatedOperation_export_steps self formatter
  formatter := t'2
  return Gen.iso19111.pipeline.PipelineFormatter.finish (α := α) formatter lines

@[nospecialize] def Gen.iso19111.model.CoordinateOperation.export_to_proj_string_with_database.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.model.CoordinateOperation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (lines : Gen.iso19111.pipeline.ProjLines) : (Except Gen.iso19111.model.FactoryError String) :=
  (rec' ()).part2.iso19111_model_CoordinateOperation_export_to_proj_string_with_tmerc self db lines Gen.iso19111.pipeline.TmercExport.Exact

@[nospecialize] def Gen.iso19111.model.CoordinateOperation.export_to_proj_string_with_tmerc.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.model.CoordinateOperation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (lines : Gen.iso19111.pipeline.ProjLines) (tmerc : Gen.iso19111.pipeline.TmercExport) : (Except Gen.iso19111.model.FactoryError String) := do
  let t'1 ← (Gen.iso19111.select.proj_grid_names (α := α)) self db
  let names := t'1
  let mut formatter := Gen.iso19111.pipeline.PipelineFormatter.with_tmerc (α := α) (Gen.iso19111.pipeline.PipelineFormatter.with_grid_steps (α := α) ((Gen.iso19111.pipeline.PipelineFormatter.with_grid_names (α := α)) names)) tmerc
  match self with
  | Gen.iso19111.model.CoordinateOperation.Transformation transformation =>
    let t'4 ← (rec' ()).part2.iso19111_model_Transformation_export_steps transformation formatter
    formatter := t'4
  | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated =>
    let t'7 ← (rec' ()).part2.iso19111_model_ConcatenatedOperation_export_steps concatenated formatter
    formatter := t'7
  | Gen.iso19111.model.CoordinateOperation.Conversion conversion =>
    let t'10 ← Gen.iso19111.model.Conversion.export_steps (α := α) conversion formatter
    formatter := t'10
  return Gen.iso19111.pipeline.PipelineFormatter.finish (α := α) formatter lines

@[nospecialize] def Gen.iso19111.model.CoordinateOperation.reads_input_time.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.model.CoordinateOperation α)) : Bool :=
  (let t'1 := self; match t'1 with | Gen.iso19111.model.CoordinateOperation.Conversion operation => (Option.map (fun (text : String) => (let plus := (Rs.words text).map (fun (word : String) => if (Rs.startsWith word (Rs.pChar '+')) = true then word else ("+" ++ word)); (Gen.iso19111.buildop.pipeline_requires_input_time (α := α)) (Rs.join plus " "))) (Gen.iso19111.model.OperationMethod.proj_based_text (α := α) (Gen.iso19111.model.Conversion.method' (α := α) operation))).getD false | Gen.iso19111.model.CoordinateOperation.Transformation operation => Gen.iso19111.model.Transformation.requires_per_coordinate_input_time (α := α) operation | Gen.iso19111.model.CoordinateOperation.Concatenated operation => (if (operation.proj_based.isSome = true) then ((Option.map (fun (text : String) => (Gen.iso19111.buildop.pipeline_requires_input_time (α := α)) text) ((rec' ()).part2.iso19111_model_ConcatenatedOperation_export_to_proj_string operation Gen.iso19111.pipeline.ProjLines.Single).toOption).getD false) else (match t'1 with | Gen.iso19111.model.CoordinateOperation.Concatenated operation => operation.steps.any (fun (step : (Gen.iso19111.model.ConcatenatedStep α)) => (rec' ()).part2.iso19111_model_CoordinateOperation_requires_per_coordinate_input_time step.operation) | _ => default)) | _ => (match t'1 with | Gen.iso19111.model.CoordinateOperation.Concatenated operation => operation.steps.any (fun (step : (Gen.iso19111.model.ConcatenatedStep α)) => (rec' ()).part2.iso19111_model_CoordinateOperation_requires_per_coordinate_input_time step.operation) | _ => default))

@[nospecialize] def Gen.iso19111.model.CoordinateOperation.requires_per_coordinate_input_time.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.model.CoordinateOperation α)) : Bool :=
  (Gen.iso19111.model.CoordinateOperation.epochs (α := α) self).1.isNone && ((rec' ()).part2.iso19111_model_CoordinateOperation_reads_input_time self)

@[nospecialize] def Gen.iso19111.model.Crs.bound_to_wgs84.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Crs α))) := do
  match self with
  | Gen.iso19111.model.Crs.Compound compound =>
    return (← ((rec' ()).part0.iso19111_bound_compound_bound) compound db)
  | _ =>
    pure ()
  if (match self with | Gen.iso19111.model.Crs.Bound _ => true | _ => false) = true then
    return none
  if ((Gen.iso19111.bound.several_unrelated_domains (α := α)) self) = true then
    return none
  let authority := (Option.map (fun (identifier : Gen.iso19111.model.Identifier) => Gen.iso19111.model.Identifier.code_space' (α := α) identifier) (Rs.getO (Gen.iso19111.model.Crs.identifiers (α := α) self) 0)).getD ((fun (_ : Unit) => "") ())
  let t'3 ← (Gen.iso19111.factory.candidate_authorities (α := α)) db "" authority "EPSG"
  for allowed in t'3 do
    let bound := match self with | Gen.iso19111.model.Crs.Vertical _ => ((rec' ()).part0.iso19111_bound_vertical_bound) self db allowed | _ => ((rec' ()).part0.iso19111_bound_horizontal_bound) self db allowed
    match bound with
    | .ok (some bound'4) =>
      return some bound'4
    | _ =>
      pure ()
  return none

@[nospecialize] def Gen.iso19111.model.Crs.create_bound_crs_to_wgs84_if_possible.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Gen.iso19111.model.Crs α) :=
  ((rec' ()).part2.iso19111_model_Crs_bound_to_wgs84 self db).toOption.join.getD self

@[nospecialize] def Gen.iso19111.model.Crs.demote_to_2d.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.model.Crs α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Gen.iso19111.model.Crs α) :=
  (let t'1 := self; match t'1 with | Gen.iso19111.model.Crs.Geographic crs => Gen.iso19111.model.Crs.Geographic ((rec' ()).part2.iso19111_model_GeographicCRS_demote_to_2d crs db) | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic crs) => Gen.iso19111.model.Crs.Geographic ((rec' ()).part2.iso19111_model_GeographicCRS_demote_to_2d crs db) | Gen.iso19111.model.Crs.Projected crs => Gen.iso19111.model.Crs.Projected ((rec' ()).part2.iso19111_model_ProjectedCRS_demote_to_2d crs db) | Gen.iso19111.model.Crs.DerivedProjected crs => Gen.iso19111.model.Crs.DerivedProjected ((rec' ()).part2.iso19111_model_DerivedProjectedCRS_demote_to_2d crs db) | Gen.iso19111.model.Crs.Derived crs => (if ((Gen.iso19111.niche.DerivedCRS.kind (α := α) crs) = Gen.iso19111.niche.DerivedKind.Geographic) then (((rec' ()).part0.iso19111_crs_ops_demote_derived_geographic) crs db) else (match t'1 with | Gen.iso19111.model.Crs.Bound crs => ((rec' ()).part0.iso19111_crs_ops_demote_bound) crs db | Gen.iso19111.model.Crs.Engineering crs => Gen.iso19111.model.Crs.Engineering (Gen.iso19111.model.EngineeringCRS.demote_to_2d (α := α) crs) | Gen.iso19111.model.Crs.Compound crs => (Rs.getO (Gen.iso19111.model.CompoundCRS.components' (α := α) crs) 0).getD self | _ => self)) | _ => (match t'1 with | Gen.iso19111.model.Crs.Bound crs => ((rec' ()).part0.iso19111_crs_ops_demote_bound) crs db | Gen.iso19111.model.Crs.Engineering crs => Gen.iso19111.model.Crs.Engineering (Gen.iso19111.model.EngineeringCRS.demote_to_2d (α := α) crs) | Gen.iso19111.model.Crs.Compound crs => (Rs.getO (Gen.iso19111.model.CompoundCRS.components' (α := α) crs) 0).getD self | _ => self))

@[nospecialize] def Gen.iso19111.model.Crs.promote_to_3d.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.model.Crs α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Gen.iso19111.model.Crs α) :=
  (let t'1 := self; match t'1 with | Gen.iso19111.model.Crs.Geographic crs => Gen.iso19111.model.Crs.Geographic ((rec' ()).part2.iso19111_model_GeographicCRS_promote_to_3d_with_db crs db) | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic crs) => Gen.iso19111.model.Crs.Geographic ((rec' ()).part2.iso19111_model_GeographicCRS_promote_to_3d_with_db crs db) | Gen.iso19111.model.Crs.Projected crs => Gen.iso19111.model.Crs.Projected ((rec' ()).part2.iso19111_model_ProjectedCRS_promote_to_3d crs db) | Gen.iso19111.model.Crs.DerivedProjected crs => Gen.iso19111.model.Crs.DerivedProjected ((rec' ()).part2.iso19111_model_DerivedProjectedCRS_promote_to_3d crs db) | Gen.iso19111.model.Crs.Derived crs => (if ((Gen.iso19111.niche.DerivedCRS.kind (α := α) crs) = Gen.iso19111.niche.DerivedKind.Geographic) then (((rec' ()).part0.iso19111_crs_ops_promote_derived_geographic) crs db) else (match t'1 with | Gen.iso19111.model.Crs.Bound crs => ((rec' ()).part0.iso19111_crs_ops_promote_bound) crs db | Gen.iso19111.model.Crs.Engineering crs => Gen.iso19111.model.Crs.Engineering (Gen.iso19111.model.EngineeringCRS.promote_to_3d (α := α) crs) | _ => self)) | _ => (match t'1 with | Gen.iso19111.model.Crs.Bound crs => ((rec' ()).part0.iso19111_crs_ops_promote_bound) crs db | Gen.iso19111.model.Crs.Engineering crs => Gen.iso19111.model.Crs.Engineering (Gen.iso19111.model.EngineeringCRS.promote_to_3d (α := α) crs) | _ => self))

@[nospecialize] def Gen.iso19111.model.Crs.promote_to_3d_as.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.model.Crs α)) (name : String) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) (axis : (Gen.iso19111.model.Axis α)) : (Gen.iso19111.model.Crs α) := Id.run do
  let mut t'1 : (Gen.iso19111.model.Crs α) := default
  let t'2 := self
  match t'2 with
  | Gen.iso19111.model.Crs.Geographic crs | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic crs) =>
    t'1 := Gen.iso19111.model.Crs.Geographic ((rec' ()).part2.iso19111_model_GeographicCRS_promote_to_3d_with_axis crs db (some axis))
  | Gen.iso19111.model.Crs.Projected crs =>
    if ((Int.ofNat (Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.ProjectedCRS.coordinate_system' (α := α) crs)).size) = (2 : Int)) then
      let mut projected := (rec' ()).part2.iso19111_model_ProjectedCRS_promote_to_3d crs db
      projected := ({ projected with coordinate_system := ({ projected.coordinate_system with axes := Rs.setIdx projected.coordinate_system.axes (2 : Int) axis } : (Gen.iso19111.model.CartesianCS α)) } : (Gen.iso19111.model.ProjectedCRS α))
      t'1 := Gen.iso19111.model.Crs.Projected projected
    else
      match t'2 with
      | Gen.iso19111.model.Crs.Engineering crs =>
        if ((Int.ofNat (Gen.iso19111.model.CoordinateSystem.axes (α := α) (Gen.iso19111.model.EngineeringCRS.coordinate_system' (α := α) crs)).size) = (2 : Int)) then
          t'1 := Gen.iso19111.model.Crs.Engineering (Gen.iso19111.model.EngineeringCRS.promote_to_3d_with_axis (α := α) crs axis)
        else
          match t'2 with
          | Gen.iso19111.model.Crs.Bound crs =>
            let source := (rec' ()).part2.iso19111_model_Crs_promote_to_3d_as crs.source name db axis
            if ((Gen.iso19111.crs_ops.operation_has_towgs84 (α := α)) crs.transformation) = true then
              return Gen.iso19111.model.Crs.Bound ((Gen.iso19111.model.BoundCRS.create (α := α)) source ((rec' ()).part2.iso19111_model_Crs_promote_to_3d crs.target db) (((rec' ()).part0.iso19111_crs_ops_promote_operation) crs.transformation db))
            else
              return Gen.iso19111.model.Crs.Bound ((Gen.iso19111.model.BoundCRS.create (α := α)) source crs.target crs.transformation)
          | _ =>
            return self
      | _ =>
        match t'2 with
        | Gen.iso19111.model.Crs.Bound crs =>
          let source := (rec' ()).part2.iso19111_model_Crs_promote_to_3d_as crs.source name db axis
          if ((Gen.iso19111.crs_ops.operation_has_towgs84 (α := α)) crs.transformation) = true then
            return Gen.iso19111.model.Crs.Bound ((Gen.iso19111.model.BoundCRS.create (α := α)) source ((rec' ()).part2.iso19111_model_Crs_promote_to_3d crs.target db) (((rec' ()).part0.iso19111_crs_ops_promote_operation) crs.transformation db))
          else
            return Gen.iso19111.model.Crs.Bound ((Gen.iso19111.model.BoundCRS.create (α := α)) source crs.target crs.transformation)
        | _ =>
          return self
  | _ =>
    match t'2 with
    | Gen.iso19111.model.Crs.Engineering crs =>
      if ((Int.ofNat (Gen.iso19111.model.CoordinateSystem.axes (α := α) (Gen.iso19111.model.EngineeringCRS.coordinate_system' (α := α) crs)).size) = (2 : Int)) then
        t'1 := Gen.iso19111.model.Crs.Engineering (Gen.iso19111.model.EngineeringCRS.promote_to_3d_with_axis (α := α) crs axis)
      else
        match t'2 with
        | Gen.iso19111.model.Crs.Bound crs =>
          let source := (rec' ()).part2.iso19111_model_Crs_promote_to_3d_as crs.source name db axis
          if ((Gen.iso19111.crs_ops.operation_has_towgs84 (α := α)) crs.transformation) = true then
            return Gen.iso19111.model.Crs.Bound ((Gen.iso19111.model.BoundCRS.create (α := α)) source ((rec' ()).part2.iso19111_model_Crs_promote_to_3d crs.target db) (((rec' ()).part0.iso19111_crs_ops_promote_operation) crs.transformation db))
          else
            return Gen.iso19111.model.Crs.Bound ((Gen.iso19111.model.BoundCRS.create (α := α)) source crs.target crs.transformation)
        | _ =>
          return self
    | _ =>
      match t'2 with
      | Gen.iso19111.model.Crs.Bound crs =>
        let source := (rec' ()).part2.iso19111_model_Crs_promote_to_3d_as crs.source name db axis
        if ((Gen.iso19111.crs_ops.operation_has_towgs84 (α := α)) crs.transformation) = true then
          return Gen.iso19111.model.Crs.Bound ((Gen.iso19111.model.BoundCRS.create (α := α)) source ((rec' ()).part2.iso19111_model_Crs_promote_to_3d crs.target db) (((rec' ()).part0.iso19111_crs_ops_promote_operation) crs.transformation db))
        else
          return Gen.iso19111.model.Crs.Bound ((Gen.iso19111.model.BoundCRS.create (α := α)) source crs.target crs.transformation)
      | _ =>
        return self
  let mut promoted := t'1
  if (¬ (name.isEmpty = true)) ∧ ((Gen.iso19111.model.Crs.identifiers (α := α) promoted).isEmpty = true) then
    let t'15 := ({ (Gen.iso19111.model.Crs.identified_mut (α := α) promoted) with name := name } : (Gen.iso19111.model.Identified α))
    let t'17 := t'15
    match promoted with
    | Gen.iso19111.model.Crs.Geographic crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'17 } : (Gen.iso19111.model.GeographicCRS α))
      promoted := Gen.iso19111.model.Crs.Geographic crs
    | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic crs) =>
      let mut crs := crs
      crs := ({ crs with identified := t'17 } : (Gen.iso19111.model.GeographicCRS α))
      promoted := Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic crs)
    | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric crs) =>
      let mut crs := crs
      crs := ({ crs with identified := t'17 } : (Gen.iso19111.model.GeocentricCRS α))
      promoted := Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric crs)
    | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Spherical crs) =>
      let mut crs := crs
      crs := ({ crs with identified := t'17 } : (Gen.iso19111.model.SphericalGeodeticCRS α))
      promoted := Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Spherical crs)
    | Gen.iso19111.model.Crs.Projected crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'17 } : (Gen.iso19111.model.ProjectedCRS α))
      promoted := Gen.iso19111.model.Crs.Projected crs
    | Gen.iso19111.model.Crs.Vertical crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'17 } : (Gen.iso19111.model.VerticalCRS α))
      promoted := Gen.iso19111.model.Crs.Vertical crs
    | Gen.iso19111.model.Crs.Compound crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'17 } : (Gen.iso19111.model.CompoundCRS α))
      promoted := Gen.iso19111.model.Crs.Compound crs
    | Gen.iso19111.model.Crs.Bound crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'17 } : (Gen.iso19111.model.BoundCRS α))
      promoted := Gen.iso19111.model.Crs.Bound crs
    | Gen.iso19111.model.Crs.Engineering crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'17 } : (Gen.iso19111.model.EngineeringCRS α))
      promoted := Gen.iso19111.model.Crs.Engineering crs
    | Gen.iso19111.model.Crs.DerivedProjected crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'17 } : (Gen.iso19111.model.DerivedProjectedCRS α))
      promoted := Gen.iso19111.model.Crs.DerivedProjected crs
    | Gen.iso19111.model.Crs.Temporal crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'17 } : (Gen.iso19111.niche.TemporalCRS α))
      promoted := Gen.iso19111.model.Crs.Temporal crs
    | Gen.iso19111.model.Crs.Parametric crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'17 } : (Gen.iso19111.niche.ParametricCRS α))
      promoted := Gen.iso19111.model.Crs.Parametric crs
    | Gen.iso19111.model.Crs.Derived crs =>
      let mut crs := crs
      crs := ({ crs with identified := t'17 } : (Gen.iso19111.niche.DerivedCRS α))
      promoted := Gen.iso19111.model.Crs.Derived crs
  return promoted

@[nospecialize] def Gen.iso19111.model.DerivedProjectedCRS.demote_to_2d.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.model.DerivedProjectedCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Gen.iso19111.model.DerivedProjectedCRS α) := Id.run do
  let Gen.iso19111.model.CoordinateSystem.Cartesian cs := self.coordinate_system
    | return self
  if (Int.ofNat cs.axes.size) ≠ (3 : Int) then
    return self
  let mut coordinate_system := cs
  coordinate_system := ({ coordinate_system with axes := Rs.slice coordinate_system.axes 0 (2 : Int) } : (Gen.iso19111.model.CartesianCS α))
  return ({ identified := (Gen.iso19111.model.Identified.named (α := α)) (Gen.iso19111.model.DerivedProjectedCRS.name (α := α) self), base := (rec' ()).part2.iso19111_model_ProjectedCRS_demote_to_2d self.base db, conversion := self.conversion, coordinate_system := Gen.iso19111.model.CoordinateSystem.Cartesian coordinate_system } : (Gen.iso19111.model.DerivedProjectedCRS α))

@[nospecialize] def Gen.iso19111.model.DerivedProjectedCRS.promote_to_3d.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.model.DerivedProjectedCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Gen.iso19111.model.DerivedProjectedCRS α) := Id.run do
  let Gen.iso19111.model.CoordinateSystem.Cartesian cs := self.coordinate_system
    | return self
  if (Int.ofNat cs.axes.size) ≠ (2 : Int) then
    return self
  let unit := Gen.iso19111.model.Axis.unit' (α := α) (Rs.idx cs.axes (0 : Int))
  let mut coordinate_system := cs
  coordinate_system := ({ coordinate_system with axes := coordinate_system.axes.push ((Gen.iso19111.model.Axis.new (α := α)) "Ellipsoidal height" "h" "up" unit) } : (Gen.iso19111.model.CartesianCS α))
  return ({ identified := (Gen.iso19111.identify.promoted_properties (α := α)) self.identified, base := (rec' ()).part2.iso19111_model_ProjectedCRS_promote_to_3d self.base db, conversion := self.conversion, coordinate_system := Gen.iso19111.model.CoordinateSystem.Cartesian coordinate_system } : (Gen.iso19111.model.DerivedProjectedCRS α))

@[nospecialize] def Gen.iso19111.model.GeographicCRS.demote_to_2d.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.model.GeographicCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Gen.iso19111.model.GeographicCRS α) := Id.run do
  if (Int.ofNat self.coordinate_system.axes.size) ≠ (3 : Int) then
    return self
  match db with
  | some db'1 =>
    if (Int.ofNat (Gen.iso19111.model.GeographicCRS.identifiers (α := α) self).size) = (1 : Int) then
      let identifier := Rs.idx (Gen.iso19111.model.GeographicCRS.identifiers (α := α) self) (0 : Int)
      match (rec' ()).part1.iso19111_factory_AuthorityFactory_create_geographic_2d_crs_from_name ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db'1 (Gen.iso19111.model.Identifier.code_space' (α := α) identifier)) (Gen.iso19111.model.GeographicCRS.name (α := α) self) with
      | .ok (some found) =>
        if (Gen.iso19111.model.GeographicCRS.is_2d_part_of_3d (α := α) found self) = true then
          return found
      | _ =>
        pure ()
  | _ =>
    pure ()
  let mut crs := self
  crs := ({ crs with coordinate_system := ({ crs.coordinate_system with axes := Rs.slice crs.coordinate_system.axes 0 (2 : Int) } : (Gen.iso19111.model.EllipsoidalCS α)) } : (Gen.iso19111.model.GeographicCRS α))
  crs := ({ crs with identified := ({ crs.identified with identifiers := #[] } : (Gen.iso19111.model.Identified α)) } : (Gen.iso19111.model.GeographicCRS α))
  return crs

@[nospecialize] def Gen.iso19111.model.GeographicCRS.promote_to_3d_with_axis.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.model.GeographicCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) (axis : (Option (Gen.iso19111.model.Axis α))) : (Gen.iso19111.model.GeographicCRS α) := Id.run do
  let some axis'1 := axis
    | return (rec' ()).part2.iso19111_model_GeographicCRS_promote_to_3d_with_db self db
  if (Int.ofNat self.coordinate_system.axes.size) ≠ (2 : Int) then
    return self
  match db with
  | some db'3 =>
    if (Int.ofNat (Gen.iso19111.model.GeographicCRS.identifiers (α := α) self).size) = (1 : Int) then
      let identifier := Rs.idx (Gen.iso19111.model.GeographicCRS.identifiers (α := α) self) (0 : Int)
      match (rec' ()).part1.iso19111_factory_AuthorityFactory_create_geographic_3d_crs_from_name ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db'3 (Gen.iso19111.model.Identifier.code_space' (α := α) identifier)) (Gen.iso19111.model.GeographicCRS.name (α := α) self) with
      | .ok (some found) =>
        let height_matches := (Option.map (fun (height : (Gen.iso19111.model.Axis α)) => ((Rs.eqIgnoreCase (Gen.iso19111.model.Axis.direction' (α := α) height) (Gen.iso19111.model.Axis.direction' (α := α) axis'1)) && (decide ((Gen.iso19111.model.UnitOfMeasure.kind' (α := α) (Gen.iso19111.model.Axis.unit' (α := α) height)) = (Gen.iso19111.model.UnitOfMeasure.kind' (α := α) (Gen.iso19111.model.Axis.unit' (α := α) axis'1))))) && (decide ((Num.abs ((Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) height)) - (Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) axis'1)))) ≤ (1.0e-10 : α)))) (Rs.getO (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) found)) (2 : Int))).getD false
        if (height_matches = true) ∧ ((Gen.iso19111.model.GeographicCRS.is_2d_part_of_3d (α := α) self found) = true) then
          return found
      | _ =>
        pure ()
  | _ =>
    pure ()
  let mut crs := Gen.iso19111.model.GeographicCRS.promote_to_3d (α := α) self
  let t'7 := (2 : Int)
  if 0 ≤ t'7 ∧ t'7 < Int.ofNat crs.coordinate_system.axes.size then
    let t'10 := t'7
    crs := ({ crs with coordinate_system := ({ crs.coordinate_system with axes := Rs.setIdx crs.coordinate_system.axes t'10 axis'1 } : (Gen.iso19111.model.EllipsoidalCS α)) } : (Gen.iso19111.model.GeographicCRS α))
  crs := ({ crs with identified := (Gen.iso19111.identify.promoted_properties (α := α)) self.identified } : (Gen.iso19111.model.GeographicCRS α))
  return crs

@[nospecialize] def Gen.iso19111.model.GeographicCRS.promote_to_3d_with_db.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.model.GeographicCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Gen.iso19111.model.GeographicCRS α) := Id.run do
  if (Int.ofNat self.coordinate_system.axes.size) ≠ (2 : Int) then
    return self
  match db with
  | some db'1 =>
    if (Int.ofNat (Gen.iso19111.model.GeographicCRS.identifiers (α := α) self).size) = (1 : Int) then
      let identifier := Rs.idx (Gen.iso19111.model.GeographicCRS.identifiers (α := α) self) (0 : Int)
      match (rec' ()).part1.iso19111_factory_AuthorityFactory_create_geographic_3d_crs_from_name ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db'1 (Gen.iso19111.model.Identifier.code_space' (α := α) identifier)) (Gen.iso19111.model.GeographicCRS.name (α := α) self) with
      | .ok (some found) =>
        let height_matches := (Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => ((decide ((Gen.iso19111.model.Axis.direction' (α := α) axis) = "up")) && (decide ((Gen.iso19111.model.UnitOfMeasure.kind' (α := α) (Gen.iso19111.model.Axis.unit' (α := α) axis)) = Gen.iso19111.model.UnitKind.Linear))) && (decide ((Num.abs ((Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) axis)) - (1.0 : α))) ≤ (1.0e-10 : α)))) (Rs.getO (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) found)) (2 : Int))).getD false
        if (height_matches = true) ∧ ((Gen.iso19111.model.GeographicCRS.is_2d_part_of_3d (α := α) self found) = true) then
          return found
      | _ =>
        pure ()
  | _ =>
    pure ()
  let mut crs := Gen.iso19111.model.GeographicCRS.promote_to_3d (α := α) self
  crs := ({ crs with identified := (Gen.iso19111.identify.promoted_properties (α := α)) self.identified } : (Gen.iso19111.model.GeographicCRS α))
  return crs

@[nospecialize] def Gen.iso19111.model.ProjectedCRS.demote_to_2d.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.model.ProjectedCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Gen.iso19111.model.ProjectedCRS α) := Id.run do
  if (Int.ofNat self.coordinate_system.axes.size) ≠ (3 : Int) then
    return self
  let base := match self.base with | Gen.iso19111.model.GeodeticCRS.Geographic crs => Gen.iso19111.model.GeodeticCRS.Geographic ((rec' ()).part2.iso19111_model_GeographicCRS_demote_to_2d crs db) | other => other
  let mut coordinate_system := self.coordinate_system
  coordinate_system := ({ coordinate_system with axes := Rs.slice coordinate_system.axes 0 (2 : Int) } : (Gen.iso19111.model.CartesianCS α))
  return ({ identified := (Gen.iso19111.model.Identified.named (α := α)) (Gen.iso19111.model.ProjectedCRS.name (α := α) self), base := base, conversion := self.conversion, coordinate_system := coordinate_system, implicit_cs := self.implicit_cs } : (Gen.iso19111.model.ProjectedCRS α))

@[nospecialize] def Gen.iso19111.model.ProjectedCRS.promote_to_3d.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.model.ProjectedCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Gen.iso19111.model.ProjectedCRS α) :=
  (let base := match self.base with | Gen.iso19111.model.GeodeticCRS.Geographic crs => Gen.iso19111.model.GeodeticCRS.Geographic ((rec' ()).part2.iso19111_model_GeographicCRS_promote_to_3d_with_db crs db) | other => other; Gen.iso19111.model.ProjectedCRS.promote_with_base (α := α) self base)

@[nospecialize] def Gen.iso19111.model.Transformation.export_steps.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.model.Transformation α)) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  if self.point_motion = true then
    let t'3 := Gen.iso19111.transform_export.point_motion_velocity_grid (α := α) self formatter
    match t'3 with
    | .ok t'2 =>
      formatter := t'2
    | .error _ => pure ()
    Except.map (fun _ => ()) t'3
    return formatter
  if self.inverted = true then
    let t'5 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
    formatter := t'5
    let forward := if (Gen.iso19111.model.Transformation.is_built_from_exports (α := α) self) = true then self else ({ self with source_epoch := self.target_epoch, target_epoch := self.source_epoch } : (Gen.iso19111.model.Transformation α))
    let t'7 ← (rec' ()).part2.iso19111_transform_export_export_forward forward (Gen.iso19111.model.Transformation.target_crs (α := α) self) (Gen.iso19111.model.Transformation.source_crs (α := α) self) formatter
    formatter := t'7
    let t'9 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
    formatter := t'9
    return formatter
  else
    let t'12 := (rec' ()).part2.iso19111_transform_export_export_forward self (Gen.iso19111.model.Transformation.source_crs (α := α) self) (Gen.iso19111.model.Transformation.target_crs (α := α) self) formatter
    match t'12 with
    | .ok t'11 =>
      formatter := t'11
    | .error _ => pure ()
    Except.map (fun _ => ()) t'12
    return formatter

@[nospecialize] def Gen.iso19111.model.Transformation.export_to_proj_string.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.model.Transformation α)) (lines : Gen.iso19111.pipeline.ProjLines) : (Except Gen.iso19111.model.FactoryError String) := do
  let mut formatter := Gen.iso19111.pipeline.PipelineFormatter.with_grid_steps (α := α) ((Gen.iso19111.pipeline.PipelineFormatter.with_grid_names (α := α)) #[])
  let t'2 ← (rec' ()).part2.iso19111_model_Transformation_export_steps self formatter
  formatter := t'2
  return Gen.iso19111.pipeline.PipelineFormatter.finish (α := α) formatter lines

@[nospecialize] def Gen.iso19111.model.lax_geographic_pair.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (first : (Gen.iso19111.model.Crs α)) (second : (Gen.iso19111.model.Crs α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Crs α))) := do
  let some second_geographic := match second with | Gen.iso19111.model.Crs.Geographic second_geographic | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic second_geographic) => some second_geographic | _ => none
    | return none
  let horizontal_source := match first with | Gen.iso19111.model.Crs.Bound bound => Gen.iso19111.model.BoundCRS.source_crs (α := α) bound | other => other
  let mut t'1 : (Option (Gen.iso19111.model.GeographicCRS α)) := default
  match horizontal_source with
  | Gen.iso19111.model.Crs.Geographic geographic | Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geographic geographic) =>
    t'1 := some geographic
  | Gen.iso19111.model.Crs.Projected projected =>
    match Gen.iso19111.model.ProjectedCRS.base_crs (α := α) projected with
    | Gen.iso19111.model.GeodeticCRS.Geographic geographic =>
      t'1 := some geographic
    | _ =>
      t'1 := none
  | _ =>
    return none
  let horizontal := t'1
  let demoted := (rec' ()).part2.iso19111_model_GeographicCRS_demote_to_2d second_geographic db
  let equivalent := (Option.map (fun (horizontal'7 : (Gen.iso19111.model.GeographicCRS α)) => Gen.iso19111.model.GeographicCRS.is_equivalent_to_with (α := α) horizontal'7 demoted Gen.iso19111.equiv.Equivalence.Equivalent) horizontal).getD false
  if ¬ (equivalent = true) then
    throw (Gen.iso19111.model.FactoryError.Invalid "The 'vertical' geographic CRS is not equivalent to the geographic CRS of the horizontal part")
  let mut promoted := (rec' ()).part2.iso19111_model_Crs_promote_to_3d first db
  let t'9 := Gen.iso19111.model.set_non_conformant_wkt1 (α := α) promoted
  promoted := t'9
  return some promoted

@[nospecialize] def Gen.iso19111.projstring.create_crs_from_proj_string.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (definition : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) :=
  ((rec' ()).part2.iso19111_projstring_crs_from_proj_string) definition none

@[nospecialize] def Gen.iso19111.projstring.create_crs_from_proj_string_with_database.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (definition : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) :=
  ((rec' ()).part2.iso19111_projstring_crs_from_proj_string) definition (some db)

@[nospecialize] def Gen.iso19111.projstring.crs_from_proj_string.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (definition : String) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) := do
  let tokens := (Gen.iso19111.projstring.proj_tokens (α := α)) definition
  let t'1 ← (Gen.iso19111.bound_import.vertical_from_units (α := α)) tokens
  match t'1 with
  | some vertical =>
    return vertical
  | _ =>
    pure ()
  match ((rec' ()).part2.iso19111_projstring_proj_string_refusal) definition with
  | some (_, refusal) =>
    throw (Gen.iso19111.model.FactoryError.Invalid refusal)
  | _ =>
    pure ()
  let tokens'2 := ((rec' ()).part2.iso19111_projstring_keys_read_by_proj) definition tokens
  if ((Rs.words definition).any (fun (word : String) => (let word'3 := (Rs.stripPrefix word (Rs.pChar '+')).getD word; decide (word'3 = "proj=pipeline")))) = true then
    let t'4 ← (Gen.iso19111.projstring.krovak_from_pipeline (α := α)) tokens'2
    match t'4 with
    | some crs =>
      return (← (Gen.iso19111.bound_import.bind_if_needed (α := α)) tokens'2 crs db)
    | none =>
      return (← (Gen.iso19111.projstring.pipeline_crs (α := α)) definition)
  let proj := (Gen.iso19111.projstring.token (α := α)) tokens'2 "proj"
  let mut t'5 : (Gen.iso19111.model.Crs α) := default
  if (match proj with | "longlat" | "lonlat" | "latlong" | "latlon" => true | _ => false) = true then
    let t'6 ← (Gen.iso19111.projstring.geographic_from_proj_string (α := α)) tokens'2
    t'5 := t'6
  else
    if (match proj with | "geocent" | "cart" => true | _ => false) = true then
      let t'7 ← (Gen.iso19111.proj_crs.geocentric_from_proj_string (α := α)) tokens'2
      t'5 := t'7
    else
      if proj = "pipeline" then
        let t'8 ← (Gen.iso19111.projstring.krovak_from_pipeline (α := α)) tokens'2
        match t'8 with
        | some crs =>
          t'5 := crs
        | none =>
          let t'9 ← (Gen.iso19111.projstring.projected_from_proj_string (α := α)) tokens'2
          t'5 := t'9
      else
        let t'10 ← (Gen.iso19111.projstring.projected_from_proj_string (α := α)) tokens'2
        t'5 := t'10
  let mut crs := t'5
  if ((Gen.iso19111.projstring.keeps_proj_string (α := α)) crs proj tokens'2) = true then
    let t'12 := Gen.iso19111.projstring.attach_proj_extension (α := α) crs proj tokens'2
    crs := t'12
  (Gen.iso19111.bound_import.bind_if_needed (α := α)) tokens'2 crs db

@[nospecialize] def Gen.iso19111.projstring.keys_read_by_proj.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (definition : String) (tokens : (Array (String × String))) : (Array (String × String)) := Id.run do
  if (tokens.any (fun ((key, _) : (String × String)) => decide (key = "step"))) = true then
    return tokens
  let .ok operation := ((rec' ()).part0.engine_Operation_create_keeping_unknown) definition
    | return tokens
  let read := ((Gen.engine.Operation.parameters' (α := α) operation).filter (fun (parameter : Gen.engine.ParamUse) => parameter.used)).map (fun (parameter : Gen.engine.ParamUse) => (Option.map (fun ((key, _) : (String × String)) => key) (Rs.splitOnce parameter.text (Rs.pChar '='))).getD parameter.text)
  if read.isEmpty = true then
    return tokens
  let proj := (Gen.iso19111.projstring.token (α := α)) tokens "proj"
  let has_geoidgrids := ((Gen.iso19111.projstring.param_token (α := α)) tokens "geoidgrids").isSome
  let mut seen : (Array String) := #[]
  let mut t'1 : (Array (String × String)) := default
  if True then
    let mut kept_c : (Array (String × String)) := #[]
    for item_c in tokens do
      let (key, _) := item_c
      if (match key with | "proj" | "type" | "title" => true | _ => false) = true then
        if True then
          if true = true then
            kept_c := kept_c.push item_c
          continue
      if (seen.contains key) = true then
        if True then
          if false = true then
            kept_c := kept_c.push item_c
          continue
      seen := seen.push key
      if (((read.contains key) = true) ∨ (((match proj with | "krovak" | "mod_krovak" => true | _ => false) = true) ∧ (key = "alpha"))) ∨ ((key = "geoid_crs") ∧ (has_geoidgrids = true)) then
        kept_c := kept_c.push item_c
    t'1 := kept_c
  return t'1

@[nospecialize] def Gen.iso19111.projstring.proj_string_refusal.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (definition : String) : (Option (Int × String)) := do
  let tokens := (Gen.iso19111.projstring.proj_tokens (α := α)) definition
  let is_crs := tokens.any (fun ((key, value) : (String × String)) => (decide (key = "type")) && (decide (value = "crs")))
  let t'1 ← Rs.errOf ((Gen.log_channel.muted (α := α)) (fun (_ : Unit) => ((rec' ()).part0.engine_Operation_create_keeping_unknown) definition) : (Except Gen.engine.CreateError (Gen.engine.Operation α)))
  let error := t'1
  if (is_crs = true) ∧ ((Gen.engine.CreateError.is_missing_file (α := α) error) = true) then
    return (← none)
  let name := if (tokens.any (fun ((key, _) : (String × String)) => decide (key = "step"))) = true then "pipeline" else ((Gen.iso19111.projstring.token (α := α)) tokens "proj")
  let t'2 := error
  match t'2 with
  | Gen.engine.CreateError.Syntax text =>
    return (← some ((Gen.errno.PROJ_ERR_INVALID_OP_WRONG_SYNTAX (α := α) : Int), text))
  | Gen.engine.CreateError.UnknownProj _ =>
    if (name ≠ "pipeline") then
      let code := (Gen.errno.PROJ_ERR_INVALID_OP_ILLEGAL_ARG_VALUE (α := α) : Int)
      let label : String := ((Gen.errno.error_string (α := α)) code).getD default
      return (← some (code, "Error " ++ (toString code) ++ " (" ++ label ++ "): Unknown projection"))
    else
      match t'2 with
      | Gen.engine.CreateError.NoShape =>
        let code := (Gen.errno.PROJ_ERR_INVALID_OP_ILLEGAL_ARG_VALUE (α := α) : Int)
        return (← some (code, (Gen.iso19111.projstring.with_code (α := α)) code "pj_init_ctx" ((Gen.engine.CreateError.fmt (α := α) error "").toOption.getD "")))
      | _ =>
        pure ()
  | _ =>
    match t'2 with
    | Gen.engine.CreateError.NoShape =>
      let code := (Gen.errno.PROJ_ERR_INVALID_OP_ILLEGAL_ARG_VALUE (α := α) : Int)
      return (← some (code, (Gen.iso19111.projstring.with_code (α := α)) code "pj_init_ctx" ((Gen.engine.CreateError.fmt (α := α) error "").toOption.getD "")))
    | _ =>
      pure ()
  let (code, detail) := match ((Gen.iso19111.projstring.frame_reason (α := α)) error tokens, error) with | (some reason, _) => ((Gen.errno.PROJ_ERR_INVALID_OP_ILLEGAL_ARG_VALUE (α := α) : Int), reason) | (none, Gen.engine.CreateError.Rejected code text) => (code, text) | (none, Gen.engine.CreateError.MissingArgument _) => ((Gen.errno.PROJ_ERR_INVALID_OP_MISSING_ARG (α := α) : Int), (Gen.engine.CreateError.fmt (α := α) error "").toOption.getD "") | (none, Gen.engine.CreateError.NoInverse _) => ((Gen.errno.PROJ_ERR_OTHER_NO_INVERSE_OP (α := α) : Int), (Gen.engine.CreateError.fmt (α := α) error "").toOption.getD "") | (none, Gen.engine.CreateError.Unsupported "grid") => ((Gen.errno.PROJ_ERR_INVALID_OP_FILE_NOT_FOUND_OR_INVALID (α := α) : Int), (Gen.engine.CreateError.fmt (α := α) error "").toOption.getD "") | (none, _) => ((Gen.errno.PROJ_ERR_INVALID_OP_ILLEGAL_ARG_VALUE (α := α) : Int), (Gen.engine.CreateError.fmt (α := α) error "").toOption.getD "")
  some (code, (Gen.iso19111.projstring.with_code (α := α)) code name detail)

@[nospecialize] def Gen.iso19111.select.characteristics.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (operation : (Gen.iso19111.model.CoordinateOperation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (availability : Gen.iso19111.factory.GridAvailabilityUse) (names : Gen.iso19111.factory.AlternativeGridNames) (extents : (Gen.iso19111.factory.SortExtents α)) : (Gen.iso19111.select.Characteristics α) :=
  (let name := Gen.iso19111.model.CoordinateOperation.name (α := α) operation; let text := ((rec' ()).part2.iso19111_select_export') operation source target db; let (exportable, proj_step_count, xyz_gridshift) := match text with | .ok text'1 => (let xyz := Rs.contains text'1 (Rs.pStr "+proj=xyzgridshift"); let steps := if xyz = true then (0 : Int) else ((Gen.iso19111.select.proj_steps (α := α)) text'1); (true, steps, xyz)) | .error _ => (false, (0 : Int), false); let grids := (Gen.iso19111.select.grid_names (α := α)) operation; let descriptions := (Gen.iso19111.select.sort_grids (α := α)) operation db availability names; let grids_available := (decide (availability ≠ Gen.iso19111.factory.GridAvailabilityUse.UseForSorting)) || (descriptions.all (fun (grid : Gen.iso19111.factory.GridDescription) => grid.info.available)); let grids_known := descriptions.all (fun (grid : Gen.iso19111.factory.GridDescription) => ((!grid.info.package_name.isEmpty) || ((!grid.info.url.isEmpty) && grid.info.open_license)) || grid.info.available); let op_box := ((Gen.iso19111.factory.operation_extent (α := α)) operation).bind (fun (extent : (Gen.iso19111.model.ObjectDomain α)) => Gen.iso19111.model.ObjectDomain.bounding_box (α := α) extent); let area := (Gen.iso19111.select.pseudo_area_of (α := α)) op_box extents; let accuracy := ((rec' ()).part0.iso19111_compound_get_accuracy) operation; let etrs_pair := (Gen.iso19111.select.etrs_pair (α := α)) operation; ({ area := area, accuracy := accuracy, exportable := exportable, has_grids := !grids.isEmpty, grids_available := grids_available, grids_known := grids_known, step_count := (Gen.iso19111.select.step_count (α := α)) operation, proj_step_count := proj_step_count, approx := Gen.iso19111.model.CoordinateOperation.has_ballpark_transformation (α := α) operation, ballpark_vertical := Rs.contains name (Rs.pStr (Gen.iso19111.select.BALLPARK_VERTICAL_TRANSFORMATION (α := α) : String)), null := (Gen.iso19111.select.is_null_transformation (α := α)) name, xyz_gridshift := xyz_gridshift, etrs_pair := etrs_pair, uses_etrf2000 := Rs.contains name (Rs.pStr "ETRF2000"), uses_etrs89_generic := Rs.contains name (Rs.pStr "ETRS89 to ETRS89-"), name := name } : (Gen.iso19111.select.Characteristics α)))

@[nospecialize] def Gen.iso19111.select.export'.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (operation : (Gen.iso19111.model.CoordinateOperation α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError String) := do
  let t'1 := operation
  match t'1 with
  | Gen.iso19111.model.CoordinateOperation.Transformation _ | Gen.iso19111.model.CoordinateOperation.Concatenated _ =>
    (rec' ()).part2.iso19111_model_CoordinateOperation_export_to_proj_string_with_database operation db Gen.iso19111.pipeline.ProjLines.Single
  | Gen.iso19111.model.CoordinateOperation.Conversion conversion =>
    if (((Gen.iso19111.model.Conversion.source_crs (α := α) conversion).isSome = true) ∧ ((Gen.iso19111.model.Conversion.target_crs (α := α) conversion).isSome = true)) then
      Gen.iso19111.model.Conversion.export_pipeline (α := α) conversion Gen.iso19111.pipeline.ProjLines.Single
    else
      match t'1 with
      | Gen.iso19111.model.CoordinateOperation.Conversion conversion =>
        if ((match Gen.iso19111.model.OperationMethod.epsg_text (α := α) (Gen.iso19111.model.Conversion.method' (α := α) conversion) with | "9843" | "9844" => true | _ => false) = true) then
          let mut formatter : Gen.iso19111.pipeline.PipelineFormatter := (default : Gen.iso19111.pipeline.PipelineFormatter)
          if conversion.inverted = true then
            let t'6 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
            formatter := t'6
          let t'8 ← Gen.iso19111.transform_export.axis_order_reversal (α := α) (some source) (some target) formatter
          formatter := t'8
          if conversion.inverted = true then
            let t'10 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
            formatter := t'10
          return Gen.iso19111.pipeline.PipelineFormatter.finish (α := α) formatter Gen.iso19111.pipeline.ProjLines.Single
        else
          match t'1 with
          | Gen.iso19111.model.CoordinateOperation.Conversion conversion =>
            if (conversion.inverted = true) then
              throw (Gen.iso19111.model.FactoryError.Format ("inverse conversion " ++ (Gen.iso19111.model.Conversion.name (α := α) conversion) ++ " has no PROJ string in this crate"))
            else
              match t'1 with
              | Gen.iso19111.model.CoordinateOperation.Conversion _ =>
                (Gen.iso19111.projstring.operation_proj_string (α := α)) source target
              | _ =>
                throw default
          | _ =>
            match t'1 with
            | Gen.iso19111.model.CoordinateOperation.Conversion _ =>
              (Gen.iso19111.projstring.operation_proj_string (α := α)) source target
            | _ =>
              throw default
      | _ =>
        match t'1 with
        | Gen.iso19111.model.CoordinateOperation.Conversion conversion =>
          if (conversion.inverted = true) then
            throw (Gen.iso19111.model.FactoryError.Format ("inverse conversion " ++ (Gen.iso19111.model.Conversion.name (α := α) conversion) ++ " has no PROJ string in this crate"))
          else
            match t'1 with
            | Gen.iso19111.model.CoordinateOperation.Conversion _ =>
              (Gen.iso19111.projstring.operation_proj_string (α := α)) source target
            | _ =>
              throw default
        | _ =>
          match t'1 with
          | Gen.iso19111.model.CoordinateOperation.Conversion _ =>
            (Gen.iso19111.projstring.operation_proj_string (α := α)) source target
          | _ =>
            throw default
  | _ =>
    match t'1 with
    | Gen.iso19111.model.CoordinateOperation.Conversion conversion =>
      if ((match Gen.iso19111.model.OperationMethod.epsg_text (α := α) (Gen.iso19111.model.Conversion.method' (α := α) conversion) with | "9843" | "9844" => true | _ => false) = true) then
        let mut formatter : Gen.iso19111.pipeline.PipelineFormatter := (default : Gen.iso19111.pipeline.PipelineFormatter)
        if conversion.inverted = true then
          let t'19 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
          formatter := t'19
        let t'21 ← Gen.iso19111.transform_export.axis_order_reversal (α := α) (some source) (some target) formatter
        formatter := t'21
        if conversion.inverted = true then
          let t'23 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
          formatter := t'23
        return Gen.iso19111.pipeline.PipelineFormatter.finish (α := α) formatter Gen.iso19111.pipeline.ProjLines.Single
      else
        match t'1 with
        | Gen.iso19111.model.CoordinateOperation.Conversion conversion =>
          if (conversion.inverted = true) then
            throw (Gen.iso19111.model.FactoryError.Format ("inverse conversion " ++ (Gen.iso19111.model.Conversion.name (α := α) conversion) ++ " has no PROJ string in this crate"))
          else
            match t'1 with
            | Gen.iso19111.model.CoordinateOperation.Conversion _ =>
              (Gen.iso19111.projstring.operation_proj_string (α := α)) source target
            | _ =>
              throw default
        | _ =>
          match t'1 with
          | Gen.iso19111.model.CoordinateOperation.Conversion _ =>
            (Gen.iso19111.projstring.operation_proj_string (α := α)) source target
          | _ =>
            throw default
    | _ =>
      match t'1 with
      | Gen.iso19111.model.CoordinateOperation.Conversion conversion =>
        if (conversion.inverted = true) then
          throw (Gen.iso19111.model.FactoryError.Format ("inverse conversion " ++ (Gen.iso19111.model.Conversion.name (α := α) conversion) ++ " has no PROJ string in this crate"))
        else
          match t'1 with
          | Gen.iso19111.model.CoordinateOperation.Conversion _ =>
            (Gen.iso19111.projstring.operation_proj_string (α := α)) source target
          | _ =>
            throw default
      | _ =>
        match t'1 with
        | Gen.iso19111.model.CoordinateOperation.Conversion _ =>
          (Gen.iso19111.projstring.operation_proj_string (α := α)) source target
        | _ =>
          throw default

@[nospecialize] def Gen.iso19111.select.sort_candidates.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) (db : (Gen.iso19111.factory.DatabaseContext α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (availability : Gen.iso19111.factory.GridAvailabilityUse) (names : Gen.iso19111.factory.AlternativeGridNames) (extents : (Gen.iso19111.factory.SortExtents α)) : (Array (Gen.iso19111.model.CoordinateOperation α)) :=
  (let ranked := operations.map (fun (operation : (Gen.iso19111.model.CoordinateOperation α)) => (let characteristics := ((rec' ()).part2.iso19111_select_characteristics) operation db source target availability names extents; (operation, characteristics))); ((Gen.iso19111.select.sort (α := α)) ranked).map (fun ((operation, _) : ((Gen.iso19111.model.CoordinateOperation α) × (Gen.iso19111.select.Characteristics α))) => operation))

@[nospecialize] def Gen.iso19111.transform_export.export_forward.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (operation : (Gen.iso19111.model.Transformation α)) (source : (Option (Gen.iso19111.model.Crs α))) (target : (Option (Gen.iso19111.model.Crs α))) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  let code := (Gen.iso19111.transform_export.epsg_method_code (α := α)) operation
  let method_name := Gen.iso19111.model.OperationMethod.name' (α := α) (Gen.iso19111.model.Transformation.method' (α := α) operation)
  match Gen.iso19111.model.OperationMethod.proj_based_text (α := α) (Gen.iso19111.model.Transformation.method' (α := α) operation) with
  | some text =>
    let t'3 := Gen.iso19111.pipeline.PipelineFormatter.ingest_proj_string (α := α) formatter text
    formatter := t'3
    return formatter
  | _ =>
    pure ()
  if ((Rs.eqIgnoreCase method_name "Inverse of Geographic3D to GravityRelatedHeight") = true) ∨ ((Rs.eqIgnoreCase method_name "Inverse of Geog3D to Geog2D+GravityRelatedHeight") = true) then
    let t'7 := Gen.iso19111.transform_export.inverse_constant_geoid_height (α := α) operation source formatter
    match t'7 with
    | .ok t'6 =>
      formatter := t'6
    | .error _ => pure ()
    Except.map (fun _ => ()) t'7
    return formatter
  if (Gen.iso19111.model.Transformation.is_built_from_exports (α := α) operation) = true then
    let years := (Gen.iso19111.transform_export.set_step_years (α := α)) operation.source_epoch operation.target_epoch
    if True then
      match years.1 with
      | some year =>
        let t'10 := Gen.iso19111.transform_export.add_epoch_step (α := α) year formatter
        formatter := t'10
      | _ =>
        pure ()
      let t'13 ← Gen.iso19111.transform_export.geodetic_proj_based (α := α) source target formatter
      formatter := t'13
      match years.2 with
      | some year =>
        let t'16 := Gen.iso19111.transform_export.add_epoch_step (α := α) year formatter
        formatter := t'16
      | _ =>
        pure ()
      return formatter
    else
      throw default
  if code = (Gen.iso19111.transform_export.METHOD_AFFINE (α := α) : Int) then
    let t'20 := Gen.iso19111.transform_export.affine (α := α) operation formatter
    match t'20 with
    | .ok t'19 =>
      formatter := t'19
    | .error _ => pure ()
    Except.map (fun _ => ()) t'20
    return formatter
  if (Gen.iso19111.model.OperationMethod.name' (α := α) (Gen.iso19111.model.Transformation.method' (α := α) operation)) = (Gen.iso19111.transform_export.METHOD_AFFINE_3D (α := α) : String) then
    let t'23 := Gen.iso19111.transform_export.affine_3d (α := α) operation formatter
    match t'23 with
    | .ok t'22 =>
      formatter := t'22
    | .error _ => pure ()
    Except.map (fun _ => ()) t'23
    return formatter
  if code = (Gen.iso19111.transform_export.METHOD_SIMILARITY (α := α) : Int) then
    let t'26 := Gen.iso19111.transform_export.similarity (α := α) operation formatter
    match t'26 with
    | .ok t'25 =>
      formatter := t'25
    | .error _ => pure ()
    Except.map (fun _ => ()) t'26
    return formatter
  if (code = (Gen.iso19111.transform_export.METHOD_SEISMIC_BIN_GRID_I_EQ_J_PLUS_90 (α := α) : Int)) ∨ (code = (Gen.iso19111.transform_export.METHOD_SEISMIC_BIN_GRID_I_EQ_J_MINUS_90 (α := α) : Int)) then
    let t'29 := Gen.iso19111.transform_export.seismic_bin_grid (α := α) operation code source formatter
    match t'29 with
    | .ok t'28 =>
      formatter := t'28
    | .error _ => pure ()
    Except.map (fun _ => ()) t'29
    return formatter
  if (code = (Gen.iso19111.transform_export.METHOD_AXIS_ORDER_REVERSAL_2D (α := α) : Int)) ∨ (code = (Gen.iso19111.transform_export.METHOD_AXIS_ORDER_REVERSAL_3D (α := α) : Int)) then
    let t'32 := Gen.iso19111.transform_export.axis_order_reversal (α := α) source target formatter
    match t'32 with
    | .ok t'31 =>
      formatter := t'31
    | .error _ => pure ()
    Except.map (fun _ => ()) t'32
    return formatter
  if code = (Gen.iso19111.transform_export.METHOD_GEOGRAPHIC_GEOCENTRIC (α := α) : Int) then
    let t'35 := Gen.iso19111.transform_export.geographic_geocentric (α := α) source target formatter
    match t'35 with
    | .ok t'34 =>
      formatter := t'34
    | .error _ => pure ()
    Except.map (fun _ => ()) t'35
    return formatter
  if code = (Gen.iso19111.transform_export.METHOD_CHANGE_VERTICAL_UNIT (α := α) : Int) then
    let t'38 := Gen.iso19111.transform_export.change_vertical_unit (α := α) operation formatter
    match t'38 with
    | .ok t'37 =>
      formatter := t'37
    | .error _ => pure ()
    Except.map (fun _ => ()) t'38
    return formatter
  if code = (Gen.iso19111.transform_export.METHOD_CARTESIAN_GRID_OFFSETS (α := α) : Int) then
    let t'41 := Gen.iso19111.transform_export.cartesian_grid_offsets (α := α) operation source target formatter
    match t'41 with
    | .ok t'40 =>
      formatter := t'40
    | .error _ => pure ()
    Except.map (fun _ => ()) t'41
    return formatter
  if code = (Gen.iso19111.transform_export.METHOD_LONGITUDE_ROTATION (α := α) : Int) then
    let t'44 := Gen.iso19111.transform_export.longitude_rotation (α := α) operation source target formatter
    match t'44 with
    | .ok t'43 =>
      formatter := t'43
    | .error _ => pure ()
    Except.map (fun _ => ()) t'44
    return formatter
  if (code = (Gen.iso19111.transform_export.METHOD_MOLODENSKY (α := α) : Int)) ∨ (code = (Gen.iso19111.transform_export.METHOD_ABRIDGED_MOLODENSKY (α := α) : Int)) then
    let t'47 := Gen.iso19111.transform_export.molodensky (α := α) operation source target formatter
    match t'47 with
    | .ok t'46 =>
      formatter := t'46
    | .error _ => pure ()
    Except.map (fun _ => ()) t'47
    return formatter
  if ((code = (Gen.iso19111.transform_export.METHOD_GEOGRAPHIC2D_OFFSETS (α := α) : Int)) ∨ (code = (Gen.iso19111.transform_export.METHOD_GEOGRAPHIC3D_OFFSETS (α := α) : Int))) ∨ (code = (Gen.iso19111.transform_export.METHOD_GEOGRAPHIC2D_WITH_HEIGHT_OFFSETS (α := α) : Int)) then
    let t'50 := Gen.iso19111.transform_export.geographic_offset (α := α) operation code source target formatter
    match t'50 with
    | .ok t'49 =>
      formatter := t'49
    | .error _ => pure ()
    Except.map (fun _ => ()) t'50
    return formatter
  if code = (Gen.iso19111.transform_export.METHOD_HEIGHT_DEPTH_REVERSAL (α := α) : Int) then
    let t'52 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "axisswap"
    formatter := t'52
    let t'54 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "order" "1,2,-3"
    formatter := t'54
    return formatter
  if code = (Gen.iso19111.transform_export.METHOD_VERTICAL_OFFSET (α := α) : Int) then
    let t'57 := Gen.iso19111.transform_export.vertical_offset (α := α) (Gen.iso19111.model.Transformation.parameters' (α := α) operation) source target formatter
    match t'57 with
    | .ok t'56 =>
      formatter := t'56
    | .error _ => pure ()
    Except.map (fun _ => ()) t'57
    return formatter
  if code = (Gen.iso19111.transform_export.METHOD_VERTICAL_OFFSET_AND_SLOPE (α := α) : Int) then
    let t'60 := Gen.iso19111.transform_export.vertical_offset_and_slope (α := α) (Gen.iso19111.model.Transformation.parameters' (α := α) operation) source target formatter
    match t'60 with
    | .ok t'59 =>
      formatter := t'59
    | .error _ => pure ()
    Except.map (fun _ => ()) t'60
    return formatter
  if code = (Gen.iso19111.transform_export.METHOD_GEOCENTRIC_GRID_IGN (α := α) : Int) then
    let t'63 := Gen.iso19111.transform_export.geocentric_grid (α := α) operation source target formatter
    match t'63 with
    | .ok t'62 =>
      formatter := t'62
    | .error _ => pure ()
    Except.map (fun _ => ()) t'63
    return formatter
  if (code = (Gen.iso19111.transform_export.METHOD_GEOGRAPHIC3D_TO_GRAVITY_HEIGHT (α := α) : Int)) ∨ (code = (Gen.iso19111.transform_export.METHOD_GEOGRAPHIC3D_TO_GEOG2D_GRAVITY_HEIGHT (α := α) : Int)) then
    let t'66 := Gen.iso19111.transform_export.constant_geoid_height (α := α) operation target formatter
    match t'66 with
    | .ok t'65 =>
      formatter := t'65
    | .error _ => pure ()
    Except.map (fun _ => ()) t'66
    return formatter
  if code = (Gen.iso19111.transform_export.METHOD_GEOGRAPHIC3D_OFFSET_BY_VELOCITY_GRID (α := α) : Int) then
    let t'69 := (rec' ()).part2.iso19111_transform_export_geographic3d_velocity_grid operation source target formatter
    match t'69 with
    | .ok t'68 =>
      formatter := t'68
    | .error _ => pure ()
    Except.map (fun _ => ()) t'69
    return formatter
  if code = (Gen.iso19111.transform_export.METHOD_VERTICAL_OFFSET_NEU_VELOCITY_GRID (α := α) : Int) then
    let t'72 := Gen.iso19111.transform_export.vertical_velocity_grid (α := α) operation source target formatter
    match t'72 with
    | .ok t'71 =>
      formatter := t'71
    | .error _ => pure ()
    Except.map (fun _ => ()) t'72
    return formatter
  if code = (Gen.iso19111.transform_export.METHOD_GEOCENTRIC_TRANSLATIONS_NEU_VELOCITY_GRID_GTG (α := α) : Int) then
    let t'75 := Gen.iso19111.transform_export.geocentric_velocity_grid (α := α) operation source target formatter
    match t'75 with
    | .ok t'74 =>
      formatter := t'74
    | .error _ => pure ()
    Except.map (fun _ => ()) t'75
    return formatter
  if code = (Gen.iso19111.transform_export.METHOD_GEOCENTRIC_TRANSLATIONS_BY_GRID_AND_NEU_VELOCITIES_GTG (α := α) : Int) then
    let t'78 := Gen.iso19111.transform_export.geocentric_translation_grid_and_velocity (α := α) operation source target formatter
    match t'78 with
    | .ok t'77 =>
      formatter := t'77
    | .error _ => pure ()
    Except.map (fun _ => ()) t'78
    return formatter
  if code = (Gen.iso19111.transform_export.METHOD_POSITION_VECTOR_NEU_VELOCITIES_GTG (α := α) : Int) then
    let t'81 := Gen.iso19111.transform_export.position_vector_velocity_grid (α := α) operation source target formatter
    match t'81 with
    | .ok t'80 =>
      formatter := t'80
    | .error _ => pure ()
    Except.map (fun _ => ()) t'81
    return formatter
  let (t'82, t'83) ← Gen.iso19111.transform_export.height_to_geog3d_grid_shift (α := α) operation target formatter
  formatter := t'83
  if t'82 = true then
    return formatter
  let (t'84, t'85) ← Gen.iso19111.transform_export.grid_shift (α := α) operation source target formatter
  formatter := t'85
  if t'84 = true then
    return formatter
  match (Gen.iso19111.transform_export.molodensky_badekas_kind (α := α)) code with
  | some kind =>
    let t'88 := Gen.iso19111.transform_export.molodensky_badekas (α := α) operation kind source target formatter
    match t'88 with
    | .ok t'87 =>
      formatter := t'87
    | .error _ => pure ()
    Except.map (fun _ => ()) t'88
    return formatter
  | _ =>
    pure ()
  let t'90 := Gen.iso19111.pipeline.PipelineFormatter.set_optimize_units (α := α) formatter
  formatter := t'90
  match (Gen.iso19111.transform_export.helmert_kind (α := α)) operation with
  | some kind =>
    let t'93 := Gen.iso19111.transform_export.helmert (α := α) operation kind source target formatter
    match t'93 with
    | .ok t'92 =>
      formatter := t'92
    | .error _ => pure ()
    Except.map (fun _ => ()) t'93
    return formatter
  | _ =>
    pure ()
  throw ((Gen.iso19111.transform_export.unimplemented (α := α)) operation)

@[nospecialize] def Gen.iso19111.transform_export.export_operation_steps.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (operation : (Gen.iso19111.model.CoordinateOperation α)) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  match operation with
  | Gen.iso19111.model.CoordinateOperation.Transformation transformation =>
    let t'4 := (rec' ()).part2.iso19111_model_Transformation_export_steps transformation formatter
    match t'4 with
    | .ok t'3 =>
      formatter := t'3
    | .error _ => pure ()
    Except.map (fun _ => ()) t'4
    return formatter
  | Gen.iso19111.model.CoordinateOperation.Concatenated concatenated =>
    let t'8 := (rec' ()).part2.iso19111_model_ConcatenatedOperation_export_steps concatenated formatter
    match t'8 with
    | .ok t'7 =>
      formatter := t'7
    | .error _ => pure ()
    Except.map (fun _ => ()) t'8
    return formatter
  | Gen.iso19111.model.CoordinateOperation.Conversion conversion =>
    let t'12 := Gen.iso19111.model.Conversion.export_steps (α := α) conversion formatter
    match t'12 with
    | .ok t'11 =>
      formatter := t'11
    | .error _ => pure ()
    Except.map (fun _ => ()) t'12
    return formatter

@[nospecialize] def Gen.iso19111.transform_export.export_proj_based.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (proj_based : (Gen.iso19111.model.ProjBased α)) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  match proj_based.kind with
  | Gen.iso19111.model.ProjBasedKind.HorizVertical =>
    let t'3 ← (rec' ()).part2.iso19111_transform_export_export_operation_steps proj_based.horizontal formatter
    formatter := t'3
    let t'5 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
    formatter := t'5
    let t'7 ← Gen.iso19111.transform_export.interpolation_axes (α := α) proj_based.interpolation formatter
    formatter := t'7
    let t'9 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
    formatter := t'9
    let t'11 := Gen.iso19111.pipeline.PipelineFormatter.push_omit_horizontal_in_vertical (α := α) formatter
    formatter := t'11
    let t'13 ← (rec' ()).part2.iso19111_transform_export_export_operation_steps proj_based.vertical formatter
    formatter := t'13
    let t'15 := Gen.iso19111.pipeline.PipelineFormatter.pop_omit_horizontal_in_vertical (α := α) formatter
    formatter := t'15
    let t'17 := Gen.iso19111.pipeline.PipelineFormatter.push_omit_z_unit_conversion (α := α) formatter
    formatter := t'17
    let t'19 ← Gen.iso19111.transform_export.interpolation_axes (α := α) proj_based.interpolation formatter
    formatter := t'19
    let t'21 := Gen.iso19111.pipeline.PipelineFormatter.pop_omit_z_unit_conversion (α := α) formatter
    formatter := t'21
    return formatter
  | Gen.iso19111.model.ProjBasedKind.HorizNullVertical =>
    let t'25 := (rec' ()).part2.iso19111_transform_export_export_operation_steps proj_based.horizontal formatter
    match t'25 with
    | .ok t'24 =>
      formatter := t'24
    | .error _ => pure ()
    Except.map (fun _ => ()) t'25
    return formatter
  | Gen.iso19111.model.ProjBasedKind.HorizVerticalHoriz =>
    let save_horizontal := ((rec' ()).part2.iso19111_transform_export_saves_horizontal_coordinates) proj_based
    if save_horizontal = true then
      let t'28 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "push"
      formatter := t'28
      let t'30 := Gen.iso19111.pipeline.PipelineFormatter.add_flag (α := α) formatter "v_1"
      formatter := t'30
      let t'32 := Gen.iso19111.pipeline.PipelineFormatter.add_flag (α := α) formatter "v_2"
      formatter := t'32
    let t'34 := Gen.iso19111.pipeline.PipelineFormatter.push_omit_z_unit_conversion (α := α) formatter
    formatter := t'34
    let t'36 ← (rec' ()).part2.iso19111_transform_export_export_operation_steps proj_based.horizontal formatter
    formatter := t'36
    let t'38 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
    formatter := t'38
    let t'40 ← Gen.iso19111.transform_export.interpolation_axes (α := α) proj_based.interpolation formatter
    formatter := t'40
    let t'42 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
    formatter := t'42
    let t'44 := Gen.iso19111.pipeline.PipelineFormatter.pop_omit_z_unit_conversion (α := α) formatter
    formatter := t'44
    let t'46 := Gen.iso19111.pipeline.PipelineFormatter.push_omit_horizontal_in_vertical (α := α) formatter
    formatter := t'46
    let t'48 ← (rec' ()).part2.iso19111_transform_export_export_operation_steps proj_based.vertical formatter
    formatter := t'48
    let t'50 := Gen.iso19111.pipeline.PipelineFormatter.pop_omit_horizontal_in_vertical (α := α) formatter
    formatter := t'50
    let t'52 := Gen.iso19111.pipeline.PipelineFormatter.push_omit_z_unit_conversion (α := α) formatter
    formatter := t'52
    let t'54 ← Gen.iso19111.transform_export.interpolation_axes (α := α) proj_based.interpolation formatter
    formatter := t'54
    match proj_based.last with
    | some last =>
      let t'57 ← (rec' ()).part2.iso19111_transform_export_export_operation_steps last formatter
      formatter := t'57
    | _ =>
      pure ()
    let t'60 := Gen.iso19111.pipeline.PipelineFormatter.pop_omit_z_unit_conversion (α := α) formatter
    formatter := t'60
    if save_horizontal = true then
      let t'62 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "pop"
      formatter := t'62
      let t'64 := Gen.iso19111.pipeline.PipelineFormatter.add_flag (α := α) formatter "v_1"
      formatter := t'64
      let t'66 := Gen.iso19111.pipeline.PipelineFormatter.add_flag (α := α) formatter "v_2"
      formatter := t'66
    return formatter

@[nospecialize] def Gen.iso19111.transform_export.geographic3d_velocity_grid.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (operation : (Gen.iso19111.model.Transformation α)) (source : (Option (Gen.iso19111.model.Crs α))) (target : (Option (Gen.iso19111.model.Crs α))) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) := do
  let mut formatter := formatter
  let method := Gen.iso19111.model.OperationMethod.name' (α := α) (Gen.iso19111.model.Transformation.method' (α := α) operation)
  let not_geographic := fun (_ : Unit) => Gen.iso19111.model.FactoryError.Format ("Can apply " ++ method ++ " only to GeographicCRS")
  let t'1 ← (Gen.iso19111.transform_export.anchor_years (α := α)) source method "source"
  let source_year := t'1
  let t'2 ← (Gen.iso19111.transform_export.anchor_years (α := α)) target method "target"
  let target_year := t'2
  let t'3 ← Rs.okOr (source.bind (Gen.iso19111.projstring.geographic_of (α := α))) (not_geographic ())
  let source'4 := t'3
  let t'5 ← Rs.okOr (target.bind (Gen.iso19111.projstring.geographic_of (α := α))) (not_geographic ())
  let target'6 := t'5
  let interpolation := (Gen.iso19111.model.Transformation.interpolation_crs (α := α) operation).bind (Gen.iso19111.projstring.geographic_of (α := α))
  let on_target := (Option.map (fun (crs : (Gen.iso19111.model.GeographicCRS α)) => Gen.iso19111.model.GeographicCRS.is_equivalent_to_with (α := α) crs ((rec' ()).part2.iso19111_model_GeographicCRS_demote_to_2d target'6 none) Gen.iso19111.equiv.Equivalence.Equivalent) interpolation).getD false
  let on_source := (Option.map (fun (crs : (Gen.iso19111.model.GeographicCRS α)) => Gen.iso19111.model.GeographicCRS.is_equivalent_to_with (α := α) crs ((rec' ()).part2.iso19111_model_GeographicCRS_demote_to_2d source'4 none) Gen.iso19111.equiv.Equivalence.Equivalent) interpolation).getD false
  if (¬ (on_source = true)) ∧ (¬ (on_target = true)) then
    throw (Gen.iso19111.model.FactoryError.Format ("For " ++ method ++ ", interpolation CRS should be the source or target CRS"))
  let t'7 ← (Gen.iso19111.transform_export.velocity_grid_file (α := α)) operation
  let grid := Gen.iso19111.pipeline.PipelineFormatter.grid_name (α := α) formatter t'7
  let source_axes := Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) source'4)
  let target_axes := Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) target'6)
  let push_pop := (decide ((Int.ofNat source_axes.size) = (2 : Int))) || (decide ((Int.ofNat target_axes.size) = (2 : Int)))
  let t'9 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
  formatter := t'9
  let t'11 ← Gen.iso19111.transform_export.angular_unit_and_axis_swap (α := α) source_axes formatter
  formatter := t'11
  let t'13 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
  formatter := t'13
  if push_pop = true then
    let t'15 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "push"
    formatter := t'15
    let t'17 := Gen.iso19111.pipeline.PipelineFormatter.add_flag (α := α) formatter "v_3"
    formatter := t'17
  let t'19 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "cart"
  formatter := t'19
  let t'21 := Gen.iso19111.transform_export.ellipsoid_steps (α := α) ((Gen.iso19111.projstring.ellipsoid_of (α := α)) source'4) formatter
  formatter := t'21
  let t'23 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "deformation"
  formatter := t'23
  let t'25 := Gen.iso19111.pipeline.PipelineFormatter.add_number (α := α) formatter "dt" (target_year - source_year)
  formatter := t'25
  let t'27 := Gen.iso19111.pipeline.PipelineFormatter.add_param (α := α) formatter "grids" grid
  formatter := t'27
  let t'29 := Gen.iso19111.transform_export.ellipsoid_steps (α := α) ((Gen.iso19111.projstring.ellipsoid_of (α := α)) (if on_target = true then target'6 else source'4)) formatter
  formatter := t'29
  let t'31 := Gen.iso19111.pipeline.PipelineFormatter.start_inversion (α := α) formatter
  formatter := t'31
  let t'33 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "cart"
  formatter := t'33
  let t'35 := Gen.iso19111.transform_export.ellipsoid_steps (α := α) ((Gen.iso19111.projstring.ellipsoid_of (α := α)) target'6) formatter
  formatter := t'35
  let t'37 := Gen.iso19111.pipeline.PipelineFormatter.stop_inversion (α := α) formatter
  formatter := t'37
  if push_pop = true then
    let t'39 := Gen.iso19111.pipeline.PipelineFormatter.add_step (α := α) formatter "pop"
    formatter := t'39
    let t'41 := Gen.iso19111.pipeline.PipelineFormatter.add_flag (α := α) formatter "v_3"
    formatter := t'41
  let t'44 := Gen.iso19111.transform_export.angular_unit_and_axis_swap (α := α) target_axes formatter
  match t'44 with
  | .ok t'43 =>
    formatter := t'43
  | .error _ => pure ()
  Except.map (fun _ => ()) t'44
  return formatter

@[nospecialize] def Gen.iso19111.transform_export.saves_horizontal_coordinates.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (proj_based : (Gen.iso19111.model.ProjBased α)) : Bool := Id.run do
  let Gen.iso19111.model.CoordinateOperation.Transformation transformation := proj_based.horizontal
    | return false
  let some last := proj_based.last
    | return false
  let (some source, some target) := (Gen.iso19111.model.Transformation.source_crs (α := α) transformation, (Gen.iso19111.bound_ops.operation_target (α := α)) last)
    | return false
  let (some source'3, some target'4) := ((Gen.iso19111.transform_export.extract_geographic (α := α)) source, (Gen.iso19111.transform_export.extract_geographic (α := α)) target)
    | return false
  if ¬ ((Gen.iso19111.model.GeographicCRS.is_equivalent_to_with (α := α) source'3 ((rec' ()).part2.iso19111_model_GeographicCRS_demote_to_2d target'4 none) Gen.iso19111.equiv.Equivalence.Equivalent) = true) then
    return false
  let code := (let method := Gen.iso19111.model.Transformation.method' (α := α) transformation; let code := if (Gen.iso19111.model.OperationMethod.code_space' (α := α) method) = "EPSG" then ((Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) (Gen.iso19111.model.OperationMethod.code' (α := α) method)).toOption.getD (0 : Int)) else (0 : Int); if code = (0 : Int) then ((Gen.iso19111.transform_export.epsg_method_code (α := α)) (Gen.iso19111.model.Transformation.inverse (α := α) transformation)) else code)
  let translation_is_null := #[(8605 : Int), (8606 : Int), (8607 : Int)].all (fun (id' : Int) => decide (Num.eq ((Gen.iso19111.transform_export.si_value (α := α)) transformation id') (0.0 : α)))
  let geocentric_translation := decide ((code = (1031 : Int)) ∨ (code = (9603 : Int)) ∨ (code = (1035 : Int)))
  return (geocentric_translation && (!translation_is_null)) || (decide ((code = (1032 : Int)) ∨ (code = (1132 : Int)) ∨ (code = (9607 : Int)) ∨ (code = (1133 : Int)) ∨ (code = (1140 : Int)) ∨ (code = (1038 : Int)) ∨ (code = (1149 : Int)) ∨ (code = (1033 : Int)) ∨ (code = (9606 : Int)) ∨ (code = (1037 : Int)) ∨ (code = (1034 : Int)) ∨ (code = (1056 : Int)) ∨ (code = (1057 : Int)) ∨ (code = (1053 : Int)) ∨ (code = (1054 : Int)) ∨ (code = (1055 : Int)) ∨ (code = (1065 : Int)) ∨ (code = (1066 : Int)) ∨ (code = (1067 : Int))))

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.base_projected_cs.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Option (Gen.iso19111.model.CoordinateSystem α)) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let some conversion_node := Gen.iso19111.wkt_import.WktNode.child (α := α) node #["CONVERSION"]
    | return (none, self)
  if (¬ (((Gen.iso19111.wkt_import.ci_eq (α := α)) node.value "BASEPROJCRS") = true)) ∨ ((Gen.iso19111.wkt_import.WktNode.child (α := α) node #["CS"]).isSome = true) then
    return (none, self)
  match self.db with
  | some db =>
    match Gen.iso19111.wkt_import.WktNode.child (α := α) node #["ID"] with
    | some id' =>
      let t'4 := Gen.iso19111.wkt_import.WktParser.build_id (α := α) self id' node
      match t'4 with
      | .ok (t'2, t'3) =>
        self := t'3
      | .error _ => pure ()
      match Except.map (fun x => x.1) t'4 with
      | .ok identifier =>
        let factory := (Gen.iso19111.factory.AuthorityFactory.create (α := α)) db (Gen.iso19111.model.Identifier.code_space' (α := α) identifier)
        match (rec' ()).part1.iso19111_factory_AuthorityFactory_create_projected_crs factory (Gen.iso19111.model.Identifier.code' (α := α) identifier) with
        | .ok projected =>
          return (some (Gen.iso19111.model.CoordinateSystem.Cartesian projected.coordinate_system), self)
        | _ =>
          pure ()
      | _ =>
        pure ()
    | _ =>
      pure ()
    let name : String := (Option.map (Gen.iso19111.wkt_import.strip_quotes (α := α)) (Rs.getO node.children 0)).getD default
    let t'5 ← (rec' ()).part1.iso19111_factory_AuthorityFactory_create_objects_from_name ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db "") name #[Gen.iso19111.factory.ObjectType.ProjectedCrs] Gen.iso19111.factory.NameMatch.Exact (2 : Int)
    let found := t'5
    let t'6 := found
    let part__7 := t'6
    if ((part__7.size = 1) ∧ ((match Rs.idx part__7 0 with | Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.Projected projected) => true | _ => false) = true)) then
      let (projected) := (match Rs.idx part__7 0 with | Gen.iso19111.factory.AuthorityObject.Crs (Gen.iso19111.model.Crs.Projected projected) => (projected) | _ => default : (Gen.iso19111.model.ProjectedCRS α))
      return (some (Gen.iso19111.model.CoordinateSystem.Cartesian projected.coordinate_system), self)
    else
      match t'6 with
      | _ =>
        pure ()
  | _ =>
    pure ()
  let (t'10, t'11) ← (rec' ()).part2.iso19111_wkt_import_WktParser_build_conversion self conversion_node (Gen.iso19111.model.UnitOfMeasure.metre (α := α)) (Gen.iso19111.model.UnitOfMeasure.degree (α := α))
  self := t'11
  let conversion := t'10
  let mut linear : (Option (Gen.iso19111.model.UnitOfMeasure α)) := none
  for parameter in conversion.parameters do
    let Gen.iso19111.model.ParameterValue.Measure measure := parameter.value
      | continue
    if measure.unit.kind ≠ Gen.iso19111.model.UnitKind.Linear then
      continue
    let t'13 := linear
    match t'13 with
    | none =>
      linear := some measure.unit
    | some unit =>
      if (¬ ((Gen.iso19111.model.UnitOfMeasure.same_name (α := α) unit measure.unit) = true)) then
        return (none, self)
      else
        match t'13 with
        | some _ =>
          pure ()
        | _ =>
          throw default
    | _ =>
      match t'13 with
      | some _ =>
        pure ()
      | _ =>
        throw default
  return (Option.map (fun (unit : (Gen.iso19111.model.UnitOfMeasure α)) => Gen.iso19111.model.CoordinateSystem.Cartesian ((Gen.iso19111.wkt_import.easting_northing (α := α)) unit)) linear, self)

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.build_bound.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let (t'1, t'2) ← (rec' ()).part2.iso19111_wkt_import_WktParser_wrapped_crs self node "SOURCECRS"
  self := t'2
  let source := t'1
  let (t'3, t'4) ← (rec' ()).part2.iso19111_wkt_import_WktParser_wrapped_crs self node "TARGETCRS"
  self := t'4
  let target := t'3
  let t'5 ← Rs.okOr (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["ABRIDGEDTRANSFORMATION", "COORDINATEOPERATION"]) ((Gen.iso19111.wkt_import.invalid (α := α)) "missing ABRIDGEDTRANSFORMATION")
  let operation := t'5
  let (t'6, t'7) ← (rec' ()).part2.iso19111_wkt_import_WktParser_build_transformation self operation
  self := t'7
  let mut transformation := t'6
  if transformation.source.isNone = true then
    transformation := ({ transformation with source := some ((Gen.iso19111.bound_import.transformation_source_of (α := α)) source) } : (Gen.iso19111.model.Transformation α))
  if transformation.target.isNone = true then
    transformation := ({ transformation with target := some target } : (Gen.iso19111.model.Transformation α))
  if (((match source with | Gen.iso19111.model.Crs.Vertical _ => true | _ => false) = true) ∧ (((Gen.iso19111.factory.geographic_of (α := α)) target).isSome = true)) ∧ (((Gen.iso19111.bound.is_gravity_related_height (α := α)) transformation) = true) then
    match (Gen.iso19111.bound.geoid_file_parameter (α := α)) transformation with
    | some file =>
      let name := Gen.iso19111.model.Transformation.name (α := α) transformation
      transformation := (Gen.iso19111.model.Transformation.create_gravity_related_height_to_geographic_3d (α := α)) (Gen.iso19111.buildop.OpProps.name' (α := α) (Gen.iso19111.buildop.OpProps.new (α := α)) name) source target file none
    | _ =>
      pure ()
  let mut bound := (Gen.iso19111.model.BoundCRS.create (α := α)) source target (Gen.iso19111.model.CoordinateOperation.Transformation transformation)
  let t'10 := Gen.iso19111.wkt_import.WktParser.build_properties_without_name (α := α) self node
  match t'10 with
  | .ok (t'8, t'9) =>
    self := t'9
  | .error _ => pure ()
  match Except.map (fun x => x.1) t'10 with
  | .ok props =>
    let identified := Gen.iso19111.wkt_import.Props.identified (α := α) props
    let t'12 := ({ (Gen.iso19111.model.BoundCRS.identified_mut (α := α) bound) with identifiers := identified.identifiers } : (Gen.iso19111.model.Identified α))
    let t'14 := t'12
    bound := ({ bound with identified := t'14 } : (Gen.iso19111.model.BoundCRS α))
    let t'16 := ({ (Gen.iso19111.model.BoundCRS.identified_mut (α := α) bound) with domains := identified.domains } : (Gen.iso19111.model.Identified α))
    let t'18 := t'16
    bound := ({ bound with identified := t'18 } : (Gen.iso19111.model.BoundCRS α))
    let t'20 := ({ (Gen.iso19111.model.BoundCRS.identified_mut (α := α) bound) with remarks := identified.remarks } : (Gen.iso19111.model.Identified α))
    let t'22 := t'20
    bound := ({ bound with identified := t'22 } : (Gen.iso19111.model.BoundCRS α))
  | _ =>
    pure ()
  return (Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Bound bound), self)

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.build_compound.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let (t'1, t'2) ← Gen.iso19111.wkt_import.WktParser.build_properties (α := α) self node
  self := t'2
  let props := t'1
  let t'3 := self.compound_geographic_name
  self := ({ self with compound_geographic_name := none } : (Gen.iso19111.wkt_import.WktParser α))
  let saved_name := t'3
  let t'4 := self.compound_geographic
  self := ({ self with compound_geographic := none } : (Gen.iso19111.wkt_import.WktParser α))
  let saved_geographic := t'4
  let mut components : (Array (Gen.iso19111.model.Crs α)) := #[]
  for child in node.children do
    if ((Gen.iso19111.wkt_import.is_crs_keyword (α := α)) child.value) = true then
      let (t'5, t'6) ← (rec' ()).part2.iso19111_wkt_import_WktParser_build_object self child
      self := t'6
      let object := t'5
      let some crs := Gen.iso19111.wkt_import.WktObject.crs (α := α) object
        | self := ({ self with compound_geographic_name := saved_name } : (Gen.iso19111.wkt_import.WktParser α))
          self := ({ self with compound_geographic := saved_geographic } : (Gen.iso19111.wkt_import.WktParser α))
          throw ((Gen.iso19111.wkt_import.invalid (α := α)) "compound component is not a CRS")
      if components.isEmpty = true then
        match (Gen.iso19111.wkt_import.horizontal_geographic (α := α)) crs with
        | some geographic =>
          self := ({ self with compound_geographic_name := some (Gen.iso19111.model.GeographicCRS.name (α := α) geographic) } : (Gen.iso19111.wkt_import.WktParser α))
          self := ({ self with compound_geographic := some geographic } : (Gen.iso19111.wkt_import.WktParser α))
        | _ =>
          pure ()
      components := components.push crs
  self := ({ self with compound_geographic_name := saved_name } : (Gen.iso19111.wkt_import.WktParser α))
  self := ({ self with compound_geographic := saved_geographic } : (Gen.iso19111.wkt_import.WktParser α))
  if (Int.ofNat components.size) < (2 : Int) then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) "compound CRS should have at least 2 components")
  if ((Gen.iso19111.wkt_import.ci_eq (α := α)) node.value "COMPD_CS") = true then
    let t'7 ← ((rec' ()).part2.iso19111_wkt_import_lax_compd_cs) props.name components self.db
    match t'7 with
    | some promoted =>
      return (Gen.iso19111.wkt_import.WktObject.Crs promoted, self)
    | _ =>
      pure ()
  if ¬ (((Gen.iso19111.model.may_be_joined (α := α)) (Rs.idx components (0 : Int)) (Rs.idx components (1 : Int))) = true) then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) (Gen.iso19111.model.NOT_ALLOWED_PARTS (α := α) : String))
  let horizontal := Int.ofNat (components.filter (fun (crs : (Gen.iso19111.model.Crs α)) => Gen.iso19111.model.Crs.is_horizontal (α := α) crs)).size
  let mut t'8 : (Gen.iso19111.model.CompoundCRS α) := default
  if horizontal > (1 : Int) then
    t'8 := ({ identified := Gen.iso19111.wkt_import.Props.identified (α := α) props, components := components } : (Gen.iso19111.model.CompoundCRS α))
  else
    let t'9 ← (Gen.iso19111.model.CompoundCRS.create (α := α)) props.name components
    let mut compound := t'9
    compound := ({ compound with identified := Gen.iso19111.wkt_import.Props.identified (α := α) props } : (Gen.iso19111.model.CompoundCRS α))
    t'8 := compound
  let compound := t'8
  return (Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Compound compound), self)

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.build_concatenated.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.ConcatenatedOperation α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let (t'1, t'2) ← Gen.iso19111.wkt_import.WktParser.build_properties (α := α) self node
  self := t'2
  let props := t'1
  let mut steps : (Array (Gen.iso19111.model.ConcatenatedStep α)) := #[]
  for child in node.children do
    if ((Gen.iso19111.wkt_import.ci_eq (α := α)) child.value "STEP") = true then
      let t'5 ← Rs.okOr (child.children.find? (fun (node'4 : Gen.iso19111.wkt_import.WktNode) => (((Gen.iso19111.wkt_import.ci_eq (α := α)) node'4.value "COORDINATEOPERATION") || ((Gen.iso19111.wkt_import.ci_eq (α := α)) node'4.value "CONVERSION")) || ((Gen.iso19111.wkt_import.ci_eq (α := α)) node'4.value "CONCATENATEDOPERATION"))) ((Gen.iso19111.wkt_import.invalid (α := α)) "STEP has no operation")
      let inner := t'5
      let mut t'6 : (Gen.iso19111.model.CoordinateOperation α) := default
      let (t'7, t'8) ← (rec' ()).part2.iso19111_wkt_import_WktParser_build_object self inner
      self := t'8
      match t'7 with
      | Gen.iso19111.wkt_import.WktObject.Conversion conversion =>
        t'6 := Gen.iso19111.model.CoordinateOperation.Conversion conversion
      | Gen.iso19111.wkt_import.WktObject.Transformation transformation =>
        t'6 := Gen.iso19111.model.CoordinateOperation.Transformation transformation
      | Gen.iso19111.wkt_import.WktObject.Concatenated operation =>
        t'6 := Gen.iso19111.model.CoordinateOperation.Concatenated operation
      | _ =>
        throw ((Gen.iso19111.wkt_import.invalid (α := α)) "STEP has no operation")
      let operation := t'6
      steps := steps.push ({ operation := operation, reverse := false } : (Gen.iso19111.model.ConcatenatedStep α))
  if (Int.ofNat steps.size) < (2 : Int) then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) "a concatenated operation needs at least two steps")
  let mut t'9 : (Option (Gen.iso19111.model.Crs α)) := default
  if (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["SOURCECRS"]).isSome = true then
    let (t'10, t'11) ← (rec' ()).part2.iso19111_wkt_import_WktParser_wrapped_crs self node "SOURCECRS"
    self := t'11
    t'9 := some t'10
  else
    t'9 := none
  let source := t'9
  let mut t'12 : (Option (Gen.iso19111.model.Crs α)) := default
  if (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["TARGETCRS"]).isSome = true then
    let (t'13, t'14) ← (rec' ()).part2.iso19111_wkt_import_WktParser_wrapped_crs self node "TARGETCRS"
    self := t'14
    t'12 := some t'13
  else
    t'12 := none
  let target := t'12
  match (source, target) with
  | (some source'15, some target'16) =>
    let t'18 := Gen.iso19111.wkt_import.fix_steps (α := α) source'15 target'16 steps
    steps := t'18
  | _ =>
    pure ()
  let accuracy := (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["OPERATIONACCURACY"]).bind (fun (accuracy : Gen.iso19111.wkt_import.WktNode) => Rs.getO accuracy.children 0)
  let accuracy_text := Option.map (fun (accuracy'19 : Gen.iso19111.wkt_import.WktNode) => accuracy'19.value) accuracy
  let t'20 ← Rs.transposeO (Option.map (Gen.iso19111.wkt_import.as_f64 (α := α)) accuracy)
  let accuracy'21 := t'20
  let interpolation := (Gen.iso19111.buildop.concatenation_interpolation_of_steps (α := α)) steps
  return (({ identified := Gen.iso19111.wkt_import.Props.identified (α := α) props, steps := steps, source := source, target := target, accuracy := accuracy'21, accuracy_text := accuracy_text, version := props.version, computed_name := false, source_epoch := none, target_epoch := none, proj_based := none, interpolation := interpolation } : (Gen.iso19111.model.ConcatenatedOperation α)), self)

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.build_conversion.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) (linear : (Gen.iso19111.model.UnitOfMeasure α)) (angular : (Gen.iso19111.model.UnitOfMeasure α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.Conversion α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let some method_node := Gen.iso19111.wkt_import.WktNode.child (α := α) node #["METHOD", "PROJECTION"]
    | throw ((Gen.iso19111.wkt_import.invalid (α := α)) "missing METHOD node")
  if method_node.children.isEmpty = true then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) "not enough children in METHOD node")
  let (t'1, t'2) ← Gen.iso19111.wkt_import.WktParser.build_properties (α := α) self node
  self := t'2
  let mut props := t'1
  let (t'3, t'4) ← Gen.iso19111.wkt_import.WktParser.build_properties (α := α) self method_node
  self := t'4
  let mut method_props := t'3
  let inverse := (Rs.startsWith props.name (Rs.pStr "Inverse of ")) && (Rs.startsWith method_props.name (Rs.pStr "Inverse of "))
  if inverse = true then
    let t'6 := Gen.iso19111.wkt_import.remove_inverse_of (α := α) props
    props := t'6
    let t'8 := Gen.iso19111.wkt_import.remove_inverse_of (α := α) method_props
    method_props := t'8
  let (t'9, t'10) ← Gen.iso19111.wkt_import.WktParser.parameters_of (α := α) self node linear angular Gen.iso19111.wkt_import.ParameterSyntax.Wkt
  self := t'10
  let mut parameters := t'9
  let (t'11, t'12) := (rec' ()).part2.iso19111_wkt_import_WktParser_take_interpolation_crs self parameters
  parameters := t'12
  let interpolation := t'11
  let conversion : (Gen.iso19111.model.Conversion α) := ({ source_epoch := none, target_epoch := none, identified := Gen.iso19111.wkt_import.Props.identified (α := α) props, method := ({ name := method_props.name, code_space := (Option.map (fun (id' : Gen.iso19111.model.Identifier) => id'.code_space) (Rs.getO method_props.identifiers 0)).getD default, code := (Option.map (fun (id' : Gen.iso19111.model.Identifier) => id'.code) (Rs.getO method_props.identifiers 0)).getD default, parameters := #[] } : (Gen.iso19111.model.OperationMethod α)), parameters := parameters, source := none, target := none, version := props.version, inverted := false, interpolation := Option.map (fun x => x) interpolation } : (Gen.iso19111.model.Conversion α))
  return (if inverse = true then (Gen.iso19111.model.Conversion.inverse (α := α) conversion) else conversion, self)

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.build_coordinate_metadata.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let some crs_node := node.children.find? (fun (child : Gen.iso19111.wkt_import.WktNode) => !((Gen.iso19111.wkt_import.ci_eq (α := α)) child.value "EPOCH"))
    | throw ((Gen.iso19111.wkt_import.invalid (α := α)) "COORDINATEMETADATA has no CRS")
  let (t'1, t'2) ← (rec' ()).part2.iso19111_wkt_import_WktParser_build_object self crs_node
  self := t'2
  let Gen.iso19111.wkt_import.WktObject.Crs crs := t'1
    | throw ((Gen.iso19111.wkt_import.invalid (α := α)) "COORDINATEMETADATA does not hold a CRS")
  let mut t'3 : (Option α) := default
  match Gen.iso19111.wkt_import.WktNode.child (α := α) node #["EPOCH"] with
  | some epoch =>
    if (Int.ofNat epoch.children.size) ≠ (1 : Int) then
      throw ((Gen.iso19111.wkt_import.invalid (α := α)) "Invalid EPOCH node")
    let t'4 ← (Gen.iso19111.wkt_import.as_f64 (α := α)) (Rs.idx epoch.children (0 : Int))
    t'3 := some t'4
  | none =>
    t'3 := none
  let epoch := t'3
  let mut t'5 : (Gen.iso19111.coordinate_metadata.CoordinateMetadata α) := default
  match (epoch, self.db) with
  | (some epoch'6, some db) =>
    let t'7 ← ((rec' ()).part0.iso19111_coordinate_metadata_CoordinateMetadata_create) crs epoch'6 db
    t'5 := t'7
  | (some epoch'8, none) =>
    let t'9 ← ((rec' ()).part0.iso19111_coordinate_metadata_CoordinateMetadata_create_without_database) crs epoch'8
    t'5 := t'9
  | (none, _) =>
    let t'10 ← (Gen.iso19111.coordinate_metadata.CoordinateMetadata.create_without_epoch (α := α)) crs
    t'5 := t'10
  let metadata := t'5
  return (Gen.iso19111.wkt_import.WktObject.CoordinateMetadata metadata, self)

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.build_derived_geodetic.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let t'1 ← Rs.okOr (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["BASEGEODCRS", "BASEGEOGCRS"]) ((Gen.iso19111.wkt_import.niche.missing (α := α)) "BASEGEODCRS")
  let base_node := t'1
  let (t'2, t'3) ← (rec' ()).part2.iso19111_wkt_import_WktParser_deriving_conversion self node
  self := t'3
  let conversion := t'2
  let t'4 ← Rs.okOr (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["CS"]) ((Gen.iso19111.wkt_import.niche.missing (α := α)) "CS")
  let cs_node := t'4
  let (t'5, t'6) ← Gen.iso19111.wkt_import.WktParser.build_cs (α := α) self (some cs_node) node ((Gen.iso19111.model.UnitOfMeasure.new (α := α)) "" (1.0 : α) Gen.iso19111.model.UnitKind.None)
  self := t'6
  let cs := t'5
  let geocentric_method := match Gen.iso19111.model.OperationMethod.epsg_text (α := α) conversion.method with | "1031" | "1032" | "1033" | "1053" | "1056" | "1132" => true | _ => false
  let force_geocentric := ((match cs with | Gen.iso19111.model.CoordinateSystem.Cartesian _ => true | _ => false) && geocentric_method) && ((Gen.iso19111.wkt_import.ci_eq (α := α)) base_node.value "BASEGEODCRS")
  let mut t'7 : (Gen.iso19111.model.Crs α) := default
  let (t'8, t'9) ← (rec' ()).part2.iso19111_wkt_import_WktParser_build_geodetic_crs self base_node
  self := t'9
  match t'8 with
  | Gen.iso19111.wkt_import.WktObject.Crs crs =>
    t'7 := crs
  | _ =>
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) "base CRS is not geodetic")
  let mut base := t'7
  if (force_geocentric = true) ∧ ((Gen.iso19111.wkt_import.WktNode.child (α := α) base_node #["CS"]).isNone = true) then
    match base with
    | Gen.iso19111.model.Crs.Geographic geographic =>
      base := Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric ({ identified := geographic.identified, datum := geographic.datum, ensemble := geographic.ensemble, coordinate_system := (Gen.iso19111.wkt_import.geocentric_cs (α := α)) (Gen.iso19111.model.UnitOfMeasure.metre (α := α)) } : (Gen.iso19111.model.GeocentricCRS α)))
    | _ =>
      pure ()
  let t'12 := cs
  match t'12 with
  | Gen.iso19111.model.CoordinateSystem.Ellipsoidal _ =>
    pure ()
  | _ =>
    if (((Gen.iso19111.wkt_import.ci_eq (α := α)) node.value "GEOGCRS") = true) then
      throw ((Gen.iso19111.wkt_import.invalid (α := α)) ("ellipsoidal CS expected, but found " ++ (Gen.iso19111.model.CoordinateSystem.wkt2_type (α := α) cs)))
    else
      match t'12 with
      | Gen.iso19111.model.CoordinateSystem.Cartesian cartesian =>
        if (Int.ofNat cartesian.axes.size) ≠ (3 : Int) then
          throw ((Gen.iso19111.wkt_import.invalid (α := α)) "Cartesian CS for a GeodeticCRS should have 3 axis")
      | Gen.iso19111.model.CoordinateSystem.Spherical _ =>
        pure ()
      | other =>
        throw ((Gen.iso19111.wkt_import.invalid (α := α)) ("unhandled CS type: " ++ (Gen.iso19111.model.CoordinateSystem.wkt2_type (α := α) other)))
  match cs with
  | Gen.iso19111.model.CoordinateSystem.Ellipsoidal system =>
    if (Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) system).size) = (3 : Int) then
      base := (Gen.iso19111.wkt_import.niche.promote_base_to_3d (α := α)) base
  | _ =>
    pure ()
  let t'21 := Gen.iso19111.wkt_import.WktParser.derived (α := α) self node base conversion cs
  match t'21 with
  | .ok (t'19, t'20) =>
    self := t'20
  | .error _ => pure ()
  let t'22 ← Except.map (fun x => x.1) t'21
  return (t'22, self)

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.build_derived_projected.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let t'1 ← Rs.okOr (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["BASEPROJCRS"]) ((Gen.iso19111.wkt_import.invalid (α := α)) "not enough children in BASEPROJCRS node")
  let base_node := t'1
  let (t'2, t'3) ← (rec' ()).part2.iso19111_wkt_import_WktParser_build_projected self base_node
  self := t'3
  let Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Projected base) := t'2
    | throw ((Gen.iso19111.wkt_import.invalid (α := α)) "base CRS is not projected")
  let t'4 ← Rs.okOr (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["DERIVINGCONVERSION"]) ((Gen.iso19111.wkt_import.invalid (α := α)) "not enough children in DERIVINGCONVERSION node")
  let conversion_node := t'4
  let (t'5, t'6) ← Gen.iso19111.wkt_import.WktParser.unit_in (α := α) self node Gen.iso19111.model.UnitKind.Unknown
  self := t'6
  let linear := t'5.getD ((Gen.iso19111.model.UnitOfMeasure.new (α := α)) "" (1.0 : α) Gen.iso19111.model.UnitKind.None)
  let angular := (Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => Gen.iso19111.model.Axis.unit' (α := α) axis) (Rs.getO (Gen.iso19111.model.CoordinateSystem.axes (α := α) (Gen.iso19111.model.GeodeticCRS.coordinate_system (α := α) base.base)) 0)).getD (Gen.iso19111.model.UnitOfMeasure.degree (α := α))
  let (t'7, t'8) ← (rec' ()).part2.iso19111_wkt_import_WktParser_build_conversion self conversion_node linear angular
  self := t'8
  let conversion := t'7
  let t'9 ← Rs.okOr (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["CS"]) ((Gen.iso19111.wkt_import.niche.missing (α := α)) "CS")
  let cs_node := t'9
  let (t'10, t'11) ← Gen.iso19111.wkt_import.WktParser.build_cs (α := α) self (some cs_node) node ((Gen.iso19111.model.UnitOfMeasure.new (α := α)) "" (1.0 : α) Gen.iso19111.model.UnitKind.None)
  self := t'11
  let cs := t'10
  let base'12 := if ((Int.ofNat (Gen.iso19111.model.CoordinateSystem.axes (α := α) cs).size) = (3 : Int)) ∧ ((Int.ofNat base.coordinate_system.axes.size) = (2 : Int)) then ((rec' ()).part2.iso19111_model_ProjectedCRS_promote_to_3d base self.db) else base
  let (t'13, t'14) ← Gen.iso19111.wkt_import.WktParser.build_properties (α := α) self node
  self := t'14
  let props := t'13
  return (Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.DerivedProjected ({ identified := Gen.iso19111.wkt_import.Props.identified (α := α) props, base := base'12, conversion := conversion, coordinate_system := cs } : (Gen.iso19111.model.DerivedProjectedCRS α))), self)

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.build_derived_vertical.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let t'1 ← Rs.okOr (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["BASEVERTCRS"]) ((Gen.iso19111.wkt_import.niche.missing (α := α)) "BASEVERTCRS")
  let base_node := t'1
  let (t'2, t'3) ← Gen.iso19111.wkt_import.WktParser.build_vertical (α := α) self base_node
  self := t'3
  let base := t'2
  let (t'4, t'5) ← (rec' ()).part2.iso19111_wkt_import_WktParser_deriving_conversion self node
  self := t'5
  let conversion := t'4
  let t'6 ← Rs.okOr (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["CS"]) ((Gen.iso19111.wkt_import.niche.missing (α := α)) "CS")
  let cs_node := t'6
  let (t'7, t'8) ← Gen.iso19111.wkt_import.WktParser.build_cs (α := α) self (some cs_node) node ((Gen.iso19111.model.UnitOfMeasure.new (α := α)) "" (1.0 : α) Gen.iso19111.model.UnitKind.None)
  self := t'8
  let cs := t'7
  if ¬ ((match cs with | Gen.iso19111.model.CoordinateSystem.Vertical _ => true | _ => false) = true) then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) ("vertical CS expected, but found " ++ (Gen.iso19111.model.CoordinateSystem.wkt2_type (α := α) cs)))
  let t'11 := Gen.iso19111.wkt_import.WktParser.derived (α := α) self node (Gen.iso19111.model.Crs.Vertical base) conversion cs
  match t'11 with
  | .ok (t'9, t'10) =>
    self := t'10
  | .error _ => pure ()
  let t'12 ← Except.map (fun x => x.1) t'11
  return (t'12, self)

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.build_engineering_object.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let some base := Gen.iso19111.wkt_import.WktNode.child (α := α) node #["BASEENGCRS"]
    | let t'3 := Gen.iso19111.wkt_import.WktParser.build_engineering (α := α) self node
      match t'3 with
      | .ok (t'1, t'2) =>
        self := t'2
      | .error _ => pure ()
      let t'4 ← Except.map (fun x => x.1) t'3
      return (t'4, self)
  let (t'5, t'6) ← Gen.iso19111.wkt_import.WktParser.build_engineering (α := α) self base
  self := t'6
  let Gen.iso19111.wkt_import.WktObject.Crs base'7 := t'5
    | throw ((Gen.iso19111.wkt_import.invalid (α := α)) "base CRS is not engineering")
  let (t'8, t'9) ← (rec' ()).part2.iso19111_wkt_import_WktParser_deriving_conversion self node
  self := t'9
  let conversion := t'8
  let t'10 ← Rs.okOr (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["CS"]) ((Gen.iso19111.wkt_import.niche.missing (α := α)) "CS")
  let cs_node := t'10
  let (t'11, t'12) ← Gen.iso19111.wkt_import.WktParser.build_cs (α := α) self (some cs_node) node ((Gen.iso19111.model.UnitOfMeasure.new (α := α)) "" (1.0 : α) Gen.iso19111.model.UnitKind.None)
  self := t'12
  let cs := t'11
  let t'15 := Gen.iso19111.wkt_import.WktParser.derived (α := α) self node base'7 conversion cs
  match t'15 with
  | .ok (t'13, t'14) =>
    self := t'14
  | .error _ => pure ()
  let t'16 ← Except.map (fun x => x.1) t'15
  return (t'16, self)

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.build_from_wkt.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.wkt_import.WktParser α)) (wkt : String) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let t'1 ← (Gen.iso19111.wkt_import.parse_node (α := α)) wkt (0 : Int) (0 : Int)
  let (root, index) := t'1
  let mut index := index
  if ((Gen.iso19111.wkt_import.ci_eq (α := α)) root.value "ID") = true then
    let (t'2, t'3) ← Gen.iso19111.wkt_import.WktParser.build_standalone_id (α := α) self root
    self := t'3
    return (Gen.iso19111.wkt_import.WktObject.Identifier t'2, self)
  if ((Gen.iso19111.wkt_import.ci_eq (α := α)) root.value "COORDINATEMETADATA") = true then
    let t'6 := (rec' ()).part2.iso19111_wkt_import_WktParser_build_coordinate_metadata self root
    match t'6 with
    | .ok (t'4, t'5) =>
      self := t'5
    | .error _ => pure ()
    let t'7 ← Except.map (fun x => x.1) t'6
    return (t'7, self)
  if ((((Gen.iso19111.wkt_import.ci_eq (α := α)) root.value "DATUM") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) root.value "GEODETICDATUM") = true)) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) root.value "TRF") = true) then
    let mut meridian := Gen.iso19111.wkt_import.greenwich (α := α)
    index := (Gen.iso19111.wkt_import.skip_space (α := α)) wkt index
    if (Rs.startsWith (Rs.sliceStr wkt index (Rs.slen wkt)) (Rs.pChar ',')) = true then
      index := (Gen.iso19111.wkt_import.skip_space (α := α)) wkt (index + (1 : Int))
      if ((Gen.iso19111.wkt_import.ci_starts (α := α)) (Rs.sliceStr wkt index (Rs.slen wkt)) "PRIMEM") = true then
        let t'8 ← (Gen.iso19111.wkt_import.parse_node (α := α)) wkt index (0 : Int)
        let (node, _) := t'8
        let (t'9, t'10) ← Gen.iso19111.wkt_import.WktParser.build_prime_meridian (α := α) self node (Gen.iso19111.model.UnitOfMeasure.degree (α := α))
        self := t'10
        meridian := t'9
    let t'13 := Gen.iso19111.wkt_import.WktParser.build_geodetic_datum (α := α) self root meridian none
    match t'13 with
    | .ok (t'11, t'12) =>
      self := t'12
    | .error _ => pure ()
    let t'14 ← Except.map (fun x => x.1) t'13
    return (t'14, self)
  if ((((Gen.iso19111.wkt_import.ci_eq (α := α)) root.value "GEOGCS") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) root.value "PROJCS") = true)) ∧ ((Gen.iso19111.wkt_import.WktParser.vertcs_follows (α := α) self wkt index) = true) then
    let (t'15, t'16) ← (rec' ()).part2.iso19111_wkt_import_WktParser_build_object self root
    self := t'16
    let horizontal := t'15
    let some horizontal'17 := Gen.iso19111.wkt_import.WktObject.crs (α := α) horizontal
      | throw ((Gen.iso19111.wkt_import.invalid (α := α)) "horizontal component is not a CRS")
    index := (Gen.iso19111.wkt_import.skip_space (α := α)) wkt index
    index := (Gen.iso19111.wkt_import.skip_space (α := α)) wkt (index + (1 : Int))
    let t'18 ← (Gen.iso19111.wkt_import.parse_node (α := α)) wkt index (0 : Int)
    let (vertical_node, _) := t'18
    match (Gen.iso19111.wkt_import.horizontal_geographic (α := α)) horizontal'17 with
    | some geographic =>
      self := ({ self with compound_geographic_name := some (Gen.iso19111.model.GeographicCRS.name (α := α) geographic) } : (Gen.iso19111.wkt_import.WktParser α))
      self := ({ self with compound_geographic := some geographic } : (Gen.iso19111.wkt_import.WktParser α))
    | _ =>
      pure ()
    let (t'19, t'20) ← Gen.iso19111.wkt_import.WktParser.build_vertical (α := α) self vertical_node
    self := t'20
    let vertical := t'19
    if ((Option.map (fun (datum : (Gen.iso19111.model.VerticalReferenceFrame α)) => decide (datum.wkt1_type = "2002")) vertical.datum).getD false) = true then
      self := ({ self with compound_geographic_name := none } : (Gen.iso19111.wkt_import.WktParser α))
      self := ({ self with compound_geographic := none } : (Gen.iso19111.wkt_import.WktParser α))
      match horizontal'17 with
      | Gen.iso19111.model.Crs.Geographic geographic =>
        if (Int.ofNat geographic.coordinate_system.axes.size) = (2 : Int) then
          return (Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Geographic ((Gen.iso19111.wkt_import.promote_ellipsoidal_height (α := α)) geographic vertical)), self)
      | _ =>
        pure ()
      match horizontal'17 with
      | Gen.iso19111.model.Crs.Projected projected =>
        if (Int.ofNat projected.coordinate_system.axes.size) = (2 : Int) then
          return (Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Projected ((Gen.iso19111.wkt_import.promote_projected_height (α := α)) projected vertical)), self)
      | _ =>
        pure ()
    let (t'25, t'26) := (rec' ()).part2.iso19111_wkt_import_WktParser_finish_vertical self vertical
    self := t'26
    let vertical'27 := t'25
    self := ({ self with compound_geographic_name := none } : (Gen.iso19111.wkt_import.WktParser α))
    self := ({ self with compound_geographic := none } : (Gen.iso19111.wkt_import.WktParser α))
    let name := (Gen.iso19111.model.Crs.name (α := α) horizontal'17) ++ " + " ++ (Gen.iso19111.model.Crs.name (α := α) vertical'27)
    let compound := ({ identified := (Gen.iso19111.model.Identified.named (α := α)) name, components := #[horizontal'17, vertical'27] } : (Gen.iso19111.model.CompoundCRS α))
    return (Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Compound compound), self)
  let t'30 := (rec' ()).part2.iso19111_wkt_import_WktParser_build_object self root
  match t'30 with
  | .ok (t'28, t'29) =>
    self := t'29
  | .error _ => pure ()
  let t'31 ← Except.map (fun x => x.1) t'30
  return (t'31, self)

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.build_geodetic_crs.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let datum_node := Gen.iso19111.wkt_import.WktNode.child (α := α) node #["DATUM", "GEODETICDATUM", "TRF"]
  let ensemble_node := Gen.iso19111.wkt_import.WktNode.child (α := α) node #["ENSEMBLE"]
  if (datum_node.isNone = true) ∧ (ensemble_node.isNone = true) then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) "Missing DATUM or ENSEMBLE node")
  let (t'1, t'2) ← Gen.iso19111.wkt_import.WktParser.build_properties (α := α) self node
  self := t'2
  let mut props := t'1
  let dynamic := Gen.iso19111.wkt_import.WktNode.child (α := α) node #["DYNAMIC"]
  let cs_node := Gen.iso19111.wkt_import.WktNode.child (α := α) node #["CS"]
  let keyword := node.value
  if ((((cs_node.isNone = true) ∧ (¬ (((Gen.iso19111.wkt_import.ci_eq (α := α)) keyword "GEOGCS") = true))) ∧ (¬ (((Gen.iso19111.wkt_import.ci_eq (α := α)) keyword "GEOCCS") = true))) ∧ (¬ (((Gen.iso19111.wkt_import.ci_eq (α := α)) keyword "BASEGEODCRS") = true))) ∧ (¬ (((Gen.iso19111.wkt_import.ci_eq (α := α)) keyword "BASEGEOGCRS") = true)) then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) "missing CS node")
  if ((Gen.iso19111.wkt_import.WktNode.child (α := α) node #["PRIMEM", "PRIMEMERIDIAN"]).isNone = true) ∧ ((((Gen.iso19111.wkt_import.ci_eq (α := α)) keyword "GEOGCS") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) keyword "GEOCCS") = true)) then
    let t'4 ← Gen.iso19111.wkt_import.WktParser.recover (α := α) self (keyword ++ " should have a PRIMEM node")
    self := t'4
  let (t'5, t'6) ← Gen.iso19111.wkt_import.WktParser.unit_in (α := α) self node (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) keyword "GEOGCS") = true then Gen.iso19111.model.UnitKind.Angular else Gen.iso19111.model.UnitKind.Unknown)
  self := t'6
  let mut angular := t'5
  if ((Option.map (fun (unit : (Gen.iso19111.model.UnitOfMeasure α)) => decide (unit.kind ≠ Gen.iso19111.model.UnitKind.Angular)) angular).getD false) = true then
    angular := none
  let mut t'7 : (Gen.iso19111.model.PrimeMeridian α) := default
  match Gen.iso19111.wkt_import.WktNode.child (α := α) node #["PRIMEM", "PRIMEMERIDIAN"] with
  | some prime =>
    let (t'8, t'9) ← Gen.iso19111.wkt_import.WktParser.build_prime_meridian (α := α) self prime (angular.getD (Gen.iso19111.model.UnitOfMeasure.degree (α := α)))
    self := t'9
    t'7 := t'8
  | _ =>
    t'7 := Gen.iso19111.wkt_import.greenwich (α := α)
  let meridian := t'7
  let angular'10 := angular.getD (Gen.iso19111.model.Measure.unit' (α := α) meridian.longitude)
  if self.esri = true then
    match Gen.iso19111.wkt_import.WktParser.alias (α := α) self ((Gen.iso19111.wkt_import.strip_quotes (α := α)) (Rs.idx node.children (0 : Int))) "geodetic_crs" with
    | some (official, _, _) =>
      props := ({ props with name := official } : (Gen.iso19111.wkt_import.Props α))
    | _ =>
      pure ()
  let mut t'11 : (Option (Gen.iso19111.model.GeodeticReferenceFrame α)) := default
  match datum_node with
  | some datum_node'12 =>
    let (t'14, t'15) ← Gen.iso19111.wkt_import.WktParser.build_geodetic_datum (α := α) self datum_node'12 meridian dynamic
    self := t'15
    match t'14 with
    | Gen.iso19111.wkt_import.WktObject.GeodeticDatum datum =>
      t'11 := some datum
    | _ =>
      t'11 := none
  | _ =>
    t'11 := none
  let datum := t'11
  let mut t'17 : (Option (Gen.iso19111.model.DatumEnsemble α)) := default
  match ensemble_node with
  | some ensemble_node'18 =>
    let (t'20, t'21) ← Gen.iso19111.wkt_import.WktParser.build_ensemble (α := α) self ensemble_node'18 (some meridian) Gen.iso19111.wkt_import.EnsembleBody.Ellipsoid
    self := t'21
    t'17 := some t'20
  | _ =>
    t'17 := none
  let ensemble := t'17
  let (t'23, t'24) ← Gen.iso19111.wkt_import.WktParser.build_cs (α := α) self cs_node node angular'10
  self := t'24
  let cs := t'23
  let (t'25, t'26) := (rec' ()).part2.iso19111_wkt_import_WktParser_geocentric_cs_of_base_id self node
  self := t'26
  let cs'27 := (t'25.filter (fun (_ : (Gen.iso19111.model.CoordinateSystem α)) => cs_node.isNone && ((Gen.iso19111.wkt_import.ci_eq (α := α)) keyword "BASEGEODCRS"))).getD cs
  let identified := Gen.iso19111.wkt_import.Props.identified (α := α) props
  match cs'27 with
  | Gen.iso19111.model.CoordinateSystem.Ellipsoidal coordinate_system =>
    if ((Gen.iso19111.wkt_import.ci_eq (α := α)) keyword "GEOCCS") = true then
      throw ((Gen.iso19111.wkt_import.invalid (α := α)) "ellipsoidal CS not expected in GEOCCS")
    if ((((Gen.iso19111.wkt_import.ci_eq (α := α)) keyword "GEOGCRS") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) keyword "GEOGRAPHICCRS") = true)) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) keyword "BASEGEOGCRS") = true) then
      pure ()
    let mut crs := ({ identified := identified, datum := datum, ensemble := ensemble, coordinate_system := coordinate_system, implicit_cs := (((Gen.iso19111.wkt_import.ci_eq (α := α)) keyword "GEOGCS") && (decide ((Gen.iso19111.wkt_import.WktNode.count_named (α := α) node "AXIS") = (0 : Int)))) && (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["CS"]).isNone } : (Gen.iso19111.model.GeographicCRS α))
    let (t'30, t'31) := (rec' ()).part2.iso19111_wkt_import_WktParser_reconcile_geographic_id self crs node
    self := t'30
    crs := t'31
    let mut t'32 : (Gen.iso19111.wkt_import.WktObject α) := default
    if ¬ (self.towgs84.isEmpty = true) then
      let (t'33, t'34) ← Gen.iso19111.wkt_import.WktParser.bind_towgs84 (α := α) self (Gen.iso19111.model.Crs.Geographic crs)
      self := t'34
      t'32 := t'33
    else
      if ¬ (self.grids.isEmpty = true) then
        let t'35 := self.grids
        self := ({ self with grids := default } : (Gen.iso19111.wkt_import.WktParser α))
        let grids := t'35
        t'32 := Gen.iso19111.wkt_import.WktObject.Crs ((Gen.iso19111.bound_import.bind_nadgrids (α := α)) (Gen.iso19111.model.Crs.Geographic crs) grids)
      else
        t'32 := Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Geographic crs)
    let object := t'32
    return (object, self)
  | Gen.iso19111.model.CoordinateSystem.Cartesian coordinate_system =>
    if (Int.ofNat coordinate_system.axes.size) ≠ (3 : Int) then
      throw ((Gen.iso19111.wkt_import.invalid (α := α)) "Cartesian CS for a GeodeticCRS should have 3 axis")
    return (Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Geocentric ({ identified := identified, datum := datum, ensemble := ensemble, coordinate_system := coordinate_system } : (Gen.iso19111.model.GeocentricCRS α)))), self)
  | Gen.iso19111.model.CoordinateSystem.Spherical coordinate_system =>
    return (Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Geodetic (Gen.iso19111.model.GeodeticCRS.Spherical ({ identified := identified, datum := datum, ensemble := ensemble, coordinate_system := coordinate_system } : (Gen.iso19111.model.SphericalGeodeticCRS α)))), self)
  | other =>
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) ("unhandled CS type: " ++ (Gen.iso19111.model.CoordinateSystem.wkt2_type (α := α) other)))

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.build_object.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let name := node.value
  if ((Gen.iso19111.wkt_import.is_geodetic_keyword (α := α)) name) = true then
    if (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["BASEGEOGCRS", "BASEGEODCRS"]).isSome = true then
      let t'3 := (rec' ()).part2.iso19111_wkt_import_WktParser_build_derived_geodetic self node
      match t'3 with
      | .ok (t'1, t'2) =>
        self := t'2
      | .error _ => pure ()
      let t'4 ← Except.map (fun x => x.1) t'3
      return (t'4, self)
    let t'7 := (rec' ()).part2.iso19111_wkt_import_WktParser_build_geodetic_crs self node
    match t'7 with
    | .ok (t'5, t'6) =>
      self := t'6
    | .error _ => pure ()
    let t'8 ← Except.map (fun x => x.1) t'7
    return (t'8, self)
  if ((((Gen.iso19111.wkt_import.ci_eq (α := α)) name "PROJCS") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "PROJCRS") = true)) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "PROJECTEDCRS") = true) then
    let t'11 := (rec' ()).part2.iso19111_wkt_import_WktParser_build_projected self node
    match t'11 with
    | .ok (t'9, t'10) =>
      self := t'10
    | .error _ => pure ()
    let t'12 ← Except.map (fun x => x.1) t'11
    return (t'12, self)
  if (((((Gen.iso19111.wkt_import.ci_eq (α := α)) name "VERTCRS") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "VERTICALCRS") = true)) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "VERT_CS") = true)) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "VERTCS") = true) then
    if (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["BASEVERTCRS"]).isSome = true then
      let t'15 := (rec' ()).part2.iso19111_wkt_import_WktParser_build_derived_vertical self node
      match t'15 with
      | .ok (t'13, t'14) =>
        self := t'14
      | .error _ => pure ()
      let t'16 ← Except.map (fun x => x.1) t'15
      return (t'16, self)
    let (t'17, t'18) ← Gen.iso19111.wkt_import.WktParser.build_vertical (α := α) self node
    self := t'18
    let vertical := t'17
    let (t'19, t'20) := (rec' ()).part2.iso19111_wkt_import_WktParser_finish_vertical self vertical
    self := t'20
    return (Gen.iso19111.wkt_import.WktObject.Crs t'19, self)
  if (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "COMPOUNDCRS") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "COMPD_CS") = true) then
    let t'23 := (rec' ()).part2.iso19111_wkt_import_WktParser_build_compound self node
    match t'23 with
    | .ok (t'21, t'22) =>
      self := t'22
    | .error _ => pure ()
    let t'24 ← Except.map (fun x => x.1) t'23
    return (t'24, self)
  if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "BOUNDCRS") = true then
    let t'27 := (rec' ()).part2.iso19111_wkt_import_WktParser_build_bound self node
    match t'27 with
    | .ok (t'25, t'26) =>
      self := t'26
    | .error _ => pure ()
    let t'28 ← Except.map (fun x => x.1) t'27
    return (t'28, self)
  if (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "ENGCRS") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "ENGINEERINGCRS") = true) then
    let t'31 := (rec' ()).part2.iso19111_wkt_import_WktParser_build_engineering_object self node
    match t'31 with
    | .ok (t'29, t'30) =>
      self := t'30
    | .error _ => pure ()
    let t'32 ← Except.map (fun x => x.1) t'31
    return (t'32, self)
  if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "LOCAL_CS") = true then
    let t'35 := Gen.iso19111.wkt_import.WktParser.build_engineering (α := α) self node
    match t'35 with
    | .ok (t'33, t'34) =>
      self := t'34
    | .error _ => pure ()
    let t'36 ← Except.map (fun x => x.1) t'35
    return (t'36, self)
  if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "TIMECRS") = true then
    let t'39 := (rec' ()).part2.iso19111_wkt_import_WktParser_build_temporal_object self node
    match t'39 with
    | .ok (t'37, t'38) =>
      self := t'38
    | .error _ => pure ()
    let t'40 ← Except.map (fun x => x.1) t'39
    return (t'40, self)
  if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "PARAMETRICCRS") = true then
    let t'43 := (rec' ()).part2.iso19111_wkt_import_WktParser_build_parametric_object self node
    match t'43 with
    | .ok (t'41, t'42) =>
      self := t'42
    | .error _ => pure ()
    let t'44 ← Except.map (fun x => x.1) t'43
    return (t'44, self)
  if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "DERIVEDPROJCRS") = true then
    let t'47 := (rec' ()).part2.iso19111_wkt_import_WktParser_build_derived_projected self node
    match t'47 with
    | .ok (t'45, t'46) =>
      self := t'46
    | .error _ => pure ()
    let t'48 ← Except.map (fun x => x.1) t'47
    return (t'48, self)
  if (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "TDATUM") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "TIMEDATUM") = true) then
    let (t'49, t'50) ← Gen.iso19111.wkt_import.WktParser.build_temporal_datum (α := α) self node
    self := t'50
    return (Gen.iso19111.wkt_import.WktObject.TemporalDatum t'49, self)
  if (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "PDATUM") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "PARAMETRICDATUM") = true) then
    let (t'51, t'52) ← Gen.iso19111.wkt_import.WktParser.build_parametric_datum (α := α) self node
    self := t'52
    return (Gen.iso19111.wkt_import.WktObject.ParametricDatum t'51, self)
  if (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "AUTHORITY") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "ID") = true) then
    return (Gen.iso19111.wkt_import.WktObject.Unknown, self)
  if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "ENSEMBLE") = true then
    let kind := if (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["ELLIPSOID", "SPHEROID"]).isSome = true then Gen.iso19111.wkt_import.EnsembleBody.Ellipsoid else Gen.iso19111.wkt_import.EnsembleBody.Vertical
    let (t'53, t'54) ← Gen.iso19111.wkt_import.WktParser.build_ensemble (α := α) self node (some (Gen.iso19111.wkt_import.greenwich (α := α))) kind
    self := t'54
    let ensemble := t'53
    return (Gen.iso19111.wkt_import.WktObject.Ensemble ensemble, self)
  if (((((Gen.iso19111.wkt_import.ci_eq (α := α)) name "VDATUM") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "VERT_DATUM") = true)) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "VERTICALDATUM") = true)) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "VRF") = true) then
    let (t'55, t'56) ← Gen.iso19111.wkt_import.WktParser.build_vertical_datum (α := α) self node none
    self := t'56
    return (Gen.iso19111.wkt_import.WktObject.VerticalDatum t'55, self)
  if (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "EDATUM") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "ENGINEERINGDATUM") = true) then
    let (t'57, t'58) ← Gen.iso19111.wkt_import.WktParser.build_properties (α := α) self node
    self := t'58
    let props := t'57
    let mut identified := Gen.iso19111.wkt_import.Props.identified (α := α) props
    let (t'59, t'60) ← Gen.iso19111.wkt_import.WktParser.anchor_of (α := α) self node
    self := t'60
    identified := ({ identified with anchor := t'59 } : (Gen.iso19111.model.Identified α))
    return (Gen.iso19111.wkt_import.WktObject.EngineeringDatum ({ identified := identified } : (Gen.iso19111.model.EngineeringDatum α)), self)
  if (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "ELLIPSOID") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) name "SPHEROID") = true) then
    let (t'61, t'62) ← Gen.iso19111.wkt_import.WktParser.build_ellipsoid (α := α) self node
    self := t'62
    return (Gen.iso19111.wkt_import.WktObject.Ellipsoid t'61, self)
  if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "CONVERSION") = true then
    let (t'63, t'64) ← (rec' ()).part2.iso19111_wkt_import_WktParser_build_conversion self node (Gen.iso19111.model.UnitOfMeasure.metre (α := α)) (Gen.iso19111.model.UnitOfMeasure.degree (α := α))
    self := t'64
    return (Gen.iso19111.wkt_import.WktObject.Conversion t'63, self)
  if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "COORDINATEOPERATION") = true then
    for keyword in #["SOURCECRS", "TARGETCRS"] do
      if (Gen.iso19111.wkt_import.WktNode.child (α := α) node #[keyword]).isNone = true then
        throw ((Gen.iso19111.wkt_import.invalid (α := α)) ("missing " ++ keyword ++ " node"))
    let (t'65, t'66) ← (rec' ()).part2.iso19111_wkt_import_WktParser_build_transformation self node
    self := t'66
    return (Gen.iso19111.wkt_import.WktObject.Transformation t'65, self)
  if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "POINTMOTIONOPERATION") = true then
    if (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["SOURCECRS"]).isNone = true then
      throw ((Gen.iso19111.wkt_import.invalid (α := α)) "missing SOURCECRS")
    let (t'67, t'68) ← (rec' ()).part2.iso19111_wkt_import_WktParser_build_transformation self node
    self := t'68
    let mut transformation := t'67
    transformation := ({ transformation with point_motion := true } : (Gen.iso19111.model.Transformation α))
    if transformation.target.isNone = true then
      transformation := ({ transformation with target := transformation.source } : (Gen.iso19111.model.Transformation α))
    match (Gen.iso19111.wkt_import.point_motion_epochs (α := α)) (Gen.iso19111.model.Transformation.name (α := α) transformation) with
    | some (source, target) =>
      transformation := ({ transformation with source_epoch := some source } : (Gen.iso19111.model.Transformation α))
      transformation := ({ transformation with target_epoch := some target } : (Gen.iso19111.model.Transformation α))
    | _ =>
      pure ()
    return (Gen.iso19111.wkt_import.WktObject.Transformation transformation, self)
  if ((Gen.iso19111.wkt_import.ci_eq (α := α)) name "CONCATENATEDOPERATION") = true then
    let (t'69, t'70) ← (rec' ()).part2.iso19111_wkt_import_WktParser_build_concatenated self node
    self := t'70
    return (Gen.iso19111.wkt_import.WktObject.Concatenated t'69, self)
  throw ((Gen.iso19111.wkt_import.invalid (α := α)) ("unhandled keyword: " ++ name))

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.build_parametric_object.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let some base := Gen.iso19111.wkt_import.WktNode.child (α := α) node #["BASEPARAMCRS"]
    | let (t'1, t'2) ← Gen.iso19111.wkt_import.WktParser.build_parametric_crs (α := α) self node
      self := t'2
      return (Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Parametric t'1), self)
  let (t'3, t'4) ← Gen.iso19111.wkt_import.WktParser.build_parametric_crs (α := α) self base
  self := t'4
  let base'5 := t'3
  let (t'6, t'7) ← (rec' ()).part2.iso19111_wkt_import_WktParser_deriving_conversion self node
  self := t'7
  let conversion := t'6
  let (t'8, t'9) ← Gen.iso19111.wkt_import.WktParser.build_parametric_cs (α := α) self node
  self := t'9
  let cs := t'8
  let t'12 := Gen.iso19111.wkt_import.WktParser.derived (α := α) self node (Gen.iso19111.model.Crs.Parametric base'5) conversion (Gen.iso19111.model.CoordinateSystem.Parametric cs)
  match t'12 with
  | .ok (t'10, t'11) =>
    self := t'11
  | .error _ => pure ()
  let t'13 ← Except.map (fun x => x.1) t'12
  return (t'13, self)

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.build_projected.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  if (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["CONVERSION", "PROJECTION"]).isNone = true then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) "missing CONVERSION node")
  let t'1 ← Rs.okOr (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["BASEGEOGCRS", "BASEGEODCRS", "GEOGCS"]) ((Gen.iso19111.wkt_import.invalid (α := α)) "Missing BASEGEODCRS / BASEGEOGCRS / GEOGCS node")
  let base_node := t'1
  let (t'2, t'3) ← Gen.iso19111.wkt_import.WktParser.build_properties (α := α) self node
  self := t'3
  let mut props := t'2
  if (((Gen.iso19111.wkt_import.WktNode.child (α := α) node #["CS"]).isNone = true) ∧ (¬ (((Gen.iso19111.wkt_import.ci_eq (α := α)) node.value "PROJCS") = true))) ∧ (¬ (((Gen.iso19111.wkt_import.ci_eq (α := α)) node.value "BASEPROJCRS") = true)) then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) "missing CS node")
  match ((rec' ()).part2.iso19111_wkt_import_derived_geographic_from_extension) props.extension_proj4 with
  | some crs =>
    return (Gen.iso19111.wkt_import.WktObject.Crs crs, self)
  | _ =>
    pure ()
  let original_name := props.name
  if (self.esri = true) ∨ (self.maybe_esri = true) then
    match Gen.iso19111.wkt_import.WktParser.alias (α := α) self props.name "projected_crs" with
    | some (official, _, _) =>
      props := ({ props with name := official } : (Gen.iso19111.wkt_import.Props α))
    | _ =>
      pure ()
  let mut t'4 : (Gen.iso19111.wkt_import.WktObject α) := default
  if ((Gen.iso19111.wkt_import.ci_eq (α := α)) base_node.value "GEOGCS") = true then
    let (t'5, t'6) ← (rec' ()).part2.iso19111_wkt_import_WktParser_build_geodetic_crs self base_node
    self := t'6
    t'4 := t'5
  else
    let (t'7, t'8) ← (rec' ()).part2.iso19111_wkt_import_WktParser_build_geodetic_crs self base_node
    self := t'8
    t'4 := t'7
  let base_object := t'4
  let mut t'9 : (Gen.iso19111.model.GeodeticCRS α) := default
  match base_object with
  | Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Geographic crs) =>
    t'9 := Gen.iso19111.model.GeodeticCRS.Geographic crs
  | Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Geodetic crs) =>
    t'9 := crs
  | Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Bound bound) =>
    if ((Gen.iso19111.wkt_import.is_web_mercator_node (α := α)) node props) = true then
      let t'15 := Gen.iso19111.wkt_import.WktParser.pseudo_mercator_projected (α := α) self node props
      match t'15 with
      | .ok (t'13, t'14) =>
        self := t'14
      | .error _ => pure ()
      let t'16 ← Except.map (fun x => x.1) t'15
      return (t'16, self)
    let t'19 := (rec' ()).part2.iso19111_wkt_import_WktParser_projected_bound self node props bound
    match t'19 with
    | .ok (t'17, t'18) =>
      self := t'18
    | .error _ => pure ()
    let t'20 ← Except.map (fun x => x.1) t'19
    return (t'20, self)
  | _ =>
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) "base CRS is not geodetic")
  let base := t'9
  let mut base'22 := base
  if ((¬ (self.esri = true)) ∧ (props.name = "ETRF2000-PL / CS92")) ∧ ((Gen.iso19111.model.GeodeticCRS.name (α := α) base'22) = "ETRF2000-PL") then
    match self.db with
    | some db =>
      match (rec' ()).part1.iso19111_factory_AuthorityFactory_create_projected_crs ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db "EPSG") "2180" with
      | .ok current =>
        props := ({ props with name := Gen.iso19111.model.ProjectedCRS.name (α := α) current } : (Gen.iso19111.wkt_import.Props α))
        base'22 := Gen.iso19111.model.ProjectedCRS.base_crs (α := α) current
      | _ =>
        pure ()
    | _ =>
      pure ()
  else
    match self.db with
    | some db =>
      let etrs_name := (Rs.startsWith original_name (Rs.pStr "ETRS89 / ")) || (self.esri && (Rs.startsWith original_name (Rs.pStr "ETRS_1989_")))
      let geographic_2d := match base'22 with | Gen.iso19111.model.GeodeticCRS.Geographic geographic => (if ((Int.ofNat (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) geographic.coordinate_system).size) = (2 : Int)) then true else (match base'22 with | _ => false)) | _ => (match base'22 with | _ => false)
      if (((etrs_name = true) ∧ ((Gen.iso19111.model.GeodeticCRS.name (α := α) base'22) = "ETRS89")) ∨ ((Rs.startsWith original_name (Rs.pStr "ETRF2000-PL /")) = true)) ∧ (geographic_2d = true) then
        let candidates : (Array ((Gen.iso19111.model.ProjectedCRS α) × String)) := ((rec' ()).part1.iso19111_factory_AuthorityFactory_create_projected_crs_by_name_matched ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db "EPSG") original_name Gen.iso19111.factory.NameMatch.Exact).toOption.getD default
        for (candidate, matched) in candidates do
          if (matched ≠ original_name) ∨ ((Gen.iso19111.model.GeodeticCRS.name (α := α) (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) candidate)) = (Gen.iso19111.model.GeodeticCRS.name (α := α) base'22)) then
            continue
          let equivalent := match (Gen.iso19111.model.ProjectedCRS.base_crs (α := α) candidate, base'22) with | (Gen.iso19111.model.GeodeticCRS.Geographic left, Gen.iso19111.model.GeodeticCRS.Geographic right) => Gen.iso19111.model.GeographicCRS.is_equivalent_to_with_database (α := α) left right Gen.iso19111.equiv.Equivalence.ExceptAxisOrder db | _ => false
          if equivalent = true then
            props := ({ props with name := Gen.iso19111.model.ProjectedCRS.name (α := α) candidate } : (Gen.iso19111.wkt_import.Props α))
            base'22 := Gen.iso19111.model.ProjectedCRS.base_crs (α := α) candidate
            break
    | _ =>
      pure ()
  let angular := (Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => Gen.iso19111.model.Axis.unit' (α := α) axis) (Rs.getO (Gen.iso19111.model.CoordinateSystem.axes (α := α) (Gen.iso19111.model.GeodeticCRS.coordinate_system (α := α) base'22)) 0)).getD (Gen.iso19111.model.UnitOfMeasure.degree (α := α))
  let (t'27, t'28) ← (rec' ()).part2.iso19111_wkt_import_WktParser_base_projected_cs self node
  self := t'28
  let inferred := t'27
  let mut t'29 : (Gen.iso19111.model.CoordinateSystem α) := default
  match inferred with
  | some cs =>
    t'29 := cs
  | none =>
    let (t'32, t'33) ← Gen.iso19111.wkt_import.WktParser.build_cs (α := α) self (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["CS"]) node angular
    self := t'33
    t'29 := t'32
  let cs := t'29
  let Gen.iso19111.model.CoordinateSystem.Cartesian coordinate_system := cs
    | throw ((Gen.iso19111.wkt_import.invalid (α := α)) "projected CRS requires a Cartesian CS")
  let mut coordinate_system := coordinate_system
  let linear := (Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => axis.unit) (Rs.getO coordinate_system.axes 0)).getD (Gen.iso19111.model.UnitOfMeasure.metre (α := α))
  if ((Gen.iso19111.wkt_import.is_web_mercator_node (α := α)) node props) = true then
    let t'36 := Gen.iso19111.wkt_import.WktParser.pseudo_mercator_projected (α := α) self node props
    match t'36 with
    | .ok (t'34, t'35) =>
      self := t'35
    | .error _ => pure ()
    let t'37 ← Except.map (fun x => x.1) t'36
    return (t'37, self)
  let mut t'38 : (Gen.iso19111.model.Conversion α) := default
  match Gen.iso19111.wkt_import.WktNode.child (α := α) node #["CONVERSION"] with
  | some conversion =>
    let (t'39, t'40) ← (rec' ()).part2.iso19111_wkt_import_WktParser_build_conversion self conversion linear angular
    self := t'40
    t'38 := t'39
  | _ =>
    match Gen.iso19111.wkt_import.WktNode.child (α := α) node #["PROJECTION"] with
    | some projection =>
      let (t'41, t'42) ← (rec' ()).part2.iso19111_wkt_import_WktParser_build_wkt1_projection self node projection linear angular ((Gen.iso19111.wkt_import.reference_surface (α := α)) (Gen.iso19111.model.GeodeticCRS.ellipsoid (α := α) base'22))
      self := t'42
      t'38 := (Gen.iso19111.wkt_import.wkt1_utm_named (α := α)) t'41
    | _ =>
      throw ((Gen.iso19111.wkt_import.invalid (α := α)) "missing CONVERSION node")
  let conversion := t'38
  if ((Gen.iso19111.wkt_import.WktNode.child (α := α) node #["CS"]).isNone = true) ∧ ((Gen.iso19111.wkt_import.WktNode.children_named (α := α) node "AXIS").isEmpty = true) then
    let unit := (Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => axis.unit) (Rs.getO coordinate_system.axes 0)).getD (Gen.iso19111.model.UnitOfMeasure.metre (α := α))
    if (Gen.iso19111.model.OperationMethod.epsg_text (α := α) conversion.method) = "9819" then
      coordinate_system := ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := #[(Gen.iso19111.model.Axis.new (α := α)) "Southing" "" "south" unit, (Gen.iso19111.model.Axis.new (α := α)) "Westing" "" "west" unit] } : (Gen.iso19111.model.CartesianCS α))
    else
      if (Gen.iso19111.model.OperationMethod.epsg_text (α := α) conversion.method) = "9808" then
        coordinate_system := ({ identified := Gen.iso19111.model.Identified.default' (α := α), axes := #[(Gen.iso19111.model.Axis.new (α := α)) "Westing" "" "west" unit, (Gen.iso19111.model.Axis.new (α := α)) "Southing" "" "south" unit] } : (Gen.iso19111.model.CartesianCS α))
      else
        match (Gen.iso19111.wkt_import.polar_pole_cs (α := α)) conversion coordinate_system with
        | some pole =>
          coordinate_system := pole
        | _ =>
          pure ()
  if ((Int.ofNat coordinate_system.axes.size) = (3 : Int)) ∧ ((Int.ofNat (Gen.iso19111.model.CoordinateSystem.axes (α := α) (Gen.iso19111.model.GeodeticCRS.coordinate_system (α := α) base'22)).size) = (2 : Int)) then
    match base'22 with
    | Gen.iso19111.model.GeodeticCRS.Geographic geographic =>
      base'22 := Gen.iso19111.model.GeodeticCRS.Geographic ((rec' ()).part2.iso19111_model_GeographicCRS_promote_to_3d_with_db geographic self.db)
    | _ =>
      pure ()
  if (self.esri = true) ∧ ((Gen.iso19111.wkt_import.WktParser.alias (α := α) self original_name "projected_crs").isSome = true) then
    let US_FOOT_CONV_FACTOR : α := (12.0 : α) / (39.37 : α)
    let factor := (Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) axis)) (Rs.getO (Gen.iso19111.model.CartesianCS.axes' (α := α) coordinate_system) 0)).getD (0.0 : α)
    if (((Rs.contains original_name (Rs.pStr "_FIPS_")) = true) ∧ (¬ ((Rs.contains original_name (Rs.pStr "_Feet")) = true))) ∧ ((Num.abs (factor - US_FOOT_CONV_FACTOR)) < ((1.0e-10 : α) * US_FOOT_CONV_FACTOR)) then
      match Gen.iso19111.wkt_import.WktParser.alias (α := α) self (original_name ++ "_Feet") "projected_crs" with
      | some (official_from_feet, _, _) =>
        props := ({ props with name := official_from_feet } : (Gen.iso19111.wkt_import.Props α))
      | _ =>
        pure ()
  let crs := ({ identified := Gen.iso19111.wkt_import.Props.identified (α := α) props, base := base'22, conversion := conversion, coordinate_system := coordinate_system, implicit_cs := ((Gen.iso19111.wkt_import.ci_eq (α := α)) (Gen.iso19111.wkt_import.WktNode.value' (α := α) node) "PROJCS") && (decide ((Gen.iso19111.wkt_import.WktNode.count_named (α := α) node "AXIS") = (0 : Int))) } : (Gen.iso19111.model.ProjectedCRS α))
  if ¬ (self.towgs84.isEmpty = true) then
    let t'47 := Gen.iso19111.wkt_import.WktParser.bind_towgs84 (α := α) self (Gen.iso19111.model.Crs.Projected crs)
    match t'47 with
    | .ok (t'45, t'46) =>
      self := t'46
    | .error _ => pure ()
    let t'48 ← Except.map (fun x => x.1) t'47
    return (t'48, self)
  return (Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Projected crs), self)

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.build_temporal_object.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let some base := Gen.iso19111.wkt_import.WktNode.child (α := α) node #["BASETIMECRS"]
    | let (t'1, t'2) ← Gen.iso19111.wkt_import.WktParser.build_temporal_crs (α := α) self node
      self := t'2
      return (Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Temporal t'1), self)
  let (t'3, t'4) ← Gen.iso19111.wkt_import.WktParser.build_temporal_crs (α := α) self base
  self := t'4
  let base'5 := t'3
  let (t'6, t'7) ← (rec' ()).part2.iso19111_wkt_import_WktParser_deriving_conversion self node
  self := t'7
  let conversion := t'6
  let (t'8, t'9) ← Gen.iso19111.wkt_import.WktParser.build_temporal_cs (α := α) self node
  self := t'9
  let cs := t'8
  let t'12 := Gen.iso19111.wkt_import.WktParser.derived (α := α) self node (Gen.iso19111.model.Crs.Temporal base'5) conversion (Gen.iso19111.model.CoordinateSystem.Temporal cs)
  match t'12 with
  | .ok (t'10, t'11) =>
    self := t'11
  | .error _ => pure ()
  let t'13 ← Except.map (fun x => x.1) t'12
  return (t'13, self)

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.build_transformation.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.Transformation α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let (t'1, t'2) ← Gen.iso19111.wkt_import.WktParser.build_properties (α := α) self node
  self := t'2
  let props := t'1
  let some method := Gen.iso19111.wkt_import.WktNode.child (α := α) node #["METHOD"]
    | throw ((Gen.iso19111.wkt_import.invalid (α := α)) "missing METHOD node")
  let (t'3, t'4) ← Gen.iso19111.wkt_import.WktParser.build_properties (α := α) self method
  self := t'4
  let method_props := t'3
  let angular := if ((Gen.iso19111.wkt_import.ci_eq (α := α)) node.value "ABRIDGEDTRANSFORMATION") = true then ((Gen.iso19111.model.UnitOfMeasure.new (α := α)) "arc-second" ((Gen.iso19111.wkt_import.DEGREE_SI (α := α) : α) / (3600.0 : α)) Gen.iso19111.model.UnitKind.Angular) else (Gen.iso19111.model.UnitOfMeasure.degree (α := α))
  let syntax' := if ((Gen.iso19111.wkt_import.ci_eq (α := α)) node.value "ABRIDGEDTRANSFORMATION") = true then Gen.iso19111.wkt_import.ParameterSyntax.Abridged else Gen.iso19111.wkt_import.ParameterSyntax.Wkt
  let (t'5, t'6) ← Gen.iso19111.wkt_import.WktParser.parameters_of (α := α) self node (Gen.iso19111.model.UnitOfMeasure.metre (α := α)) angular syntax'
  self := t'6
  let mut parameters := t'5
  let method_code : String := (Option.map (fun (id' : Gen.iso19111.model.Identifier) => id'.code) (Rs.getO method_props.identifiers 0)).getD default
  let t'8 := Gen.iso19111.wkt_import.assign_parameter_codes (α := α) method_code parameters
  parameters := t'8
  let mut t'9 : (Option (Gen.iso19111.model.Crs α)) := default
  if (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["SOURCECRS"]).isSome = true then
    let (t'10, t'11) ← (rec' ()).part2.iso19111_wkt_import_WktParser_wrapped_crs self node "SOURCECRS"
    self := t'11
    t'9 := some t'10
  else
    t'9 := none
  let source := t'9
  let mut t'12 : (Option (Gen.iso19111.model.Crs α)) := default
  if (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["TARGETCRS"]).isSome = true then
    let (t'13, t'14) ← (rec' ()).part2.iso19111_wkt_import_WktParser_wrapped_crs self node "TARGETCRS"
    self := t'14
    t'12 := some t'13
  else
    t'12 := none
  let target := t'12
  let mut t'15 : (Option (Gen.iso19111.model.Crs α)) := default
  if (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["INTERPOLATIONCRS"]).isSome = true then
    let (t'16, t'17) ← (rec' ()).part2.iso19111_wkt_import_WktParser_wrapped_crs self node "INTERPOLATIONCRS"
    self := t'17
    t'15 := some t'16
  else
    t'15 := none
  let mut interpolation := t'15
  if interpolation.isNone = true then
    let (t'18, t'19) := (rec' ()).part2.iso19111_wkt_import_WktParser_take_interpolation_crs self parameters
    parameters := t'19
    match t'18 with
    | some crs =>
      interpolation := some crs
    | _ =>
      pure ()
  let accuracy := (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["OPERATIONACCURACY"]).bind (fun (accuracy : Gen.iso19111.wkt_import.WktNode) => Rs.getO accuracy.children 0)
  let accuracy_text := Option.map (fun (accuracy'20 : Gen.iso19111.wkt_import.WktNode) => accuracy'20.value) accuracy
  let t'21 ← Rs.transposeO (Option.map (Gen.iso19111.wkt_import.as_f64 (α := α)) accuracy)
  let accuracy'22 := t'21
  return (({ identified := Gen.iso19111.wkt_import.Props.identified (α := α) props, method := ({ name := method_props.name, code_space := (Option.map (fun (id' : Gen.iso19111.model.Identifier) => id'.code_space) (Rs.getO method_props.identifiers 0)).getD default, code := (Option.map (fun (id' : Gen.iso19111.model.Identifier) => id'.code) (Rs.getO method_props.identifiers 0)).getD default, parameters := #[] } : (Gen.iso19111.model.OperationMethod α)), parameters := parameters, source := source, target := target, interpolation := interpolation, accuracy := accuracy'22, accuracy_text := accuracy_text, version := props.version, point_motion := false, forward := none, ballpark := false, source_epoch := none, target_epoch := none, inverted := false } : (Gen.iso19111.model.Transformation α)), self)

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.build_wkt1_projection.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) (projection : Gen.iso19111.wkt_import.WktNode) (linear : (Gen.iso19111.model.UnitOfMeasure α)) (angular : (Gen.iso19111.model.UnitOfMeasure α)) (surface : Gen.iso19111.esri_parammap.ReferenceSurface) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.Conversion α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  if projection.children.isEmpty = true then
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) "not enough children in PROJECTION node")
  let mut method_name := (Gen.iso19111.wkt_import.strip_quotes (α := α)) (Rs.idx projection.children (0 : Int))
  if (¬ (((Gen.iso19111.wkt_import.ci_eq (α := α)) method_name "Mercator_1SP") = true)) ∧ (¬ (((Gen.iso19111.wkt_import.ci_eq (α := α)) method_name "Polar_Stereographic") = true)) then
    let t'1 ← ((rec' ()).part2.iso19111_wkt_import_WktParser_conversion_from_proj4_extension) node
    match t'1 with
    | some conversion =>
      return (conversion, self)
    | _ =>
      pure ()
  let (t'2, t'3) ← Gen.iso19111.wkt_import.WktParser.parameters_of (α := α) self node linear angular Gen.iso19111.wkt_import.ParameterSyntax.Wkt
  self := t'3
  let mut parameters := t'2
  let polar_variant_b := (((Gen.iso19111.wkt_import.ci_eq (α := α)) method_name "Polar_Stereographic") && (parameters.any (fun (parameter : (Gen.iso19111.model.Parameter α)) => (Gen.iso19111.wkt_import.ci_eq (α := α)) (Gen.iso19111.model.Parameter.name' (α := α) parameter) "latitude_of_origin"))) && ((parameters.filter (fun (parameter : (Gen.iso19111.model.Parameter α)) => (Gen.iso19111.wkt_import.ci_eq (α := α)) (Gen.iso19111.model.Parameter.name' (α := α) parameter) "scale_factor")).all (Gen.iso19111.wkt_import.is_one_measure (α := α)))
  if polar_variant_b = true then
    parameters := (Gen.iso19111.wkt_import.polar_stereographic_parameters (α := α)) parameters Gen.iso19111.wkt_import.PolarVariant.B
  if (self.esri = true) ∧ (((Gen.iso19111.wkt_import.ci_eq (α := α)) method_name "Transverse_Mercator") = true) then
    let mut negative := false
    for index in Rs.rangeI (0 : Int) (Int.ofNat parameters.size) do
      if ((Gen.iso19111.wkt_import.ci_eq (α := α)) (Gen.iso19111.model.Parameter.name' (α := α) (Rs.idx parameters index)) "scale_factor") = true then
        match (Rs.idx parameters index).value with
        | Gen.iso19111.model.ParameterValue.Measure kept =>
          let t'6 := index
          if Num.eq kept.value (-1.0 : α) then
            let mut measure := kept
            measure := ({ measure with value := (1.0 : α) } : (Gen.iso19111.model.Measure α))
            parameters := Rs.setIdx parameters index ({ (Rs.idx parameters index) with value := Gen.iso19111.model.ParameterValue.Measure measure } : (Gen.iso19111.model.Parameter α))
            negative := true
        | _ =>
          let t'9 := index
          pure ()
        break
    if negative = true then
      method_name := "Transverse_Mercator_South_Orientated"
  let crs_name : String := (Option.map (Gen.iso19111.wkt_import.strip_quotes (α := α)) (Rs.getO node.children 0)).getD default
  let south_orientated := (Gen.iso19111.wkt_import.ci_eq (α := α)) method_name "Transverse_Mercator_South_Orientated"
  if (¬ (south_orientated = true)) ∧ ((self.esri = true) ∨ (self.maybe_esri = true)) then
    let (t'10, t'11) ← Gen.iso19111.wkt_import.WktParser.conversion_from_esri (α := α) self node method_name crs_name (linear, angular) surface (if self.maybe_esri = true then Gen.iso19111.esri_parammap.EsriRowChoice.Guessed else Gen.iso19111.esri_parammap.EsriRowChoice.AnyScore)
    self := t'11
    match t'10 with
    | some conversion =>
      return (conversion, self)
    | _ =>
      pure ()
  if (((Gen.iso19111.wkt_import.ci_eq (α := α)) method_name "Mercator_1SP") = true) ∧ (¬ (((Gen.iso19111.wkt_import.has_center_latitude (α := α)) node) = true)) then
    let origin := (parameters.findIdx? (fun (parameter : (Gen.iso19111.model.Parameter α)) => (Gen.iso19111.wkt_import.ci_eq (α := α)) (Gen.iso19111.model.Parameter.name' (α := α) parameter) "latitude_of_origin")).map Int.ofNat
    match origin.filter (fun (index : Int) => (Gen.iso19111.wkt_import.non_zero_measure (α := α)) (Rs.idx parameters index)) with
    | some index =>
      method_name := "Mercator_2SP"
      parameters := Rs.setIdx parameters index ({ (Rs.idx parameters index) with name := "standard_parallel_1" } : (Gen.iso19111.model.Parameter α))
      parameters := parameters.filter (fun (parameter : (Gen.iso19111.model.Parameter α)) => !(((Gen.iso19111.wkt_import.ci_eq (α := α)) (Gen.iso19111.model.Parameter.name' (α := α) parameter) "scale_factor") && ((Gen.iso19111.wkt_import.is_one_measure (α := α)) parameter)))
    | _ =>
      pure ()
  if (((Gen.iso19111.wkt_import.ci_eq (α := α)) method_name "Mercator_1SP") = true) ∧ (¬ ((parameters.any (fun (parameter : (Gen.iso19111.model.Parameter α)) => (Gen.iso19111.wkt_import.ci_contains (α := α)) (Gen.iso19111.model.Parameter.name' (α := α) parameter) "latitude")) = true)) then
    parameters := Rs.slice parameters 0 (0 : Int) ++ #[((Gen.iso19111.wkt_import.parameter (α := α)) "Latitude of natural origin" "8801" (0.0 : α) angular)] ++ Rs.slice parameters (0 : Int) (Int.ofNat parameters.size)
  let polar_variant_a := (((Gen.iso19111.wkt_import.ci_eq (α := α)) method_name "Polar_Stereographic") && (!polar_variant_b)) && ((Gen.iso19111.wkt_import.latitude_near_pole (α := α)) parameters)
  if polar_variant_a = true then
    parameters := (Gen.iso19111.wkt_import.polar_stereographic_parameters (α := α)) parameters Gen.iso19111.wkt_import.PolarVariant.A
  let polar_ambiguous := (((Gen.iso19111.wkt_import.ci_eq (α := α)) method_name "Polar_Stereographic") && (!polar_variant_b)) && (!polar_variant_a)
  let (mapped_name, code) := if polar_variant_b = true then ("Polar Stereographic (variant B)", "9829") else (if polar_variant_a = true then ("Polar Stereographic (variant A)", "9810") else (if (((Gen.iso19111.wkt_import.ci_eq (α := α)) method_name "Krovak") = true) ∧ (¬ (((Gen.iso19111.wkt_import.axes_are (α := α)) node "SOUTH" "WEST") = true)) then ("Krovak (North Orientated)", "1041") else (if polar_ambiguous = true then ("", "") else (let (name, epsg) := (Gen.iso19111.wkt_import.wkt1_method (α := α)) method_name; (name, epsg)))))
  let mut mapped_name := mapped_name
  let mut code := code
  if (code.isEmpty = true) ∧ (¬ (polar_ambiguous = true)) then
    match (Gen.iso19111.parammap.method_by_wkt1_name (α := α)) method_name with
    | some found =>
      let adjusted := (Gen.iso19111.esri_parammap.spherical_or_ellipsoidal (α := α)) found surface
      if adjusted.epsg_code ≠ (0 : Int) then
        mapped_name := adjusted.wkt2_name
        code := toString adjusted.epsg_code
    | _ =>
      if ¬ ((self.esri = true) ∨ (self.maybe_esri = true)) then
        let (t'12, t'13) ← Gen.iso19111.wkt_import.WktParser.conversion_from_esri (α := α) self node method_name crs_name (linear, angular) surface Gen.iso19111.esri_parammap.EsriRowChoice.AnyScore
        self := t'13
        match t'12 with
        | some conversion =>
          return (conversion, self)
        | _ =>
          pure ()
      else
        if ((Gen.iso19111.equiv.equivalent_name (α := α)) method_name "Lambert Conformal Conic") = true then
          let parallel := parameters.any (fun (parameter : (Gen.iso19111.model.Parameter α)) => (Gen.iso19111.equiv.equivalent_name (α := α)) (Gen.iso19111.model.Parameter.name' (α := α) parameter) "standard_parallel_2")
          let scale := parameters.any (fun (parameter : (Gen.iso19111.model.Parameter α)) => (Gen.iso19111.equiv.equivalent_name (α := α)) (Gen.iso19111.model.Parameter.name' (α := α) parameter) "scale_factor")
          let lambert := if (parallel = true) ∧ (¬ (scale = true)) then (some ("Lambert Conic Conformal (2SP)", "9802")) else (if (¬ (parallel = true)) ∧ (scale = true) then (some ("Lambert Conic Conformal (1SP)", "9801")) else (if (parallel = true) ∧ (scale = true) then (some ("Lambert Conic Conformal (2SP Michigan)", "1051")) else none))
          match lambert with
          | some (name, epsg) =>
            mapped_name := name
            code := epsg
          | _ =>
            pure ()
  if ¬ (code.isEmpty = true) then
    method_name := mapped_name
  let method_params := if polar_ambiguous = true then none else (Option.map (fun (method : Gen.iso19111.parammap.MethodMap) => method.params) (((Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) code).toOption.bind (Gen.iso19111.parammap.method_by_code (α := α))).or ((Gen.iso19111.parammap.method_by_wkt1_name (α := α)) method_name)))
  let bound := (Gen.iso19111.wkt_import.bind_wkt1_parameters (α := α)) method_params parameters
  for t'17 in Rs.rangeI 0 (Rs.imin (Int.ofNat parameters.size) (Int.ofNat bound.size)) do
    let t'20 := t'17
    let own := Rs.idx bound t'17
    if (code = "1041") ∧ ((Rs.idx parameters t'20).code.isEmpty = true) then
      let krovak_north := if ((Gen.iso19111.wkt_import.ci_eq (α := α)) (Rs.idx parameters t'20).name "latitude_of_center") = true then (some ("Latitude of projection centre", "8811")) else (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) (Rs.idx parameters t'20).name "longitude_of_center") = true then (some ("Longitude of origin", "8833")) else (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) (Rs.idx parameters t'20).name "azimuth") = true then (some ("Co-latitude of cone axis", "1036")) else (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) (Rs.idx parameters t'20).name "pseudo_standard_parallel_1") = true then (some ("Latitude of pseudo standard parallel", "8818")) else (if ((Gen.iso19111.wkt_import.ci_eq (α := α)) (Rs.idx parameters t'20).name "scale_factor") = true then (some ("Scale factor on pseudo standard parallel", "8819")) else none))))
      match krovak_north with
      | some (name, code'21) =>
        parameters := Rs.setIdx parameters t'20 ({ (Rs.idx parameters t'20) with name := name } : (Gen.iso19111.model.Parameter α))
        parameters := Rs.setIdx parameters t'20 ({ (Rs.idx parameters t'20) with code_space := "EPSG" } : (Gen.iso19111.model.Parameter α))
        parameters := Rs.setIdx parameters t'20 ({ (Rs.idx parameters t'20) with code := code'21 } : (Gen.iso19111.model.Parameter α))
        continue
      | _ =>
        pure ()
    if (Rs.idx parameters t'20).code.isEmpty = true then
      match own with
      | some own'24 =>
        parameters := Rs.setIdx parameters t'20 ({ (Rs.idx parameters t'20) with name := own'24.wkt2_name } : (Gen.iso19111.model.Parameter α))
        if own'24.epsg_code ≠ (0 : Int) then
          parameters := Rs.setIdx parameters t'20 ({ (Rs.idx parameters t'20) with code_space := "EPSG" } : (Gen.iso19111.model.Parameter α))
          parameters := Rs.setIdx parameters t'20 ({ (Rs.idx parameters t'20) with code := toString own'24.epsg_code } : (Gen.iso19111.model.Parameter α))
      | _ =>
        if ¬ (code.isEmpty = true) then
          match (Gen.iso19111.wkt_import.wkt1_parameter (α := α)) (Rs.idx parameters t'20).name with
          | some (name, param_code, _) =>
            parameters := Rs.setIdx parameters t'20 ({ (Rs.idx parameters t'20) with name := name } : (Gen.iso19111.model.Parameter α))
            parameters := Rs.setIdx parameters t'20 ({ (Rs.idx parameters t'20) with code_space := "EPSG" } : (Gen.iso19111.model.Parameter α))
            parameters := Rs.setIdx parameters t'20 ({ (Rs.idx parameters t'20) with code := param_code } : (Gen.iso19111.model.Parameter α))
          | _ =>
            pure ()
  let scale_expected := (Option.map (fun (method : Gen.iso19111.parammap.MethodMap) => method.params.any (fun (param : Gen.iso19111.parammap.ParamMap) => decide (param.epsg_code = (8805 : Int)))) ((Rs.parseInt (-(2 ^ 31)) (2 ^ 31 - 1) code).toOption.bind (Gen.iso19111.parammap.method_by_code (α := α)))).getD false
  if (scale_expected = true) ∧ (¬ ((parameters.any (fun (parameter : (Gen.iso19111.model.Parameter α)) => decide (parameter.code = "8805"))) = true)) then
    let t'28 ← Gen.iso19111.wkt_import.WktParser.recover (α := α) self "The WKT string lacks a value for Scale factor at natural origin. Default it to 1."
    self := t'28
    parameters := parameters.push ((Gen.iso19111.wkt_import.parameter (α := α)) "Scale factor at natural origin" "8805" (1.0 : α) (Gen.iso19111.model.UnitOfMeasure.unity (α := α)))
  return (({ source_epoch := none, target_epoch := none, identified := (Gen.iso19111.model.Identified.named (α := α)) "unknown", method := ({ name := method_name, code_space := if code.isEmpty = true then "" else "EPSG", code := code, parameters := #[] } : (Gen.iso19111.model.OperationMethod α)), parameters := parameters, source := none, target := none, version := none, inverted := false, interpolation := none } : (Gen.iso19111.model.Conversion α)), self)

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.conversion_from_proj4_extension.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Conversion α))) := do
  let some extension := Gen.iso19111.wkt_import.WktNode.child (α := α) node #["EXTENSION"]
    | return none
  if ((Int.ofNat extension.children.size) ≠ (2 : Int)) ∨ (¬ (((Gen.iso19111.wkt_import.ci_eq (α := α)) ((Gen.iso19111.wkt_import.strip_quotes (α := α)) (Rs.idx extension.children (0 : Int))) "PROJ4") = true)) then
    return none
  let mut proj := (Gen.iso19111.wkt_import.strip_quotes (α := α)) (Rs.idx extension.children (1 : Int))
  if (¬ ((Rs.startsWith proj (Rs.pStr "+proj=")) = true)) ∧ (¬ ((Rs.startsWith proj (Rs.pStr "proj=")) = true)) then
    return none
  if ¬ ((Rs.contains proj (Rs.pStr "type=crs")) = true) then
    proj := proj ++ " +type=crs"
  match ((rec' ()).part2.iso19111_projstring_create_crs_from_proj_string) proj with
  | .ok (Gen.iso19111.model.Crs.Projected projected) =>
    return some (Gen.iso19111.model.ProjectedCRS.deriving_conversion (α := α) projected)
  | _ =>
    return none

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.create_from_wkt.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.wkt_import.WktParser α)) (wkt : String) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  self := ({ self with warnings := #[] } : (Gen.iso19111.wkt_import.WktParser α))
  self := ({ self with grammar_errors := #[] } : (Gen.iso19111.wkt_import.WktParser α))
  self := ({ self with grammar_error_bytes := #[] } : (Gen.iso19111.wkt_import.WktParser α))
  self := ({ self with failure_bytes := none } : (Gen.iso19111.wkt_import.WktParser α))
  self := ({ self with towgs84 := #[] } : (Gen.iso19111.wkt_import.WktParser α))
  self := ({ self with grids := "" } : (Gen.iso19111.wkt_import.WktParser α))
  self := ({ self with vertical_grids := "" } : (Gen.iso19111.wkt_import.WktParser α))
  self := ({ self with compound_geographic_name := none } : (Gen.iso19111.wkt_import.WktParser α))
  self := ({ self with compound_geographic := none } : (Gen.iso19111.wkt_import.WktParser α))
  self := ({ self with esri := false } : (Gen.iso19111.wkt_import.WktParser α))
  let dialect := (Gen.iso19111.wkt_import.guess_dialect (α := α)) wkt
  self := ({ self with maybe_esri := decide (dialect = Gen.iso19111.wkt_import.WktDialect.Wkt1Esri) } : (Gen.iso19111.wkt_import.WktParser α))
  if (self.maybe_esri = true) ∧ ((Rs.contains wkt (Rs.pStr "PARAMETER[\"X_Scale\",")) = true) then
    self := ({ self with esri := true } : (Gen.iso19111.wkt_import.WktParser α))
    self := ({ self with maybe_esri := false } : (Gen.iso19111.wkt_import.WktParser α))
  let (t'1, t'2) ← (rec' ()).part2.iso19111_wkt_import_WktParser_build_from_wkt self wkt
  self := t'2
  let object := t'1
  let grammar_error := match dialect with | Gen.iso19111.wkt_import.WktDialect.Wkt1Gdal | Gen.iso19111.wkt_import.WktDialect.Wkt1Esri => (Gen.iso19111.wkt_grammar.wkt1_parse (α := α)) wkt | Gen.iso19111.wkt_import.WktDialect.Wkt2_2015 | Gen.iso19111.wkt_import.WktDialect.Wkt2_2019 => (Gen.iso19111.wkt_grammar.wkt2_parse (α := α)) wkt | Gen.iso19111.wkt_import.WktDialect.NotWkt => none
  match grammar_error with
  | some message =>
    let t'5 ← Gen.iso19111.wkt_import.WktParser.grammar_bytes (α := α) self message
    self := t'5
  | _ =>
    pure ()
  return (object, self)

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.deriving_conversion.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.Conversion α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let t'1 ← Rs.okOr (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["DERIVINGCONVERSION"]) ((Gen.iso19111.wkt_import.invalid (α := α)) "not enough children in DERIVINGCONVERSION node")
  let conversion := t'1
  let none' := (Gen.iso19111.model.UnitOfMeasure.new (α := α)) "" (1.0 : α) Gen.iso19111.model.UnitKind.None
  let t'4 := (rec' ()).part2.iso19111_wkt_import_WktParser_build_conversion self conversion none' none'
  match t'4 with
  | .ok (t'2, t'3) =>
    self := t'3
  | .error _ => pure ()
  let t'5 ← Except.map (fun x => x.1) t'4
  return (t'5, self)

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.finish_vertical.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.wkt_import.WktParser α)) (vertical : (Gen.iso19111.model.VerticalCRS α)) : ((Gen.iso19111.model.Crs α) × (Gen.iso19111.wkt_import.WktParser α)) := Id.run do
  let mut self := self
  let t'1 := self.vertical_grids
  self := ({ self with vertical_grids := default } : (Gen.iso19111.wkt_import.WktParser α))
  let grids := t'1
  if (grids.isEmpty = true) ∨ (((Gen.iso19111.wkt_import.gdal_hardcoded_geoid (α := α)) grids) = true) then
    return (Gen.iso19111.model.Crs.Vertical vertical, self)
  let hub := (rec' ()).part2.iso19111_wkt_import_WktParser_vertical_grid_hub self
  let source := (Gen.iso19111.wkt_import.vertical_grid_source (α := α)) vertical
  let target := Gen.iso19111.model.Crs.Geographic hub
  let transformation := ({ identified := (Gen.iso19111.model.Identified.named (α := α)) ((Gen.iso19111.model.Crs.name (α := α) source) ++ " to " ++ (Gen.iso19111.model.Crs.name (α := α) target) ++ " ellipsoidal height"), method := (Gen.iso19111.model.OperationMethod.create (α := α)) "GravityRelatedHeight to Geographic3D" #[], parameters := #[({ name := "Geoid (height correction) model file", code_space := "EPSG", code := "8666", value := (Gen.iso19111.model.ParameterValue.filename (α := α)) grids } : (Gen.iso19111.model.Parameter α))], source := some source, target := some target, interpolation := none, accuracy := none, accuracy_text := none, version := none, point_motion := false, forward := none, ballpark := false, source_epoch := none, target_epoch := none, inverted := false } : (Gen.iso19111.model.Transformation α))
  return (Gen.iso19111.model.Crs.Bound ((Gen.iso19111.model.BoundCRS.create (α := α)) (Gen.iso19111.model.Crs.Vertical vertical) target (Gen.iso19111.model.CoordinateOperation.Transformation transformation)), self)

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.geocentric_cs_of_base_id.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : ((Option (Gen.iso19111.model.CoordinateSystem α)) × (Gen.iso19111.wkt_import.WktParser α)) := Id.run do
  let mut self := self
  let some t'1 := self.db
    | return (none, self)
  let db := t'1
  for child in node.children do
    if ¬ ((((Gen.iso19111.wkt_import.ci_eq (α := α)) child.value "ID") = true) ∨ (((Gen.iso19111.wkt_import.ci_eq (α := α)) child.value "AUTHORITY") = true)) then
      continue
    let t'4 := Gen.iso19111.wkt_import.WktParser.build_id (α := α) self child node
    match t'4 with
    | .ok (t'2, t'3) =>
      self := t'3
    | .error _ => pure ()
    let .ok id' := Except.map (fun x => x.1) t'4
      | continue
    match (rec' ()).part0.iso19111_factory_AuthorityFactory_create_geodetic_crs ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db (Gen.iso19111.model.Identifier.code_space' (α := α) id')) (Gen.iso19111.model.Identifier.code' (α := α) id') with
    | .ok (Gen.iso19111.model.GeodeticCRS.Geocentric found) =>
      return (some (Gen.iso19111.model.CoordinateSystem.Cartesian found.coordinate_system), self)
    | .ok (Gen.iso19111.model.GeodeticCRS.Spherical found) =>
      return (some (Gen.iso19111.model.CoordinateSystem.Spherical found.coordinate_system), self)
    | _ =>
      pure ()
  return (none, self)

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.projected_bound.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) (props : (Gen.iso19111.wkt_import.Props α)) (bound : (Gen.iso19111.model.BoundCRS α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let Gen.iso19111.model.Crs.Geographic base_geo := Gen.iso19111.model.BoundCRS.source_crs (α := α) bound
    | throw ((Gen.iso19111.wkt_import.invalid (α := α)) "bound base is not geographic")
  let angular := (Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => Gen.iso19111.model.Axis.unit' (α := α) axis) (Rs.getO (Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) base_geo)) 0)).getD (Gen.iso19111.model.UnitOfMeasure.degree (α := α))
  let (t'2, t'3) ← Gen.iso19111.wkt_import.WktParser.build_cs (α := α) self (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["CS"]) node angular
  self := t'3
  let cs := t'2
  let Gen.iso19111.model.CoordinateSystem.Cartesian coordinate_system := cs
    | throw ((Gen.iso19111.wkt_import.invalid (α := α)) "projected CRS requires a Cartesian CS")
  let linear := (Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => axis.unit) (Rs.getO coordinate_system.axes 0)).getD (Gen.iso19111.model.UnitOfMeasure.metre (α := α))
  let mut t'4 : (Gen.iso19111.model.Conversion α) := default
  match Gen.iso19111.wkt_import.WktNode.child (α := α) node #["PROJECTION"] with
  | some projection =>
    let (t'5, t'6) ← (rec' ()).part2.iso19111_wkt_import_WktParser_build_wkt1_projection self node projection linear angular ((Gen.iso19111.wkt_import.reference_surface (α := α)) (Gen.iso19111.model.GeographicCRS.ellipsoid (α := α) base_geo))
    self := t'6
    t'4 := t'5
  | _ =>
    throw ((Gen.iso19111.wkt_import.invalid (α := α)) "missing PROJECTION")
  let conversion := t'4
  let projected := ({ identified := Gen.iso19111.wkt_import.Props.identified (α := α) props, base := Gen.iso19111.model.GeodeticCRS.Geographic base_geo, conversion := conversion, coordinate_system := coordinate_system, implicit_cs := ((Gen.iso19111.wkt_import.ci_eq (α := α)) (Gen.iso19111.wkt_import.WktNode.value' (α := α) node) "PROJCS") && (decide ((Gen.iso19111.wkt_import.WktNode.count_named (α := α) node "AXIS") = (0 : Int))) } : (Gen.iso19111.model.ProjectedCRS α))
  let mut bound'7 := bound
  let t'8 := ({ (Gen.iso19111.model.BoundCRS.identified_mut (α := α) bound'7) with name := projected.identified.name } : (Gen.iso19111.model.Identified α))
  let t'10 := t'8
  bound'7 := ({ bound'7 with identified := t'10 } : (Gen.iso19111.model.BoundCRS α))
  let t'12 := Gen.iso19111.model.Crs.Projected projected
  let t'14 := t'12
  bound'7 := ({ bound'7 with source := t'14 } : (Gen.iso19111.model.BoundCRS α))
  return (Gen.iso19111.wkt_import.WktObject.Crs (Gen.iso19111.model.Crs.Bound bound'7), self)

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.reconcile_geographic_id.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.wkt_import.WktParser α)) (crs : (Gen.iso19111.model.GeographicCRS α)) (node : Gen.iso19111.wkt_import.WktNode) : ((Gen.iso19111.wkt_import.WktParser α) × (Gen.iso19111.model.GeographicCRS α)) := Id.run do
  let mut self := self
  let mut crs := crs
  let some db := self.db
    | return (self, crs)
  let some id' := Rs.getO (Gen.iso19111.model.GeographicCRS.identifiers (α := α) crs) 0
    | return (self, crs)
  let .ok db_crs := (rec' ()).part1.iso19111_factory_AuthorityFactory_create_geographic_crs ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db (Gen.iso19111.model.Identifier.code_space' (α := α) id')) (Gen.iso19111.model.Identifier.code' (α := α) id')
    | return (self, crs)
  let had_unit := (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["UNIT", "ANGLEUNIT"]).isSome
  let had_axis := (decide ((Gen.iso19111.wkt_import.WktNode.count_named (α := α) node "AXIS") > (0 : Int))) || (Gen.iso19111.wkt_import.WktNode.child (α := α) node #["CS"]).isSome
  let wkt_axes := Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) crs)
  let db_axes := Gen.iso19111.model.EllipsoidalCS.axes' (α := α) (Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) db_crs)
  let unset := match self.id_conflict with | Gen.iso19111.wkt_import.IdConflict.Unset => true | _ => false
  let cs_differs := (decide ((Int.ofNat wkt_axes.size) ≠ (Int.ofNat db_axes.size))) || ((wkt_axes.zip db_axes).any (fun ((left, right) : ((Gen.iso19111.model.Axis α) × (Gen.iso19111.model.Axis α))) => (decide ((Gen.iso19111.model.Axis.direction' (α := α) left) ≠ (Gen.iso19111.model.Axis.direction' (α := α) right))) || (!((Gen.iso19111.wkt_import.units_close (α := α)) (Gen.iso19111.model.Axis.unit' (α := α) left) (Gen.iso19111.model.Axis.unit' (α := α) right)))))
  if (had_axis = true) ∧ (cs_differs = true) then
    if unset = true then
      let (t'4, t'5) := Gen.iso19111.wkt_import.WktParser.warn_unset_geographic_id (α := α) self crs
      self := t'4
      crs := t'5
    return (self, crs)
  let mut system := Gen.iso19111.model.GeographicCRS.coordinate_system' (α := α) db_crs
  match (had_unit, Option.map (fun (axis : (Gen.iso19111.model.Axis α)) => axis.unit) (Rs.getO wkt_axes 0)) with
  | (true, some unit) =>
    for index in Rs.rangeI (0 : Int) (Rs.imin (Int.ofNat system.axes.size) (2 : Int)) do
      system := ({ system with axes := Rs.setIdx system.axes index ({ (Rs.idx system.axes index) with unit := unit } : (Gen.iso19111.model.Axis α)) } : (Gen.iso19111.model.EllipsoidalCS α))
    let altered := (system.axes.zip db_axes).any (fun ((left, right) : ((Gen.iso19111.model.Axis α) × (Gen.iso19111.model.Axis α))) => !((Gen.iso19111.wkt_import.units_close (α := α)) (Gen.iso19111.model.Axis.unit' (α := α) left) (Gen.iso19111.model.Axis.unit' (α := α) right)))
    if (unset = true) ∧ (altered = true) then
      let (t'7, t'8) := Gen.iso19111.wkt_import.WktParser.warn_unset_geographic_id (α := α) self crs
      self := t'7
      crs := t'8
  | _ =>
    pure ()
  crs := ({ crs with coordinate_system := system } : (Gen.iso19111.model.GeographicCRS α))
  return (self, crs)

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.take_interpolation_crs.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.wkt_import.WktParser α)) (parameters : (Array (Gen.iso19111.model.Parameter α))) : ((Option (Gen.iso19111.model.Crs α)) × (Array (Gen.iso19111.model.Parameter α))) := Id.run do
  let mut parameters := parameters
  let some t'1 := self.db
    | return (none, parameters)
  let db := t'1
  let some t'2 := (parameters.findIdx? (Gen.iso19111.wkt_import.is_interpolation_parameter (α := α))).map Int.ofNat
    | return (none, parameters)
  let index := t'2
  let mut t'3 : Int := default
  match (Rs.idx parameters index).value with
  | Gen.iso19111.model.ParameterValue.Integer value =>
    let t'6 := index
    t'3 := value
  | Gen.iso19111.model.ParameterValue.Measure measure =>
    let t'9 := index
    let rounded := Num.round (Gen.iso19111.model.Measure.value' (α := α) measure)
    if (Num.abs ((Gen.iso19111.model.Measure.value' (α := α) measure) - rounded)) > (1.0e-8 : α) then
      return (none, parameters)
    let code := Rs.satInt (-(2 ^ 63)) (2 ^ 63 - 1) rounded
    t'3 := code
  | _ =>
    let t'12 := index
    return (none, parameters)
  let value := t'3
  if value ≤ (0 : Int) then
    return (none, parameters)
  let some t'13 := ((rec' ()).part1.iso19111_factory_AuthorityFactory_create_geographic_crs ((Gen.iso19111.factory.AuthorityFactory.create (α := α)) db "EPSG") (toString value)).toOption
    | return (none, parameters)
  let crs := t'13
  let t'14 := index
  let t'15 := Rs.idx parameters t'14
  parameters := parameters.eraseIdxIfInBounds t'14.toNat
  return (some (Gen.iso19111.model.Crs.Geographic crs), parameters)

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.vertical_grid_hub.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.wkt_import.WktParser α)) : (Gen.iso19111.model.GeographicCRS α) := Id.run do
  let some geographic := self.compound_geographic
    | return Gen.iso19111.model.GeographicCRS.epsg_4979 (α := α)
  if ((Gen.iso19111.wkt_import.greenwich_degree_geographic (α := α)) geographic) = true then
    return (rec' ()).part2.iso19111_model_GeographicCRS_promote_to_3d_with_db geographic self.db
  else
    return Gen.iso19111.model.GeographicCRS.epsg_4979 (α := α)

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.wrapped_crs.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) (keyword : String) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.Crs α) × (Gen.iso19111.wkt_import.WktParser α))) := do
  let mut self := self
  let t'1 ← Rs.okOr (Gen.iso19111.wkt_import.WktNode.child (α := α) node #[keyword]) ((Gen.iso19111.wkt_import.invalid (α := α)) ("missing " ++ keyword ++ " node"))
  let wrapper := t'1
  let t'2 ← Rs.okOr (wrapper.children.find? (fun (child : Gen.iso19111.wkt_import.WktNode) => (Gen.iso19111.wkt_import.is_crs_keyword (α := α)) child.value)) ((Gen.iso19111.wkt_import.invalid (α := α)) (keyword ++ " has no CRS"))
  let inner := t'2
  let (t'3, t'4) ← (rec' ()).part2.iso19111_wkt_import_WktParser_build_object self inner
  self := t'4
  let object := t'3
  let t'5 ← Rs.okOr (Gen.iso19111.wkt_import.WktObject.crs (α := α) object) ((Gen.iso19111.wkt_import.invalid (α := α)) (keyword ++ " has no CRS"))
  return (t'5, self)

@[nospecialize] def Gen.iso19111.wkt_import.derived_geographic_from_extension.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (proj4 : String) : (Option (Gen.iso19111.model.Crs α)) := Id.run do
  let PREFIXES : (Array String) := #["+proj=ob_tran +o_proj=longlat", "+proj=ob_tran +o_proj=lonlat", "+proj=ob_tran +o_proj=latlong", "+proj=ob_tran +o_proj=latlon"]
  if ¬ ((PREFIXES.any (fun (prefix' : String) => Rs.startsWith proj4 (Rs.pStr prefix'))) = true) then
    return none
  let definition := if (Rs.contains proj4 (Rs.pStr " +type=crs")) = true then proj4 else (proj4 ++ " +type=crs")
  return (((rec' ()).part2.iso19111_projstring_create_crs_from_proj_string) definition).toOption

@[nospecialize] def Gen.iso19111.wkt_import.lax_compd_cs.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (name : String) (components : (Array (Gen.iso19111.model.Crs α))) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Crs α))) := do
  let mut components := components
  if (Int.ofNat components.size) ≠ (2 : Int) then
    return none
  let t'1 := components.back?
  components := components.pop
  let some second := t'1
    | return none
  let t'3 := components.back?
  components := components.pop
  let some first := t'3
    | return none
  match second with
  | Gen.iso19111.model.Crs.Geographic vertical_geog =>
    match (Gen.iso19111.wkt_import.horizontal_geographic (α := α)) first with
    | some horizontal =>
      let demoted := if (Int.ofNat vertical_geog.coordinate_system.axes.size) = (3 : Int) then ((rec' ()).part2.iso19111_model_GeographicCRS_demote_to_2d vertical_geog none) else vertical_geog
      if ¬ ((Gen.iso19111.model.GeographicCRS.is_equivalent_to_with (α := α) horizontal demoted Gen.iso19111.equiv.Equivalence.Equivalent) = true) then
        throw ((Gen.iso19111.wkt_import.invalid (α := α)) "The 'vertical' geographic CRS is not equivalent to the geographic CRS of the horizontal part")
      let mut promoted := first
      let axis : (Gen.iso19111.model.Axis α) := (Gen.iso19111.wkt_import.default_up_axis (α := α)) promoted
      let t'7 := Gen.iso19111.wkt_import.add_height_axis (α := α) promoted axis ""
      promoted := t'7
      let t'9 := Gen.iso19111.wkt_import.set_nonconformant (α := α) promoted
      promoted := t'9
      return some promoted
    | _ =>
      pure ()
  | _ =>
    pure ()
  match second with
  | Gen.iso19111.model.Crs.Vertical vertical =>
    if ((Option.map (fun (datum : (Gen.iso19111.model.VerticalReferenceFrame α)) => decide (datum.wkt1_type = "2002")) vertical.datum).getD false) = true then
      let axis := Gen.iso19111.model.VerticalCS.axis' (α := α) vertical.coordinate_system
      let metre_up := ((decide ((Gen.iso19111.model.Axis.direction' (α := α) axis) = "up")) && (decide ((Gen.iso19111.model.UnitOfMeasure.kind' (α := α) (Gen.iso19111.model.Axis.unit' (α := α) axis)) = Gen.iso19111.model.UnitKind.Linear))) && (decide ((Num.abs ((Gen.iso19111.model.UnitOfMeasure.conversion_to_si (α := α) (Gen.iso19111.model.Axis.unit' (α := α) axis)) - (1.0 : α))) < (1.0e-12 : α)))
      let mut new_name := Gen.iso19111.model.Crs.name (α := α) first
      if ¬ (metre_up = true) then
        new_name := new_name ++ " (" ++ (Gen.iso19111.model.VerticalCRS.name (α := α) vertical) ++ ")"
      let height := (Gen.iso19111.model.Axis.new (α := α)) "Ellipsoidal height" "h" (Gen.iso19111.model.Axis.direction' (α := α) axis) (Gen.iso19111.model.Axis.unit' (α := α) axis)
      if ((Option.map (fun (projected : (Gen.iso19111.model.ProjectedCRS α)) => (decide ((Int.ofNat (Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.ProjectedCRS.coordinate_system' (α := α) projected)).size) = (2 : Int))) && ((Gen.iso19111.model.CartesianCS.axes' (α := α) (Gen.iso19111.model.ProjectedCRS.coordinate_system' (α := α) projected)).any (fun (horizontal : (Gen.iso19111.model.Axis α)) => decide ((Gen.iso19111.model.UnitOfMeasure.name' (α := α) (Gen.iso19111.model.Axis.unit' (α := α) horizontal)) ≠ (Gen.iso19111.model.UnitOfMeasure.name' (α := α) (Gen.iso19111.model.Axis.unit' (α := α) axis)))))) ((Gen.iso19111.wkt_import.projected_of (α := α)) first)).getD false) = true then
        throw ((Gen.iso19111.wkt_import.invalid (α := α)) "All axis of a CartesianCS must have the same unit")
      let original_first := match first with | Gen.iso19111.model.Crs.Bound bound => Gen.iso19111.model.BoundCRS.source_crs (α := α) bound | _ => first
      let compound := ({ identified := (Gen.iso19111.model.Identified.named (α := α)) name, components := #[original_first, second] } : (Gen.iso19111.model.CompoundCRS α))
      let mut promoted := (rec' ()).part2.iso19111_model_Crs_promote_to_3d_as first new_name db height
      let t'13 := Gen.iso19111.wkt_import.attach_compound (α := α) promoted compound
      promoted := t'13
      return some promoted
  | _ =>
    pure ()
  return none

@[nospecialize] def Gen.projections.build.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  let t'1 ← (Gen.projections.simple.build (α := α)) name params frame
  let t'2 ← (Gen.projections.adams.build (α := α)) name params frame
  let t'3 ← (Gen.projections.aeqd.build (α := α)) name params frame
  let t'4 ← (Gen.projections.affine.build (α := α)) name params frame
  let t'5 ← (Gen.projections.airocean.build (α := α)) name params frame
  let t'6 ← (Gen.projections.axisswap.build (α := α)) name params frame
  let t'7 ← (Gen.projections.airy.build (α := α)) name params frame
  let t'8 ← (Gen.projections.bipc.build (α := α)) name params frame
  let t'9 ← (Gen.projections.calcofi.build (α := α)) name params frame
  let t'10 ← (Gen.projections.cass.build (α := α)) name params frame
  let t'11 ← (Gen.projections.ccon.build (α := α)) name params frame
  let t'12 ← (Gen.projections.cea.build (α := α)) name params frame
  let t'13 ← (Gen.projections.chamb.build (α := α)) name params frame
  let t'14 ← (Gen.projections.col_urban.build (α := α)) name params frame
  let t'15 ← (Gen.projections.conversions.build (α := α)) name params frame
  let t'16 ← (Gen.projections.ellip.build (α := α)) name params frame
  let t'17 ← (Gen.projections.geos.build (α := α)) name params frame
  let t'18 ← (Gen.projections.gnom.build (α := α)) name params frame
  let t'19 ← (Gen.projections.gridshift.build (α := α)) name params frame
  let t'20 ← (Gen.projections.guyou.build (α := α)) name params frame
  let t'21 ← (Gen.projections.imw_p.build (α := α)) name params frame
  let t'22 ← (Gen.projections.healpix.build (α := α)) name params frame
  let t'23 ← (Gen.projections.hourglass.build (α := α)) name params frame
  let t'24 ← (Gen.projections.interrupt.build (α := α)) name params frame
  let t'25 ← ((rec' ()).part2.projections_interrupted_build) name params frame
  let t'26 ← (Gen.projections.krovak.build (α := α)) name params frame
  let t'27 ← (Gen.projections.labrd.build (α := α)) name params frame
  let t'28 ← (Gen.projections.laea.build (α := α)) name params frame
  let t'29 ← (Gen.projections.lcca.build (α := α)) name params frame
  let t'30 ← (Gen.projections.lagrng.build (α := α)) name params frame
  let t'31 ← (Gen.projections.misc.build (α := α)) name params frame
  let t'32 ← (Gen.projections.more.build (α := α)) name params frame
  let t'33 ← (Gen.projections.mod_ster.build (α := α)) name params frame
  let t'34 ← (Gen.projections.models.build (α := α)) name params frame
  let t'35 ← (Gen.projections.nsper.build (α := α)) name params frame
  let t'36 ← (Gen.projections.nzmg.build (α := α)) name params frame
  let t'37 ← ((rec' ()).part2.projections_ob_tran_build) name params frame
  let t'38 ← (Gen.projections.ocea.build (α := α)) name params frame
  let t'39 ← (Gen.projections.oea.build (α := α)) name params frame
  let t'40 ← (Gen.projections.omerc.build (α := α)) name params frame
  let t'41 ← (Gen.projections.patterson.build (α := α)) name params frame
  let t'42 ← (Gen.projections.peirce.build (α := α)) name params frame
  let t'43 ← (Gen.projections.polyhedral.build (α := α)) name params frame
  let t'44 ← (Gen.projections.qsc.build (α := α)) name params frame
  let t'45 ← (Gen.projections.robin.build (α := α)) name params frame
  let t'46 ← (Gen.projections.rouss.build (α := α)) name params frame
  let t'47 ← (Gen.projections.s2.build (α := α)) name params frame
  let t'48 ← (Gen.projections.sch.build (α := α)) name params frame
  let t'49 ← (Gen.projections.som.build (α := α)) name params frame
  let t'50 ← (Gen.projections.sphere2.build (α := α)) name params frame
  let t'51 ← (Gen.projections.sphere3.build (α := α)) name params frame
  let t'52 ← (Gen.projections.sphere_ops.build (α := α)) name params frame
  let t'53 ← (Gen.projections.spheroid.build (α := α)) name params frame
  let t'54 ← (Gen.projections.spilhaus.build (α := α)) name params frame
  let t'55 ← (Gen.projections.stere.build (α := α)) name params frame
  let t'56 ← (Gen.projections.sterea.build (α := α)) name params frame
  let t'57 ← (Gen.projections.tpeqd.build (α := α)) name params frame
  let t'58 ← (Gen.projections.tmerczoned.build (α := α)) name params frame
  let t'59 ← (Gen.projections.topocentric.build (α := α)) name params frame
  match (((((((((((((((((((((((((((((((((((((((((((((((((((((((((t'1.or t'2).or t'3).or t'4).or t'5).or t'6).or t'7).or t'8).or t'9).or t'10).or t'11).or t'12).or t'13).or t'14).or t'15).or t'16).or t'17).or t'18).or t'19).or t'20).or t'21).or t'22).or t'23).or t'24).or t'25).or t'26).or t'27).or t'28).or t'29).or t'30).or t'31).or t'32).or t'33).or t'34).or t'35).or t'36).or t'37).or t'38).or t'39).or t'40).or t'41).or t'42).or t'43).or t'44).or t'45).or t'46).or t'47).or t'48).or t'49).or t'50).or t'51).or t'52).or t'53).or t'54).or t'55).or t'56).or t'57).or t'58).or t'59 with
  | some step =>
    return some step
  | _ =>
    pure ()
  match name with
  | "aea" =>
    let t'61 ← (Gen.projections.aea.build (α := α)) params frame false
    return some t'61
  | "leac" =>
    let t'63 ← (Gen.projections.aea.build (α := α)) params frame true
    return some t'63
  | "bonne" =>
    let t'65 ← (Gen.projections.bonne.build (α := α)) params frame
    return some t'65
  | "eqc" =>
    let t'67 ← (Gen.projections.eqc.build (α := α)) params frame
    return some t'67
  | "eqdc" =>
    let t'69 ← (Gen.projections.eqdc.build (α := α)) params frame
    return some t'69
  | "ortho" =>
    let t'71 ← (Gen.projections.ortho.build (α := α)) params frame
    return some t'71
  | _ =>
    return none

@[nospecialize] def Gen.projections.interrupted.base_step.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (name : String) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  let t'1 ← (Gen.engine.Params.parse (α := α)) ""
  let bare := t'1
  let mut t'2 : (Option (Gen.engine.Step α)) := default
  match name with
  | "sinu" =>
    let t'4 ← (Gen.projections.sphere2.build (α := α)) name bare frame
    t'2 := t'4
  | "cass" =>
    let t'6 ← (Gen.projections.cass.build (α := α)) name bare frame
    t'2 := t'6
  | "poly" =>
    let t'8 ← (Gen.projections.more.build (α := α)) name bare frame
    t'2 := t'8
  | "tmerc" =>
    return (← ((rec' ()).part2.projections_interrupted_tmerc_step) frame)
  | _ =>
    throw (Gen.engine.CreateError.IllegalValue "base")
  let built := t'2
  Rs.okOr built (Gen.engine.CreateError.IllegalValue "base")

@[nospecialize] def Gen.projections.interrupted.build.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "interrupted" then
    return none
  let base_name := (Gen.engine.Params.text (α := α) params "base").getD ""
  if ¬ ((match base_name with | "cass" | "poly" | "sinu" | "tmerc" => true | _ => false) = true) then
    throw (Gen.engine.CreateError.IllegalValue "base")
  let t'1 ← (Gen.projections.interrupted.gore_sizes (α := α)) params
  let sizes := t'1
  let child := (Gen.projections.interrupted.child_frame (α := α)) frame
  let t'2 ← ((rec' ()).part2.projections_interrupted_base_step) base_name child
  let base := t'2
  let t'3 ← (Gen.projections.interrupted.layout (α := α)) base sizes (Gen.ellipsoid.Ellipsoid.ra' (α := α) frame.earth)
  let layout := t'3
  return some ((Gen.engine.classic_step (α := α)) frame (Gen.projections.interrupted.Interrupted.toKernel (α := α) ({ base := base, a := Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth, ra := Gen.ellipsoid.Ellipsoid.ra' (α := α) frame.earth, lam_borders := layout.lam_borders, lam_centers := layout.lam_centers, x_borders := layout.x_borders, x_centers := layout.x_centers } : (Gen.projections.interrupted.Interrupted α))))

@[nospecialize] def Gen.projections.interrupted.tmerc_step.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) := do
  if Num.eq (Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth) (0.0 : α) then
    let definition := "+proj=tmerc +R=" ++ ((Gen.projections.interrupted.format_f64 (α := α)) (Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth)) ++ " +k_0=" ++ ((Gen.projections.interrupted.format_f64 (α := α)) frame.k0) ++ " +over"
    let t'1 ← ((rec' ()).part0.engine_Operation_create) definition
    let operation := t'1
    return Gen.projections.interrupted.SphereTmerc.toStep (α := α) ({ operation := operation, a := Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth, es := (0.0 : α) } : (Gen.projections.interrupted.SphereTmerc α))
  let t'2 ← Except.mapError (fun (_ : Gen.error.ProjectionError) => Gen.engine.CreateError.IllegalValue "base") ((Gen.tmerc.Tmerc.try_new (α := α)) frame.earth (0.0 : α) (0.0 : α) frame.k0 (0.0 : α) (0.0 : α))
  let tmerc := t'2
  return Gen.projections.interrupted.ExactTmerc.toStep (α := α) ({ tmerc := tmerc, a := Gen.ellipsoid.Ellipsoid.a' (α := α) frame.earth, es := Gen.ellipsoid.Ellipsoid.es' (α := α) frame.earth } : (Gen.projections.interrupted.ExactTmerc α))

@[nospecialize] def Gen.projections.ob_tran.build.once {α : Type} [Num α] (rec' : Unit → Gen.crs.ignf_definition.Cycle α) (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) := do
  if name ≠ "ob_tran" then
    return none
  let some target := Gen.engine.Params.text (α := α) params "o_proj"
    | if (Gen.engine.Params.flag (α := α) params "o_proj") = true then
        throw ((Gen.engine.CreateError.missing (α := α)) "Failed to find projection to be rotated")
      throw ((Gen.engine.CreateError.missing (α := α)) "Missing parameter: o_proj")
  if (target.isEmpty = true) ∨ (target = "ob_tran") then
    throw ((Gen.engine.CreateError.missing (α := α)) "Failed to find projection to be rotated")
  let t'1 ← (Gen.projections.ob_tran.pole (α := α)) params
  let (lamp, pole) := t'1
  let transverse := decide ((Num.abs pole) ≤ (Gen.projections.ob_tran.TOL (α := α) : α))
  let mut t'2 : (Gen.projections.ob_tran.Target α) := default
  if (match target with | "latlon" | "latlong" | "longlat" | "lonlat" => true | _ => false) = true then
    t'2 := Gen.projections.ob_tran.Target.Angles
  else
    if target = "geocent" then
      t'2 := Gen.projections.ob_tran.Target.Geocent
    else
      let t'3 ← ((rec' ()).part0.engine_Operation_create_keeping_unknown) ((Gen.projections.ob_tran.child_definition (α := α)) target params)
      let child := t'3
      t'2 := Gen.projections.ob_tran.Target.Projection child
  let target'4 := t'2
  return some (Gen.projections.ob_tran.ObTran.toStep (α := α) ({ frame := frame, lamp := lamp, sin_pole := Num.sin pole, cos_pole := Num.cos pole, transverse := transverse, target := target'4 } : (Gen.projections.ob_tran.ObTran α)))

@[nospecialize] def Gen.crs.ignf_definition.deep {α : Type} [Num α] (n : Nat) : Unit → Gen.crs.ignf_definition.Cycle α :=
  match n with
  | 0 => fun _ => {
      part0.crs_ignf_definition := fun code => default
      part0.crs_init_definition := fun spec => default
      part0.engine_Operation_create := fun definition => default
      part0.engine_Operation_create_keeping_unknown := fun definition => default
      part0.engine_Operation_create_with := fun definition datum over unknown => default
      part0.engine_build_pipeline := fun definition over unknown => default
      part0.engine_build_step := fun name params frame => default
      part0.engine_expand_init := fun params => default
      part0.engine_finish_step := fun name params frame unknown => default
      part0.engine_prepare_params := fun params => default
      part0.engine_legacy_datum_cart := fun params frame => default
      part0.engine_legacy_open' := fun definition => default
      part0.engine_legacy_wrap := fun name inner params frame => default
      part0.engine_nkg_bake := fun link => default
      part0.engine_nkg_build := fun name params u_frame => default
      part0.engine_nkg_chain_from := fun links => default
      part0.engine_nkg_from_code := fun code => default
      part0.engine_nkg_from_definition := fun definition => default
      part0.iso19111_bound_candidate_operations := fun db source target authority area => default
      part0.iso19111_bound_compound_bound := fun compound db => default
      part0.iso19111_bound_geodetic_extent := fun crs db => default
      part0.iso19111_bound_horizontal_bound := fun crs db authority => default
      part0.iso19111_bound_resolved_domains := fun crs db => default
      part0.iso19111_bound_vertical_bound := fun vertical db authority => default
      part0.iso19111_bound_ops_bound_candidates := fun factory source target context => default
      part0.iso19111_bound_ops_bound_of_spherical_planetocentric := fun factory source bound target context => default
      part0.iso19111_bound_ops_bound_to_bound := fun factory source source_bound target target_bound context => default
      part0.iso19111_bound_ops_bound_to_compound := fun factory source bound_src target compound_dst context => default
      part0.iso19111_bound_ops_bound_to_geod := fun factory source geodetic target context => default
      part0.iso19111_bound_ops_bound_to_geog := fun factory source bound target context => default
      part0.iso19111_bound_ops_bound_to_vertical := fun factory bound target context => default
      part0.iso19111_bound_ops_concatenate := fun operations context => default
      part0.iso19111_bound_ops_intermediate_operation := fun factory base_geog transformation context => default
      part0.iso19111_bound_ops_skip_horizontal_transformation := fun firsts hub hub_geog geog_dst context => default
      part0.iso19111_compound_bound_cancels := fun horizontal target interpolation => default
      part0.iso19111_compound_bound_compound_to_geog3d := fun factory source target context => default
      part0.iso19111_compound_bound_horizontal_and_vertical_to_other_datum := fun factory source target context => default
      part0.iso19111_compound_chain := fun steps extent => default
      part0.iso19111_compound_combine := fun source target horizontal vertical context => default
      part0.iso19111_compound_compound_horizontal_vertical := fun factory source target horizontal vertical geog_src geog_dst context => default
      part0.iso19111_compound_compound_point_motion := fun factory source target epochs context => default
      part0.iso19111_compound_compound_to_compound := fun factory source target epochs context => default
      part0.iso19111_compound_compound_to_geog3d := fun factory source target epochs context => default
      part0.iso19111_compound_compute_metadata := fun operations context => default
      part0.iso19111_compound_compute_metadata_unchecked := fun operations => default
      part0.iso19111_compound_concatenate_vertical_steps := fun steps vertical geog => default
      part0.iso19111_compound_derived_horizontal_to_geog := fun factory source target base vertical epochs context => default
      part0.iso19111_compound_geog_to_compound := fun factory source target epochs context => default
      part0.iso19111_compound_geog_to_vertical_alternative := fun factory geog vertical context extents => default
      part0.iso19111_compound_geog_to_vertical_intermediate := fun factory geog vertical context => default
      part0.iso19111_compound_geoid_vertical := fun source target context => default
      part0.iso19111_compound_geoid_vertical_non_metre := fun vertical geog context => default
      part0.iso19111_compound_geoid_vertical_non_metre_geographic := fun vertical geog context => default
      part0.iso19111_compound_get_accuracy := fun operation => default
      part0.iso19111_compound_get_accuracy_of_steps := fun operations => default
      part0.iso19111_compound_horiz_vertical_horiz_checked := fun source target first vertical last interpolation context => default
      part0.iso19111_compound_horizontal_null_vertical := fun source target horizontal vertical interpolation => default
      part0.iso19111_compound_horizontal_only := fun factory source target horizontal context => default
      part0.iso19111_compound_interpolation_geographic := fun operation db => default
      part0.iso19111_compound_interpolation_geographic_2d := fun operation => default
      part0.iso19111_compound_interpolation_legs := fun factory horizontal target interpolation geog_dst context => default
      part0.iso19111_compound_is_noop := fun operation => default
      part0.iso19111_compound_model_operations := fun vertical_metre geog model context => default
      part0.iso19111_compound_nad83_csrs_v7_epoch_hack := fun factory source target horizontal vertical geog_dst epochs context => default
      part0.iso19111_compound_proj_based_horiz_vertical := fun source target horizontal vertical geog_dst => default
      part0.iso19111_compound_proj_based_horiz_vertical_horiz := fun source target first vertical last interpolation => default
      part0.iso19111_compound_proj_based_operation := fun name source target steps accuracy proj_based => default
      part0.iso19111_compound_proj_geoid_operation := fun vertical geog model grid context => default
      part0.iso19111_compound_promote_with_axis := fun geographic height => default
      part0.iso19111_compound_through_crs := fun factory source target interm context res => default
      part0.iso19111_compound_two_steps := fun ops1 ops2 context res best => default
      part0.iso19111_compound_vertical_geog_fallback := fun factory source target context => default
      part0.iso19111_compound_vertical_pivot := fun factory source target context => default
      part0.iso19111_compound_vertical_to_geog_candidates := fun factory vertical vertical_crs geographic horizontal context => default
      part0.iso19111_coordinate_metadata_CoordinateMetadata_checked := fun crs epoch db => default
      part0.iso19111_coordinate_metadata_CoordinateMetadata_create := fun crs epoch db => default
      part0.iso19111_coordinate_metadata_CoordinateMetadata_create_without_database := fun crs epoch => default
      part0.iso19111_coordinate_metadata_has_point_motion := fun crs db => default
      part0.iso19111_crs_ops_demote_bound := fun crs db => default
      part0.iso19111_crs_ops_demote_derived_geographic := fun crs db => default
      part0.iso19111_crs_ops_demote_operation := fun operation db => default
      part0.iso19111_crs_ops_promote_bound := fun crs db => default
      part0.iso19111_crs_ops_promote_derived_geographic := fun crs db => default
      part0.iso19111_crs_ops_promote_operation := fun operation db => default
      part0.iso19111_derived_derived_candidates := fun factory source target epochs context => default
      part0.iso19111_derived_derived_to := fun factory conversion base target epochs context => default
      part0.iso19111_engineering_engineering_operations := fun factory source target epochs context extents => default
      part0.iso19111_engineering_through_registered_crs := fun factory engineering target epochs context extents => default
      part0.iso19111_factory_AuthorityFactory_collect_geodetic_crs := fun self sql params => default
      part0.iso19111_factory_AuthorityFactory_concatenated := fun self code grids => default
      part0.iso19111_factory_AuthorityFactory_create_compound_crs := fun self code => default
      part0.iso19111_factory_AuthorityFactory_create_conversion := fun self code => default
      part0.iso19111_factory_AuthorityFactory_create_coordinate_metadata := fun self code => default
      part0.iso19111_factory_AuthorityFactory_create_coordinate_operation := fun self code grids => default
      part0.iso19111_factory_AuthorityFactory_create_coordinate_operation_typed := fun self code concatenated grids type_hint => default
      part0.iso19111_factory_AuthorityFactory_create_coordinate_reference_system := fun self code => default
      part0.iso19111_factory_AuthorityFactory_create_derived_projected_crs := fun self code => default
      part0.iso19111_factory_AuthorityFactory_create_derived_projected_crs_from_columns := fun self code => default
      part0.iso19111_factory_AuthorityFactory_create_geodetic_crs := fun self code => default
      part0.iso19111_factory_AuthorityFactory_create_geodetic_crs_from_datum := fun self datum_auth datum_code crs_type => default
      part1.iso19111_factory_AuthorityFactory_create_geographic_2d_crs_from_name := fun self name => default
      part1.iso19111_factory_AuthorityFactory_create_geographic_3d_crs_from_name := fun self name => default
      part1.iso19111_factory_AuthorityFactory_create_geographic_crs := fun self code => default
      part1.iso19111_factory_AuthorityFactory_create_objects_from_name := fun self name types mode limit => default
      part1.iso19111_factory_AuthorityFactory_create_projected_crs := fun self code => default
      part1.iso19111_factory_AuthorityFactory_create_projected_crs_by_name_matched := fun self name mode => default
      part1.iso19111_factory_AuthorityFactory_create_projected_crs_from_columns := fun self code => default
      part1.iso19111_factory_AuthorityFactory_create_shared_crs := fun self code => default
      part1.iso19111_factory_AuthorityFactory_datum_by_name := fun db name => default
      part1.iso19111_factory_AuthorityFactory_derived_projected_crs_from_definition := fun self code => default
      part1.iso19111_factory_AuthorityFactory_expand_geodetic_text := fun self code text name deprecated remarks => default
      part1.iso19111_factory_AuthorityFactory_finish_transformation := fun self code table name description method_auth method_code method_name source_auth source_code target_auth target_code accuracy version deprecated parameters interpolation motion => default
      part1.iso19111_factory_AuthorityFactory_geodetic_crs := fun self code filter => default
      part1.iso19111_factory_AuthorityFactory_geodetic_crs_from_text := fun self code text name deprecated remarks => default
      part1.iso19111_factory_AuthorityFactory_geographic_crs_from_name := fun self name crs_type => default
      part1.iso19111_factory_AuthorityFactory_get_point_motion_operations_for := fun self crs grids => default
      part1.iso19111_factory_AuthorityFactory_grid_transformation := fun self code grids => default
      part1.iso19111_factory_AuthorityFactory_helmert := fun self code => default
      part1.iso19111_factory_AuthorityFactory_other_transformation := fun self code grids => default
      part1.iso19111_factory_AuthorityFactory_proj_method_operation := fun self row => default
      part1.iso19111_factory_AuthorityFactory_projected_crs_from_definition := fun self code => default
      part1.iso19111_factory_AuthorityFactory_projected_from_text := fun self code => default
      part1.iso19111_factory_CoordinateOperationFactory_candidates_at_epochs := fun self source epochs target context => default
      part1.iso19111_factory_CoordinateOperationFactory_create_candidates := fun self source target context => default
      part1.iso19111_factory_CoordinateOperationFactory_create_candidates_at := fun self source target epochs context => default
      part1.iso19111_factory_CoordinateOperationFactory_create_operation := fun self source target => default
      part1.iso19111_factory_CoordinateOperationFactory_create_operations := fun self source target context => default
      part1.iso19111_factory_CoordinateOperationFactory_create_operations_between_epochs := fun self source target epochs context => default
      part1.iso19111_factory_CoordinateOperationFactory_forced_geodetic_operations := fun self source target context => default
      part1.iso19111_factory_CoordinateOperationFactory_geographic_geocentric_pivot := fun self source target rule context => default
      part1.iso19111_factory_CoordinateOperationFactory_point_motion_from_database := fun self source source_epoch target target_epoch context => default
      part1.iso19111_factory_CoordinateOperationFactory_registry_operations := fun self source target context => default
      part1.iso19111_factory_accuracy_allowed := fun operation desired => default
      part1.iso19111_factory_append_vertical_ballpark := fun found source target context => default
      part1.iso19111_factory_ballpark_operations := fun source target rule => default
      part1.iso19111_factory_candidate_geodetic_crs := fun db context_authority datum crs => default
      part1.iso19111_factory_crs_codes_intermediate_operations := fun source target context scope => default
      part1.iso19111_factory_crs_with_same_datum := fun db crs => default
      part1.iso19111_factory_datum_based_intermediate_operations := fun source target context => default
      part1.iso19111_factory_datum_identity := fun crs db => default
      part1.iso19111_factory_datum_pivot_operations := fun source target epochs context => default
      part1.iso19111_factory_direct_registry_operations := fun context source target crs_boxes => default
      part1.iso19111_factory_ends_with_perfect_registry_result := fun operations source target context => default
      part1.iso19111_factory_ensemble_to_other_geodetic := fun source target context => default
      part1.iso19111_factory_filter_and_sort := fun operations context extents => default
      part1.iso19111_factory_filter_only := fun operations source target context => default
      part1.iso19111_factory_filtered_indices := fun operations context extents => default
      part1.iso19111_factory_find_ops_in_registry_direct_to := fun context target extents => default
      part1.iso19111_factory_forced_ballpark_operations := fun source target => default
      part1.iso19111_factory_geoid_model_operations := fun context name => default
      part1.iso19111_factory_grid_name_operations := fun context grid => default
      part1.iso19111_factory_has_perfect_accuracy_result := fun operations context extent1 extent2 => default
      part1.iso19111_factory_intermediate_through_candidates := fun source target context => default
      part1.iso19111_factory_load_named := fun factory row types => default
      part1.iso19111_factory_operations_between := fun db authority source target crs_boxes search grids => default
      part1.iso19111_factory_pivot_chains := fun second first third epoch_changes prepare source target context => default
      part1.iso19111_factory_pivot_epoch_changes := fun factory left right epochs context => default
      part1.iso19111_factory_point_motion_candidates := fun crs context => default
      part1.iso19111_factory_promote_crs_to_3d := fun crs db => default
      part1.iso19111_factory_promote_operation_to_3d := fun operation db => default
      part1.iso19111_factory_promote_pivot_operation_to_3d := fun operation db => default
      part1.iso19111_factory_promoted_registry_vertical := fun source target boxes context => default
      part1.iso19111_factory_registered_operation := fun context authority code => default
      part1.iso19111_factory_registry_identity := fun crs context => default
      part1.iso19111_factory_remove_duplicate_ops := fun operations db => default
      part1.iso19111_factory_remove_uninteresting_ops := fun operations => default
      part1.iso19111_factory_resolve_crs := fun crs context => default
      part1.iso19111_factory_select_candidates := fun found source target context => default
      part1.iso19111_geodetic_ops_geodetic_operations := fun source target rule => default
      part1.iso19111_geodetic_ops_geographic_geocentric_different_datum := fun source target rule => default
      part1.iso19111_geodetic_ops_geographic_to_geographic := fun source target left right rule => default
      part1.iso19111_geodetic_ops_spherical_planetocentric_operations := fun factory source target context => default
      part1.iso19111_json_authority_crs := fun db authority version code => default
      part1.iso19111_json_compound_of_names := fun text db => default
      part1.iso19111_json_concatenated_operation_from_urn := fun text db => default
      part1.iso19111_json_create_from_user_input := fun text db => default
      part1.iso19111_json_create_from_user_input_with_init_rules := fun text db rules => default
      part1.iso19111_json_create_from_user_input_with_optional_database := fun text db rules => default
      part1.iso19111_json_crs_from_authority_code := fun text db => default
      part1.iso19111_json_crs_from_init_text := fun text db rules => default
      part1.iso19111_json_crs_from_init_with_parameters := fun text title crs db => default
      part1.iso19111_json_crs_from_urn := fun text db => default
      part1.iso19111_json_crs_from_urn_combination := fun text db => default
      part1.iso19111_json_crs_from_urn_derived := fun parts db => default
      part1.iso19111_json_crs_from_urn_part := fun db kind authority version code => default
      part1.iso19111_json_crs_of_compound_name := fun name db => default
      part1.iso19111_json_datum_by_name := fun db name => default
      part1.iso19111_json_ensemble_members_by_name := fun db name => default
      part1.iso19111_json_implicit_compound := fun db first_factory first_code second_factory second_code => default
      part1.iso19111_json_import_json_object := fun text db => default
      part1.iso19111_json_import_ogc_crs_url := fun text db => default
      part1.iso19111_json_import_user_object := fun text db => default
      part1.iso19111_json_object_from_name := fun text db => default
      part1.iso19111_json_object_from_urn := fun text db => default
      part1.iso19111_json_read_coordinate_metadata := fun object db => default
      part1.iso19111_json_read_crs_object := fun object db => default
      part1.iso19111_json_read_crs_of_type := fun type_name object db => default
      part1.iso19111_json_read_derived := fun object db => default
      part1.iso19111_json_read_derived_projected := fun object db => default
      part1.iso19111_json_read_projected_crs := fun object db => default
      part2.iso19111_json_read_user_conversion := fun object db => default
      part2.iso19111_json_read_user_object := fun text db rules => default
      part2.iso19111_json_search_object := fun db name mode types => default
      part2.iso19111_json_take_json_interpolation := fun parameters db => default
      part2.iso19111_json_typed_object := fun factory kind code => default
      part2.iso19111_json_wkt_user_object := fun text db => default
      part2.iso19111_json_read_Reader_build_bound_crs := fun self object => default
      part2.iso19111_json_read_Reader_build_compound_crs := fun self object => default
      part2.iso19111_json_read_Reader_build_concatenated := fun self object => default
      part2.iso19111_json_read_Reader_build_crs := fun self value => default
      part2.iso19111_json_read_Reader_build_derived_crs := fun self object => default
      part2.iso19111_json_read_Reader_build_derived_projected_crs := fun self object => default
      part2.iso19111_json_read_Reader_build_ensemble := fun self object => default
      part2.iso19111_json_read_Reader_build_ensemble_member := fun self parent member has_ellipsoid => default
      part2.iso19111_json_read_Reader_build_geodetic_crs := fun self object => default
      part2.iso19111_json_read_Reader_build_geodetic_datum_or_ensemble := fun self object => default
      part2.iso19111_json_read_Reader_build_geographic_crs := fun self object => default
      part2.iso19111_json_read_Reader_build_geoid_model := fun self object => default
      part2.iso19111_json_read_Reader_build_projected_crs := fun self object => default
      part2.iso19111_json_read_Reader_build_transformation := fun self object motion => default
      part2.iso19111_json_read_Reader_build_vertical_crs := fun self object => default
      part2.iso19111_json_read_Reader_create := fun self value => default
      part2.iso19111_json_read_create_object_from_json := fun text db => default
      part2.iso19111_json_read_read_crs_value := fun value db => default
      part2.iso19111_model_CompoundCRS_create_lax_with_database := fun name components db => default
      part2.iso19111_model_ConcatenatedOperation_export_steps := fun self formatter => default
      part2.iso19111_model_ConcatenatedOperation_export_to_proj_string := fun self lines => default
      part2.iso19111_model_CoordinateOperation_export_to_proj_string_with_database := fun self db lines => default
      part2.iso19111_model_CoordinateOperation_export_to_proj_string_with_tmerc := fun self db lines tmerc => default
      part2.iso19111_model_CoordinateOperation_reads_input_time := fun self => default
      part2.iso19111_model_CoordinateOperation_requires_per_coordinate_input_time := fun self => default
      part2.iso19111_model_Crs_bound_to_wgs84 := fun self db => default
      part2.iso19111_model_Crs_create_bound_crs_to_wgs84_if_possible := fun self db => default
      part2.iso19111_model_Crs_demote_to_2d := fun self db => default
      part2.iso19111_model_Crs_promote_to_3d := fun self db => default
      part2.iso19111_model_Crs_promote_to_3d_as := fun self name db axis => default
      part2.iso19111_model_DerivedProjectedCRS_demote_to_2d := fun self db => default
      part2.iso19111_model_DerivedProjectedCRS_promote_to_3d := fun self db => default
      part2.iso19111_model_GeographicCRS_demote_to_2d := fun self db => default
      part2.iso19111_model_GeographicCRS_promote_to_3d_with_axis := fun self db axis => default
      part2.iso19111_model_GeographicCRS_promote_to_3d_with_db := fun self db => default
      part2.iso19111_model_ProjectedCRS_demote_to_2d := fun self db => default
      part2.iso19111_model_ProjectedCRS_promote_to_3d := fun self db => default
      part2.iso19111_model_Transformation_export_steps := fun self formatter => default
      part2.iso19111_model_Transformation_export_to_proj_string := fun self lines => default
      part2.iso19111_model_lax_geographic_pair := fun first second db => default
      part2.iso19111_projstring_create_crs_from_proj_string := fun definition => default
      part2.iso19111_projstring_create_crs_from_proj_string_with_database := fun definition db => default
      part2.iso19111_projstring_crs_from_proj_string := fun definition db => default
      part2.iso19111_projstring_keys_read_by_proj := fun definition tokens => default
      part2.iso19111_projstring_proj_string_refusal := fun definition => default
      part2.iso19111_select_characteristics := fun operation db source target availability names extents => default
      part2.iso19111_select_export' := fun operation source target db => default
      part2.iso19111_select_sort_candidates := fun operations db source target availability names extents => default
      part2.iso19111_transform_export_export_forward := fun operation source target formatter => default
      part2.iso19111_transform_export_export_operation_steps := fun operation formatter => default
      part2.iso19111_transform_export_export_proj_based := fun proj_based formatter => default
      part2.iso19111_transform_export_geographic3d_velocity_grid := fun operation source target formatter => default
      part2.iso19111_transform_export_saves_horizontal_coordinates := fun proj_based => default
      part2.iso19111_wkt_import_WktParser_base_projected_cs := fun self node => default
      part2.iso19111_wkt_import_WktParser_build_bound := fun self node => default
      part2.iso19111_wkt_import_WktParser_build_compound := fun self node => default
      part2.iso19111_wkt_import_WktParser_build_concatenated := fun self node => default
      part2.iso19111_wkt_import_WktParser_build_conversion := fun self node linear angular => default
      part2.iso19111_wkt_import_WktParser_build_coordinate_metadata := fun self node => default
      part2.iso19111_wkt_import_WktParser_build_derived_geodetic := fun self node => default
      part2.iso19111_wkt_import_WktParser_build_derived_projected := fun self node => default
      part2.iso19111_wkt_import_WktParser_build_derived_vertical := fun self node => default
      part2.iso19111_wkt_import_WktParser_build_engineering_object := fun self node => default
      part2.iso19111_wkt_import_WktParser_build_from_wkt := fun self wkt => default
      part2.iso19111_wkt_import_WktParser_build_geodetic_crs := fun self node => default
      part2.iso19111_wkt_import_WktParser_build_object := fun self node => default
      part2.iso19111_wkt_import_WktParser_build_parametric_object := fun self node => default
      part2.iso19111_wkt_import_WktParser_build_projected := fun self node => default
      part2.iso19111_wkt_import_WktParser_build_temporal_object := fun self node => default
      part2.iso19111_wkt_import_WktParser_build_transformation := fun self node => default
      part2.iso19111_wkt_import_WktParser_build_wkt1_projection := fun self node projection linear angular surface => default
      part2.iso19111_wkt_import_WktParser_conversion_from_proj4_extension := fun node => default
      part2.iso19111_wkt_import_WktParser_create_from_wkt := fun self wkt => default
      part2.iso19111_wkt_import_WktParser_deriving_conversion := fun self node => default
      part2.iso19111_wkt_import_WktParser_finish_vertical := fun self vertical => default
      part2.iso19111_wkt_import_WktParser_geocentric_cs_of_base_id := fun self node => default
      part2.iso19111_wkt_import_WktParser_projected_bound := fun self node props bound => default
      part2.iso19111_wkt_import_WktParser_reconcile_geographic_id := fun self crs node => default
      part2.iso19111_wkt_import_WktParser_take_interpolation_crs := fun self parameters => default
      part2.iso19111_wkt_import_WktParser_vertical_grid_hub := fun self => default
      part2.iso19111_wkt_import_WktParser_wrapped_crs := fun self node keyword => default
      part2.iso19111_wkt_import_derived_geographic_from_extension := fun proj4 => default
      part2.iso19111_wkt_import_lax_compd_cs := fun name components db => default
      part2.projections_build := fun name params frame => default
      part2.projections_interrupted_base_step := fun name frame => default
      part2.projections_interrupted_build := fun name params frame => default
      part2.projections_interrupted_tmerc_step := fun frame => default
      part2.projections_ob_tran_build := fun name params frame => default
    }
  | n + 1 => fun _ => {
      part0.crs_ignf_definition := fun code => Gen.crs.ignf_definition.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) code
      part0.crs_init_definition := fun spec => Gen.crs.init_definition.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) spec
      part0.engine_Operation_create := fun definition => Gen.engine.Operation.create.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) definition
      part0.engine_Operation_create_keeping_unknown := fun definition => Gen.engine.Operation.create_keeping_unknown.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) definition
      part0.engine_Operation_create_with := fun definition datum over unknown => Gen.engine.Operation.create_with.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) definition datum over unknown
      part0.engine_build_pipeline := fun definition over unknown => Gen.engine.build_pipeline.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) definition over unknown
      part0.engine_build_step := fun name params frame => Gen.engine.build_step.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) name params frame
      part0.engine_expand_init := fun params => Gen.engine.expand_init.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) params
      part0.engine_finish_step := fun name params frame unknown => Gen.engine.finish_step.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) name params frame unknown
      part0.engine_prepare_params := fun params => Gen.engine.prepare_params.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) params
      part0.engine_legacy_datum_cart := fun params frame => Gen.engine.legacy.datum_cart.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) params frame
      part0.engine_legacy_open' := fun definition => Gen.engine.legacy.open'.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) definition
      part0.engine_legacy_wrap := fun name inner params frame => Gen.engine.legacy.wrap.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) name inner params frame
      part0.engine_nkg_bake := fun link => Gen.engine.nkg.bake.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) link
      part0.engine_nkg_build := fun name params u_frame => Gen.engine.nkg.build.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) name params u_frame
      part0.engine_nkg_chain_from := fun links => Gen.engine.nkg.chain_from.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) links
      part0.engine_nkg_from_code := fun code => Gen.engine.nkg.from_code.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) code
      part0.engine_nkg_from_definition := fun definition => Gen.engine.nkg.from_definition.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) definition
      part0.iso19111_bound_candidate_operations := fun db source target authority area => Gen.iso19111.bound.candidate_operations.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) db source target authority area
      part0.iso19111_bound_compound_bound := fun compound db => Gen.iso19111.bound.compound_bound.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) compound db
      part0.iso19111_bound_geodetic_extent := fun crs db => Gen.iso19111.bound.geodetic_extent.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) crs db
      part0.iso19111_bound_horizontal_bound := fun crs db authority => Gen.iso19111.bound.horizontal_bound.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) crs db authority
      part0.iso19111_bound_resolved_domains := fun crs db => Gen.iso19111.bound.resolved_domains.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) crs db
      part0.iso19111_bound_vertical_bound := fun vertical db authority => Gen.iso19111.bound.vertical_bound.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) vertical db authority
      part0.iso19111_bound_ops_bound_candidates := fun factory source target context => Gen.iso19111.bound_ops.bound_candidates.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) factory source target context
      part0.iso19111_bound_ops_bound_of_spherical_planetocentric := fun factory source bound target context => Gen.iso19111.bound_ops.bound_of_spherical_planetocentric.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) factory source bound target context
      part0.iso19111_bound_ops_bound_to_bound := fun factory source source_bound target target_bound context => Gen.iso19111.bound_ops.bound_to_bound.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) factory source source_bound target target_bound context
      part0.iso19111_bound_ops_bound_to_compound := fun factory source bound_src target compound_dst context => Gen.iso19111.bound_ops.bound_to_compound.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) factory source bound_src target compound_dst context
      part0.iso19111_bound_ops_bound_to_geod := fun factory source geodetic target context => Gen.iso19111.bound_ops.bound_to_geod.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) factory source geodetic target context
      part0.iso19111_bound_ops_bound_to_geog := fun factory source bound target context => Gen.iso19111.bound_ops.bound_to_geog.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) factory source bound target context
      part0.iso19111_bound_ops_bound_to_vertical := fun factory bound target context => Gen.iso19111.bound_ops.bound_to_vertical.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) factory bound target context
      part0.iso19111_bound_ops_concatenate := fun operations context => Gen.iso19111.bound_ops.concatenate.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) operations context
      part0.iso19111_bound_ops_intermediate_operation := fun factory base_geog transformation context => Gen.iso19111.bound_ops.intermediate_operation.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) factory base_geog transformation context
      part0.iso19111_bound_ops_skip_horizontal_transformation := fun firsts hub hub_geog geog_dst context => Gen.iso19111.bound_ops.skip_horizontal_transformation.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) firsts hub hub_geog geog_dst context
      part0.iso19111_compound_bound_cancels := fun horizontal target interpolation => Gen.iso19111.compound.bound_cancels.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) horizontal target interpolation
      part0.iso19111_compound_bound_compound_to_geog3d := fun factory source target context => Gen.iso19111.compound.bound_compound_to_geog3d.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) factory source target context
      part0.iso19111_compound_bound_horizontal_and_vertical_to_other_datum := fun factory source target context => Gen.iso19111.compound.bound_horizontal_and_vertical_to_other_datum.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) factory source target context
      part0.iso19111_compound_chain := fun steps extent => Gen.iso19111.compound.chain.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) steps extent
      part0.iso19111_compound_combine := fun source target horizontal vertical context => Gen.iso19111.compound.combine.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) source target horizontal vertical context
      part0.iso19111_compound_compound_horizontal_vertical := fun factory source target horizontal vertical geog_src geog_dst context => Gen.iso19111.compound.compound_horizontal_vertical.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) factory source target horizontal vertical geog_src geog_dst context
      part0.iso19111_compound_compound_point_motion := fun factory source target epochs context => Gen.iso19111.compound.compound_point_motion.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) factory source target epochs context
      part0.iso19111_compound_compound_to_compound := fun factory source target epochs context => Gen.iso19111.compound.compound_to_compound.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) factory source target epochs context
      part0.iso19111_compound_compound_to_geog3d := fun factory source target epochs context => Gen.iso19111.compound.compound_to_geog3d.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) factory source target epochs context
      part0.iso19111_compound_compute_metadata := fun operations context => Gen.iso19111.compound.compute_metadata.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) operations context
      part0.iso19111_compound_compute_metadata_unchecked := fun operations => Gen.iso19111.compound.compute_metadata_unchecked.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) operations
      part0.iso19111_compound_concatenate_vertical_steps := fun steps vertical geog => Gen.iso19111.compound.concatenate_vertical_steps.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) steps vertical geog
      part0.iso19111_compound_derived_horizontal_to_geog := fun factory source target base vertical epochs context => Gen.iso19111.compound.derived_horizontal_to_geog.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) factory source target base vertical epochs context
      part0.iso19111_compound_geog_to_compound := fun factory source target epochs context => Gen.iso19111.compound.geog_to_compound.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) factory source target epochs context
      part0.iso19111_compound_geog_to_vertical_alternative := fun factory geog vertical context extents => Gen.iso19111.compound.geog_to_vertical_alternative.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) factory geog vertical context extents
      part0.iso19111_compound_geog_to_vertical_intermediate := fun factory geog vertical context => Gen.iso19111.compound.geog_to_vertical_intermediate.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) factory geog vertical context
      part0.iso19111_compound_geoid_vertical := fun source target context => Gen.iso19111.compound.geoid_vertical.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) source target context
      part0.iso19111_compound_geoid_vertical_non_metre := fun vertical geog context => Gen.iso19111.compound.geoid_vertical_non_metre.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) vertical geog context
      part0.iso19111_compound_geoid_vertical_non_metre_geographic := fun vertical geog context => Gen.iso19111.compound.geoid_vertical_non_metre_geographic.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) vertical geog context
      part0.iso19111_compound_get_accuracy := fun operation => Gen.iso19111.compound.get_accuracy.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) operation
      part0.iso19111_compound_get_accuracy_of_steps := fun operations => Gen.iso19111.compound.get_accuracy_of_steps.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) operations
      part0.iso19111_compound_horiz_vertical_horiz_checked := fun source target first vertical last interpolation context => Gen.iso19111.compound.horiz_vertical_horiz_checked.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) source target first vertical last interpolation context
      part0.iso19111_compound_horizontal_null_vertical := fun source target horizontal vertical interpolation => Gen.iso19111.compound.horizontal_null_vertical.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) source target horizontal vertical interpolation
      part0.iso19111_compound_horizontal_only := fun factory source target horizontal context => Gen.iso19111.compound.horizontal_only.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) factory source target horizontal context
      part0.iso19111_compound_interpolation_geographic := fun operation db => Gen.iso19111.compound.interpolation_geographic.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) operation db
      part0.iso19111_compound_interpolation_geographic_2d := fun operation => Gen.iso19111.compound.interpolation_geographic_2d.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) operation
      part0.iso19111_compound_interpolation_legs := fun factory horizontal target interpolation geog_dst context => Gen.iso19111.compound.interpolation_legs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) factory horizontal target interpolation geog_dst context
      part0.iso19111_compound_is_noop := fun operation => Gen.iso19111.compound.is_noop.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) operation
      part0.iso19111_compound_model_operations := fun vertical_metre geog model context => Gen.iso19111.compound.model_operations.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) vertical_metre geog model context
      part0.iso19111_compound_nad83_csrs_v7_epoch_hack := fun factory source target horizontal vertical geog_dst epochs context => Gen.iso19111.compound.nad83_csrs_v7_epoch_hack.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) factory source target horizontal vertical geog_dst epochs context
      part0.iso19111_compound_proj_based_horiz_vertical := fun source target horizontal vertical geog_dst => Gen.iso19111.compound.proj_based_horiz_vertical.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) source target horizontal vertical geog_dst
      part0.iso19111_compound_proj_based_horiz_vertical_horiz := fun source target first vertical last interpolation => Gen.iso19111.compound.proj_based_horiz_vertical_horiz.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) source target first vertical last interpolation
      part0.iso19111_compound_proj_based_operation := fun name source target steps accuracy proj_based => Gen.iso19111.compound.proj_based_operation.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) name source target steps accuracy proj_based
      part0.iso19111_compound_proj_geoid_operation := fun vertical geog model grid context => Gen.iso19111.compound.proj_geoid_operation.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) vertical geog model grid context
      part0.iso19111_compound_promote_with_axis := fun geographic height => Gen.iso19111.compound.promote_with_axis.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) geographic height
      part0.iso19111_compound_through_crs := fun factory source target interm context res => Gen.iso19111.compound.through_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) factory source target interm context res
      part0.iso19111_compound_two_steps := fun ops1 ops2 context res best => Gen.iso19111.compound.two_steps.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) ops1 ops2 context res best
      part0.iso19111_compound_vertical_geog_fallback := fun factory source target context => Gen.iso19111.compound.vertical_geog_fallback.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) factory source target context
      part0.iso19111_compound_vertical_pivot := fun factory source target context => Gen.iso19111.compound.vertical_pivot.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) factory source target context
      part0.iso19111_compound_vertical_to_geog_candidates := fun factory vertical vertical_crs geographic horizontal context => Gen.iso19111.compound.vertical_to_geog_candidates.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) factory vertical vertical_crs geographic horizontal context
      part0.iso19111_coordinate_metadata_CoordinateMetadata_checked := fun crs epoch db => Gen.iso19111.coordinate_metadata.CoordinateMetadata.checked.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) crs epoch db
      part0.iso19111_coordinate_metadata_CoordinateMetadata_create := fun crs epoch db => Gen.iso19111.coordinate_metadata.CoordinateMetadata.create.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) crs epoch db
      part0.iso19111_coordinate_metadata_CoordinateMetadata_create_without_database := fun crs epoch => Gen.iso19111.coordinate_metadata.CoordinateMetadata.create_without_database.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) crs epoch
      part0.iso19111_coordinate_metadata_has_point_motion := fun crs db => Gen.iso19111.coordinate_metadata.has_point_motion.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) crs db
      part0.iso19111_crs_ops_demote_bound := fun crs db => Gen.iso19111.crs_ops.demote_bound.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) crs db
      part0.iso19111_crs_ops_demote_derived_geographic := fun crs db => Gen.iso19111.crs_ops.demote_derived_geographic.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) crs db
      part0.iso19111_crs_ops_demote_operation := fun operation db => Gen.iso19111.crs_ops.demote_operation.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) operation db
      part0.iso19111_crs_ops_promote_bound := fun crs db => Gen.iso19111.crs_ops.promote_bound.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) crs db
      part0.iso19111_crs_ops_promote_derived_geographic := fun crs db => Gen.iso19111.crs_ops.promote_derived_geographic.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) crs db
      part0.iso19111_crs_ops_promote_operation := fun operation db => Gen.iso19111.crs_ops.promote_operation.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) operation db
      part0.iso19111_derived_derived_candidates := fun factory source target epochs context => Gen.iso19111.derived.derived_candidates.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) factory source target epochs context
      part0.iso19111_derived_derived_to := fun factory conversion base target epochs context => Gen.iso19111.derived.derived_to.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) factory conversion base target epochs context
      part0.iso19111_engineering_engineering_operations := fun factory source target epochs context extents => Gen.iso19111.engineering.engineering_operations.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) factory source target epochs context extents
      part0.iso19111_engineering_through_registered_crs := fun factory engineering target epochs context extents => Gen.iso19111.engineering.through_registered_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) factory engineering target epochs context extents
      part0.iso19111_factory_AuthorityFactory_collect_geodetic_crs := fun self sql params => Gen.iso19111.factory.AuthorityFactory.collect_geodetic_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self sql params
      part0.iso19111_factory_AuthorityFactory_concatenated := fun self code grids => Gen.iso19111.factory.AuthorityFactory.concatenated.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self code grids
      part0.iso19111_factory_AuthorityFactory_create_compound_crs := fun self code => Gen.iso19111.factory.AuthorityFactory.create_compound_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self code
      part0.iso19111_factory_AuthorityFactory_create_conversion := fun self code => Gen.iso19111.factory.AuthorityFactory.create_conversion.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self code
      part0.iso19111_factory_AuthorityFactory_create_coordinate_metadata := fun self code => Gen.iso19111.factory.AuthorityFactory.create_coordinate_metadata.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self code
      part0.iso19111_factory_AuthorityFactory_create_coordinate_operation := fun self code grids => Gen.iso19111.factory.AuthorityFactory.create_coordinate_operation.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self code grids
      part0.iso19111_factory_AuthorityFactory_create_coordinate_operation_typed := fun self code concatenated grids type_hint => Gen.iso19111.factory.AuthorityFactory.create_coordinate_operation_typed.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self code concatenated grids type_hint
      part0.iso19111_factory_AuthorityFactory_create_coordinate_reference_system := fun self code => Gen.iso19111.factory.AuthorityFactory.create_coordinate_reference_system.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self code
      part0.iso19111_factory_AuthorityFactory_create_derived_projected_crs := fun self code => Gen.iso19111.factory.AuthorityFactory.create_derived_projected_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self code
      part0.iso19111_factory_AuthorityFactory_create_derived_projected_crs_from_columns := fun self code => Gen.iso19111.factory.AuthorityFactory.create_derived_projected_crs_from_columns.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self code
      part0.iso19111_factory_AuthorityFactory_create_geodetic_crs := fun self code => Gen.iso19111.factory.AuthorityFactory.create_geodetic_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self code
      part0.iso19111_factory_AuthorityFactory_create_geodetic_crs_from_datum := fun self datum_auth datum_code crs_type => Gen.iso19111.factory.AuthorityFactory.create_geodetic_crs_from_datum.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self datum_auth datum_code crs_type
      part1.iso19111_factory_AuthorityFactory_create_geographic_2d_crs_from_name := fun self name => Gen.iso19111.factory.AuthorityFactory.create_geographic_2d_crs_from_name.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self name
      part1.iso19111_factory_AuthorityFactory_create_geographic_3d_crs_from_name := fun self name => Gen.iso19111.factory.AuthorityFactory.create_geographic_3d_crs_from_name.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self name
      part1.iso19111_factory_AuthorityFactory_create_geographic_crs := fun self code => Gen.iso19111.factory.AuthorityFactory.create_geographic_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self code
      part1.iso19111_factory_AuthorityFactory_create_objects_from_name := fun self name types mode limit => Gen.iso19111.factory.AuthorityFactory.create_objects_from_name.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self name types mode limit
      part1.iso19111_factory_AuthorityFactory_create_projected_crs := fun self code => Gen.iso19111.factory.AuthorityFactory.create_projected_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self code
      part1.iso19111_factory_AuthorityFactory_create_projected_crs_by_name_matched := fun self name mode => Gen.iso19111.factory.AuthorityFactory.create_projected_crs_by_name_matched.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self name mode
      part1.iso19111_factory_AuthorityFactory_create_projected_crs_from_columns := fun self code => Gen.iso19111.factory.AuthorityFactory.create_projected_crs_from_columns.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self code
      part1.iso19111_factory_AuthorityFactory_create_shared_crs := fun self code => Gen.iso19111.factory.AuthorityFactory.create_shared_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self code
      part1.iso19111_factory_AuthorityFactory_datum_by_name := fun db name => Gen.iso19111.factory.AuthorityFactory.datum_by_name.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) db name
      part1.iso19111_factory_AuthorityFactory_derived_projected_crs_from_definition := fun self code => Gen.iso19111.factory.AuthorityFactory.derived_projected_crs_from_definition.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self code
      part1.iso19111_factory_AuthorityFactory_expand_geodetic_text := fun self code text name deprecated remarks => Gen.iso19111.factory.AuthorityFactory.expand_geodetic_text.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self code text name deprecated remarks
      part1.iso19111_factory_AuthorityFactory_finish_transformation := fun self code table name description method_auth method_code method_name source_auth source_code target_auth target_code accuracy version deprecated parameters interpolation motion => Gen.iso19111.factory.AuthorityFactory.finish_transformation.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self code table name description method_auth method_code method_name source_auth source_code target_auth target_code accuracy version deprecated parameters interpolation motion
      part1.iso19111_factory_AuthorityFactory_geodetic_crs := fun self code filter => Gen.iso19111.factory.AuthorityFactory.geodetic_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self code filter
      part1.iso19111_factory_AuthorityFactory_geodetic_crs_from_text := fun self code text name deprecated remarks => Gen.iso19111.factory.AuthorityFactory.geodetic_crs_from_text.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self code text name deprecated remarks
      part1.iso19111_factory_AuthorityFactory_geographic_crs_from_name := fun self name crs_type => Gen.iso19111.factory.AuthorityFactory.geographic_crs_from_name.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self name crs_type
      part1.iso19111_factory_AuthorityFactory_get_point_motion_operations_for := fun self crs grids => Gen.iso19111.factory.AuthorityFactory.get_point_motion_operations_for.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self crs grids
      part1.iso19111_factory_AuthorityFactory_grid_transformation := fun self code grids => Gen.iso19111.factory.AuthorityFactory.grid_transformation.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self code grids
      part1.iso19111_factory_AuthorityFactory_helmert := fun self code => Gen.iso19111.factory.AuthorityFactory.helmert.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self code
      part1.iso19111_factory_AuthorityFactory_other_transformation := fun self code grids => Gen.iso19111.factory.AuthorityFactory.other_transformation.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self code grids
      part1.iso19111_factory_AuthorityFactory_proj_method_operation := fun self row => Gen.iso19111.factory.AuthorityFactory.proj_method_operation.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self row
      part1.iso19111_factory_AuthorityFactory_projected_crs_from_definition := fun self code => Gen.iso19111.factory.AuthorityFactory.projected_crs_from_definition.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self code
      part1.iso19111_factory_AuthorityFactory_projected_from_text := fun self code => Gen.iso19111.factory.AuthorityFactory.projected_from_text.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self code
      part1.iso19111_factory_CoordinateOperationFactory_candidates_at_epochs := fun self source epochs target context => Gen.iso19111.factory.CoordinateOperationFactory.candidates_at_epochs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self source epochs target context
      part1.iso19111_factory_CoordinateOperationFactory_create_candidates := fun self source target context => Gen.iso19111.factory.CoordinateOperationFactory.create_candidates.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self source target context
      part1.iso19111_factory_CoordinateOperationFactory_create_candidates_at := fun self source target epochs context => Gen.iso19111.factory.CoordinateOperationFactory.create_candidates_at.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self source target epochs context
      part1.iso19111_factory_CoordinateOperationFactory_create_operation := fun self source target => Gen.iso19111.factory.CoordinateOperationFactory.create_operation.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self source target
      part1.iso19111_factory_CoordinateOperationFactory_create_operations := fun self source target context => Gen.iso19111.factory.CoordinateOperationFactory.create_operations.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self source target context
      part1.iso19111_factory_CoordinateOperationFactory_create_operations_between_epochs := fun self source target epochs context => Gen.iso19111.factory.CoordinateOperationFactory.create_operations_between_epochs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self source target epochs context
      part1.iso19111_factory_CoordinateOperationFactory_forced_geodetic_operations := fun self source target context => Gen.iso19111.factory.CoordinateOperationFactory.forced_geodetic_operations.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self source target context
      part1.iso19111_factory_CoordinateOperationFactory_geographic_geocentric_pivot := fun self source target rule context => Gen.iso19111.factory.CoordinateOperationFactory.geographic_geocentric_pivot.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self source target rule context
      part1.iso19111_factory_CoordinateOperationFactory_point_motion_from_database := fun self source source_epoch target target_epoch context => Gen.iso19111.factory.CoordinateOperationFactory.point_motion_from_database.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self source source_epoch target target_epoch context
      part1.iso19111_factory_CoordinateOperationFactory_registry_operations := fun self source target context => Gen.iso19111.factory.CoordinateOperationFactory.registry_operations.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self source target context
      part1.iso19111_factory_accuracy_allowed := fun operation desired => Gen.iso19111.factory.accuracy_allowed.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) operation desired
      part1.iso19111_factory_append_vertical_ballpark := fun found source target context => Gen.iso19111.factory.append_vertical_ballpark.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) found source target context
      part1.iso19111_factory_ballpark_operations := fun source target rule => Gen.iso19111.factory.ballpark_operations.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) source target rule
      part1.iso19111_factory_candidate_geodetic_crs := fun db context_authority datum crs => Gen.iso19111.factory.candidate_geodetic_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) db context_authority datum crs
      part1.iso19111_factory_crs_codes_intermediate_operations := fun source target context scope => Gen.iso19111.factory.crs_codes_intermediate_operations.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) source target context scope
      part1.iso19111_factory_crs_with_same_datum := fun db crs => Gen.iso19111.factory.crs_with_same_datum.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) db crs
      part1.iso19111_factory_datum_based_intermediate_operations := fun source target context => Gen.iso19111.factory.datum_based_intermediate_operations.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) source target context
      part1.iso19111_factory_datum_identity := fun crs db => Gen.iso19111.factory.datum_identity.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) crs db
      part1.iso19111_factory_datum_pivot_operations := fun source target epochs context => Gen.iso19111.factory.datum_pivot_operations.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) source target epochs context
      part1.iso19111_factory_direct_registry_operations := fun context source target crs_boxes => Gen.iso19111.factory.direct_registry_operations.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) context source target crs_boxes
      part1.iso19111_factory_ends_with_perfect_registry_result := fun operations source target context => Gen.iso19111.factory.ends_with_perfect_registry_result.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) operations source target context
      part1.iso19111_factory_ensemble_to_other_geodetic := fun source target context => Gen.iso19111.factory.ensemble_to_other_geodetic.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) source target context
      part1.iso19111_factory_filter_and_sort := fun operations context extents => Gen.iso19111.factory.filter_and_sort.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) operations context extents
      part1.iso19111_factory_filter_only := fun operations source target context => Gen.iso19111.factory.filter_only.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) operations source target context
      part1.iso19111_factory_filtered_indices := fun operations context extents => Gen.iso19111.factory.filtered_indices.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) operations context extents
      part1.iso19111_factory_find_ops_in_registry_direct_to := fun context target extents => Gen.iso19111.factory.find_ops_in_registry_direct_to.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) context target extents
      part1.iso19111_factory_forced_ballpark_operations := fun source target => Gen.iso19111.factory.forced_ballpark_operations.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) source target
      part1.iso19111_factory_geoid_model_operations := fun context name => Gen.iso19111.factory.geoid_model_operations.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) context name
      part1.iso19111_factory_grid_name_operations := fun context grid => Gen.iso19111.factory.grid_name_operations.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) context grid
      part1.iso19111_factory_has_perfect_accuracy_result := fun operations context extent1 extent2 => Gen.iso19111.factory.has_perfect_accuracy_result.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) operations context extent1 extent2
      part1.iso19111_factory_intermediate_through_candidates := fun source target context => Gen.iso19111.factory.intermediate_through_candidates.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) source target context
      part1.iso19111_factory_load_named := fun factory row types => Gen.iso19111.factory.load_named.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) factory row types
      part1.iso19111_factory_operations_between := fun db authority source target crs_boxes search grids => Gen.iso19111.factory.operations_between.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) db authority source target crs_boxes search grids
      part1.iso19111_factory_pivot_chains := fun second first third epoch_changes prepare source target context => Gen.iso19111.factory.pivot_chains.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) second first third epoch_changes prepare source target context
      part1.iso19111_factory_pivot_epoch_changes := fun factory left right epochs context => Gen.iso19111.factory.pivot_epoch_changes.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) factory left right epochs context
      part1.iso19111_factory_point_motion_candidates := fun crs context => Gen.iso19111.factory.point_motion_candidates.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) crs context
      part1.iso19111_factory_promote_crs_to_3d := fun crs db => Gen.iso19111.factory.promote_crs_to_3d.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) crs db
      part1.iso19111_factory_promote_operation_to_3d := fun operation db => Gen.iso19111.factory.promote_operation_to_3d.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) operation db
      part1.iso19111_factory_promote_pivot_operation_to_3d := fun operation db => Gen.iso19111.factory.promote_pivot_operation_to_3d.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) operation db
      part1.iso19111_factory_promoted_registry_vertical := fun source target boxes context => Gen.iso19111.factory.promoted_registry_vertical.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) source target boxes context
      part1.iso19111_factory_registered_operation := fun context authority code => Gen.iso19111.factory.registered_operation.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) context authority code
      part1.iso19111_factory_registry_identity := fun crs context => Gen.iso19111.factory.registry_identity.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) crs context
      part1.iso19111_factory_remove_duplicate_ops := fun operations db => Gen.iso19111.factory.remove_duplicate_ops.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) operations db
      part1.iso19111_factory_remove_uninteresting_ops := fun operations => Gen.iso19111.factory.remove_uninteresting_ops.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) operations
      part1.iso19111_factory_resolve_crs := fun crs context => Gen.iso19111.factory.resolve_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) crs context
      part1.iso19111_factory_select_candidates := fun found source target context => Gen.iso19111.factory.select_candidates.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) found source target context
      part1.iso19111_geodetic_ops_geodetic_operations := fun source target rule => Gen.iso19111.geodetic_ops.geodetic_operations.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) source target rule
      part1.iso19111_geodetic_ops_geographic_geocentric_different_datum := fun source target rule => Gen.iso19111.geodetic_ops.geographic_geocentric_different_datum.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) source target rule
      part1.iso19111_geodetic_ops_geographic_to_geographic := fun source target left right rule => Gen.iso19111.geodetic_ops.geographic_to_geographic.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) source target left right rule
      part1.iso19111_geodetic_ops_spherical_planetocentric_operations := fun factory source target context => Gen.iso19111.geodetic_ops.spherical_planetocentric_operations.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) factory source target context
      part1.iso19111_json_authority_crs := fun db authority version code => Gen.iso19111.json.authority_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) db authority version code
      part1.iso19111_json_compound_of_names := fun text db => Gen.iso19111.json.compound_of_names.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) text db
      part1.iso19111_json_concatenated_operation_from_urn := fun text db => Gen.iso19111.json.concatenated_operation_from_urn.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) text db
      part1.iso19111_json_create_from_user_input := fun text db => Gen.iso19111.json.create_from_user_input.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) text db
      part1.iso19111_json_create_from_user_input_with_init_rules := fun text db rules => Gen.iso19111.json.create_from_user_input_with_init_rules.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) text db rules
      part1.iso19111_json_create_from_user_input_with_optional_database := fun text db rules => Gen.iso19111.json.create_from_user_input_with_optional_database.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) text db rules
      part1.iso19111_json_crs_from_authority_code := fun text db => Gen.iso19111.json.crs_from_authority_code.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) text db
      part1.iso19111_json_crs_from_init_text := fun text db rules => Gen.iso19111.json.crs_from_init_text.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) text db rules
      part1.iso19111_json_crs_from_init_with_parameters := fun text title crs db => Gen.iso19111.json.crs_from_init_with_parameters.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) text title crs db
      part1.iso19111_json_crs_from_urn := fun text db => Gen.iso19111.json.crs_from_urn.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) text db
      part1.iso19111_json_crs_from_urn_combination := fun text db => Gen.iso19111.json.crs_from_urn_combination.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) text db
      part1.iso19111_json_crs_from_urn_derived := fun parts db => Gen.iso19111.json.crs_from_urn_derived.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) parts db
      part1.iso19111_json_crs_from_urn_part := fun db kind authority version code => Gen.iso19111.json.crs_from_urn_part.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) db kind authority version code
      part1.iso19111_json_crs_of_compound_name := fun name db => Gen.iso19111.json.crs_of_compound_name.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) name db
      part1.iso19111_json_datum_by_name := fun db name => Gen.iso19111.json.datum_by_name.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) db name
      part1.iso19111_json_ensemble_members_by_name := fun db name => Gen.iso19111.json.ensemble_members_by_name.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) db name
      part1.iso19111_json_implicit_compound := fun db first_factory first_code second_factory second_code => Gen.iso19111.json.implicit_compound.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) db first_factory first_code second_factory second_code
      part1.iso19111_json_import_json_object := fun text db => Gen.iso19111.json.import_json_object.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) text db
      part1.iso19111_json_import_ogc_crs_url := fun text db => Gen.iso19111.json.import_ogc_crs_url.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) text db
      part1.iso19111_json_import_user_object := fun text db => Gen.iso19111.json.import_user_object.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) text db
      part1.iso19111_json_object_from_name := fun text db => Gen.iso19111.json.object_from_name.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) text db
      part1.iso19111_json_object_from_urn := fun text db => Gen.iso19111.json.object_from_urn.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) text db
      part1.iso19111_json_read_coordinate_metadata := fun object db => Gen.iso19111.json.read_coordinate_metadata.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) object db
      part1.iso19111_json_read_crs_object := fun object db => Gen.iso19111.json.read_crs_object.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) object db
      part1.iso19111_json_read_crs_of_type := fun type_name object db => Gen.iso19111.json.read_crs_of_type.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) type_name object db
      part1.iso19111_json_read_derived := fun object db => Gen.iso19111.json.read_derived.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) object db
      part1.iso19111_json_read_derived_projected := fun object db => Gen.iso19111.json.read_derived_projected.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) object db
      part1.iso19111_json_read_projected_crs := fun object db => Gen.iso19111.json.read_projected_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) object db
      part2.iso19111_json_read_user_conversion := fun object db => Gen.iso19111.json.read_user_conversion.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) object db
      part2.iso19111_json_read_user_object := fun text db rules => Gen.iso19111.json.read_user_object.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) text db rules
      part2.iso19111_json_search_object := fun db name mode types => Gen.iso19111.json.search_object.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) db name mode types
      part2.iso19111_json_take_json_interpolation := fun parameters db => Gen.iso19111.json.take_json_interpolation.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) parameters db
      part2.iso19111_json_typed_object := fun factory kind code => Gen.iso19111.json.typed_object.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) factory kind code
      part2.iso19111_json_wkt_user_object := fun text db => Gen.iso19111.json.wkt_user_object.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) text db
      part2.iso19111_json_read_Reader_build_bound_crs := fun self object => Gen.iso19111.json_read.Reader.build_bound_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self object
      part2.iso19111_json_read_Reader_build_compound_crs := fun self object => Gen.iso19111.json_read.Reader.build_compound_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self object
      part2.iso19111_json_read_Reader_build_concatenated := fun self object => Gen.iso19111.json_read.Reader.build_concatenated.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self object
      part2.iso19111_json_read_Reader_build_crs := fun self value => Gen.iso19111.json_read.Reader.build_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self value
      part2.iso19111_json_read_Reader_build_derived_crs := fun self object => Gen.iso19111.json_read.Reader.build_derived_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self object
      part2.iso19111_json_read_Reader_build_derived_projected_crs := fun self object => Gen.iso19111.json_read.Reader.build_derived_projected_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self object
      part2.iso19111_json_read_Reader_build_ensemble := fun self object => Gen.iso19111.json_read.Reader.build_ensemble.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self object
      part2.iso19111_json_read_Reader_build_ensemble_member := fun self parent member has_ellipsoid => Gen.iso19111.json_read.Reader.build_ensemble_member.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self parent member has_ellipsoid
      part2.iso19111_json_read_Reader_build_geodetic_crs := fun self object => Gen.iso19111.json_read.Reader.build_geodetic_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self object
      part2.iso19111_json_read_Reader_build_geodetic_datum_or_ensemble := fun self object => Gen.iso19111.json_read.Reader.build_geodetic_datum_or_ensemble.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self object
      part2.iso19111_json_read_Reader_build_geographic_crs := fun self object => Gen.iso19111.json_read.Reader.build_geographic_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self object
      part2.iso19111_json_read_Reader_build_geoid_model := fun self object => Gen.iso19111.json_read.Reader.build_geoid_model.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self object
      part2.iso19111_json_read_Reader_build_projected_crs := fun self object => Gen.iso19111.json_read.Reader.build_projected_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self object
      part2.iso19111_json_read_Reader_build_transformation := fun self object motion => Gen.iso19111.json_read.Reader.build_transformation.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self object motion
      part2.iso19111_json_read_Reader_build_vertical_crs := fun self object => Gen.iso19111.json_read.Reader.build_vertical_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self object
      part2.iso19111_json_read_Reader_create := fun self value => Gen.iso19111.json_read.Reader.create.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self value
      part2.iso19111_json_read_create_object_from_json := fun text db => Gen.iso19111.json_read.create_object_from_json.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) text db
      part2.iso19111_json_read_read_crs_value := fun value db => Gen.iso19111.json_read.read_crs_value.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) value db
      part2.iso19111_model_CompoundCRS_create_lax_with_database := fun name components db => Gen.iso19111.model.CompoundCRS.create_lax_with_database.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) name components db
      part2.iso19111_model_ConcatenatedOperation_export_steps := fun self formatter => Gen.iso19111.model.ConcatenatedOperation.export_steps.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self formatter
      part2.iso19111_model_ConcatenatedOperation_export_to_proj_string := fun self lines => Gen.iso19111.model.ConcatenatedOperation.export_to_proj_string.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self lines
      part2.iso19111_model_CoordinateOperation_export_to_proj_string_with_database := fun self db lines => Gen.iso19111.model.CoordinateOperation.export_to_proj_string_with_database.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self db lines
      part2.iso19111_model_CoordinateOperation_export_to_proj_string_with_tmerc := fun self db lines tmerc => Gen.iso19111.model.CoordinateOperation.export_to_proj_string_with_tmerc.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self db lines tmerc
      part2.iso19111_model_CoordinateOperation_reads_input_time := fun self => Gen.iso19111.model.CoordinateOperation.reads_input_time.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self
      part2.iso19111_model_CoordinateOperation_requires_per_coordinate_input_time := fun self => Gen.iso19111.model.CoordinateOperation.requires_per_coordinate_input_time.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self
      part2.iso19111_model_Crs_bound_to_wgs84 := fun self db => Gen.iso19111.model.Crs.bound_to_wgs84.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self db
      part2.iso19111_model_Crs_create_bound_crs_to_wgs84_if_possible := fun self db => Gen.iso19111.model.Crs.create_bound_crs_to_wgs84_if_possible.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self db
      part2.iso19111_model_Crs_demote_to_2d := fun self db => Gen.iso19111.model.Crs.demote_to_2d.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self db
      part2.iso19111_model_Crs_promote_to_3d := fun self db => Gen.iso19111.model.Crs.promote_to_3d.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self db
      part2.iso19111_model_Crs_promote_to_3d_as := fun self name db axis => Gen.iso19111.model.Crs.promote_to_3d_as.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self name db axis
      part2.iso19111_model_DerivedProjectedCRS_demote_to_2d := fun self db => Gen.iso19111.model.DerivedProjectedCRS.demote_to_2d.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self db
      part2.iso19111_model_DerivedProjectedCRS_promote_to_3d := fun self db => Gen.iso19111.model.DerivedProjectedCRS.promote_to_3d.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self db
      part2.iso19111_model_GeographicCRS_demote_to_2d := fun self db => Gen.iso19111.model.GeographicCRS.demote_to_2d.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self db
      part2.iso19111_model_GeographicCRS_promote_to_3d_with_axis := fun self db axis => Gen.iso19111.model.GeographicCRS.promote_to_3d_with_axis.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self db axis
      part2.iso19111_model_GeographicCRS_promote_to_3d_with_db := fun self db => Gen.iso19111.model.GeographicCRS.promote_to_3d_with_db.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self db
      part2.iso19111_model_ProjectedCRS_demote_to_2d := fun self db => Gen.iso19111.model.ProjectedCRS.demote_to_2d.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self db
      part2.iso19111_model_ProjectedCRS_promote_to_3d := fun self db => Gen.iso19111.model.ProjectedCRS.promote_to_3d.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self db
      part2.iso19111_model_Transformation_export_steps := fun self formatter => Gen.iso19111.model.Transformation.export_steps.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self formatter
      part2.iso19111_model_Transformation_export_to_proj_string := fun self lines => Gen.iso19111.model.Transformation.export_to_proj_string.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self lines
      part2.iso19111_model_lax_geographic_pair := fun first second db => Gen.iso19111.model.lax_geographic_pair.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) first second db
      part2.iso19111_projstring_create_crs_from_proj_string := fun definition => Gen.iso19111.projstring.create_crs_from_proj_string.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) definition
      part2.iso19111_projstring_create_crs_from_proj_string_with_database := fun definition db => Gen.iso19111.projstring.create_crs_from_proj_string_with_database.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) definition db
      part2.iso19111_projstring_crs_from_proj_string := fun definition db => Gen.iso19111.projstring.crs_from_proj_string.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) definition db
      part2.iso19111_projstring_keys_read_by_proj := fun definition tokens => Gen.iso19111.projstring.keys_read_by_proj.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) definition tokens
      part2.iso19111_projstring_proj_string_refusal := fun definition => Gen.iso19111.projstring.proj_string_refusal.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) definition
      part2.iso19111_select_characteristics := fun operation db source target availability names extents => Gen.iso19111.select.characteristics.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) operation db source target availability names extents
      part2.iso19111_select_export' := fun operation source target db => Gen.iso19111.select.export'.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) operation source target db
      part2.iso19111_select_sort_candidates := fun operations db source target availability names extents => Gen.iso19111.select.sort_candidates.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) operations db source target availability names extents
      part2.iso19111_transform_export_export_forward := fun operation source target formatter => Gen.iso19111.transform_export.export_forward.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) operation source target formatter
      part2.iso19111_transform_export_export_operation_steps := fun operation formatter => Gen.iso19111.transform_export.export_operation_steps.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) operation formatter
      part2.iso19111_transform_export_export_proj_based := fun proj_based formatter => Gen.iso19111.transform_export.export_proj_based.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) proj_based formatter
      part2.iso19111_transform_export_geographic3d_velocity_grid := fun operation source target formatter => Gen.iso19111.transform_export.geographic3d_velocity_grid.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) operation source target formatter
      part2.iso19111_transform_export_saves_horizontal_coordinates := fun proj_based => Gen.iso19111.transform_export.saves_horizontal_coordinates.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) proj_based
      part2.iso19111_wkt_import_WktParser_base_projected_cs := fun self node => Gen.iso19111.wkt_import.WktParser.base_projected_cs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self node
      part2.iso19111_wkt_import_WktParser_build_bound := fun self node => Gen.iso19111.wkt_import.WktParser.build_bound.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self node
      part2.iso19111_wkt_import_WktParser_build_compound := fun self node => Gen.iso19111.wkt_import.WktParser.build_compound.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self node
      part2.iso19111_wkt_import_WktParser_build_concatenated := fun self node => Gen.iso19111.wkt_import.WktParser.build_concatenated.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self node
      part2.iso19111_wkt_import_WktParser_build_conversion := fun self node linear angular => Gen.iso19111.wkt_import.WktParser.build_conversion.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self node linear angular
      part2.iso19111_wkt_import_WktParser_build_coordinate_metadata := fun self node => Gen.iso19111.wkt_import.WktParser.build_coordinate_metadata.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self node
      part2.iso19111_wkt_import_WktParser_build_derived_geodetic := fun self node => Gen.iso19111.wkt_import.WktParser.build_derived_geodetic.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self node
      part2.iso19111_wkt_import_WktParser_build_derived_projected := fun self node => Gen.iso19111.wkt_import.WktParser.build_derived_projected.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self node
      part2.iso19111_wkt_import_WktParser_build_derived_vertical := fun self node => Gen.iso19111.wkt_import.WktParser.build_derived_vertical.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self node
      part2.iso19111_wkt_import_WktParser_build_engineering_object := fun self node => Gen.iso19111.wkt_import.WktParser.build_engineering_object.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self node
      part2.iso19111_wkt_import_WktParser_build_from_wkt := fun self wkt => Gen.iso19111.wkt_import.WktParser.build_from_wkt.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self wkt
      part2.iso19111_wkt_import_WktParser_build_geodetic_crs := fun self node => Gen.iso19111.wkt_import.WktParser.build_geodetic_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self node
      part2.iso19111_wkt_import_WktParser_build_object := fun self node => Gen.iso19111.wkt_import.WktParser.build_object.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self node
      part2.iso19111_wkt_import_WktParser_build_parametric_object := fun self node => Gen.iso19111.wkt_import.WktParser.build_parametric_object.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self node
      part2.iso19111_wkt_import_WktParser_build_projected := fun self node => Gen.iso19111.wkt_import.WktParser.build_projected.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self node
      part2.iso19111_wkt_import_WktParser_build_temporal_object := fun self node => Gen.iso19111.wkt_import.WktParser.build_temporal_object.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self node
      part2.iso19111_wkt_import_WktParser_build_transformation := fun self node => Gen.iso19111.wkt_import.WktParser.build_transformation.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self node
      part2.iso19111_wkt_import_WktParser_build_wkt1_projection := fun self node projection linear angular surface => Gen.iso19111.wkt_import.WktParser.build_wkt1_projection.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self node projection linear angular surface
      part2.iso19111_wkt_import_WktParser_conversion_from_proj4_extension := fun node => Gen.iso19111.wkt_import.WktParser.conversion_from_proj4_extension.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) node
      part2.iso19111_wkt_import_WktParser_create_from_wkt := fun self wkt => Gen.iso19111.wkt_import.WktParser.create_from_wkt.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self wkt
      part2.iso19111_wkt_import_WktParser_deriving_conversion := fun self node => Gen.iso19111.wkt_import.WktParser.deriving_conversion.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self node
      part2.iso19111_wkt_import_WktParser_finish_vertical := fun self vertical => Gen.iso19111.wkt_import.WktParser.finish_vertical.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self vertical
      part2.iso19111_wkt_import_WktParser_geocentric_cs_of_base_id := fun self node => Gen.iso19111.wkt_import.WktParser.geocentric_cs_of_base_id.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self node
      part2.iso19111_wkt_import_WktParser_projected_bound := fun self node props bound => Gen.iso19111.wkt_import.WktParser.projected_bound.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self node props bound
      part2.iso19111_wkt_import_WktParser_reconcile_geographic_id := fun self crs node => Gen.iso19111.wkt_import.WktParser.reconcile_geographic_id.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self crs node
      part2.iso19111_wkt_import_WktParser_take_interpolation_crs := fun self parameters => Gen.iso19111.wkt_import.WktParser.take_interpolation_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self parameters
      part2.iso19111_wkt_import_WktParser_vertical_grid_hub := fun self => Gen.iso19111.wkt_import.WktParser.vertical_grid_hub.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self
      part2.iso19111_wkt_import_WktParser_wrapped_crs := fun self node keyword => Gen.iso19111.wkt_import.WktParser.wrapped_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) self node keyword
      part2.iso19111_wkt_import_derived_geographic_from_extension := fun proj4 => Gen.iso19111.wkt_import.derived_geographic_from_extension.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) proj4
      part2.iso19111_wkt_import_lax_compd_cs := fun name components db => Gen.iso19111.wkt_import.lax_compd_cs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) name components db
      part2.projections_build := fun name params frame => Gen.projections.build.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) name params frame
      part2.projections_interrupted_base_step := fun name frame => Gen.projections.interrupted.base_step.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) name frame
      part2.projections_interrupted_build := fun name params frame => Gen.projections.interrupted.build.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) name params frame
      part2.projections_interrupted_tmerc_step := fun frame => Gen.projections.interrupted.tmerc_step.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) frame
      part2.projections_ob_tran_build := fun name params frame => Gen.projections.ob_tran.build.once (α := α) (Gen.crs.ignf_definition.deep (α := α) n) name params frame
    }

@[nospecialize] def Gen.crs.ignf_definition {α : Type} [Num α] (code : String) : (Except Gen.engine.CreateError String) :=
  Gen.crs.ignf_definition.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) code

@[nospecialize] def Gen.crs.init_definition {α : Type} [Num α] (spec : String) : (Except Gen.engine.CreateError String) :=
  Gen.crs.init_definition.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) spec

@[nospecialize] def Gen.engine.Operation.create {α : Type} [Num α] (definition : String) : (Except Gen.engine.CreateError (Gen.engine.Operation α)) :=
  Gen.engine.Operation.create.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) definition

@[nospecialize] def Gen.engine.Operation.create_keeping_unknown {α : Type} [Num α] (definition : String) : (Except Gen.engine.CreateError (Gen.engine.Operation α)) :=
  Gen.engine.Operation.create_keeping_unknown.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) definition

@[nospecialize] def Gen.engine.Operation.create_with {α : Type} [Num α] (definition : String) (datum : Gen.engine.DatumMode) (over : Gen.proj.ForceOver) (unknown : Gen.engine.UnknownKeys) : (Except Gen.engine.CreateError (Gen.engine.Operation α)) :=
  Gen.engine.Operation.create_with.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) definition datum over unknown

@[nospecialize] def Gen.engine.build_pipeline {α : Type} [Num α] (definition : String) (over : Gen.proj.ForceOver) (unknown : Gen.engine.UnknownKeys) : (Except Gen.engine.CreateError (Gen.engine.Pipeline α)) :=
  Gen.engine.build_pipeline.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) definition over unknown

@[nospecialize] def Gen.engine.build_step {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) :=
  Gen.engine.build_step.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) name params frame

@[nospecialize] def Gen.engine.expand_init {α : Type} [Num α] (params : Gen.engine.Params) : (Except Gen.engine.CreateError Gen.engine.Params) :=
  Gen.engine.expand_init.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) params

@[nospecialize] def Gen.engine.finish_step {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) (unknown : Gen.engine.UnknownKeys) : (Except Gen.engine.CreateError (Gen.engine.Step α)) :=
  Gen.engine.finish_step.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) name params frame unknown

@[nospecialize] def Gen.engine.prepare_params {α : Type} [Num α] (params : Gen.engine.Params) : (Except Gen.engine.CreateError Gen.engine.Params) :=
  Gen.engine.prepare_params.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) params

@[nospecialize] def Gen.engine.legacy.datum_cart {α : Type} [Num α] (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.legacy.DatumCart α))) :=
  Gen.engine.legacy.datum_cart.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) params frame

@[nospecialize] def Gen.engine.legacy.open' {α : Type} [Num α] (definition : String) : (Except Gen.engine.CreateError (Gen.engine.Step α)) :=
  Gen.engine.legacy.open'.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) definition

@[nospecialize] def Gen.engine.legacy.wrap {α : Type} [Num α] (name : String) (inner : (Gen.engine.Step α)) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) :=
  Gen.engine.legacy.wrap.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) name inner params frame

@[nospecialize] def Gen.engine.nkg.bake {α : Type} [Num α] (link : (Gen.engine.nkg.Link α)) : (Except Gen.engine.CreateError (Gen.engine.nkg.Baked α)) :=
  Gen.engine.nkg.bake.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) link

@[nospecialize] def Gen.engine.nkg.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (u_frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) :=
  Gen.engine.nkg.build.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) name params u_frame

@[nospecialize] def Gen.engine.nkg.chain_from {α : Type} [Num α] (links : (Array (Gen.engine.nkg.Link α))) : (Except Gen.engine.CreateError (Gen.engine.Step α)) :=
  Gen.engine.nkg.chain_from.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) links

@[nospecialize] def Gen.engine.nkg.from_code {α : Type} [Num α] (code : String) : (Except Gen.engine.CreateError (Gen.engine.Step α)) :=
  Gen.engine.nkg.from_code.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) code

@[nospecialize] def Gen.engine.nkg.from_definition {α : Type} [Num α] (definition : String) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) :=
  Gen.engine.nkg.from_definition.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) definition

@[nospecialize] def Gen.iso19111.bound.candidate_operations {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (authority : String) (area : (Option (Gen.iso19111.model.ObjectDomain α))) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.bound.candidate_operations.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) db source target authority area

@[nospecialize] def Gen.iso19111.bound.compound_bound {α : Type} [Num α] (compound : (Gen.iso19111.model.CompoundCRS α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Crs α))) :=
  Gen.iso19111.bound.compound_bound.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) compound db

@[nospecialize] def Gen.iso19111.bound.geodetic_extent {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Option (Gen.iso19111.model.ObjectDomain α)) :=
  Gen.iso19111.bound.geodetic_extent.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) crs db

@[nospecialize] def Gen.iso19111.bound.horizontal_bound {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (authority : String) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Crs α))) :=
  Gen.iso19111.bound.horizontal_bound.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) crs db authority

@[nospecialize] def Gen.iso19111.bound.resolved_domains {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Option (Array (Gen.iso19111.model.ObjectDomain α))) :=
  Gen.iso19111.bound.resolved_domains.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) crs db

@[nospecialize] def Gen.iso19111.bound.vertical_bound {α : Type} [Num α] (vertical : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (authority : String) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Crs α))) :=
  Gen.iso19111.bound.vertical_bound.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) vertical db authority

@[nospecialize] def Gen.iso19111.bound_ops.bound_candidates {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Array (Gen.iso19111.model.CoordinateOperation α)))) :=
  Gen.iso19111.bound_ops.bound_candidates.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) factory source target context

@[nospecialize] def Gen.iso19111.bound_ops.bound_of_spherical_planetocentric {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (bound : (Gen.iso19111.model.BoundCRS α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.bound_ops.bound_of_spherical_planetocentric.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) factory source bound target context

@[nospecialize] def Gen.iso19111.bound_ops.bound_to_bound {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (source_bound : (Gen.iso19111.model.BoundCRS α)) (target : (Gen.iso19111.model.Crs α)) (target_bound : (Gen.iso19111.model.BoundCRS α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.bound_ops.bound_to_bound.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) factory source source_bound target target_bound context

@[nospecialize] def Gen.iso19111.bound_ops.bound_to_compound {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (bound_src : (Gen.iso19111.model.BoundCRS α)) (target : (Gen.iso19111.model.Crs α)) (compound_dst : (Gen.iso19111.model.CompoundCRS α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.bound_ops.bound_to_compound.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) factory source bound_src target compound_dst context

@[nospecialize] def Gen.iso19111.bound_ops.bound_to_geod {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (geodetic : (Gen.iso19111.model.GeodeticCRS α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.bound_ops.bound_to_geod.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) factory source geodetic target context

@[nospecialize] def Gen.iso19111.bound_ops.bound_to_geog {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (bound : (Gen.iso19111.model.BoundCRS α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.bound_ops.bound_to_geog.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) factory source bound target context

@[nospecialize] def Gen.iso19111.bound_ops.bound_to_vertical {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (bound : (Gen.iso19111.model.BoundCRS α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.bound_ops.bound_to_vertical.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) factory bound target context

@[nospecialize] def Gen.iso19111.bound_ops.concatenate {α : Type} [Num α] (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Option (Gen.iso19111.model.CoordinateOperation α)) :=
  Gen.iso19111.bound_ops.concatenate.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) operations context

@[nospecialize] def Gen.iso19111.bound_ops.intermediate_operation {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (base_geog : (Gen.iso19111.model.Crs α)) (transformation : (Gen.iso19111.model.CoordinateOperation α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.bound_ops.intermediate_operation.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) factory base_geog transformation context

@[nospecialize] def Gen.iso19111.bound_ops.skip_horizontal_transformation {α : Type} [Num α] (firsts : (Array (Gen.iso19111.model.CoordinateOperation α))) (hub : (Gen.iso19111.model.Crs α)) (hub_geog : (Gen.iso19111.model.GeographicCRS α)) (geog_dst : (Gen.iso19111.model.GeographicCRS α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.bound_ops.skip_horizontal_transformation.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) firsts hub hub_geog geog_dst context

@[nospecialize] def Gen.iso19111.compound.bound_cancels {α : Type} [Num α] (horizontal : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (interpolation : (Gen.iso19111.model.GeographicCRS α)) : Bool :=
  Gen.iso19111.compound.bound_cancels.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) horizontal target interpolation

@[nospecialize] def Gen.iso19111.compound.bound_compound_to_geog3d {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.compound.bound_compound_to_geog3d.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) factory source target context

@[nospecialize] def Gen.iso19111.compound.bound_horizontal_and_vertical_to_other_datum {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Array (Gen.iso19111.model.CoordinateOperation α)))) :=
  Gen.iso19111.compound.bound_horizontal_and_vertical_to_other_datum.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) factory source target context

@[nospecialize] def Gen.iso19111.compound.chain {α : Type} [Num α] (steps : (Array (Gen.iso19111.model.CoordinateOperation α))) (extent : (Option (Gen.iso19111.model.ObjectDomain α))) : (Gen.iso19111.model.CoordinateOperation α) :=
  Gen.iso19111.compound.chain.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) steps extent

@[nospecialize] def Gen.iso19111.compound.combine {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (horizontal : (Gen.iso19111.model.CoordinateOperation α)) (vertical : (Gen.iso19111.model.CoordinateOperation α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Option (Gen.iso19111.model.CoordinateOperation α)) :=
  Gen.iso19111.compound.combine.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) source target horizontal vertical context

@[nospecialize] def Gen.iso19111.compound.compound_horizontal_vertical {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (horizontal : (Gen.iso19111.model.Crs α)) (vertical : (Gen.iso19111.model.Crs α)) (geog_src : (Gen.iso19111.model.GeographicCRS α)) (geog_dst : (Gen.iso19111.model.GeographicCRS α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.compound.compound_horizontal_vertical.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) factory source target horizontal vertical geog_src geog_dst context

@[nospecialize] def Gen.iso19111.compound.compound_point_motion {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.compound.compound_point_motion.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) factory source target epochs context

@[nospecialize] def Gen.iso19111.compound.compound_to_compound {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.compound.compound_to_compound.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) factory source target epochs context

@[nospecialize] def Gen.iso19111.compound.compound_to_geog3d {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.compound.compound_to_geog3d.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) factory source target epochs context

@[nospecialize] def Gen.iso19111.compound.compute_metadata {α : Type} [Num α] (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Option (Gen.iso19111.model.CoordinateOperation α)) :=
  Gen.iso19111.compound.compute_metadata.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) operations context

@[nospecialize] def Gen.iso19111.compound.compute_metadata_unchecked {α : Type} [Num α] (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) : (Gen.iso19111.model.CoordinateOperation α) :=
  Gen.iso19111.compound.compute_metadata_unchecked.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) operations

@[nospecialize] def Gen.iso19111.compound.concatenate_vertical_steps {α : Type} [Num α] (steps : (Array (Gen.iso19111.model.CoordinateOperation α))) (vertical : (Gen.iso19111.model.Crs α)) (geog : (Gen.iso19111.model.GeographicCRS α)) : (Gen.iso19111.model.CoordinateOperation α) :=
  Gen.iso19111.compound.concatenate_vertical_steps.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) steps vertical geog

@[nospecialize] def Gen.iso19111.compound.derived_horizontal_to_geog {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (base : (Gen.iso19111.model.Crs α)) (vertical : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.compound.derived_horizontal_to_geog.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) factory source target base vertical epochs context

@[nospecialize] def Gen.iso19111.compound.geog_to_compound {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.compound.geog_to_compound.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) factory source target epochs context

@[nospecialize] def Gen.iso19111.compound.geog_to_vertical_alternative {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (geog : (Gen.iso19111.model.Crs α)) (vertical : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (extents : (Gen.iso19111.factory.SortExtents α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.compound.geog_to_vertical_alternative.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) factory geog vertical context extents

@[nospecialize] def Gen.iso19111.compound.geog_to_vertical_intermediate {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (geog : (Gen.iso19111.model.Crs α)) (vertical : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.compound.geog_to_vertical_intermediate.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) factory geog vertical context

@[nospecialize] def Gen.iso19111.compound.geoid_vertical {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.compound.geoid_vertical.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) source target context

@[nospecialize] def Gen.iso19111.compound.geoid_vertical_non_metre {α : Type} [Num α] (vertical : (Gen.iso19111.model.VerticalCRS α)) (geog : (Gen.iso19111.model.GeographicCRS α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.compound.geoid_vertical_non_metre.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) vertical geog context

@[nospecialize] def Gen.iso19111.compound.geoid_vertical_non_metre_geographic {α : Type} [Num α] (vertical : (Gen.iso19111.model.VerticalCRS α)) (geog : (Gen.iso19111.model.GeographicCRS α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.compound.geoid_vertical_non_metre_geographic.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) vertical geog context

@[nospecialize] def Gen.iso19111.compound.get_accuracy {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : α :=
  Gen.iso19111.compound.get_accuracy.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) operation

@[nospecialize] def Gen.iso19111.compound.get_accuracy_of_steps {α : Type} [Num α] (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) : α :=
  Gen.iso19111.compound.get_accuracy_of_steps.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) operations

@[nospecialize] def Gen.iso19111.compound.horiz_vertical_horiz_checked {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (first : (Gen.iso19111.model.CoordinateOperation α)) (vertical : (Gen.iso19111.model.CoordinateOperation α)) (last : (Gen.iso19111.model.CoordinateOperation α)) (interpolation : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Option (Gen.iso19111.model.CoordinateOperation α)) :=
  Gen.iso19111.compound.horiz_vertical_horiz_checked.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) source target first vertical last interpolation context

@[nospecialize] def Gen.iso19111.compound.horizontal_null_vertical {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (horizontal : (Gen.iso19111.model.CoordinateOperation α)) (vertical : (Gen.iso19111.model.CoordinateOperation α)) (interpolation : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.CoordinateOperation α)) :=
  Gen.iso19111.compound.horizontal_null_vertical.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) source target horizontal vertical interpolation

@[nospecialize] def Gen.iso19111.compound.horizontal_only {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (horizontal : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.compound.horizontal_only.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) factory source target horizontal context

@[nospecialize] def Gen.iso19111.compound.interpolation_geographic {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Option (Gen.iso19111.model.GeographicCRS α)) :=
  Gen.iso19111.compound.interpolation_geographic.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) operation db

@[nospecialize] def Gen.iso19111.compound.interpolation_geographic_2d {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : (Option (Gen.iso19111.model.GeographicCRS α)) :=
  Gen.iso19111.compound.interpolation_geographic_2d.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) operation

@[nospecialize] def Gen.iso19111.compound.interpolation_legs {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (horizontal : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (interpolation : (Gen.iso19111.model.GeographicCRS α)) (geog_dst : (Gen.iso19111.model.GeographicCRS α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError ((Array (Gen.iso19111.model.CoordinateOperation α)) × (Array (Gen.iso19111.model.CoordinateOperation α)))) :=
  Gen.iso19111.compound.interpolation_legs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) factory horizontal target interpolation geog_dst context

@[nospecialize] def Gen.iso19111.compound.is_noop {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) : Bool :=
  Gen.iso19111.compound.is_noop.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) operation

@[nospecialize] def Gen.iso19111.compound.model_operations {α : Type} [Num α] (vertical_metre : (Gen.iso19111.model.VerticalCRS α)) (geog : (Gen.iso19111.model.GeographicCRS α)) (model : (Gen.iso19111.model.GeoidModel α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.compound.model_operations.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) vertical_metre geog model context

@[nospecialize] def Gen.iso19111.compound.nad83_csrs_v7_epoch_hack {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (horizontal : (Gen.iso19111.model.Crs α)) (vertical : (Gen.iso19111.model.Crs α)) (geog_dst : (Gen.iso19111.model.GeographicCRS α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Array (Gen.iso19111.model.CoordinateOperation α)))) :=
  Gen.iso19111.compound.nad83_csrs_v7_epoch_hack.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) factory source target horizontal vertical geog_dst epochs context

@[nospecialize] def Gen.iso19111.compound.proj_based_horiz_vertical {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (horizontal : (Gen.iso19111.model.CoordinateOperation α)) (vertical : (Gen.iso19111.model.CoordinateOperation α)) (geog_dst : (Gen.iso19111.model.GeographicCRS α)) : (Option (Gen.iso19111.model.CoordinateOperation α)) :=
  Gen.iso19111.compound.proj_based_horiz_vertical.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) source target horizontal vertical geog_dst

@[nospecialize] def Gen.iso19111.compound.proj_based_horiz_vertical_horiz {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (first : (Gen.iso19111.model.CoordinateOperation α)) (vertical : (Gen.iso19111.model.CoordinateOperation α)) (last : (Gen.iso19111.model.CoordinateOperation α)) (interpolation : (Gen.iso19111.model.Crs α)) : (Option (Gen.iso19111.model.CoordinateOperation α)) :=
  Gen.iso19111.compound.proj_based_horiz_vertical_horiz.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) source target first vertical last interpolation

@[nospecialize] def Gen.iso19111.compound.proj_based_operation {α : Type} [Num α] (name : String) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (steps : (Array (Gen.iso19111.model.CoordinateOperation α))) (accuracy : (Option α)) (proj_based : (Gen.iso19111.model.ProjBased α)) : (Option (Gen.iso19111.model.CoordinateOperation α)) :=
  Gen.iso19111.compound.proj_based_operation.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) name source target steps accuracy proj_based

@[nospecialize] def Gen.iso19111.compound.proj_geoid_operation {α : Type} [Num α] (vertical : (Gen.iso19111.model.VerticalCRS α)) (geog : (Gen.iso19111.model.GeographicCRS α)) (model : (Gen.iso19111.model.GeoidModel α)) (grid : String) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.compound.proj_geoid_operation.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) vertical geog model grid context

@[nospecialize] def Gen.iso19111.compound.promote_with_axis {α : Type} [Num α] (geographic : (Gen.iso19111.model.GeographicCRS α)) (height : (Option (Gen.iso19111.model.Axis α))) : (Gen.iso19111.model.GeographicCRS α) :=
  Gen.iso19111.compound.promote_with_axis.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) geographic height

@[nospecialize] def Gen.iso19111.compound.through_crs {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (interm : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (res : (Array (Gen.iso19111.model.CoordinateOperation α))) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.compound.through_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) factory source target interm context res

@[nospecialize] def Gen.iso19111.compound.two_steps {α : Type} [Num α] (ops1 : (Array (Gen.iso19111.model.CoordinateOperation α))) (ops2 : (Array (Gen.iso19111.model.CoordinateOperation α))) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (res : (Array (Gen.iso19111.model.CoordinateOperation α))) (best : (α × Int)) : ((Array (Gen.iso19111.model.CoordinateOperation α)) × (α × Int)) :=
  Gen.iso19111.compound.two_steps.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) ops1 ops2 context res best

@[nospecialize] def Gen.iso19111.compound.vertical_geog_fallback {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.compound.vertical_geog_fallback.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) factory source target context

@[nospecialize] def Gen.iso19111.compound.vertical_pivot {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.compound.vertical_pivot.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) factory source target context

@[nospecialize] def Gen.iso19111.compound.vertical_to_geog_candidates {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (vertical : (Gen.iso19111.model.Crs α)) (vertical_crs : (Gen.iso19111.model.VerticalCRS α)) (geographic : (Gen.iso19111.model.Crs α)) (horizontal : (Gen.iso19111.model.GeographicCRS α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.compound.vertical_to_geog_candidates.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) factory vertical vertical_crs geographic horizontal context

@[nospecialize] def Gen.iso19111.coordinate_metadata.CoordinateMetadata.checked {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (epoch : α) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.coordinate_metadata.CoordinateMetadata α)) :=
  Gen.iso19111.coordinate_metadata.CoordinateMetadata.checked.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) crs epoch db

@[nospecialize] def Gen.iso19111.coordinate_metadata.CoordinateMetadata.create {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (epoch : α) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.coordinate_metadata.CoordinateMetadata α)) :=
  Gen.iso19111.coordinate_metadata.CoordinateMetadata.create.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) crs epoch db

@[nospecialize] def Gen.iso19111.coordinate_metadata.CoordinateMetadata.create_without_database {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (epoch : α) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.coordinate_metadata.CoordinateMetadata α)) :=
  Gen.iso19111.coordinate_metadata.CoordinateMetadata.create_without_database.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) crs epoch

@[nospecialize] def Gen.iso19111.coordinate_metadata.has_point_motion {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError Bool) :=
  Gen.iso19111.coordinate_metadata.has_point_motion.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) crs db

@[nospecialize] def Gen.iso19111.crs_ops.demote_bound {α : Type} [Num α] (crs : (Gen.iso19111.model.BoundCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Gen.iso19111.model.Crs α) :=
  Gen.iso19111.crs_ops.demote_bound.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) crs db

@[nospecialize] def Gen.iso19111.crs_ops.demote_derived_geographic {α : Type} [Num α] (crs : (Gen.iso19111.niche.DerivedCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Gen.iso19111.model.Crs α) :=
  Gen.iso19111.crs_ops.demote_derived_geographic.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) crs db

@[nospecialize] def Gen.iso19111.crs_ops.demote_operation {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Gen.iso19111.model.CoordinateOperation α) :=
  Gen.iso19111.crs_ops.demote_operation.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) operation db

@[nospecialize] def Gen.iso19111.crs_ops.promote_bound {α : Type} [Num α] (crs : (Gen.iso19111.model.BoundCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Gen.iso19111.model.Crs α) :=
  Gen.iso19111.crs_ops.promote_bound.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) crs db

@[nospecialize] def Gen.iso19111.crs_ops.promote_derived_geographic {α : Type} [Num α] (crs : (Gen.iso19111.niche.DerivedCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Gen.iso19111.model.Crs α) :=
  Gen.iso19111.crs_ops.promote_derived_geographic.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) crs db

@[nospecialize] def Gen.iso19111.crs_ops.promote_operation {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Gen.iso19111.model.CoordinateOperation α) :=
  Gen.iso19111.crs_ops.promote_operation.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) operation db

@[nospecialize] def Gen.iso19111.derived.derived_candidates {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Array (Gen.iso19111.model.CoordinateOperation α)))) :=
  Gen.iso19111.derived.derived_candidates.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) factory source target epochs context

@[nospecialize] def Gen.iso19111.derived.derived_to {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (conversion : (Gen.iso19111.model.Conversion α)) (base : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.derived.derived_to.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) factory conversion base target epochs context

@[nospecialize] def Gen.iso19111.engineering.engineering_operations {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (extents : (Gen.iso19111.factory.SortExtents α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.engineering.engineering_operations.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) factory source target epochs context extents

@[nospecialize] def Gen.iso19111.engineering.through_registered_crs {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (engineering : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (extents : (Gen.iso19111.factory.SortExtents α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.engineering.through_registered_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) factory engineering target epochs context extents

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.collect_geodetic_crs {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (sql : String) (params : (Array String)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.GeodeticCRS α))) :=
  Gen.iso19111.factory.AuthorityFactory.collect_geodetic_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self sql params

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.concatenated {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) (grids : Gen.iso19111.factory.AlternativeGridNames) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.ConcatenatedOperation α)) :=
  Gen.iso19111.factory.AuthorityFactory.concatenated.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self code grids

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_compound_crs {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CompoundCRS α)) :=
  Gen.iso19111.factory.AuthorityFactory.create_compound_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self code

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_conversion {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  Gen.iso19111.factory.AuthorityFactory.create_conversion.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self code

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_coordinate_metadata {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.coordinate_metadata.CoordinateMetadata α)) :=
  Gen.iso19111.factory.AuthorityFactory.create_coordinate_metadata.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self code

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_coordinate_operation {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) (grids : Gen.iso19111.factory.AlternativeGridNames) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateOperation α)) :=
  Gen.iso19111.factory.AuthorityFactory.create_coordinate_operation.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self code grids

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_coordinate_operation_typed {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) (concatenated : Gen.iso19111.factory.ConcatenatedSteps) (grids : Gen.iso19111.factory.AlternativeGridNames) (type_hint : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateOperation α)) :=
  Gen.iso19111.factory.AuthorityFactory.create_coordinate_operation_typed.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self code concatenated grids type_hint

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_coordinate_reference_system {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) :=
  Gen.iso19111.factory.AuthorityFactory.create_coordinate_reference_system.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self code

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_derived_projected_crs {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.DerivedProjectedCRS α)) :=
  Gen.iso19111.factory.AuthorityFactory.create_derived_projected_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self code

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_derived_projected_crs_from_columns {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.DerivedProjectedCRS α)) :=
  Gen.iso19111.factory.AuthorityFactory.create_derived_projected_crs_from_columns.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self code

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_geodetic_crs {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.GeodeticCRS α)) :=
  Gen.iso19111.factory.AuthorityFactory.create_geodetic_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self code

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_geodetic_crs_from_datum {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (datum_auth : String) (datum_code : String) (crs_type : String) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.GeodeticCRS α))) :=
  Gen.iso19111.factory.AuthorityFactory.create_geodetic_crs_from_datum.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self datum_auth datum_code crs_type

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_geographic_2d_crs_from_name {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (name : String) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.GeographicCRS α))) :=
  Gen.iso19111.factory.AuthorityFactory.create_geographic_2d_crs_from_name.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self name

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_geographic_3d_crs_from_name {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (name : String) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.GeographicCRS α))) :=
  Gen.iso19111.factory.AuthorityFactory.create_geographic_3d_crs_from_name.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self name

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_geographic_crs {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.GeographicCRS α)) :=
  Gen.iso19111.factory.AuthorityFactory.create_geographic_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self code

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_objects_from_name {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (name : String) (types : (Array Gen.iso19111.factory.ObjectType)) (mode : Gen.iso19111.factory.NameMatch) (limit : Int) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.factory.AuthorityObject α))) :=
  Gen.iso19111.factory.AuthorityFactory.create_objects_from_name.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self name types mode limit

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_projected_crs {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.ProjectedCRS α)) :=
  Gen.iso19111.factory.AuthorityFactory.create_projected_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self code

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_projected_crs_by_name_matched {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (name : String) (mode : Gen.iso19111.factory.NameMatch) : (Except Gen.iso19111.model.FactoryError (Array ((Gen.iso19111.model.ProjectedCRS α) × String))) :=
  Gen.iso19111.factory.AuthorityFactory.create_projected_crs_by_name_matched.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self name mode

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_projected_crs_from_columns {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.ProjectedCRS α)) :=
  Gen.iso19111.factory.AuthorityFactory.create_projected_crs_from_columns.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self code

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.create_shared_crs {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) :=
  Gen.iso19111.factory.AuthorityFactory.create_shared_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self code

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.datum_by_name {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) (name : String) : (Option (String × String)) :=
  Gen.iso19111.factory.AuthorityFactory.datum_by_name.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) db name

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.derived_projected_crs_from_definition {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.DerivedProjectedCRS α)) :=
  Gen.iso19111.factory.AuthorityFactory.derived_projected_crs_from_definition.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self code

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.expand_geodetic_text {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) (text : String) (name : String) (deprecated : (Gen.iso19111.factory.Cell α)) (remarks : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.GeodeticCRS α)) :=
  Gen.iso19111.factory.AuthorityFactory.expand_geodetic_text.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self code text name deprecated remarks

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.finish_transformation {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) (table : String) (name : String) (description : String) (method_auth : String) (method_code : String) (method_name : String) (source_auth : String) (source_code : String) (target_auth : String) (target_code : String) (accuracy : (Gen.iso19111.factory.Cell α)) (version : String) (deprecated : (Gen.iso19111.factory.Cell α)) (parameters : (Array (Gen.iso19111.model.Parameter α))) (interpolation : (Option (Gen.iso19111.model.Crs α))) (motion : Gen.iso19111.factory.PointMotion) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Transformation α)) :=
  Gen.iso19111.factory.AuthorityFactory.finish_transformation.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self code table name description method_auth method_code method_name source_auth source_code target_auth target_code accuracy version deprecated parameters interpolation motion

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.geodetic_crs {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) (filter : Gen.iso19111.factory.GeodeticFilter) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.GeodeticCRS α)) :=
  Gen.iso19111.factory.AuthorityFactory.geodetic_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self code filter

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.geodetic_crs_from_text {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) (text : String) (name : String) (deprecated : (Gen.iso19111.factory.Cell α)) (remarks : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.GeodeticCRS α)) :=
  Gen.iso19111.factory.AuthorityFactory.geodetic_crs_from_text.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self code text name deprecated remarks

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.geographic_crs_from_name {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (name : String) (crs_type : String) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.GeographicCRS α))) :=
  Gen.iso19111.factory.AuthorityFactory.geographic_crs_from_name.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self name crs_type

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.get_point_motion_operations_for {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (crs : (Gen.iso19111.model.GeodeticCRS α)) (grids : Gen.iso19111.factory.AlternativeGridNames) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.Transformation α))) :=
  Gen.iso19111.factory.AuthorityFactory.get_point_motion_operations_for.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self crs grids

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.grid_transformation {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) (grids : Gen.iso19111.factory.AlternativeGridNames) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Transformation α)) :=
  Gen.iso19111.factory.AuthorityFactory.grid_transformation.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self code grids

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.helmert {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Transformation α)) :=
  Gen.iso19111.factory.AuthorityFactory.helmert.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self code

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.other_transformation {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) (grids : Gen.iso19111.factory.AlternativeGridNames) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateOperation α)) :=
  Gen.iso19111.factory.AuthorityFactory.other_transformation.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self code grids

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.proj_method_operation {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (row : (Array (Gen.iso19111.factory.Cell α))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateOperation α)) :=
  Gen.iso19111.factory.AuthorityFactory.proj_method_operation.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self row

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.projected_crs_from_definition {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.ProjectedCRS α)) :=
  Gen.iso19111.factory.AuthorityFactory.projected_crs_from_definition.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self code

@[nospecialize] def Gen.iso19111.factory.AuthorityFactory.projected_from_text {α : Type} [Num α] (self : (Gen.iso19111.factory.AuthorityFactory α)) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.ProjectedCRS α)) :=
  Gen.iso19111.factory.AuthorityFactory.projected_from_text.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self code

@[nospecialize] def Gen.iso19111.factory.CoordinateOperationFactory.candidates_at_epochs {α : Type} [Num α] (self : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.factory.CoordinateOperationFactory.candidates_at_epochs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self source epochs target context

@[nospecialize] def Gen.iso19111.factory.CoordinateOperationFactory.create_candidates {α : Type} [Num α] (self : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.factory.CoordinateOperationFactory.create_candidates.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self source target context

@[nospecialize] def Gen.iso19111.factory.CoordinateOperationFactory.create_candidates_at {α : Type} [Num α] (self : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.factory.CoordinateOperationFactory.create_candidates_at.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self source target epochs context

@[nospecialize] def Gen.iso19111.factory.CoordinateOperationFactory.create_operation {α : Type} [Num α] (self : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.factory.CoordinateOperationFactory.create_operation.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self source target

@[nospecialize] def Gen.iso19111.factory.CoordinateOperationFactory.create_operations {α : Type} [Num α] (self : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.factory.CoordinateOperationFactory.create_operations.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self source target context

@[nospecialize] def Gen.iso19111.factory.CoordinateOperationFactory.create_operations_between_epochs {α : Type} [Num α] (self : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.factory.CoordinateOperationFactory.create_operations_between_epochs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self source target epochs context

@[nospecialize] def Gen.iso19111.factory.CoordinateOperationFactory.forced_geodetic_operations {α : Type} [Num α] (self : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.factory.CoordinateOperationFactory.forced_geodetic_operations.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self source target context

@[nospecialize] def Gen.iso19111.factory.CoordinateOperationFactory.geographic_geocentric_pivot {α : Type} [Num α] (self : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (rule : Gen.iso19111.geodetic_ops.BallparkRule) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Array (Gen.iso19111.model.CoordinateOperation α)))) :=
  Gen.iso19111.factory.CoordinateOperationFactory.geographic_geocentric_pivot.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self source target rule context

@[nospecialize] def Gen.iso19111.factory.CoordinateOperationFactory.point_motion_from_database {α : Type} [Num α] (self : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (source_epoch : α) (target : (Gen.iso19111.model.Crs α)) (target_epoch : α) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Array (Gen.iso19111.model.CoordinateOperation α)))) :=
  Gen.iso19111.factory.CoordinateOperationFactory.point_motion_from_database.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self source source_epoch target target_epoch context

@[nospecialize] def Gen.iso19111.factory.CoordinateOperationFactory.registry_operations {α : Type} [Num α] (self : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.factory.CoordinateOperationFactory.registry_operations.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self source target context

@[nospecialize] def Gen.iso19111.factory.accuracy_allowed {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) (desired : α) : Bool :=
  Gen.iso19111.factory.accuracy_allowed.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) operation desired

@[nospecialize] def Gen.iso19111.factory.append_vertical_ballpark {α : Type} [Num α] (found : (Array (Gen.iso19111.model.CoordinateOperation α))) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Array (Gen.iso19111.model.CoordinateOperation α)) :=
  Gen.iso19111.factory.append_vertical_ballpark.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) found source target context

@[nospecialize] def Gen.iso19111.factory.ballpark_operations {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (rule : Gen.iso19111.geodetic_ops.BallparkRule) : (Array (Gen.iso19111.model.CoordinateOperation α)) :=
  Gen.iso19111.factory.ballpark_operations.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) source target rule

@[nospecialize] def Gen.iso19111.factory.candidate_geodetic_crs {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) (context_authority : String) (datum : (String × String)) (crs : (Gen.iso19111.model.Crs α)) : (Array (Gen.iso19111.model.Crs α)) :=
  Gen.iso19111.factory.candidate_geodetic_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) db context_authority datum crs

@[nospecialize] def Gen.iso19111.factory.crs_codes_intermediate_operations {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (scope : Gen.iso19111.factory.PivotScope) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.factory.crs_codes_intermediate_operations.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) source target context scope

@[nospecialize] def Gen.iso19111.factory.crs_with_same_datum {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) (crs : (Gen.iso19111.model.Crs α)) : (Except Gen.iso19111.model.FactoryError (Array (String × String))) :=
  Gen.iso19111.factory.crs_with_same_datum.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) db crs

@[nospecialize] def Gen.iso19111.factory.datum_based_intermediate_operations {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.factory.datum_based_intermediate_operations.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) source target context

@[nospecialize] def Gen.iso19111.factory.datum_identity {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Option (String × String)) :=
  Gen.iso19111.factory.datum_identity.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) crs db

@[nospecialize] def Gen.iso19111.factory.datum_pivot_operations {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Array (Gen.iso19111.model.CoordinateOperation α)) :=
  Gen.iso19111.factory.datum_pivot_operations.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) source target epochs context

@[nospecialize] def Gen.iso19111.factory.direct_registry_operations {α : Type} [Num α] (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (source : (String × String)) (target : (String × String)) (crs_boxes : ((Option (Gen.iso19111.model.BoundingBox α)) × (Option (Gen.iso19111.model.BoundingBox α)))) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.factory.direct_registry_operations.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) context source target crs_boxes

@[nospecialize] def Gen.iso19111.factory.ends_with_perfect_registry_result {α : Type} [Num α] (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : Bool :=
  Gen.iso19111.factory.ends_with_perfect_registry_result.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) operations source target context

@[nospecialize] def Gen.iso19111.factory.ensemble_to_other_geodetic {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.factory.ensemble_to_other_geodetic.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) source target context

@[nospecialize] def Gen.iso19111.factory.filter_and_sort {α : Type} [Num α] (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (extents : (Gen.iso19111.factory.SortExtents α)) : (Gen.iso19111.factory.Filtered α) :=
  Gen.iso19111.factory.filter_and_sort.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) operations context extents

@[nospecialize] def Gen.iso19111.factory.filter_only {α : Type} [Num α] (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Array (Gen.iso19111.model.CoordinateOperation α)) :=
  Gen.iso19111.factory.filter_only.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) operations source target context

@[nospecialize] def Gen.iso19111.factory.filtered_indices {α : Type} [Num α] (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (extents : (Gen.iso19111.factory.SortExtents α)) : ((Array Int) × Bool) :=
  Gen.iso19111.factory.filtered_indices.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) operations context extents

@[nospecialize] def Gen.iso19111.factory.find_ops_in_registry_direct_to {α : Type} [Num α] (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (target : (Gen.iso19111.model.Crs α)) (extents : (Gen.iso19111.factory.SortExtents α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.factory.find_ops_in_registry_direct_to.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) context target extents

@[nospecialize] def Gen.iso19111.factory.forced_ballpark_operations {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) : (Array (Gen.iso19111.model.CoordinateOperation α)) :=
  Gen.iso19111.factory.forced_ballpark_operations.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) source target

@[nospecialize] def Gen.iso19111.factory.geoid_model_operations {α : Type} [Num α] (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (name : String) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.factory.geoid_model_operations.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) context name

@[nospecialize] def Gen.iso19111.factory.grid_name_operations {α : Type} [Num α] (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (grid : String) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.factory.grid_name_operations.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) context grid

@[nospecialize] def Gen.iso19111.factory.has_perfect_accuracy_result {α : Type} [Num α] (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (extent1 : (Option (Gen.iso19111.model.ObjectDomain α))) (extent2 : (Option (Gen.iso19111.model.ObjectDomain α))) : Bool :=
  Gen.iso19111.factory.has_perfect_accuracy_result.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) operations context extent1 extent2

@[nospecialize] def Gen.iso19111.factory.intermediate_through_candidates {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.factory.intermediate_through_candidates.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) source target context

@[nospecialize] def Gen.iso19111.factory.load_named {α : Type} [Num α] (factory : (Gen.iso19111.factory.AuthorityFactory α)) (row : Gen.iso19111.factory.NameRow) (types : (Array Gen.iso19111.factory.ObjectType)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.factory.AuthorityObject α)) :=
  Gen.iso19111.factory.load_named.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) factory row types

@[nospecialize] def Gen.iso19111.factory.operations_between {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) (authority : String) (source : (String × String)) (target : (String × String)) (crs_boxes : ((Option (Gen.iso19111.model.BoundingBox α)) × (Option (Gen.iso19111.model.BoundingBox α)))) (search : Gen.iso19111.factory.RegistrySearch) (grids : Gen.iso19111.factory.AlternativeGridNames) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.factory.operations_between.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) db authority source target crs_boxes search grids

@[nospecialize] def Gen.iso19111.factory.pivot_chains {α : Type} [Num α] (second : (Array (Gen.iso19111.model.CoordinateOperation α))) (first : (Option (Gen.iso19111.model.CoordinateOperation α))) (third : (Option (Gen.iso19111.model.CoordinateOperation α))) (epoch_changes : ((Array (Gen.iso19111.model.CoordinateOperation α)) × (Array (Gen.iso19111.model.CoordinateOperation α)))) (prepare : ((Gen.iso19111.model.CoordinateOperation α) → (Gen.iso19111.model.CoordinateOperation α))) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Array (Gen.iso19111.model.CoordinateOperation α)) :=
  Gen.iso19111.factory.pivot_chains.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) second first third epoch_changes prepare source target context

@[nospecialize] def Gen.iso19111.factory.pivot_epoch_changes {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (left : (Gen.iso19111.model.Crs α)) (right : (Gen.iso19111.model.Crs α)) (epochs : (Gen.iso19111.factory.Epochs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError ((Array (Gen.iso19111.model.CoordinateOperation α)) × (Array (Gen.iso19111.model.CoordinateOperation α)))) :=
  Gen.iso19111.factory.pivot_epoch_changes.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) factory left right epochs context

@[nospecialize] def Gen.iso19111.factory.point_motion_candidates {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.Transformation α))) :=
  Gen.iso19111.factory.point_motion_candidates.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) crs context

@[nospecialize] def Gen.iso19111.factory.promote_crs_to_3d {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Gen.iso19111.model.Crs α) :=
  Gen.iso19111.factory.promote_crs_to_3d.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) crs db

@[nospecialize] def Gen.iso19111.factory.promote_operation_to_3d {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Gen.iso19111.model.CoordinateOperation α) :=
  Gen.iso19111.factory.promote_operation_to_3d.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) operation db

@[nospecialize] def Gen.iso19111.factory.promote_pivot_operation_to_3d {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Gen.iso19111.model.CoordinateOperation α) :=
  Gen.iso19111.factory.promote_pivot_operation_to_3d.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) operation db

@[nospecialize] def Gen.iso19111.factory.promoted_registry_vertical {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (boxes : ((Option (Gen.iso19111.model.BoundingBox α)) × (Option (Gen.iso19111.model.BoundingBox α)))) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.factory.promoted_registry_vertical.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) source target boxes context

@[nospecialize] def Gen.iso19111.factory.registered_operation {α : Type} [Num α] (context : (Gen.iso19111.factory.CoordinateOperationContext α)) (authority : String) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateOperation α)) :=
  Gen.iso19111.factory.registered_operation.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) context authority code

@[nospecialize] def Gen.iso19111.factory.registry_identity {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Option (String × String)) :=
  Gen.iso19111.factory.registry_identity.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) crs context

@[nospecialize] def Gen.iso19111.factory.remove_duplicate_ops {α : Type} [Num α] (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Array (Gen.iso19111.model.CoordinateOperation α)) :=
  Gen.iso19111.factory.remove_duplicate_ops.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) operations db

@[nospecialize] def Gen.iso19111.factory.remove_uninteresting_ops {α : Type} [Num α] (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) : (Array (Gen.iso19111.model.CoordinateOperation α)) :=
  Gen.iso19111.factory.remove_uninteresting_ops.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) operations

@[nospecialize] def Gen.iso19111.factory.resolve_crs {α : Type} [Num α] (crs : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : ((Gen.iso19111.model.Crs α) × (Option (Gen.iso19111.model.ObjectDomain α)) × Bool) :=
  Gen.iso19111.factory.resolve_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) crs context

@[nospecialize] def Gen.iso19111.factory.select_candidates {α : Type} [Num α] (found : (Array (Gen.iso19111.model.CoordinateOperation α))) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Array (Gen.iso19111.model.CoordinateOperation α)) :=
  Gen.iso19111.factory.select_candidates.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) found source target context

@[nospecialize] def Gen.iso19111.geodetic_ops.geodetic_operations {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (rule : Gen.iso19111.geodetic_ops.BallparkRule) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.geodetic_ops.geodetic_operations.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) source target rule

@[nospecialize] def Gen.iso19111.geodetic_ops.geographic_geocentric_different_datum {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (rule : Gen.iso19111.geodetic_ops.BallparkRule) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.geodetic_ops.geographic_geocentric_different_datum.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) source target rule

@[nospecialize] def Gen.iso19111.geodetic_ops.geographic_to_geographic {α : Type} [Num α] (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (left : (Gen.iso19111.model.GeographicCRS α)) (right : (Gen.iso19111.model.GeographicCRS α)) (rule : Gen.iso19111.geodetic_ops.BallparkRule) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.geodetic_ops.geographic_to_geographic.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) source target left right rule

@[nospecialize] def Gen.iso19111.geodetic_ops.spherical_planetocentric_operations {α : Type} [Num α] (factory : Gen.iso19111.factory.CoordinateOperationFactory) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (context : (Gen.iso19111.factory.CoordinateOperationContext α)) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.CoordinateOperation α))) :=
  Gen.iso19111.geodetic_ops.spherical_planetocentric_operations.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) factory source target context

@[nospecialize] def Gen.iso19111.json.authority_crs {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) (authority : String) (version : String) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) :=
  Gen.iso19111.json.authority_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) db authority version code

@[nospecialize] def Gen.iso19111.json.compound_of_names {α : Type} [Num α] (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Option (Gen.iso19111.model.Crs α)) :=
  Gen.iso19111.json.compound_of_names.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) text db

@[nospecialize] def Gen.iso19111.json.concatenated_operation_from_urn {α : Type} [Num α] (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.CoordinateOperation α)) :=
  Gen.iso19111.json.concatenated_operation_from_urn.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) text db

@[nospecialize] def Gen.iso19111.json.create_from_user_input {α : Type} [Num α] (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) :=
  Gen.iso19111.json.create_from_user_input.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) text db

@[nospecialize] def Gen.iso19111.json.create_from_user_input_with_init_rules {α : Type} [Num α] (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)) (rules : Gen.iso19111.json.InitRules) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) :=
  Gen.iso19111.json.create_from_user_input_with_init_rules.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) text db rules

@[nospecialize] def Gen.iso19111.json.create_from_user_input_with_optional_database {α : Type} [Num α] (text : String) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) (rules : Gen.iso19111.json.InitRules) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) :=
  Gen.iso19111.json.create_from_user_input_with_optional_database.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) text db rules

@[nospecialize] def Gen.iso19111.json.crs_from_authority_code {α : Type} [Num α] (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Crs α))) :=
  Gen.iso19111.json.crs_from_authority_code.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) text db

@[nospecialize] def Gen.iso19111.json.crs_from_init_text {α : Type} [Num α] (text : String) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) (rules : Gen.iso19111.json.InitRules) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) :=
  Gen.iso19111.json.crs_from_init_text.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) text db rules

@[nospecialize] def Gen.iso19111.json.crs_from_init_with_parameters {α : Type} [Num α] (text : String) (title : (Option String)) (crs : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) :=
  Gen.iso19111.json.crs_from_init_with_parameters.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) text title crs db

@[nospecialize] def Gen.iso19111.json.crs_from_urn {α : Type} [Num α] (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Crs α))) :=
  Gen.iso19111.json.crs_from_urn.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) text db

@[nospecialize] def Gen.iso19111.json.crs_from_urn_combination {α : Type} [Num α] (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) :=
  Gen.iso19111.json.crs_from_urn_combination.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) text db

@[nospecialize] def Gen.iso19111.json.crs_from_urn_derived {α : Type} [Num α] (parts : (Array String)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) :=
  Gen.iso19111.json.crs_from_urn_derived.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) parts db

@[nospecialize] def Gen.iso19111.json.crs_from_urn_part {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) (kind : String) (authority : String) (version : String) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) :=
  Gen.iso19111.json.crs_from_urn_part.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) db kind authority version code

@[nospecialize] def Gen.iso19111.json.crs_of_compound_name {α : Type} [Num α] (name : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Crs α))) :=
  Gen.iso19111.json.crs_of_compound_name.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) name db

@[nospecialize] def Gen.iso19111.json.datum_by_name {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) (name : String) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Datum α))) :=
  Gen.iso19111.json.datum_by_name.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) db name

@[nospecialize] def Gen.iso19111.json.ensemble_members_by_name {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) (name : String) : (Except Gen.iso19111.model.FactoryError (Array (Gen.iso19111.model.Datum α))) :=
  Gen.iso19111.json.ensemble_members_by_name.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) db name

@[nospecialize] def Gen.iso19111.json.implicit_compound {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) (first_factory : (Gen.iso19111.factory.AuthorityFactory α)) (first_code : String) (second_factory : (Gen.iso19111.factory.AuthorityFactory α)) (second_code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) :=
  Gen.iso19111.json.implicit_compound.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) db first_factory first_code second_factory second_code

@[nospecialize] def Gen.iso19111.json.import_json_object {α : Type} [Num α] (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.json.UserObject α)) :=
  Gen.iso19111.json.import_json_object.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) text db

@[nospecialize] def Gen.iso19111.json.import_ogc_crs_url {α : Type} [Num α] (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) :=
  Gen.iso19111.json.import_ogc_crs_url.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) text db

@[nospecialize] def Gen.iso19111.json.import_user_object {α : Type} [Num α] (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.json.UserObject α)) :=
  Gen.iso19111.json.import_user_object.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) text db

@[nospecialize] def Gen.iso19111.json.object_from_name {α : Type} [Num α] (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.json.UserObject α))) :=
  Gen.iso19111.json.object_from_name.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) text db

@[nospecialize] def Gen.iso19111.json.object_from_urn {α : Type} [Num α] (text : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.json.UserObject α))) :=
  Gen.iso19111.json.object_from_urn.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) text db

@[nospecialize] def Gen.iso19111.json.read_coordinate_metadata {α : Type} [Num α] (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.coordinate_metadata.CoordinateMetadata α)) :=
  Gen.iso19111.json.read_coordinate_metadata.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) object db

@[nospecialize] def Gen.iso19111.json.read_crs_object {α : Type} [Num α] (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) :=
  Gen.iso19111.json.read_crs_object.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) object db

@[nospecialize] def Gen.iso19111.json.read_crs_of_type {α : Type} [Num α] (type_name : String) (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Crs α))) :=
  Gen.iso19111.json.read_crs_of_type.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) type_name object db

@[nospecialize] def Gen.iso19111.json.read_derived {α : Type} [Num α] (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.niche.DerivedCRS α)) :=
  Gen.iso19111.json.read_derived.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) object db

@[nospecialize] def Gen.iso19111.json.read_derived_projected {α : Type} [Num α] (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.DerivedProjectedCRS α)) :=
  Gen.iso19111.json.read_derived_projected.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) object db

@[nospecialize] def Gen.iso19111.json.read_projected_crs {α : Type} [Num α] (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.ProjectedCRS α)) :=
  Gen.iso19111.json.read_projected_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) object db

@[nospecialize] def Gen.iso19111.json.read_user_conversion {α : Type} [Num α] (object : (Gen.crs_text.Object α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Conversion α)) :=
  Gen.iso19111.json.read_user_conversion.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) object db

@[nospecialize] def Gen.iso19111.json.read_user_object {α : Type} [Num α] (text : String) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) (rules : Gen.iso19111.json.InitRules) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.json.UserObject α)) :=
  Gen.iso19111.json.read_user_object.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) text db rules

@[nospecialize] def Gen.iso19111.json.search_object {α : Type} [Num α] (db : (Gen.iso19111.factory.DatabaseContext α)) (name : String) (mode : Gen.iso19111.factory.NameMatch) (types : (Array Gen.iso19111.factory.ObjectType)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.factory.AuthorityObject α))) :=
  Gen.iso19111.json.search_object.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) db name mode types

@[nospecialize] def Gen.iso19111.json.take_json_interpolation {α : Type} [Num α] (parameters : (Array (Gen.iso19111.model.Parameter α))) (db : (Gen.iso19111.factory.DatabaseContext α)) : ((Option (Gen.iso19111.model.Crs α)) × (Array (Gen.iso19111.model.Parameter α))) :=
  Gen.iso19111.json.take_json_interpolation.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) parameters db

@[nospecialize] def Gen.iso19111.json.typed_object {α : Type} [Num α] (factory : (Gen.iso19111.factory.AuthorityFactory α)) (kind : String) (code : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.json.UserObject α)) :=
  Gen.iso19111.json.typed_object.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) factory kind code

@[nospecialize] def Gen.iso19111.json.wkt_user_object {α : Type} [Num α] (text : String) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.json.UserObject α)) :=
  Gen.iso19111.json.wkt_user_object.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) text db

@[nospecialize] def Gen.iso19111.json_read.Reader.build_bound_crs {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.BoundCRS α) × (Gen.iso19111.json_read.Reader α))) :=
  Gen.iso19111.json_read.Reader.build_bound_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self object

@[nospecialize] def Gen.iso19111.json_read.Reader.build_compound_crs {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.CompoundCRS α) × (Gen.iso19111.json_read.Reader α))) :=
  Gen.iso19111.json_read.Reader.build_compound_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self object

@[nospecialize] def Gen.iso19111.json_read.Reader.build_concatenated {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.ConcatenatedOperation α) × (Gen.iso19111.json_read.Reader α))) :=
  Gen.iso19111.json_read.Reader.build_concatenated.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self object

@[nospecialize] def Gen.iso19111.json_read.Reader.build_crs {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (value : (Gen.crs_text.Value α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.Crs α) × (Gen.iso19111.json_read.Reader α))) :=
  Gen.iso19111.json_read.Reader.build_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self value

@[nospecialize] def Gen.iso19111.json_read.Reader.build_derived_crs {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.niche.DerivedCRS α) × (Gen.iso19111.json_read.Reader α))) :=
  Gen.iso19111.json_read.Reader.build_derived_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self object

@[nospecialize] def Gen.iso19111.json_read.Reader.build_derived_projected_crs {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.DerivedProjectedCRS α) × (Gen.iso19111.json_read.Reader α))) :=
  Gen.iso19111.json_read.Reader.build_derived_projected_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self object

@[nospecialize] def Gen.iso19111.json_read.Reader.build_ensemble {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.DatumEnsemble α)) :=
  Gen.iso19111.json_read.Reader.build_ensemble.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self object

@[nospecialize] def Gen.iso19111.json_read.Reader.build_ensemble_member {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (parent : (Gen.crs_text.Object α)) (member : (Gen.crs_text.Object α)) (has_ellipsoid : Bool) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Datum α)) :=
  Gen.iso19111.json_read.Reader.build_ensemble_member.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self parent member has_ellipsoid

@[nospecialize] def Gen.iso19111.json_read.Reader.build_geodetic_crs {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.GeodeticCRS α) × (Gen.iso19111.json_read.Reader α))) :=
  Gen.iso19111.json_read.Reader.build_geodetic_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self object

@[nospecialize] def Gen.iso19111.json_read.Reader.build_geodetic_datum_or_ensemble {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError (((Option (Gen.iso19111.model.GeodeticReferenceFrame α)) × (Option (Gen.iso19111.model.DatumEnsemble α))) × (Gen.iso19111.json_read.Reader α))) :=
  Gen.iso19111.json_read.Reader.build_geodetic_datum_or_ensemble.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self object

@[nospecialize] def Gen.iso19111.json_read.Reader.build_geographic_crs {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.GeographicCRS α) × (Gen.iso19111.json_read.Reader α))) :=
  Gen.iso19111.json_read.Reader.build_geographic_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self object

@[nospecialize] def Gen.iso19111.json_read.Reader.build_geoid_model {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.GeoidModel α) × (Gen.iso19111.json_read.Reader α))) :=
  Gen.iso19111.json_read.Reader.build_geoid_model.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self object

@[nospecialize] def Gen.iso19111.json_read.Reader.build_projected_crs {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.ProjectedCRS α) × (Gen.iso19111.json_read.Reader α))) :=
  Gen.iso19111.json_read.Reader.build_projected_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self object

@[nospecialize] def Gen.iso19111.json_read.Reader.build_transformation {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) (motion : Gen.iso19111.json_read.Motion) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.Transformation α) × (Gen.iso19111.json_read.Reader α))) :=
  Gen.iso19111.json_read.Reader.build_transformation.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self object motion

@[nospecialize] def Gen.iso19111.json_read.Reader.build_vertical_crs {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (object : (Gen.crs_text.Object α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.VerticalCRS α) × (Gen.iso19111.json_read.Reader α))) :=
  Gen.iso19111.json_read.Reader.build_vertical_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self object

@[nospecialize] def Gen.iso19111.json_read.Reader.create {α : Type} [Num α] (self : (Gen.iso19111.json_read.Reader α)) (value : (Gen.crs_text.Value α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.json_read.JsonObject α) × (Gen.iso19111.json_read.Reader α))) :=
  Gen.iso19111.json_read.Reader.create.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self value

@[nospecialize] def Gen.iso19111.json_read.create_object_from_json {α : Type} [Num α] (text : String) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.json_read.JsonObject α)) :=
  Gen.iso19111.json_read.create_object_from_json.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) text db

@[nospecialize] def Gen.iso19111.json_read.read_crs_value {α : Type} [Num α] (value : (Gen.crs_text.Value α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Option (Gen.iso19111.model.Crs α)) :=
  Gen.iso19111.json_read.read_crs_value.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) value db

@[nospecialize] def Gen.iso19111.model.CompoundCRS.create_lax_with_database {α : Type} [Num α] (name : String) (components : (Array (Gen.iso19111.model.Crs α))) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) :=
  Gen.iso19111.model.CompoundCRS.create_lax_with_database.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) name components db

@[nospecialize] def Gen.iso19111.model.ConcatenatedOperation.export_steps {α : Type} [Num α] (self : (Gen.iso19111.model.ConcatenatedOperation α)) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) :=
  Gen.iso19111.model.ConcatenatedOperation.export_steps.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self formatter

@[nospecialize] def Gen.iso19111.model.ConcatenatedOperation.export_to_proj_string {α : Type} [Num α] (self : (Gen.iso19111.model.ConcatenatedOperation α)) (lines : Gen.iso19111.pipeline.ProjLines) : (Except Gen.iso19111.model.FactoryError String) :=
  Gen.iso19111.model.ConcatenatedOperation.export_to_proj_string.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self lines

@[nospecialize] def Gen.iso19111.model.CoordinateOperation.export_to_proj_string_with_database {α : Type} [Num α] (self : (Gen.iso19111.model.CoordinateOperation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (lines : Gen.iso19111.pipeline.ProjLines) : (Except Gen.iso19111.model.FactoryError String) :=
  Gen.iso19111.model.CoordinateOperation.export_to_proj_string_with_database.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self db lines

@[nospecialize] def Gen.iso19111.model.CoordinateOperation.export_to_proj_string_with_tmerc {α : Type} [Num α] (self : (Gen.iso19111.model.CoordinateOperation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (lines : Gen.iso19111.pipeline.ProjLines) (tmerc : Gen.iso19111.pipeline.TmercExport) : (Except Gen.iso19111.model.FactoryError String) :=
  Gen.iso19111.model.CoordinateOperation.export_to_proj_string_with_tmerc.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self db lines tmerc

@[nospecialize] def Gen.iso19111.model.CoordinateOperation.reads_input_time {α : Type} [Num α] (self : (Gen.iso19111.model.CoordinateOperation α)) : Bool :=
  Gen.iso19111.model.CoordinateOperation.reads_input_time.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self

@[nospecialize] def Gen.iso19111.model.CoordinateOperation.requires_per_coordinate_input_time {α : Type} [Num α] (self : (Gen.iso19111.model.CoordinateOperation α)) : Bool :=
  Gen.iso19111.model.CoordinateOperation.requires_per_coordinate_input_time.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self

@[nospecialize] def Gen.iso19111.model.Crs.bound_to_wgs84 {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Crs α))) :=
  Gen.iso19111.model.Crs.bound_to_wgs84.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self db

@[nospecialize] def Gen.iso19111.model.Crs.create_bound_crs_to_wgs84_if_possible {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Gen.iso19111.model.Crs α) :=
  Gen.iso19111.model.Crs.create_bound_crs_to_wgs84_if_possible.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self db

@[nospecialize] def Gen.iso19111.model.Crs.demote_to_2d {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Gen.iso19111.model.Crs α) :=
  Gen.iso19111.model.Crs.demote_to_2d.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self db

@[nospecialize] def Gen.iso19111.model.Crs.promote_to_3d {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Gen.iso19111.model.Crs α) :=
  Gen.iso19111.model.Crs.promote_to_3d.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self db

@[nospecialize] def Gen.iso19111.model.Crs.promote_to_3d_as {α : Type} [Num α] (self : (Gen.iso19111.model.Crs α)) (name : String) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) (axis : (Gen.iso19111.model.Axis α)) : (Gen.iso19111.model.Crs α) :=
  Gen.iso19111.model.Crs.promote_to_3d_as.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self name db axis

@[nospecialize] def Gen.iso19111.model.DerivedProjectedCRS.demote_to_2d {α : Type} [Num α] (self : (Gen.iso19111.model.DerivedProjectedCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Gen.iso19111.model.DerivedProjectedCRS α) :=
  Gen.iso19111.model.DerivedProjectedCRS.demote_to_2d.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self db

@[nospecialize] def Gen.iso19111.model.DerivedProjectedCRS.promote_to_3d {α : Type} [Num α] (self : (Gen.iso19111.model.DerivedProjectedCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Gen.iso19111.model.DerivedProjectedCRS α) :=
  Gen.iso19111.model.DerivedProjectedCRS.promote_to_3d.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self db

@[nospecialize] def Gen.iso19111.model.GeographicCRS.demote_to_2d {α : Type} [Num α] (self : (Gen.iso19111.model.GeographicCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Gen.iso19111.model.GeographicCRS α) :=
  Gen.iso19111.model.GeographicCRS.demote_to_2d.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self db

@[nospecialize] def Gen.iso19111.model.GeographicCRS.promote_to_3d_with_axis {α : Type} [Num α] (self : (Gen.iso19111.model.GeographicCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) (axis : (Option (Gen.iso19111.model.Axis α))) : (Gen.iso19111.model.GeographicCRS α) :=
  Gen.iso19111.model.GeographicCRS.promote_to_3d_with_axis.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self db axis

@[nospecialize] def Gen.iso19111.model.GeographicCRS.promote_to_3d_with_db {α : Type} [Num α] (self : (Gen.iso19111.model.GeographicCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Gen.iso19111.model.GeographicCRS α) :=
  Gen.iso19111.model.GeographicCRS.promote_to_3d_with_db.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self db

@[nospecialize] def Gen.iso19111.model.ProjectedCRS.demote_to_2d {α : Type} [Num α] (self : (Gen.iso19111.model.ProjectedCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Gen.iso19111.model.ProjectedCRS α) :=
  Gen.iso19111.model.ProjectedCRS.demote_to_2d.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self db

@[nospecialize] def Gen.iso19111.model.ProjectedCRS.promote_to_3d {α : Type} [Num α] (self : (Gen.iso19111.model.ProjectedCRS α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Gen.iso19111.model.ProjectedCRS α) :=
  Gen.iso19111.model.ProjectedCRS.promote_to_3d.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self db

@[nospecialize] def Gen.iso19111.model.Transformation.export_steps {α : Type} [Num α] (self : (Gen.iso19111.model.Transformation α)) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) :=
  Gen.iso19111.model.Transformation.export_steps.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self formatter

@[nospecialize] def Gen.iso19111.model.Transformation.export_to_proj_string {α : Type} [Num α] (self : (Gen.iso19111.model.Transformation α)) (lines : Gen.iso19111.pipeline.ProjLines) : (Except Gen.iso19111.model.FactoryError String) :=
  Gen.iso19111.model.Transformation.export_to_proj_string.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self lines

@[nospecialize] def Gen.iso19111.model.lax_geographic_pair {α : Type} [Num α] (first : (Gen.iso19111.model.Crs α)) (second : (Gen.iso19111.model.Crs α)) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Crs α))) :=
  Gen.iso19111.model.lax_geographic_pair.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) first second db

@[nospecialize] def Gen.iso19111.projstring.create_crs_from_proj_string {α : Type} [Num α] (definition : String) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) :=
  Gen.iso19111.projstring.create_crs_from_proj_string.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) definition

@[nospecialize] def Gen.iso19111.projstring.create_crs_from_proj_string_with_database {α : Type} [Num α] (definition : String) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) :=
  Gen.iso19111.projstring.create_crs_from_proj_string_with_database.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) definition db

@[nospecialize] def Gen.iso19111.projstring.crs_from_proj_string {α : Type} [Num α] (definition : String) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Except Gen.iso19111.model.FactoryError (Gen.iso19111.model.Crs α)) :=
  Gen.iso19111.projstring.crs_from_proj_string.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) definition db

@[nospecialize] def Gen.iso19111.projstring.keys_read_by_proj {α : Type} [Num α] (definition : String) (tokens : (Array (String × String))) : (Array (String × String)) :=
  Gen.iso19111.projstring.keys_read_by_proj.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) definition tokens

@[nospecialize] def Gen.iso19111.projstring.proj_string_refusal {α : Type} [Num α] (definition : String) : (Option (Int × String)) :=
  Gen.iso19111.projstring.proj_string_refusal.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) definition

@[nospecialize] def Gen.iso19111.select.characteristics {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) (db : (Gen.iso19111.factory.DatabaseContext α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (availability : Gen.iso19111.factory.GridAvailabilityUse) (names : Gen.iso19111.factory.AlternativeGridNames) (extents : (Gen.iso19111.factory.SortExtents α)) : (Gen.iso19111.select.Characteristics α) :=
  Gen.iso19111.select.characteristics.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) operation db source target availability names extents

@[nospecialize] def Gen.iso19111.select.export' {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (db : (Gen.iso19111.factory.DatabaseContext α)) : (Except Gen.iso19111.model.FactoryError String) :=
  Gen.iso19111.select.export'.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) operation source target db

@[nospecialize] def Gen.iso19111.select.sort_candidates {α : Type} [Num α] (operations : (Array (Gen.iso19111.model.CoordinateOperation α))) (db : (Gen.iso19111.factory.DatabaseContext α)) (source : (Gen.iso19111.model.Crs α)) (target : (Gen.iso19111.model.Crs α)) (availability : Gen.iso19111.factory.GridAvailabilityUse) (names : Gen.iso19111.factory.AlternativeGridNames) (extents : (Gen.iso19111.factory.SortExtents α)) : (Array (Gen.iso19111.model.CoordinateOperation α)) :=
  Gen.iso19111.select.sort_candidates.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) operations db source target availability names extents

@[nospecialize] def Gen.iso19111.transform_export.export_forward {α : Type} [Num α] (operation : (Gen.iso19111.model.Transformation α)) (source : (Option (Gen.iso19111.model.Crs α))) (target : (Option (Gen.iso19111.model.Crs α))) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) :=
  Gen.iso19111.transform_export.export_forward.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) operation source target formatter

@[nospecialize] def Gen.iso19111.transform_export.export_operation_steps {α : Type} [Num α] (operation : (Gen.iso19111.model.CoordinateOperation α)) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) :=
  Gen.iso19111.transform_export.export_operation_steps.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) operation formatter

@[nospecialize] def Gen.iso19111.transform_export.export_proj_based {α : Type} [Num α] (proj_based : (Gen.iso19111.model.ProjBased α)) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) :=
  Gen.iso19111.transform_export.export_proj_based.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) proj_based formatter

@[nospecialize] def Gen.iso19111.transform_export.geographic3d_velocity_grid {α : Type} [Num α] (operation : (Gen.iso19111.model.Transformation α)) (source : (Option (Gen.iso19111.model.Crs α))) (target : (Option (Gen.iso19111.model.Crs α))) (formatter : Gen.iso19111.pipeline.PipelineFormatter) : (Except Gen.iso19111.model.FactoryError Gen.iso19111.pipeline.PipelineFormatter) :=
  Gen.iso19111.transform_export.geographic3d_velocity_grid.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) operation source target formatter

@[nospecialize] def Gen.iso19111.transform_export.saves_horizontal_coordinates {α : Type} [Num α] (proj_based : (Gen.iso19111.model.ProjBased α)) : Bool :=
  Gen.iso19111.transform_export.saves_horizontal_coordinates.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) proj_based

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.base_projected_cs {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Option (Gen.iso19111.model.CoordinateSystem α)) × (Gen.iso19111.wkt_import.WktParser α))) :=
  Gen.iso19111.wkt_import.WktParser.base_projected_cs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self node

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.build_bound {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) :=
  Gen.iso19111.wkt_import.WktParser.build_bound.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self node

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.build_compound {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) :=
  Gen.iso19111.wkt_import.WktParser.build_compound.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self node

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.build_concatenated {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.ConcatenatedOperation α) × (Gen.iso19111.wkt_import.WktParser α))) :=
  Gen.iso19111.wkt_import.WktParser.build_concatenated.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self node

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.build_conversion {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) (linear : (Gen.iso19111.model.UnitOfMeasure α)) (angular : (Gen.iso19111.model.UnitOfMeasure α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.Conversion α) × (Gen.iso19111.wkt_import.WktParser α))) :=
  Gen.iso19111.wkt_import.WktParser.build_conversion.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self node linear angular

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.build_coordinate_metadata {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) :=
  Gen.iso19111.wkt_import.WktParser.build_coordinate_metadata.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self node

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.build_derived_geodetic {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) :=
  Gen.iso19111.wkt_import.WktParser.build_derived_geodetic.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self node

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.build_derived_projected {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) :=
  Gen.iso19111.wkt_import.WktParser.build_derived_projected.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self node

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.build_derived_vertical {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) :=
  Gen.iso19111.wkt_import.WktParser.build_derived_vertical.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self node

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.build_engineering_object {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) :=
  Gen.iso19111.wkt_import.WktParser.build_engineering_object.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self node

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.build_from_wkt {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (wkt : String) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) :=
  Gen.iso19111.wkt_import.WktParser.build_from_wkt.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self wkt

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.build_geodetic_crs {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) :=
  Gen.iso19111.wkt_import.WktParser.build_geodetic_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self node

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.build_object {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) :=
  Gen.iso19111.wkt_import.WktParser.build_object.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self node

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.build_parametric_object {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) :=
  Gen.iso19111.wkt_import.WktParser.build_parametric_object.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self node

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.build_projected {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) :=
  Gen.iso19111.wkt_import.WktParser.build_projected.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self node

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.build_temporal_object {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) :=
  Gen.iso19111.wkt_import.WktParser.build_temporal_object.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self node

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.build_transformation {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.Transformation α) × (Gen.iso19111.wkt_import.WktParser α))) :=
  Gen.iso19111.wkt_import.WktParser.build_transformation.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self node

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.build_wkt1_projection {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) (projection : Gen.iso19111.wkt_import.WktNode) (linear : (Gen.iso19111.model.UnitOfMeasure α)) (angular : (Gen.iso19111.model.UnitOfMeasure α)) (surface : Gen.iso19111.esri_parammap.ReferenceSurface) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.Conversion α) × (Gen.iso19111.wkt_import.WktParser α))) :=
  Gen.iso19111.wkt_import.WktParser.build_wkt1_projection.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self node projection linear angular surface

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.conversion_from_proj4_extension {α : Type} [Num α] (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Conversion α))) :=
  Gen.iso19111.wkt_import.WktParser.conversion_from_proj4_extension.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) node

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.create_from_wkt {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (wkt : String) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) :=
  Gen.iso19111.wkt_import.WktParser.create_from_wkt.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self wkt

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.deriving_conversion {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.Conversion α) × (Gen.iso19111.wkt_import.WktParser α))) :=
  Gen.iso19111.wkt_import.WktParser.deriving_conversion.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self node

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.finish_vertical {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (vertical : (Gen.iso19111.model.VerticalCRS α)) : ((Gen.iso19111.model.Crs α) × (Gen.iso19111.wkt_import.WktParser α)) :=
  Gen.iso19111.wkt_import.WktParser.finish_vertical.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self vertical

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.geocentric_cs_of_base_id {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) : ((Option (Gen.iso19111.model.CoordinateSystem α)) × (Gen.iso19111.wkt_import.WktParser α)) :=
  Gen.iso19111.wkt_import.WktParser.geocentric_cs_of_base_id.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self node

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.projected_bound {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) (props : (Gen.iso19111.wkt_import.Props α)) (bound : (Gen.iso19111.model.BoundCRS α)) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.wkt_import.WktObject α) × (Gen.iso19111.wkt_import.WktParser α))) :=
  Gen.iso19111.wkt_import.WktParser.projected_bound.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self node props bound

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.reconcile_geographic_id {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (crs : (Gen.iso19111.model.GeographicCRS α)) (node : Gen.iso19111.wkt_import.WktNode) : ((Gen.iso19111.wkt_import.WktParser α) × (Gen.iso19111.model.GeographicCRS α)) :=
  Gen.iso19111.wkt_import.WktParser.reconcile_geographic_id.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self crs node

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.take_interpolation_crs {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (parameters : (Array (Gen.iso19111.model.Parameter α))) : ((Option (Gen.iso19111.model.Crs α)) × (Array (Gen.iso19111.model.Parameter α))) :=
  Gen.iso19111.wkt_import.WktParser.take_interpolation_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self parameters

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.vertical_grid_hub {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) : (Gen.iso19111.model.GeographicCRS α) :=
  Gen.iso19111.wkt_import.WktParser.vertical_grid_hub.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self

@[nospecialize] def Gen.iso19111.wkt_import.WktParser.wrapped_crs {α : Type} [Num α] (self : (Gen.iso19111.wkt_import.WktParser α)) (node : Gen.iso19111.wkt_import.WktNode) (keyword : String) : (Except Gen.iso19111.model.FactoryError ((Gen.iso19111.model.Crs α) × (Gen.iso19111.wkt_import.WktParser α))) :=
  Gen.iso19111.wkt_import.WktParser.wrapped_crs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) self node keyword

@[nospecialize] def Gen.iso19111.wkt_import.derived_geographic_from_extension {α : Type} [Num α] (proj4 : String) : (Option (Gen.iso19111.model.Crs α)) :=
  Gen.iso19111.wkt_import.derived_geographic_from_extension.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) proj4

@[nospecialize] def Gen.iso19111.wkt_import.lax_compd_cs {α : Type} [Num α] (name : String) (components : (Array (Gen.iso19111.model.Crs α))) (db : (Option (Gen.iso19111.factory.DatabaseContext α))) : (Except Gen.iso19111.model.FactoryError (Option (Gen.iso19111.model.Crs α))) :=
  Gen.iso19111.wkt_import.lax_compd_cs.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) name components db

@[nospecialize] def Gen.projections.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) :=
  Gen.projections.build.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) name params frame

@[nospecialize] def Gen.projections.interrupted.base_step {α : Type} [Num α] (name : String) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) :=
  Gen.projections.interrupted.base_step.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) name frame

@[nospecialize] def Gen.projections.interrupted.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) :=
  Gen.projections.interrupted.build.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) name params frame

@[nospecialize] def Gen.projections.interrupted.tmerc_step {α : Type} [Num α] (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Gen.engine.Step α)) :=
  Gen.projections.interrupted.tmerc_step.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) frame

@[nospecialize] def Gen.projections.ob_tran.build {α : Type} [Num α] (name : String) (params : Gen.engine.Params) (frame : (Gen.engine.Frame α)) : (Except Gen.engine.CreateError (Option (Gen.engine.Step α))) :=
  Gen.projections.ob_tran.build.once (α := α) (Gen.crs.ignf_definition.deep (α := α) Rs.loopFuel) name params frame

@[nospecialize] def Gen.crs.has_horizontal_component {α : Type} [Num α] (code : Int) : Bool := Id.run do
  let .ok db := Gen.iso19111.factory.DatabaseContext.create (α := α)
    | return false
  return match (Gen.iso19111.json.create_from_user_input (α := α)) ("EPSG:" ++ (toString code)) db with | .ok (Gen.iso19111.model.Crs.Compound compound) => (if ((match Rs.getO (Gen.iso19111.model.CompoundCRS.components' (α := α) compound) 0 with | some (Gen.iso19111.model.Crs.Projected _) | some (Gen.iso19111.model.Crs.Geographic _) => true | _ => false) = true) then true else (match (Gen.iso19111.json.create_from_user_input (α := α)) ("EPSG:" ++ (toString code)) db with | _ => false)) | _ => (match (Gen.iso19111.json.create_from_user_input (α := α)) ("EPSG:" ++ (toString code)) db with | _ => false)

@[nospecialize] def Gen.crs.check_epsg {α : Type} [Num α] (code : Int) : (Except Gen.proj.ProjCreateError Unit) := do
  let mut t'1 : (Gen.crs.Loaded α) := default
  match ((Gen.projdb.with_db (α := α)) (fun (connection : (Gen.outside.Connection α)) => (Gen.crs.load_crs (α := α)) connection code) : (Except Gen.projdb.DbFail (Gen.crs.Loaded α))) with
  | .ok loaded =>
    t'1 := loaded
  | .error error =>
    if ((Gen.crs.has_horizontal_component (α := α)) code) = true then
      return ()
    else
      throw ((Gen.crs.db_fail (α := α)) error)
  let loaded := t'1
  let t'2 ← Except.mapError (Gen.crs.create_error (α := α)) ((Gen.engine.Operation.create (α := α)) loaded.definition)
  let op := t'2
  let t'3 := loaded.kind
  match t'3 with
  | Gen.crs.LoadedKind.Geographic | Gen.crs.LoadedKind.Geocentric =>
    return ()
  | Gen.crs.LoadedKind.Projected =>
    if (((Gen.engine.Operation.angular_input (α := α) op false) = true) ∧ (¬ ((Gen.engine.Operation.angular_output (α := α) op false) = true))) then
      return ()
    else
      match t'3 with
      | Gen.crs.LoadedKind.Projected =>
        throw (Gen.proj.ProjCreateError.ProjError ("EPSG:" ++ (toString code) ++ " is not a projected CRS"))
      | _ =>
        throw default
  | _ =>
    match t'3 with
    | Gen.crs.LoadedKind.Projected =>
      throw (Gen.proj.ProjCreateError.ProjError ("EPSG:" ++ (toString code) ++ " is not a projected CRS"))
    | _ =>
      throw default

@[nospecialize] def Gen.crs.check_topocentric {α : Type} [Num α] (definition : String) : (Except Gen.proj.ProjCreateError Unit) := do
  let mut ellipsoid : (Array String) := #[]
  let mut origin : (Array String) := #[]
  for token in Rs.words definition do
    let bare := Rs.trimStartMatches token (Rs.pChar '+')
    if ((Rs.startsWith bare (Rs.pStr "proj=")) = true) ∨ (bare = "type=crs") then
      continue
    if ((Gen.crs.is_ellipsoid_key (α := α)) bare) = true then
      ellipsoid := ellipsoid.push token
    else
      origin := origin.push token
  let pipeline := "+proj=pipeline " ++ (Rs.join ellipsoid " ") ++ " +step +proj=cart +step +proj=topocentric " ++ (Rs.join origin " ")
  let t'1 ← Except.mapError (Gen.crs.create_error (α := α)) ((Gen.engine.Operation.create (α := α)) pipeline)
  return ()

@[nospecialize] def Gen.crs.check_proj {α : Type} [Num α] (definition : String) : (Except Gen.proj.ProjCreateError Unit) := do
  if (Rs.contains definition (Rs.pStr "proj=pipeline")) = true then
    throw (Gen.proj.ProjCreateError.ProjError "a pipeline is not a CRS")
  if ((Gen.crs.is_topocentric_crs (α := α)) definition) = true then
    return (← (Gen.crs.check_topocentric (α := α)) definition)
  let t'1 ← Except.mapError (Gen.crs.create_error (α := α)) ((Gen.engine.Operation.create (α := α)) definition)
  let op := t'1
  let is_crs := ((((((Rs.contains definition (Rs.pStr "proj=cart")) || (Rs.contains definition (Rs.pStr "proj=geocent"))) || (Rs.contains definition (Rs.pStr "proj=longlat"))) || (Rs.contains definition (Rs.pStr "proj=latlong"))) || (Rs.contains definition (Rs.pStr "proj=latlon"))) || (Rs.contains definition (Rs.pStr "proj=lonlat"))) || ((Gen.engine.Operation.angular_input (α := α) op false) && (!(Gen.engine.Operation.angular_output (α := α) op false)))
  if is_crs = true then
    return ()
  else
    throw (Gen.proj.ProjCreateError.ProjError ("`" ++ definition ++ "` is not a geographic, projected, or geocentric CRS"))

@[nospecialize] def Gen.crs.check_crs {α : Type} [Num α] (text : String) : (Except Gen.proj.ProjCreateError Unit) := do
  let text'1 := Rs.trim text
  match (Gen.crs.authority_code (α := α)) text'1 with
  | some code =>
    return (← (Gen.crs.check_epsg (α := α)) code)
  | _ =>
    pure ()
  if (Rs.contains text'1 (Rs.pStr "proj=")) = true then
    return (← (Gen.crs.check_proj (α := α)) text'1)
  throw (Gen.proj.ProjCreateError.ProjError ("unknown CRS `" ++ text'1 ++ "`"))

@[nospecialize] def Gen.crs.user_crs {α : Type} [Num α] (text : String) : (Except Gen.proj.ProjCreateError (Gen.iso19111.model.Crs α)) := do
  let t'1 ← Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => Gen.proj.ProjCreateError.ProjError ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "")) (Gen.iso19111.factory.DatabaseContext.create (α := α))
  let db := t'1
  Except.mapError (fun (error : Gen.iso19111.model.FactoryError) => Gen.proj.ProjCreateError.ProjError ((Gen.iso19111.model.FactoryError.fmt (α := α) error "").toOption.getD "")) ((Gen.iso19111.json.create_from_user_input (α := α)) text db)

@[nospecialize] def Gen.crs.check_readable {α : Type} [Num α] (text : String) : (Except Gen.proj.ProjCreateError Unit) :=
  Except.map (fun (_ : (Gen.iso19111.model.Crs α)) => ()) ((Gen.crs.user_crs (α := α)) text)

end ProjModel
