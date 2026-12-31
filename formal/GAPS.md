# What the Lean model leaves out, and who checks it

Written by `formal/gaps.py`; do not edit. The Lean proofs are about real numbers and integers without a bound, with a default
value for a bad index and fuel for a loop. Kani runs the Rust itself, bit by bit, for every input of a bounded size; Verus proves it at any
size. Both refuse an index out of an array and an integer overflow. The bounds of each proof are in
`kani/proofs-*.tsv` and `verus/proofs-*.tsv`.

| | All | Checked by Kani or Verus |
|---|---|---|
| Functions of `src/` | 6307 | 818 (661 Kani, 229 Verus) |
| Indices that a test of the length, or a search in the text, keeps inside (`sites.tsv`) | 744 | 744 |
| Columns read from an SQL answer: the query gives them (`columns.tsv`) | 479 | 479 |
| Functions with another index that can leave its array | 314 | 131 |
| … such indices | 875 | 428 |
| Operations that a test of the length keeps from overflowing (`sites.tsv`) | 163 | 163 |
| Functions with another operation that can overflow | 368 | 192 |
| … such operations | 1008 | 647 |
| … of which add 1 to a counter | 362 | 216 |
| Functions with a loop without a fixed count | 156 | 85 |
| … the others, read one by one: what ends each is in `loops.tsv` | 71 | 0 |

301 lines of Kani harnesses, 79 lines of Verus proofs. What a `&mut` holds after a failure: `lost.tsv`.

| File | Functions | Checked | With an index | Checked | With integers | Checked | With a loop | Checked |
|---|---|---|---|---|---|---|---|---|
| `src/angle.rs` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/api/transformer.rs` | 27 | 4 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/bin/bench.rs` | 17 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| `src/bin/cct.rs` | 17 | 1 | 2 | 0 | 3 | 1 | 2 | 0 |
| `src/bin/cs2cs.rs` | 119 | 5 | 10 | 1 | 12 | 2 | 9 | 2 |
| `src/bin/gie.rs` | 5 | 0 | 1 | 0 | 2 | 0 | 1 | 0 |
| `src/bin/gpu_bench.rs` | 11 | 0 | 3 | 0 | 0 | 0 | 1 | 0 |
| `src/bin/proj-rs.rs` | 4 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| `src/bin/projsync.rs` | 11 | 0 | 0 | 0 | 0 | 0 | 1 | 0 |
| `src/bin/support/dms.rs` | 11 | 0 | 1 | 0 | 2 | 0 | 1 | 0 |
| `src/bin/support/geod_cli.rs` | 28 | 2 | 5 | 1 | 5 | 1 | 3 | 1 |
| `src/bin/support/proj_cli.rs` | 24 | 2 | 6 | 2 | 4 | 1 | 3 | 1 |
| `src/bin/support/proj_monitor.rs` | 7 | 0 | 2 | 0 | 2 | 0 | 1 | 0 |
| `src/bin/support/serve.rs` | 53 | 0 | 3 | 0 | 6 | 0 | 3 | 0 |
| `src/compat.rs` | 2 | 0 | 0 | 0 | 1 | 0 | 0 | 0 |
| `src/crs.rs` | 59 | 0 | 2 | 0 | 2 | 0 | 1 | 0 |
| `src/crs_text.rs` | 56 | 20 | 9 | 7 | 15 | 14 | 10 | 9 |
| `src/dms.rs` | 16 | 5 | 4 | 4 | 5 | 3 | 3 | 3 |
| `src/ellipsoid.rs` | 14 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/engine.rs` | 228 | 32 | 8 | 4 | 5 | 2 | 2 | 2 |
| `src/fmath.rs` | 7 | 3 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/geodesic.rs` | 89 | 13 | 12 | 9 | 19 | 10 | 2 | 1 |
| `src/gie.rs` | 20 | 0 | 2 | 0 | 2 | 0 | 2 | 0 |
| `src/gpu/array.rs` | 8 | 0 | 2 | 0 | 3 | 0 | 1 | 0 |
| `src/gpu/device.rs` | 53 | 0 | 3 | 0 | 8 | 0 | 1 | 0 |
| `src/gpu/shader.rs` | 9 | 0 | 1 | 0 | 2 | 0 | 0 | 0 |
| `src/grid_info.rs` | 12 | 0 | 0 | 0 | 3 | 0 | 0 | 0 |
| `src/height_axis.rs` | 2 | 1 | 1 | 0 | 1 | 0 | 0 | 0 |
| `src/info.rs` | 11 | 0 | 1 | 0 | 0 | 0 | 1 | 0 |
| `src/iso19111/alternatives.rs` | 36 | 1 | 2 | 0 | 0 | 0 | 0 | 0 |
| `src/iso19111/alternatives_index.rs` | 5 | 2 | 2 | 0 | 2 | 0 | 0 | 0 |
| `src/iso19111/bound.rs` | 30 | 0 | 1 | 0 | 1 | 0 | 0 | 0 |
| `src/iso19111/bound_ops.rs` | 24 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| `src/iso19111/buildop.rs` | 164 | 0 | 3 | 0 | 2 | 0 | 0 | 0 |
| `src/iso19111/compound.rs` | 81 | 0 | 1 | 0 | 0 | 0 | 1 | 0 |
| `src/iso19111/crs_ops.rs` | 32 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| `src/iso19111/derived.rs` | 7 | 0 | 1 | 0 | 1 | 0 | 1 | 0 |
| `src/iso19111/equiv.rs` | 125 | 6 | 2 | 0 | 4 | 4 | 1 | 1 |
| `src/iso19111/esri_parammap.rs` | 25 | 0 | 4 | 0 | 1 | 0 | 0 | 0 |
| `src/iso19111/factory.rs` | 370 | 0 | 9 | 0 | 8 | 0 | 4 | 0 |
| `src/iso19111/geodetic_ops.rs` | 31 | 0 | 0 | 0 | 1 | 0 | 1 | 0 |
| `src/iso19111/identify.rs` | 61 | 2 | 6 | 0 | 1 | 0 | 0 | 0 |
| `src/iso19111/insert.rs` | 41 | 0 | 0 | 0 | 5 | 0 | 0 | 0 |
| `src/iso19111/introsort.rs` | 12 | 12 | 5 | 5 | 9 | 9 | 8 | 8 |
| `src/iso19111/json.rs` | 160 | 1 | 5 | 0 | 7 | 0 | 0 | 0 |
| `src/iso19111/json_read.rs` | 61 | 1 | 1 | 0 | 1 | 0 | 0 | 0 |
| `src/iso19111/model.rs` | 390 | 5 | 1 | 0 | 0 | 0 | 0 | 0 |
| `src/iso19111/pipeline.rs` | 77 | 0 | 11 | 0 | 12 | 0 | 3 | 0 |
| `src/iso19111/projstring.rs` | 174 | 0 | 4 | 0 | 1 | 0 | 0 | 0 |
| `src/iso19111/search_cache.rs` | 11 | 0 | 0 | 0 | 2 | 0 | 0 | 0 |
| `src/iso19111/select.rs` | 65 | 1 | 1 | 0 | 1 | 0 | 0 | 0 |
| `src/iso19111/suggest.rs` | 9 | 2 | 1 | 0 | 0 | 0 | 0 | 0 |
| `src/iso19111/transform_export.rs` | 122 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| `src/iso19111/wkt.rs` | 135 | 0 | 3 | 0 | 5 | 0 | 2 | 0 |
| `src/iso19111/wkt/niche.rs` | 18 | 0 | 0 | 0 | 0 | 0 | 2 | 0 |
| `src/iso19111/wkt_grammar/mod.rs` | 15 | 9 | 1 | 0 | 7 | 6 | 3 | 2 |
| `src/iso19111/wkt_grammar/wkt1.rs` | 1 | 1 | 0 | 0 | 1 | 1 | 1 | 1 |
| `src/iso19111/wkt_grammar/wkt2.rs` | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 |
| `src/iso19111/wkt_import.rs` | 177 | 3 | 23 | 3 | 13 | 2 | 3 | 2 |
| `src/lcc.rs` | 14 | 5 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/merc.rs` | 16 | 5 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/network.rs` | 92 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/network_builtin.rs` | 11 | 0 | 0 | 0 | 0 | 0 | 1 | 0 |
| `src/network_cache.rs` | 26 | 2 | 1 | 0 | 1 | 0 | 1 | 0 |
| `src/network_chunks.rs` | 37 | 7 | 3 | 3 | 3 | 2 | 1 | 1 |
| `src/network_download.rs` | 12 | 3 | 0 | 0 | 1 | 1 | 1 | 1 |
| `src/network_http.rs` | 20 | 1 | 2 | 1 | 2 | 1 | 2 | 1 |
| `src/proj.rs` | 117 | 7 | 1 | 0 | 1 | 0 | 0 | 0 |
| `src/proj/bounds.rs` | 16 | 5 | 6 | 4 | 4 | 4 | 1 | 1 |
| `src/proj/convert_iter.rs` | 3 | 0 | 1 | 0 | 2 | 0 | 1 | 0 |
| `src/proj_iso.rs` | 54 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/proj_words.rs` | 4 | 0 | 1 | 0 | 1 | 0 | 3 | 0 |
| `src/projdb.rs` | 26 | 0 | 0 | 0 | 2 | 0 | 0 | 0 |
| `src/projdb_pages.rs` | 23 | 7 | 3 | 2 | 10 | 7 | 1 | 1 |
| `src/projections/adams.rs` | 12 | 8 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/aea.rs` | 3 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/aeqd.rs` | 9 | 5 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/affine.rs` | 27 | 13 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/airocean.rs` | 12 | 3 | 4 | 2 | 0 | 0 | 0 | 0 |
| `src/projections/airy.rs` | 4 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/axisswap.rs` | 9 | 2 | 3 | 2 | 1 | 0 | 0 | 0 |
| `src/projections/bipc.rs` | 8 | 2 | 0 | 0 | 1 | 0 | 1 | 0 |
| `src/projections/bonne.rs` | 3 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/calcofi.rs` | 12 | 5 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/cart_batch.rs` | 8 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/cass.rs` | 5 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/ccon.rs` | 4 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/cea.rs` | 4 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/chamb.rs` | 8 | 6 | 2 | 1 | 2 | 1 | 0 | 0 |
| `src/projections/classic_batch.rs` | 4 | 4 | 1 | 1 | 0 | 0 | 0 | 0 |
| `src/projections/col_urban.rs` | 6 | 4 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/conversions.rs` | 61 | 21 | 1 | 1 | 2 | 2 | 0 | 0 |
| `src/projections/datum_ops.rs` | 38 | 14 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/ellip.rs` | 8 | 6 | 0 | 0 | 1 | 1 | 1 | 1 |
| `src/projections/eqc.rs` | 3 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/eqdc.rs` | 3 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/failure_log.rs` | 5 | 0 | 2 | 0 | 1 | 0 | 0 | 0 |
| `src/projections/generic_inverse.rs` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/geos.rs` | 4 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/gnom.rs` | 6 | 2 | 0 | 0 | 0 | 0 | 1 | 0 |
| `src/projections/gridshift/geotiff/coded.rs` | 6 | 4 | 0 | 0 | 1 | 1 | 0 | 0 |
| `src/projections/gridshift/geotiff/gdal.rs` | 3 | 1 | 2 | 1 | 2 | 1 | 1 | 1 |
| `src/projections/gridshift/geotiff/georef.rs` | 2 | 0 | 0 | 0 | 1 | 0 | 1 | 0 |
| `src/projections/gridshift/geotiff/ifd.rs` | 3 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/gridshift/geotiff/mod.rs` | 6 | 0 | 0 | 0 | 0 | 0 | 2 | 0 |
| `src/projections/gridshift/geotiff/samples.rs` | 20 | 4 | 0 | 0 | 3 | 3 | 0 | 0 |
| `src/projections/gridshift/geotiff/tags.rs` | 7 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/gridshift/mod.rs` | 138 | 38 | 14 | 8 | 15 | 14 | 4 | 2 |
| `src/projections/gridshift/ntv1.rs` | 6 | 5 | 4 | 4 | 1 | 1 | 0 | 0 |
| `src/projections/gridshift/ntv2.rs` | 9 | 4 | 5 | 3 | 2 | 2 | 0 | 0 |
| `src/projections/gridshift/public.rs` | 47 | 2 | 1 | 1 | 1 | 1 | 0 | 0 |
| `src/projections/gridshift/tiles.rs` | 33 | 10 | 0 | 0 | 10 | 7 | 1 | 1 |
| `src/projections/guyou.rs` | 7 | 5 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/healpix.rs` | 16 | 13 | 2 | 2 | 3 | 3 | 0 | 0 |
| `src/projections/helmert_batch.rs` | 8 | 1 | 2 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/hourglass.rs` | 5 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/imw_p.rs` | 6 | 2 | 0 | 0 | 1 | 0 | 1 | 0 |
| `src/projections/interrupt.rs` | 25 | 21 | 9 | 9 | 2 | 2 | 0 | 0 |
| `src/projections/interrupted.rs` | 23 | 4 | 2 | 0 | 1 | 0 | 0 | 0 |
| `src/projections/krovak.rs` | 6 | 4 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/labrd.rs` | 4 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/laea.rs` | 9 | 7 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/lagrng.rs` | 4 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/lcca.rs` | 4 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/legacy.rs` | 30 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/misc.rs` | 20 | 18 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/mod_ster.rs` | 10 | 5 | 2 | 2 | 2 | 2 | 1 | 1 |
| `src/projections/models/defmodel.rs` | 106 | 4 | 2 | 1 | 3 | 2 | 1 | 1 |
| `src/projections/models/deformation.rs` | 23 | 4 | 1 | 0 | 3 | 2 | 1 | 0 |
| `src/projections/models/deformation_generic.rs` | 4 | 0 | 2 | 0 | 1 | 0 | 0 | 0 |
| `src/projections/models/grid.rs` | 14 | 6 | 0 | 0 | 6 | 6 | 0 | 0 |
| `src/projections/models/grid_tiff.rs` | 16 | 11 | 5 | 3 | 11 | 8 | 2 | 1 |
| `src/projections/models/horner.rs` | 20 | 11 | 6 | 5 | 5 | 5 | 5 | 5 |
| `src/projections/models/inflate.rs` | 10 | 10 | 4 | 4 | 7 | 7 | 4 | 4 |
| `src/projections/models/json.rs` | 18 | 11 | 0 | 0 | 7 | 7 | 5 | 5 |
| `src/projections/models/tinshift.rs` | 33 | 10 | 1 | 1 | 4 | 4 | 0 | 0 |
| `src/projections/more.rs` | 21 | 14 | 0 | 0 | 3 | 2 | 3 | 1 |
| `src/projections/nkg.rs` | 46 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/nsper.rs` | 15 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/nzmg.rs` | 15 | 6 | 3 | 3 | 3 | 3 | 1 | 1 |
| `src/projections/ocea.rs` | 4 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/oea.rs` | 6 | 4 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/omerc.rs` | 5 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/ortho.rs` | 9 | 3 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/patterson.rs` | 4 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/peirce.rs` | 17 | 10 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/plan.rs` | 16 | 7 | 4 | 3 | 2 | 2 | 0 | 0 |
| `src/projections/polyhedral.rs` | 48 | 29 | 6 | 3 | 3 | 2 | 1 | 0 |
| `src/projections/qsc.rs` | 8 | 6 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/robin.rs` | 6 | 2 | 2 | 1 | 1 | 0 | 1 | 0 |
| `src/projections/rouss.rs` | 7 | 3 | 2 | 2 | 2 | 2 | 2 | 2 |
| `src/projections/s2.rs` | 20 | 11 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/sch.rs` | 8 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/simple.rs` | 40 | 37 | 0 | 0 | 0 | 0 | 1 | 1 |
| `src/projections/som.rs` | 8 | 3 | 0 | 0 | 2 | 0 | 3 | 1 |
| `src/projections/sphere2.rs` | 56 | 46 | 0 | 0 | 8 | 8 | 8 | 8 |
| `src/projections/sphere3.rs` | 11 | 5 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/spheroid.rs` | 8 | 3 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/spilhaus.rs` | 10 | 6 | 0 | 0 | 0 | 0 | 1 | 0 |
| `src/projections/stere.rs` | 11 | 7 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/sterea.rs` | 9 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/tiff_codec/lzw.rs` | 5 | 5 | 4 | 4 | 4 | 4 | 1 | 1 |
| `src/projections/tiff_codec/packbits.rs` | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 |
| `src/projections/tiff_codec/predictor.rs` | 5 | 5 | 2 | 2 | 3 | 3 | 0 | 0 |
| `src/projections/tmerczoned.rs` | 10 | 1 | 0 | 0 | 2 | 0 | 0 | 0 |
| `src/projections/topocentric.rs` | 7 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/tpeqd.rs` | 6 | 4 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/webmerc_batch.rs` | 21 | 4 | 1 | 1 | 0 | 0 | 0 | 0 |
| `src/projinfo.rs` | 72 | 0 | 3 | 0 | 4 | 0 | 1 | 0 |
| `src/projmath.rs` | 23 | 19 | 3 | 3 | 2 | 1 | 3 | 2 |
| `src/projsync.rs` | 32 | 17 | 5 | 5 | 10 | 9 | 5 | 5 |
| `src/simd/drive.rs` | 6 | 6 | 2 | 2 | 0 | 0 | 0 | 0 |
| `src/simd/math.rs` | 28 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| `src/simd/mod.rs` | 6 | 2 | 1 | 1 | 0 | 0 | 0 | 0 |
| `src/simd/v4.rs` | 44 | 0 | 0 | 0 | 1 | 0 | 0 | 0 |
| `src/simd/v8.rs` | 44 | 0 | 0 | 0 | 1 | 0 | 0 | 0 |
| `src/tmerc.rs` | 17 | 5 | 1 | 1 | 0 | 0 | 0 | 0 |
| `src/tmerc/batch.rs` | 11 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| `src/tmerc/portable.rs` | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 |
| `src/tmerc_approx.rs` | 6 | 4 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/version.rs` | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
