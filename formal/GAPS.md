# What the Lean model leaves out, and who checks it

Written by `formal/gaps.py`; do not edit. The Lean proofs are about real numbers and integers without a bound, with a default
value for a bad index and fuel for a loop. Kani runs the Rust itself, bit by bit, for every input of a bounded size; Verus proves it at any
size. Both refuse an index out of an array and an integer overflow. The bounds of each proof are in
`kani/proofs-*.tsv` and `verus/proofs-*.tsv`.

| | All | Checked by Kani or Verus |
|---|---|---|
| Functions of `src/` | 6318 | 1216 (770 Kani, 533 Verus) |
| Indices that a test of the length, or a search in the text, keeps inside (`sites.tsv`) | 977 | 977 |
| Columns read from an SQL answer: the query gives them (`columns.tsv`) | 479 | 479 |
| Functions with another index that can leave its array | 239 | 239 |
| … such indices | 646 | 646 |
| Operations that a test of the length keeps from overflowing (`sites.tsv`) | 266 | 266 |
| Functions with another operation that can overflow | 330 | 327 |
| … such operations | 905 | 902 |
| … of which add 1 to a counter | 328 | 328 |
| Functions with a loop without a fixed count | 156 | 151 |
| … the others, read one by one: what ends each is in `loops.tsv` | 5 | 0 |

388 lines of Kani harnesses, 301 lines of Verus proofs. What a `&mut` holds after a failure: `lost.tsv`.

| File | Functions | Checked | With an index | Checked | With integers | Checked | With a loop | Checked |
|---|---|---|---|---|---|---|---|---|
| `src/angle.rs` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/api/transformer.rs` | 27 | 4 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/bin/bench.rs` | 17 | 3 | 2 | 2 | 0 | 0 | 0 | 0 |
| `src/bin/cct.rs` | 17 | 5 | 2 | 2 | 3 | 3 | 2 | 2 |
| `src/bin/cs2cs.rs` | 119 | 22 | 9 | 9 | 12 | 12 | 9 | 9 |
| `src/bin/gie.rs` | 5 | 2 | 1 | 1 | 2 | 2 | 1 | 1 |
| `src/bin/gpu_bench.rs` | 11 | 3 | 2 | 2 | 0 | 0 | 1 | 1 |
| `src/bin/projsync.rs` | 11 | 1 | 0 | 0 | 0 | 0 | 1 | 1 |
| `src/bin/support/dms.rs` | 11 | 2 | 0 | 0 | 2 | 2 | 1 | 1 |
| `src/bin/support/geod_cli.rs` | 28 | 6 | 4 | 4 | 5 | 5 | 3 | 3 |
| `src/bin/support/proj_cli.rs` | 24 | 7 | 3 | 3 | 4 | 4 | 3 | 3 |
| `src/bin/support/proj_monitor.rs` | 7 | 3 | 2 | 2 | 2 | 2 | 1 | 1 |
| `src/bin/support/serve.rs` | 53 | 6 | 1 | 1 | 5 | 5 | 3 | 2 |
| `src/compat.rs` | 2 | 2 | 0 | 0 | 1 | 1 | 0 | 0 |
| `src/crs.rs` | 59 | 5 | 2 | 2 | 1 | 1 | 1 | 1 |
| `src/crs_text.rs` | 56 | 21 | 7 | 7 | 14 | 14 | 10 | 10 |
| `src/dms.rs` | 16 | 7 | 3 | 3 | 4 | 4 | 3 | 3 |
| `src/ellipsoid.rs` | 14 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/engine.rs` | 232 | 49 | 9 | 9 | 4 | 4 | 2 | 2 |
| `src/fmath.rs` | 7 | 3 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/geodesic.rs` | 89 | 26 | 9 | 9 | 19 | 19 | 2 | 2 |
| `src/gie.rs` | 20 | 5 | 2 | 2 | 2 | 2 | 2 | 2 |
| `src/gpu/array.rs` | 8 | 3 | 1 | 1 | 3 | 3 | 1 | 1 |
| `src/gpu/device.rs` | 53 | 13 | 3 | 3 | 8 | 8 | 1 | 1 |
| `src/gpu/shader.rs` | 9 | 2 | 1 | 1 | 2 | 2 | 0 | 0 |
| `src/grid_info.rs` | 12 | 3 | 0 | 0 | 2 | 2 | 0 | 0 |
| `src/height_axis.rs` | 2 | 2 | 1 | 1 | 1 | 1 | 0 | 0 |
| `src/info.rs` | 11 | 2 | 1 | 1 | 0 | 0 | 1 | 1 |
| `src/iso19111/alternatives.rs` | 36 | 3 | 2 | 2 | 0 | 0 | 0 | 0 |
| `src/iso19111/alternatives_index.rs` | 5 | 4 | 2 | 2 | 2 | 2 | 0 | 0 |
| `src/iso19111/bound.rs` | 30 | 3 | 0 | 0 | 1 | 1 | 0 | 0 |
| `src/iso19111/buildop.rs` | 165 | 5 | 0 | 0 | 2 | 2 | 0 | 0 |
| `src/iso19111/compound.rs` | 81 | 2 | 1 | 1 | 0 | 0 | 1 | 1 |
| `src/iso19111/crs_ops.rs` | 32 | 2 | 1 | 1 | 0 | 0 | 0 | 0 |
| `src/iso19111/derived.rs` | 7 | 1 | 0 | 0 | 0 | 0 | 1 | 1 |
| `src/iso19111/equiv.rs` | 126 | 14 | 2 | 2 | 4 | 4 | 1 | 1 |
| `src/iso19111/esri_parammap.rs` | 25 | 2 | 2 | 2 | 1 | 1 | 0 | 0 |
| `src/iso19111/factory.rs` | 370 | 18 | 11 | 11 | 6 | 6 | 4 | 2 |
| `src/iso19111/geodetic_ops.rs` | 31 | 1 | 0 | 0 | 0 | 0 | 1 | 1 |
| `src/iso19111/identify.rs` | 61 | 10 | 6 | 6 | 1 | 1 | 0 | 0 |
| `src/iso19111/insert.rs` | 41 | 3 | 0 | 0 | 4 | 3 | 0 | 0 |
| `src/iso19111/introsort.rs` | 12 | 12 | 5 | 5 | 8 | 8 | 8 | 8 |
| `src/iso19111/json.rs` | 160 | 9 | 4 | 4 | 5 | 5 | 0 | 0 |
| `src/iso19111/json_read.rs` | 61 | 2 | 0 | 0 | 1 | 1 | 0 | 0 |
| `src/iso19111/model.rs` | 390 | 6 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/iso19111/pipeline.rs` | 77 | 31 | 8 | 8 | 11 | 11 | 3 | 3 |
| `src/iso19111/projstring.rs` | 174 | 5 | 3 | 3 | 0 | 0 | 0 | 0 |
| `src/iso19111/search_cache.rs` | 11 | 2 | 0 | 0 | 2 | 2 | 0 | 0 |
| `src/iso19111/select.rs` | 65 | 3 | 1 | 1 | 1 | 1 | 0 | 0 |
| `src/iso19111/suggest.rs` | 9 | 3 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/iso19111/transform_export.rs` | 122 | 1 | 1 | 1 | 0 | 0 | 0 | 0 |
| `src/iso19111/wkt.rs` | 135 | 7 | 1 | 1 | 5 | 5 | 2 | 2 |
| `src/iso19111/wkt/niche.rs` | 18 | 2 | 0 | 0 | 0 | 0 | 2 | 2 |
| `src/iso19111/wkt_grammar/mod.rs` | 15 | 11 | 0 | 0 | 7 | 7 | 3 | 3 |
| `src/iso19111/wkt_grammar/wkt1.rs` | 1 | 1 | 0 | 0 | 1 | 1 | 1 | 1 |
| `src/iso19111/wkt_grammar/wkt2.rs` | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 |
| `src/iso19111/wkt_import.rs` | 177 | 21 | 12 | 12 | 8 | 8 | 3 | 3 |
| `src/lcc.rs` | 14 | 5 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/merc.rs` | 16 | 5 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/network.rs` | 92 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/network_builtin.rs` | 11 | 1 | 0 | 0 | 0 | 0 | 1 | 1 |
| `src/network_cache.rs` | 26 | 3 | 0 | 0 | 1 | 1 | 1 | 1 |
| `src/network_chunks.rs` | 37 | 8 | 3 | 3 | 3 | 3 | 1 | 1 |
| `src/network_download.rs` | 12 | 3 | 0 | 0 | 1 | 1 | 1 | 1 |
| `src/network_http.rs` | 20 | 3 | 1 | 1 | 0 | 0 | 2 | 2 |
| `src/proj.rs` | 117 | 8 | 0 | 0 | 1 | 1 | 0 | 0 |
| `src/proj/bounds.rs` | 16 | 7 | 6 | 6 | 4 | 4 | 1 | 1 |
| `src/proj/convert_iter.rs` | 3 | 2 | 1 | 1 | 2 | 2 | 1 | 1 |
| `src/proj_iso.rs` | 54 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/proj_words.rs` | 4 | 3 | 0 | 0 | 0 | 0 | 3 | 3 |
| `src/projdb.rs` | 26 | 2 | 0 | 0 | 2 | 2 | 0 | 0 |
| `src/projdb_pages.rs` | 23 | 10 | 2 | 2 | 9 | 9 | 1 | 1 |
| `src/projections/adams.rs` | 12 | 10 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/aea.rs` | 3 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/aeqd.rs` | 9 | 5 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/affine.rs` | 28 | 13 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/airocean.rs` | 12 | 10 | 1 | 1 | 0 | 0 | 0 | 0 |
| `src/projections/airy.rs` | 4 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/axisswap.rs` | 9 | 3 | 3 | 3 | 1 | 1 | 0 | 0 |
| `src/projections/bipc.rs` | 8 | 5 | 0 | 0 | 1 | 1 | 1 | 1 |
| `src/projections/bonne.rs` | 3 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/calcofi.rs` | 12 | 5 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/cart_batch.rs` | 8 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/cass.rs` | 5 | 3 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/ccon.rs` | 4 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/cea.rs` | 4 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/chamb.rs` | 8 | 7 | 0 | 0 | 2 | 2 | 0 | 0 |
| `src/projections/classic_batch.rs` | 4 | 4 | 1 | 1 | 0 | 0 | 0 | 0 |
| `src/projections/col_urban.rs` | 6 | 4 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/conversions.rs` | 61 | 25 | 0 | 0 | 2 | 2 | 0 | 0 |
| `src/projections/datum_ops.rs` | 38 | 18 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/ellip.rs` | 8 | 6 | 0 | 0 | 1 | 1 | 1 | 1 |
| `src/projections/eqc.rs` | 3 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/eqdc.rs` | 3 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/failure_log.rs` | 5 | 2 | 1 | 1 | 0 | 0 | 0 | 0 |
| `src/projections/framed.rs` | 12 | 6 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/generic_inverse.rs` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/geos.rs` | 4 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/globe.rs` | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/gnom.rs` | 6 | 3 | 0 | 0 | 0 | 0 | 1 | 1 |
| `src/projections/gridshift/geotiff/coded.rs` | 6 | 4 | 0 | 0 | 1 | 1 | 0 | 0 |
| `src/projections/gridshift/geotiff/gdal.rs` | 3 | 2 | 1 | 1 | 1 | 1 | 1 | 1 |
| `src/projections/gridshift/geotiff/georef.rs` | 2 | 1 | 0 | 0 | 1 | 1 | 1 | 1 |
| `src/projections/gridshift/geotiff/ifd.rs` | 3 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/gridshift/geotiff/mod.rs` | 6 | 0 | 0 | 0 | 0 | 0 | 2 | 0 |
| `src/projections/gridshift/geotiff/samples.rs` | 20 | 4 | 0 | 0 | 3 | 3 | 0 | 0 |
| `src/projections/gridshift/geotiff/tags.rs` | 7 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/gridshift/mod.rs` | 138 | 49 | 14 | 14 | 11 | 11 | 4 | 4 |
| `src/projections/gridshift/ntv1.rs` | 6 | 5 | 2 | 2 | 1 | 1 | 0 | 0 |
| `src/projections/gridshift/ntv2.rs` | 9 | 6 | 4 | 4 | 2 | 2 | 0 | 0 |
| `src/projections/gridshift/public.rs` | 47 | 2 | 1 | 1 | 1 | 1 | 0 | 0 |
| `src/projections/gridshift/tiles.rs` | 33 | 13 | 0 | 0 | 10 | 10 | 1 | 1 |
| `src/projections/guyou.rs` | 7 | 5 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/healpix.rs` | 16 | 13 | 2 | 2 | 3 | 3 | 0 | 0 |
| `src/projections/helmert_batch.rs` | 8 | 3 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/hourglass.rs` | 5 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/imw_p.rs` | 6 | 3 | 0 | 0 | 1 | 1 | 1 | 1 |
| `src/projections/interrupt.rs` | 25 | 21 | 8 | 8 | 1 | 1 | 0 | 0 |
| `src/projections/interrupted.rs` | 23 | 4 | 2 | 2 | 0 | 0 | 0 | 0 |
| `src/projections/krovak.rs` | 6 | 4 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/labrd.rs` | 4 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/laea.rs` | 9 | 7 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/lagrng.rs` | 4 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/lcca.rs` | 4 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/legacy.rs` | 30 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/misc.rs` | 20 | 18 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/mod_ster.rs` | 10 | 7 | 2 | 2 | 2 | 2 | 1 | 1 |
| `src/projections/models/defmodel.rs` | 106 | 5 | 2 | 2 | 3 | 3 | 1 | 1 |
| `src/projections/models/deformation.rs` | 23 | 5 | 0 | 0 | 3 | 3 | 1 | 1 |
| `src/projections/models/deformation_generic.rs` | 4 | 1 | 0 | 0 | 1 | 1 | 0 | 0 |
| `src/projections/models/grid.rs` | 14 | 6 | 0 | 0 | 5 | 5 | 0 | 0 |
| `src/projections/models/grid_tiff.rs` | 16 | 14 | 4 | 4 | 9 | 9 | 2 | 2 |
| `src/projections/models/horner.rs` | 20 | 13 | 6 | 6 | 5 | 5 | 5 | 5 |
| `src/projections/models/inflate.rs` | 10 | 10 | 4 | 4 | 7 | 7 | 4 | 4 |
| `src/projections/models/json.rs` | 18 | 11 | 0 | 0 | 7 | 7 | 5 | 5 |
| `src/projections/models/tinshift.rs` | 33 | 10 | 1 | 1 | 4 | 4 | 0 | 0 |
| `src/projections/more.rs` | 21 | 16 | 0 | 0 | 3 | 3 | 3 | 3 |
| `src/projections/nsper.rs` | 17 | 10 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/nzmg.rs` | 15 | 8 | 3 | 3 | 3 | 3 | 1 | 1 |
| `src/projections/ob_tran.rs` | 18 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/ocea.rs` | 4 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/oea.rs` | 6 | 4 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/omerc.rs` | 5 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/ortho.rs` | 9 | 7 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/patterson.rs` | 4 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/peirce.rs` | 17 | 14 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/plan.rs` | 16 | 8 | 3 | 3 | 2 | 2 | 0 | 0 |
| `src/projections/polyhedral.rs` | 48 | 35 | 6 | 6 | 3 | 3 | 1 | 1 |
| `src/projections/qsc.rs` | 8 | 6 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/robin.rs` | 6 | 3 | 0 | 0 | 1 | 1 | 1 | 1 |
| `src/projections/rouss.rs` | 7 | 5 | 2 | 2 | 2 | 2 | 2 | 2 |
| `src/projections/s2.rs` | 20 | 11 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/sch.rs` | 8 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/simple.rs` | 40 | 37 | 0 | 0 | 0 | 0 | 1 | 1 |
| `src/projections/som.rs` | 8 | 5 | 0 | 0 | 2 | 2 | 3 | 3 |
| `src/projections/sphere2.rs` | 56 | 48 | 0 | 0 | 8 | 8 | 8 | 8 |
| `src/projections/sphere3.rs` | 12 | 7 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/sphere_ops.rs` | 10 | 4 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/spheroid.rs` | 8 | 3 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/spilhaus.rs` | 10 | 8 | 0 | 0 | 0 | 0 | 1 | 1 |
| `src/projections/stere.rs` | 11 | 7 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/sterea.rs` | 9 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/tiff_codec/lzw.rs` | 5 | 5 | 4 | 4 | 4 | 4 | 1 | 1 |
| `src/projections/tiff_codec/packbits.rs` | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 |
| `src/projections/tiff_codec/predictor.rs` | 5 | 5 | 2 | 2 | 3 | 3 | 0 | 0 |
| `src/projections/tmerczoned.rs` | 10 | 7 | 0 | 0 | 2 | 2 | 0 | 0 |
| `src/projections/topocentric.rs` | 7 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/tpeqd.rs` | 6 | 4 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/projections/webmerc_batch.rs` | 21 | 4 | 1 | 1 | 0 | 0 | 0 | 0 |
| `src/projinfo.rs` | 72 | 3 | 1 | 1 | 2 | 2 | 1 | 1 |
| `src/projmath.rs` | 23 | 20 | 3 | 3 | 2 | 2 | 3 | 3 |
| `src/projsync.rs` | 32 | 18 | 5 | 5 | 10 | 10 | 5 | 5 |
| `src/simd/drive.rs` | 6 | 6 | 2 | 2 | 0 | 0 | 0 | 0 |
| `src/simd/math.rs` | 28 | 2 | 2 | 2 | 0 | 0 | 0 | 0 |
| `src/simd/mod.rs` | 6 | 2 | 1 | 1 | 0 | 0 | 0 | 0 |
| `src/simd/v4.rs` | 44 | 0 | 0 | 0 | 1 | 0 | 0 | 0 |
| `src/simd/v8.rs` | 44 | 0 | 0 | 0 | 1 | 0 | 0 | 0 |
| `src/tmerc.rs` | 17 | 5 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/tmerc/batch.rs` | 11 | 2 | 2 | 2 | 0 | 0 | 0 | 0 |
| `src/tmerc/portable.rs` | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 |
| `src/tmerc_approx.rs` | 6 | 4 | 0 | 0 | 0 | 0 | 0 | 0 |
| `src/version.rs` | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
