# Changelog

Versions follow [semver](https://semver.org). The stable surface is the one of
[docs/API-v1.md](docs/API-v1.md): the native facade, `proj-rs-georust` and the C API. The
rest is outside semver.

## Unreleased

## 1.5.0

- **PROJ-RS now goes its own way.** Where PROJ 9.9.1 is wrong, PROJ-RS gives the right answer. The list, with both values, is
  [docs/PROJ-9.9.1-DEFECTS.md](docs/PROJ-9.9.1-DEFECTS.md). Results that change on official systems:
  - `EPSG:31300` (Belge Lambert 72) and the EPSG method 9803: 745 m. `EPSG:31370` was right.
  - EPSG method 9838, vertical perspective on the ellipsoid: 410 m. New `+proj=nsper +ellipsoidal [+h_0=]`.
  - `EPSG:9311` and `EPSG:8044`/`8045` read back from their own WKT1 or PROJ string: 2.1 km, or the axes reversed. `EPSG:9311` has
    no `WKT1_ESRI` form any more.
  - `EPSG:5400` and ten deprecated operations between a height and a depth, by their code: the axis is reversed.
  - Factors (`proj -S`, `-V`) of the Paris Lambert zones, `healpix` and `rhealpix`.
- Corrected projections: `laea`, `aeqd`, `ccon`, `lcca`, `geos`, `krovak` on another ellipsoid than Bessel, `tmerczoned`, `som`,
  `lsat`, `misrsom`, `omerc` at 90 degrees, `tpeqd`, `bipc`, `gs48`, `lee_os`, `mil_os`, `alsk`, `gs50`, `weren`, `putp4p`, `somerc`,
  `tissot`, `imw_p`, `peirce_q`, `hammer`, `moll`, `robin`, `poly`, `mbt_fps`, `hatano`, `+R_C` with `+lat_0`.
- `wag5` has the factor 0.8855 of Wagner V on the latitude, which PROJ leaves out: on the unit sphere `10 40` is at 0.1417 0.7456,
  not 0.1370 0.8350. The inverse refuses a point beyond its poles.
- An operation refuses an infinite easting, northing, longitude, latitude or height, of either sign, in both directions: `echo "1000 abc" | cct -I
  +proj=merc` gave 90 degrees north, and `+proj=cart` gave `90 nan nan`. PROJ refuses plus infinity and gives the south pole for minus infinity.
  A missing height, which PROJ writes as an infinity, still passes through `unitconvert` and `axisswap`.
- `unitconvert` refuses a date out of its calendar: a decimal year beyond 10000, a modified Julian date beyond 1e8 days, a `yyyymmdd` whose year is
  not between -10000 and 1000000. It gave the time 0, which is a real date, as PROJ does. A missing time still passes.
- `tmerc +approx` and `utm +approx` come back to the latitude 7 µm closer at 3 degrees from the central meridian, 0.5 mm closer at 6: a term
  of the series was missing in the inverse, as in PROJ 9.9.1.
- `ortho` on an ellipsoid, oblique: the inverse is a formula instead of an iteration. It answers for every point inside the outline of the Earth, and for
  no other.
- `nsper +ellipsoidal` draws a point in the air as long as the Earth does not hide it. It refused a point just beyond its own horizon, though the
  viewpoint saw it. Its inverse gives the nearer of two places of one height on the same line of sight, and finds a place higher than the viewpoint.
  The inverse always answers for a place well in view, from any distance.
- The inverse of a projection gives a latitude between the poles, or refuses the point. 42 projections went on past the edge of their map: `echo
  "0 12000000" | cct -I +proj=gall +R=6371000` gave 95.6 degrees, and `eqc +R=1` gives 1718 degrees for `0 30` in PROJ. A latitude found within
  1e-9 rad (6 mm) beyond a pole is the pole.
- With the network on, `cs2cs` and the C API no longer search again without the grids that are not on disk: with `--only-best`, or by default, the height
  came out unchanged for 20 official pairs (`EPSG:8251` to `EPSG:6663`: 2549.470 m instead of 2570.404 m).
- The ballpark change of height is a candidate again between a height and a system reached through another version of it
  (`EPSG:8251` to `EPSG:6663`): a point outside the area had no operation.
- The inverse of `vertoffset` with a slope along the longitude gives the height back on the other side of the antimeridian and with
  `+lon_wrap`, with or without `+over`. It was wrong by the slope over a whole turn, as in PROJ. The meridian opposite `+lon_0` has one height,
  the one of +180 degrees, whether it is written -180 or 180 (except with `+over` and no `+lon_wrap`, where they are two longitudes).
- `A.is_equivalent_to(B)` and `B.is_equivalent_to(A)` always agree, for any two CRSs or operations, in the three criteria, with the database
  or without it. A tolerance is relative to the larger of the two values, names are read in both orders, and with
  `ExceptAxisOrder` a CRS with `+lon_wrap` or `+over` is not equivalent to one without, whichever comes first.
- A velocity GeoTIFF cut in the middle of its metadata, of its nodata value or of its keys is refused: it was read without the scale.
- A text no longer stops the program: an accent in the name of a datum, `cct -d 70000`, 2,000 nested OGC URLs or suffixes of a name, `proj -d`
  with a count too large. They are refused, or read.
- The indentation of a WKT, PROJJSON or PROJ text is 255 spaces per level at most: a width without bound stopped the program.
- A damaged grid file is refused before its sizes are trusted: GTX, NTv1, NTv2, GeoTIFF. A size could overflow, or ask for more memory than
  the file can fill. Grids nested 100,000 deep no longer overflow the stack. Nor does the cell number of a velocity
  grid whose step is close to 0.
- `tmerczoned` refuses a longitude or an easting too far to have a zone: it answered with zone 1. A NaN coordinate stays NaN in every projection.
- `aeqd +guam` on a sphere uses the formulas of the sphere, as in PROJ: it stopped the program.
- `affine` refuses a matrix whose determinant overflows when it is inverted, and `unitconvert` keeps a missing time as it is: PROJ gives 0 in both cases.
- `projinfo -s A B`, `projinfo -t A B` and a third positional argument are refused, as in PROJ, as is a `--bbox` that is not finite.
- `projsync` takes the name of a file after the last `/` or `\`: an address could name a file in another directory on Windows.
- The inverse of `igh`, `igh_o`, `imoll` and `imoll_o` gives the south pole back instead of refusing it.
- A WKT text nested without end no longer overflows the stack: 16 levels, as in PROJ.
- The candidate operations between two CRSs are ranked by an order: PROJ's comparison allows circles, and its first answer then depends on
  the sort of the C++ library. The operation applied changes for some pairs of national realizations of ETRS89, such as `EPSG:11047` to
  `EPSG:11053`, which goes through ETRF2000.
- Twenty-five CRSs that PROJ accepts and cannot compute work: the EPSG methods 9817, 9826, 9828 and 9830 (`EPSG:2218` in Greenland, `EPSG:22700`
  in the Levant, `EPSG:5017` in Portugal, `EPSG:2985` in Antarctica).
- `calcofi`, `nzmg` and `s2` take a latitude less than 1e-12 radian beyond the south pole as the pole, as they did in the north.
- `proj_pj_info` gives `proj=noop` for two CRSs that differ by the order of their axes, once normalised for visualisation, as in PROJ. It
  gave `proj=axisswap`; the coordinates were right.
- GPU: the shader without `fma` is tried when the driver refuses the one with it, and no longer only when its result is wrong. A block of
  points is never larger than the buffers of the device.
- `proj-rs serve` refuses a request with two different `Content-Length`: it kept the last one.
- `nicol` refuses a point more than 90 degrees from its central meridian: the map is a disk that covers a hemisphere, and two places had
  one image.
- A compressed block of a GeoTIFF read by `defmodel` is refused when its Adler-32 checksum does not agree: a damaged file was read
  without a word.
- `projinfo` reads an operation given as text with `-k operation`, and the URN of an operation, a datum, an ensemble, an ellipsoid or a
  prime meridian.
- PROJJSON: a transformation from or to an engineering CRS, or with a reference epoch (EPSG parameter 1049), is read.
- A form feed between two words of a `tinshift` or `defmodel` file is refused: JSON has four blanks (RFC 8259).
- `urn:ogc:def:coordinateOperation,` with operations that do not follow each other is refused: they were joined all the same.
- A compound CRS whose parts are not a horizontal then a vertical CRS (or any spatial CRS then a temporal or parametric one) is refused, as
  in PROJ: two vertical CRSs gave two geoid corrections.
- `cct` reads an operation by its URN, its name in any case, its PROJJSON, and by a code of any authority.
- A name with square brackets, such as `ETRS89-BEL [BEREF2011]`, is no longer taken for WKT.
- `EPSG:10778` is written with its last step reversed, as it runs. `EPSG:9731`, `EPSG:10146`, `EPSG:12091` and `EPSG:12092` are written with
  the CRSs their steps start from and lead to, as in PROJ.
- PROJJSON is written for a projected CRS on planetocentric latitudes (`IAU_2015:19987` and the 1,767 others of the planets), and its WKT1 has the unit of its base.
- The PROJ string of a CRS of ESRI or IGNF has the `+towgs84` of its EPSG transformation: `ESRI:102581` was written without its 360 m shift.
- `gie` takes the operation of a `crs_src`, `crs_dst` pair as `proj_create_crs_to_crs` does. NAD27 to WGS 84 used the row of Panama everywhere
  (274 m in Canada), and the first geocentric step had the flattening of the target. `CrsPipeline::create` refuses a pair with several operations.
- PROJJSON without a member that PROJ asks for (a name, a coordinate system, an abbreviation, a number for a parameter) is refused: it was
  read with `unnamed`, or with a default.
- `projinfo --authority` applies to the operations between two CRSs: it was read and not used.
- The PROJ string of `IGNF:RGAF09UTM20`, of the compound CRSs built on it and of `ESRI:104015` has its null `+towgs84`, as in PROJ.
- Two units with one name and two lengths are no longer equal: PROJ compares the names alone.
- A geocentric CRS of the IGNF to another datum: the operation PROJ chooses was not found. `IGNF:RGSPM06` to
  `IGNF:STPM50UTM21` was 0.7 m away, and `IGNF:IGN72` to `IGNF:RGNCLAM` changed the height by 239 m.
- Two compound CRS with projected parts and no known change of height go through the CRS of their datums: `EPSG:10499` to
  `IGNF:ED50UTM31.NGF84` was 135 m away, and `IGNF:WGS72UTM32.IGN78C` to `EPSG:10500` 13 m without the IGN78C grid.
- Two areas that only touch at the antimeridian no longer intersect.
- `EPSG:7421` to `IGNF:ED50G.IGN69` works: the sort of its operations stopped the program.
- `ESRI:102066`: the prime meridian of Ferro was ignored, 1300 km away. A CRS read from a WKT or a PROJJSON that gives a known datum
  another prime meridian had the same error.
- `ESRI:102096` and `ESRI:102237` (Palau, Pohnpei) use the registered transformation: their datum was not recognised, up to 390 m away.
- `EPSG:31461`, `EPSG:21817` and the other CRS whose extent has no box take the operation of the best accuracy.
- A WKT1 of a polar projection has the meridians of its axes, and an unknown Esri datum keeps its name.
- The WKT1 of a PROJ projection that WKT cannot name (`IGNF:MILLER`) carries its PROJ string.
- `ESRI:102470` to `ESRI:102489` (South Africa, transverse Mercator of scale -1) work: no operation could be created with them.
- `+towgs84` is written without a run of nines at the fifteenth digit (`EPSG:9332`).
- A remote grid whose first reply was cut is read whole: its start was kept as the first chunk, in `cache.db` too, and the grid never worked
  again.
- `gie` ends with 255 when 255 tests or more fail: 256 failures gave the code of a success, as in PROJ.
- A chunked HTTP reply without its last chunk is refused, and so is a chunk of an impossible size, which stopped the program. A redirect to
  `//host/path` goes to that host, a redirect to a relative path (`grid.tif`, `../grid.tif`, `?v=2`) is followed (RFC 3986), and the `Host` header of an IPv6 address has its brackets.
  Any 2xx answer of a proxy opens its tunnel: only 200 did.
- `proj-rs serve`: `12 30'` or `48° 51 24` is refused, some of its numbers having no unit: it was read as 1230 minutes. The code of a CRS
  comes first in a search in any case. A request whose `Content-Length` is no number is refused: it was read as empty.
- `proj-rs-bench` and `proj-rs-gpu-bench` see a result that is not a number: the check of the results let it pass.
- `cct` refuses `+init=epsg:` and `+init=IGNF:`, as in PROJ: they name a CRS, not an operation.
- A pipeline that swaps the axes before Krovak, and not after it, is no longer read as the south-west Krovak CRS.
- PROJJSON: an axis without a direction and a `\u` without four hexadecimal digits are refused.
- `cs2cs`, `Proj::new_known_crs` and the C API apply a third axis that points down, `+axis=end`: the height had the opposite sign.
- A WKT or PROJJSON number too large for a double, `inf` and `nan` are refused, as in PROJ: a CRS was read with an infinite longitude, and
  its PROJJSON was not JSON.
- PROJJSON: control characters are escaped when written and refused when read, `\ud83d\ude00` is read as one character, and
  `projinfo --single-line` applies.
- A rotated geographic CRS keeps `+towgs84` and `+nadgrids` in its PROJ string, and `+pm` in a form that can be read back.
- A derived vertical CRS is dynamic when its base is: its coordinate metadata takes an epoch.
- Corrected operations: `hgridshift` and `gridshift` next to a node without data, the north edge of CTable2 grids, the edges of
  `tinshift` triangles, dates before 1859 in `unitconvert`, `molodensky` at a pole, `+f` and `+rf` beside `+ellps` in `cs2cs`.
- `wink2` within 0.08 degrees of a pole took the pole for the point: up to 97 km.
- A rotated geographic CRS with `+nadgrids` is rotated back before its grid is read, and its datum is named after its shift.
- `+init=file:key`: the words of the dictionary come before those of the caller, a definition that is a pipeline is read inside a
  step, and `+inv` applies to it, as in PROJ.
- The inverse of `+proj=deformation` converges to the point instead of moving away from it: 0.13 mm for a century of the NKG
  velocities.
- A geographic CRS whose longitude is counted westwards is no longer read as eastwards towards a longitude-first CRS: `cs2cs` to `OGC:CRS84`
  gave 3°W for 3°E.
- A method without identifier has the EPSG code of its name everywhere, as in PROJ: Krovak and Transverse Mercator (South Orientated) read from a
  WKT2 or a PROJJSON without identifiers gave coordinates of the opposite sign or order, and grid transformations were refused.
- A datum named in a WKT without identifier is found when the database defines its ellipsoid by the other parameter (NTF, NAD27): its shift
  was lost without a message.
- `cs2cs` prints a geographic CRS given as WKT or PROJJSON in degrees, as PROJ does, and takes the base CRS of a projected one given alone.
- Helmert constructors use the EPSG method of geographic 3D CRSs, and refuse a geocentric CRS paired with another kind.
- `projsync --bbox` finds a grid that crosses the antimeridian from either side.
- `projinfo -o SQL` gives two new usages two codes.
- Angular units other than degree and grad are written in the exported steps, and a source axis order such as `2,-1` is inverted.
- A CRS derived by the affine method (EPSG:9624) or its 3D form from a projected CRS is converted, instead of being refused.
- PROJJSON: a parametric unit keeps its kind, a code or a version that is not a JSON number is written as a string, and a datum
  without its coordinate system keeps its semi-minor axis and the unit of its meridian.
- PROJJSON: a conversion whose name and method both begin by `Inverse of ` is read as an inverse, as in PROJ.
- `+proj=deformation` refuses a point whose horizontal velocity needs a node without data, no longer mixes the GTX marker -88.8888
  into the vertical velocity, applies the scale and offset of a GeoTIFF, and reads CTable2 grids up to their north edge.
- GeoTIFF grids: a predictor on uncompressed data is ignored, as in libtiff, a reversed `FillOrder` is refused, and blanks around a
  GDAL scale are accepted.
- Two concatenated operations whose steps run in opposite directions are no longer taken for one another when CRSs are compared.
- `projinfo` reads any WKT or PROJJSON object: ellipsoid, datum, ensemble, operation, `COORDINATEMETADATA`. The accuracy of an
  operation read from WKT is kept as written, and the steps of a PROJJSON concatenated operation are put in the right direction.
- `cct EPSG:<code>` of an operation that is not a Helmert shift returned the point unchanged.
- The inverse of `hgridshift` near the border of a subgrid was wrong, without an error: the search went on in the parent grid from
  the wrong place (1.995 44.5 instead of 2.985 45.5 on a test file). It stopped at the first guess at the border between two files
  of `+grids`, and so did `gridshift`. Both go on in the next grid, as in PROJ 9.9.1.
- `+datum=WGS84` or `+datum=NAD83` with another ellipsoid (`+ellps=intl`, `+a`, `+R`) changes the ellipsoid of the points, as
  `cct` and `proj_create` do: with `+ellps=intl` they were 130 m off in the plane and 200 m in height. `proj` still ignores the
  datum. `+datum=GRS80`, which PROJ does not know, is refused.
  With `+datum=NAD83` the points go through the datum shift, as in PROJ, and no longer through the GPU kernel. The factors of a
  definition with a datum shift no longer depend on it, nor on `+units`.
- `+geoc` was wrong by up to several kilometres on `alsk`, `gs50`, `bertin1953` and `peirce_q`, and ignored by the inverse of
  `calcofi`. `+lon_wrap` was ignored on `geoc`, `geogoffset`, `vertoffset` and `unitconvert`.
- `gridshift`: a node without height in a 3D grid gave a height shift of 0; the point is now refused. The inverse of `gridshift`
  and `hgridshift` stops at the same iteration as PROJ, and keeps the height when it falls back at a grid edge.
- A pipeline that starts or ends with `unitconvert` in grads (NTF Paris, Voirol, Madagascar) was read as degrees by `cct`, 4580 km
  off. A step without a unit takes the one of its neighbours in the order of PROJ, and the pipelines that PROJ refuses for
  mismatched units are refused.
- `+omit_fwd` and `+omit_inv` were exchanged when `+inv` stands on the header of the pipeline: the step ran in the wrong direction.
- `+rf` between 0.5 and 1 is refused, and `+R_lat_a` and `+R_lat_g` win over `+R_C`, as in PROJ.
- Two dynamic datums of the same name and epoch but of different deformation models are no longer one datum: the operation
  between them is a ballpark, not a null offset at 0 m.
- `Transformation::create_coordinate_frame_rotation` between geocentric CRS was refused, and the time-dependent Helmert
  constructors gave them the 2D method. `Extent::is_equivalent_to` compares the heights and the dates, not only their number.
- The embedded `proj.db` takes 830 KB less in a program, and creating a pair of CRS takes a third less
  time (`EPSG:4326` to `EPSG:2154`: 18.6 to 12.6 ms for the whole process). The pages of a table share
  a dictionary, and an index finds an object by its alias.
- Embedded `proj.db` of PROJ 9.9.1: EPSG v13.108 (was v13.102), PROJ-data 1.26. 1,451 more projected
  CRS, and areas of use corrected by the EPSG. The candidate operations and their order change with
  them for some pairs, as in PROJ 9.9.1: `EPSG:2225+6360` to `EPSG:4269` in 3D now leads with the
  NADCON5 grid instead of the California HARN grid. `proj_version()`, `proj.h` and the `--version` of
  the tools say 9.9.1.
- Aligned with PROJ 9.9.1: `krovak` inverse with `x_0` different from `y_0`, `ortho` ellipsoidal
  inverse with `alpha` or `k`, and spherical `tmerc` (`+R=...`) accurate near the equator. Spherical
  `tmerc` results change by a few ulp everywhere. The vendored `test/gie` files are now those of 9.9.1.
- Engineering CRS, as in PROJ 9.9.1: a north/east one is normalized to east/north for visualization,
  `Cartesian Grid Offsets` follow its axis order (a north/east or north/west grid gave swapped
  results), and an operation to any CRS is found through the CRS its registered operation starts
  from (`EPSG:11378`, Heathrow Airport Grid, to `EPSG:4326`). `Proj::new_known_crs` and
  `proj_create_crs_to_crs` refused every engineering CRS before.
- Points of a pair with several candidate operations (`EPSG:4267` to `EPSG:4326`), one at a time or in
  a slice, take about a fifth less time.
- `proj` writes and reads the axes of the CRS, in their order and sign. The inverse of a CRS whose
  first axis is north was wrong (`proj -I EPSG:2193` gave a longitude of -118 instead of 173), and
  so were south or west axes (`EPSG:2065`, `EPSG:2048`) and polar CRS (`EPSG:3031`, `EPSG:32661`).
  The labels of `proj -V` follow the axes, as in PROJ 9.9.1.
- `CRS@epoch` (`EPSG:7912@2010`) is read by `cs2cs`, `projinfo` and `proj_create_operations`,
  which returned NULL for a dated CRS. `--s_epoch` and `--t_epoch` of
  `cs2cs` now take part in the choice of the operation.
- As in PROJ 9.9.1: `TOWGS84` of a CRS that is the target of its registered transformation
  (`EPSG:6990`) has the right sign; the PROJJSON of an inverse Helmert holds the inverse parameters;
  the spherical equal-area methods have a WKT1_ESRI form (`EPSG:3408`, `EPSG:3410`); an engineering
  CRS has a 3D form; two heights of one datum in different units (`EPSG:6588+6360` to
  `EPSG:4326+5703`) need no geoid grid; `normalizeForVisualization` handles a vertical CRS and keeps
  the coordinate epochs, and a dated operation built from a PROJ string writes its epochs.
- C API: `proj_normalize_for_visualization` of a listed operation in several steps
  (`EPSG:9000` to `EPSG:7844`) returned NULL. It is normalized, and `proj_get_source_crs` and
  `proj_get_target_crs` give its two CRS.
- PROJ strings: a double quote opens a value only after `=`. `+lat_ts=45d30'30"N` was refused by the
  engine, and a quoted value lost its repeated spaces in a pipeline.
- As in PROJ 9.9.1, the operation of a `+type=crs` string is built before the CRS is accepted (its
  grids are not looked for), so an invalid parameter is refused with PROJ's text. `+proj=mill`,
  `+proj=vandg` and the projections PROJ knows by name only are accepted as a side of `cs2cs`,
  `Proj::new_known_crs` and `proj_create_crs_to_crs`, which refused them.
- `cs2cs`: a side that is not a CRS logs its error and counts as missing, as in PROJ 9.9.1
  (`cs2cs EPSG:32631 foo` answers with the geographic base of EPSG:32631).
- Coordinate epochs: when one side of a pair has one, it replaces the time of each point; two epochs
  on a CRS with point motion (`EPSG:8254@2010` to `EPSG:8254@2020`) are no longer refused.
- C API: the operation of `proj_trans_get_last_used_operation` has the name, the epochs, the identifiers
  and the WKT, PROJJSON and PROJ exports of libproj, before and after normalization.
- `normalizeForVisualization` swaps the axes of a south/north polar CRS (`EPSG:5482`).
- The code that converts a slice is compiled once for all the projections: a Rust program is 513 KB
  smaller, at the same speed.
- NTv1 grids: a header with 2^30 by 2^30 nodes is refused (`could not find required grid(s)`), as in PROJ 9.9.1, instead of panicking with a capacity overflow.
- Network grids: a `read_range` reply shorter than requested (inside the file) is a network error and is not cached, as in PROJ 9.9.1.

## 1.4.0

- GPU back end for slices, feature `gpu` (off by default, `wgpu`: Metal, Vulkan, DX12):
  `Proj::convert_array_gpu` runs on the GPU every transform whose steps all have a kernel (axis
  swaps and units, exact transverse Mercator, Lambert conformal conic, spherical Mercator) and
  sends any other to the CPU path; the `GpuReport` says which. Results agree with the CPU within
  the parity rule (1 µm, 1e-11 degree). On an Apple M1 Max, 4,000,000 points take 2.2 ns per
  point for EPSG:4326 to EPSG:3857 and 3.6 for EPSG:4326 to EPSG:32631, 9.5 and 8.6 times one
  core; a call has a floor of 0.4 ms, so calls under 65,536 points stay on the CPU. The context
  keeps the buffers of a call for the next one (48 MiB with the default blocks,
  `GpuContext::release_buffers` frees them). No `unsafe`. See `docs/PORTING-gpu.md`.
- `proj-rs serve`: a Geoid tab shows a geoid grid as a 3D globe: the undulation `N` colours the
  globe (blue below the ellipsoid, ochre to red above, symmetric around 0) and moves each point
  along its normal by `N` times an exaggeration (x0 to x30,000, x10,000 by default; the slider
  does not ask the server again). The route `GET /api/geoid?grid=<name>&step=<degrees>` samples a
  local vertical grid on the whole Earth (step 0.1 to 2 degrees, 0.5 by default) and answers
  little-endian `f32` metres, NaN outside the grid, with the size in the `X-Geoid` header. Grids
  of `PROJ_DATA` (or `PROJ_LIB`) are now listed in the Grids tab. three.js is loaded from unpkg
  (pinned version, SRI) when the tab is opened.
- A GeoTIFF grid of the search path is read tile by tile (or strip by strip), as a remote one
  already was and as PROJ reads it (`GTiffGrid`): opening it reads its directory, and a point
  reads the chunks it needs. Before, the file was read and decoded whole when the operation was
  created. With `us_nga_egm08_25.tif` (EPSG:4979 to EPSG:3855): creation 260 ms to 11 ms, memory
  160 MiB to 5 MiB for points in one region, same values to the bit. Other formats (NTv2, GTX),
  and the TIFF compressions the chunk reader does not undo, are read whole as before.

## 1.3.0

- `proj-rs serve`: a local web page to convert coordinates between any two CRS of `proj.db`
  (vertical CRS and geoid grids included, input in decimal degrees or degrees, minutes and
  seconds, optional epoch), convert whole files (CSV, KML, GeoJSON, GPX), read a CRS as
  `projinfo` does, list the CRS that cover a point, and see, fetch or download the grids. It
  listens on 127.0.0.1 only and uses the standard library alone; the map loads Leaflet and
  OpenStreetMap tiles. A file of 1,000,000 points converts in 0.12 s on the server.
- The repository of the crates is `https://github.com/helix-aero/proj-rs` (transferred to the
  organization): `repository` in the three manifests, the README and the tool archives. Links in
  earlier release notes keep working through GitHub's redirect.
- Minimum supported Rust version raised from 1.83 to 1.89, in the three crates. `rusqlite` 0.43
  needs 1.89 (edition 2024); it carries the fix of RUSTSEC-2026-0459. A project on Rust 1.83 to
  1.88 must stay on proj-rs 1.2.7 or older.

## 1.2.7

- `proj-rs-georust` is published on crates.io, with `proj-rs`, as `1.2.7`.
- License: the crates are released under AGPL-3.0-only, with a commercial license on request
  ([COMMERCIAL-LICENSE.md](COMMERCIAL-LICENSE.md)). Versions up to 1.2.6 stay under the MIT
  license they were published with.

## 1.2.6

- PDAL bench: when github.com refuses the remote COPC file, `pdal_io_copc_remote_reader_test`
  reads PDAL's copy on S3, once its sha256 matches the Git LFS object id of the GitHub file.
  PDAL 2.10.2 now passes 142 of 142 tests with PROJ 9.9.0 and with proj-rs.

- The GMT 6.5.0 bench (`tools/clients/gmt.sh`, `docs/CLIENTS-gmt.md`) runs the suite as GMT's CI
  does: the baseline images of the release (`baseline-images.zip`, each output checked against
  the md5 of its `.dvc` file by `gmt_baselines.py`; the DVC remote refuses anonymous reads), the
  packages and the configuration of `ci/` (long options, OpenMP, the `static` data server, the
  examples; Release, where Debug writes uninitialised colours that Ghostscript refuses), GMT
  installed on `PATH`, `gawk`, `RUNNER_OS=Linux` for the known failures, the remote datasets of
  `ci-caches.yml` downloaded once into a home directory each pass starts from, and `ctest
  --rerun-failed` twice. On `07edeec`: 1240 tests, 1230 pass with PROJ 9.9.0 and 1228 with
  proj-rs, 5900 files compared, the libproj calls identical (28415 `proj_trans` in 18 tests), no
  real difference; `grdproject/units` is now identical. The 4 outcomes that differ make no libproj
  call and come from GMT (2 resolved by a solo pair, 2 that differ between two runs with one
  library: `gmt.history` is emptied by `fopen("w")` before it is locked). The 10 failures of the
  reference fail with proj-rs too: 3 tests on remote files that are gone (IRIS, Scripps), the
  live USGS catalogue, `\t` read as a tab by macOS `grep` only, the history race, and 3 images
  over the RMS limit. 18 files differ between two runs with one library (`/dev/urandom`, the
  history race).
- The pyproj 3.8.0 bench (`tools/clients/pyproj.sh`, `docs/CLIENTS-pyproj.md`) runs the whole
  suite in the environment it expects: the tests marked `network` (through the proxy), shapely,
  pandas and xarray, the `pyproj` command on `PATH`, PROJ 9.9.0 built with TIFF and curl and the
  C library of proj-rs with `network`, and it proves the libproj each pass loads
  (`libproj_proof.sh`; `proj_count.c` now finds a libproj loaded with `RTLD_LOCAL`, as Python
  loads it). It no longer preloads PROJ's `geodesic.c` in the proj-rs pass: its check of the
  exported `geod_init` failed under `pipefail`. On `07edeec`: 1044 of 1045 tests pass with both
  libraries, test by test, the last one skipped by pyproj itself; the script fails when an outcome
  differs.
- The GRASS GIS, PDAL, SpatiaLite and libgeotiff benches (`tools/clients/`) set up the
  environment their suites expect, so that what is left says something about libproj, and prove
  the libproj each pass loads (`tools/clients/libproj_proof.sh`: `ldd`, no `DT_RPATH`,
  `LD_DEBUG=libs` on a real call, the `proj_count.c` interposer for the whole pass). GRASS 8.5.0:
  FFTW, the Python of the venv for the modules, IPython and ipywidgets, an unprivileged user;
  818 of 825 tests pass with both libraries, the 7 others are skipped by GRASS itself
  (`@pytest.mark.skip`). PDAL 2.10.2: `split_proxy.py` for arbiter behind an HTTPS-only proxy;
  141 of 142 with both, `pdal_io_copc_remote_reader_test` refused by the network of the bench
  machine (HTTP 403 on `github.com/PDAL/data/raw/...`). SpatiaLite 5.1.0: built against SQLite
  3.42.0 (`check_bufovflw` fails with SQLite 3.43 and later); 105 of 108 with both, the 3 others
  expect the message of PROJ 9.1 to 9.4 (`crs not found`, PROJ 9.5 added `: NONE:0`) and pass,
  7241 cases each, once given the message of PROJ 9.5. libgeotiff 1.7.4: `testlistgeo` skips the
  corners of 2 of its 48 files itself (`-no_corners`); `listgeo -proj4` now prints the corners of
  all 48, identical with both libraries. No difference between PROJ 9.9.0 and proj-rs.
- `+datum=` no longer hides `+R`, `+a`, `+b`, `+rf`, `+f`, `+e`, `+es` or an earlier `+ellps`.
  As in `pj_datum_set`, the datum's `ellps=` is appended at the end of the list, so an earlier
  `+ellps` wins and the size and shape keys override it: `+proj=merc +datum=WGS84 +R=6370000`
  is a sphere again (it was WGS 84, 23 km off at 45°N), and `+datum=WGS84 +a=6378137 +b=6356752.314`
  is the `unknown` datum PROJ 9.9.0 builds from the numbers, the SRS GMT writes for its grids
  (`grdproject/units`). Tests: `tests/datum_ellipsoid_override.rs`.
- GMT 6.5.0 runs as a tenth real client (`tools/clients/gmt.sh`, `docs/CLIENTS-gmt.md`): its 1180
  test scripts run once with the libproj of PROJ 9.9.0 and once with proj-rs. GMT reaches libproj
  through GDAL alone (`-J+proj=...` becomes an `OGRCreateCoordinateTransformation`, GeoTIFF and
  JPEG 2000 SRS, the SRS of the grids it writes). Each pass proves the library it loads (`ldd`, no
  `DT_RPATH`, `LD_DEBUG=libs` on a real `gmt mapproject -J+proj=...`, and the interposer
  `tools/clients/proj_count.c`, which logs the libproj of every process: 16914 and 16918 of them,
  all on the expected file) and counts the calls into libproj (270 `proj_create`, 173
  `proj_create_from_wkt`, 28415 `proj_trans` in 29 tests). Run on Linux x86-64, 4 vCPU, GDAL 3.8.4
  of Ubuntu 24.04, with the network, 80 minutes: the 1180 verdicts agree, 4673 files compared,
  and one real difference, a defect of proj-rs, fixed by the `+datum=` entry above (#361):
  `+datum=WGS84` with `+a`/`+b` (or `+rf`) kept the named datum where PROJ 9.9.0 builds an
  `unknown` ellipsoid from the numbers (`grdproject/units`, reproduced with `projinfo -o
  WKT1_GDAL "+proj=longlat +a=6378137 +b=6356752.314 +datum=WGS84 +type=crs"`). 18 files differ
  between two runs with the same library (GMT is not deterministic there) and are listed apart.
- R 4.5.0 with sf 1.1-3, terra 1.9-60 and lwgeom 0.2-17 runs as an eleventh real client
  (`tools/clients/r.sh`, `docs/CLIENTS-r.md`): the 25 test scripts of sf and terra's tinytest
  suite run once with the libproj of PROJ 9.9.0 and once with proj-rs, the dependencies pinned
  by a dated CRAN snapshot, and the script fails when the two passes differ. The 25 outputs of
  sf are identical and terra passes its 981 results on both sides (`docs/CLIENTS-r.md`). Their paths through libproj found these gaps, each now compared with the reference libproj by
  `capi/tests/run.sh network_listing missing_input`, `tests/network_listing.rs` and a unit test
  of `src/crs.rs`:
  - the sort of `proj_create_operations` (`PROJ_GRID_AVAILABILITY_USED_FOR_SORTING`) took a CDN
    grid as available from its `proj.db` row, where PROJ opens it (`lookForGridInfo`): with the
    network on and no grid, `EPSG:4326` to `EPSG:5070` under `PJ_CRS_EXTENT_NONE` (terra's
    `proj_pipelines` default) listed grid operations ahead of the Helmerts of Hawaii and Alaska.
    `gridpath::available` now opens; the building of a pair, of a pipeline and of an
    instantiability mark uses `gridpath::known_available`, which does not, so
    `proj_create_crs_to_crs` still attempts no network open, as PROJ;
  - the `Cannot open <url>: <error>` line of a failed network open went nowhere: it now reaches
    the logger of the context of the call, once per open (47 and 49 lines for the two listings,
    as PROJ), through a per-thread channel the C library points at its context for the time of
    each entry point (`src/log_channel.rs`); it is not sent from inside the instantiation of a
    PROJ string by `proj_create`, where PROJ keeps only the last error line, nor twice when a
    failed point is replayed to find its message. A point whose grid does not open already gave
    infinity and `PROJ_ERR_OTHER_NETWORK_ERROR`; it now logs that line too;
  - `proj_list_get_count(NULL)` returned -1 instead of 0;
  - the NULL and wrongly typed arguments of `proj_create_projected_crs`,
    `proj_create_derived_projected_crs`, `proj_create_derived_geographic_crs`,
    `proj_create_geographic_crs_from_datum`, `proj_create_geocentric_crs_from_datum`,
    `proj_crs_create_bound_vertical_crs` and `proj_create_operations` give PROJ's object, errno
    and line (35 calls): `missing required input` with `PROJ_ERR_OTHER_API_MISUSE` for a NULL
    where PROJ says so, `Missing input datum_or_datum_ensemble` for the two datum constructors,
    NULL with nothing logged for a wrong type where PROJ logs nothing, and PROJ's own text
    otherwise (`vert_crs is not a VerticalCRS`, `source_crs is not a CRS or a
    CoordinateMetadata`...).
- The R client bench (`tools/clients/r.sh`) now agrees on all 27 files, the 99 `Cannot open`
  lines included (4 in sf, 95 in terra, as PROJ 9.9.0), where 154 were logged in terra's suite
  (`docs/CLIENTS-r.md`, points 7 to 9):
  - a context keeps the answers of `lookForGridInfo` as PROJ does (`cacheGridInfo_`): an LRU of
    128 keys, pruned once it passes 138, keyed by the grid name, the network state and
    `considerKnownGridsAsAvailable`, shared by the clones of a `ProjBuilder` and renewed where
    PROJ makes a new `DatabaseContext` (`proj_context_clone`, `proj_context_create`,
    `proj_context_set_database_path`, `proj_cleanup`); a grid that did not open is not tried
    again while its key is kept, and `proj_download_file` drops the keys of the file. The sort,
    the grid rejection (now network off, as `DisableNetwork`: it opened the 49 grids of
    `EPSG:5070` to `EPSG:4326`), the lookup before a network open,
    `proj_coordoperation_get_grid_used_count` (once per object) and
    `proj_coordoperation_is_instantiable` read it in PROJ's order, so the key sequence and the
    counts of a series of calls match the reference (`capi/tests/run.sh grid_miss_cache`,
    `tests/grid_miss_cache.rs`, `docs/PORTING-grid-info-cache.md`);
  - `proj_create_crs_to_crs` and `proj_create_crs_to_crs_from_pj` under `ONLY_BEST=NO` (the
    `only_best_default = off` of PROJ's `proj.ini`) with the network on sorted the candidates on
    the disk and dropped those with a missing grid, opening each grid at creation; PROJ asks
    `KNOWN_AVAILABLE` there and keeps them, so GDAL's `EPSG:5070` to `EPSG:4326` now fails with
    `PROJ_ERR_OTHER_NETWORK_ERROR` in the north as PROJ does, instead of using a Helmert;
  - a grid deferred at creation with the network on is opened at the first point only, its
    failure kept for the later points (`defer_grid_opening`), instead of a new open and a new
    `Cannot open` line at each point.
- Memory: the read-only `proj.db` embedded in proj-rs has no triggers (`data/proj-triggers.sql` holds
  them and writable copies replay them). Creating a transform peaks at about 2.5 MiB less, and starts
  faster. The embedded database is stored compressed, page by page (`data/proj.pages`): the binary
  is 7.6 MB smaller, creation takes about 9 ms more once per process, the conversions do not change.
  See [docs/PORTING-memory.md](docs/PORTING-memory.md).
- x86-64 has an AVX-512 batch path (8 lanes of `f64`, `src/simd/v8.rs`) behind the new `avx512`
  cargo feature (off by default; also relayed by `proj-rs-georust`). On an AVX-512 CPU,
  `batch_path()` gives `avx512` and every batch kernel runs 8 points at a time: Transverse
  Mercator/UTM, Lambert conic, Mercator/Web Mercator, `laea`, `somerc`, `sterea`, `cart` and
  Helmert, forward and inverse. The code is generic over the lane count (`Vector<N>` in
  `src/simd/vec.rs`), so one formula runs on AVX2 (4 lanes), AVX-512 (8) and NEON with the same
  bits per lane; only `asinh`/`atanh` differ between 4 and 8 lanes (their "all lanes small"
  branch depends on the group), within the same ULP bounds. The feature needs Rust >= 1.89 (the
  AVX-512 types of `std::arch`; `pulp/x86-v4` does not build below), so the MSRV (1.83) build
  never enables it and the CI `msrv` job lists the features explicitly without `avx512`. Measured
  on a Xeon 6985P-C with `proj-rs-bench`: batch conversions are 1.1x to 1.8x faster than the AVX2
  path (e.g. UTM 31 forward batch 19.3 -> 10.8 ns/point), one-point calls unchanged. Tests:
  digests per path in `src/simd/math.rs` and `tests/simd_bits.rs`/`tests/convert_array_golden.rs`
  (a `GOLDEN_AVX512` table), batch-vs-scalar in `tests/simd_batch.rs` over all lane positions of
  a group. See [docs/PORTING-simd.md](docs/PORTING-simd.md).

## 1.2.5

- aarch64 (Apple silicon, Linux ARM) has a batch path in lanes of four with NEON, as x86-64 has
  with AVX2: `batch_path()` gives `neon`. `V4` has a second realisation on two `float64x2_t`
  registers with the same API, built on the safe wrappers of `pulp`, so the vector math functions,
  the kernels and the formulas of the projections are the same code on both architectures and give
  the same bits (digests measured on AVX2 for the 11 functions of `math.rs`, checked on Apple
  silicon and Linux ARM, and for equatorial `laea`, `somerc`, `sterea`, `cart` and `helmert`,
  forward and inverse, checked on Linux ARM). Batches run 1.5 to 4 times faster than the portable
  path on an Apple M1 and a Neoverse N2. There is no `libmvec` and no Accelerate. The CI runs the whole suite on Linux ARM as well as on Apple silicon. See
  [docs/PORTING-simd.md](docs/PORTING-simd.md).

## 1.2.0

- Six more real clients run their own test suites once on libproj 9.9.0 and once on proj-rs, the
  scripts in `tools/clients/` and the results in `docs/CLIENTS-<name>.md`: SpatiaLite 5.1.0
  (104 of 108 tests on both sides, 0 logs that differ), georust/proj 0.31.0 (26 of 26 tests and 24
  of 24 examples on the C library; 24 of 26 on the facade, the two others explained),
  libgeotiff 1.7.4 (0 lines of `listgeo` and `geotifcp` that differ), PDAL 2.10.2 (140 of 142,
  the same two tests that read remote files fail on both), PostGIS 3.6.4 (247 of 247) and GRASS
  8.5.0 (the same result for each of 818 tests). With pyproj, QGIS and GDAL of 1.1.0 that makes
  nine.
- `proj_create` and `proj_create_from_wkt` follow PROJ more closely:
  - an operation or a CRS that `pj_init` refuses (`k <= 0`, `|lat_0| > 90`) is refused at creation,
    with PROJ's error code and text, and `proj_errno` is PROJ's (`capi/tests/run.sh`
    `errno_parity`);
  - a WKT that contains ` +proj=` is read as WKT, not as a PROJ string (PDAL);
  - `proj_create_from_wkt` adds the `validateParameters` warnings of PROJ, so GDAL caches the same
    CRS;
  - a `+proj=pipeline ... +type=crs` string that has no CRS shape is a PROJ-based operation, and
    `proj_pj_info` keeps an inverted one-step pipeline as a pipeline (GRASS);
  - a polar `stere` with `lat_ts` at the pole and `k != 1` is read as variant A (libgeotiff);
  - `proj_create_crs_to_crs` re-creates a side that fails with `proj_create` (SpatiaLite).
- The grammar errors of a WKT are PROJ's, byte for byte. The bison grammars of PROJ's WKT1 and WKT2
  parsers are ported (`tools/wkt-grammar/extract.py` writes the tables from the generated parsers
  of PROJ 9.9.0). On 21,342 WKT of the EPSG database and 64,703 malformed ones, there is no
  difference in the grammar errors. A grammar error that cuts a multi-byte character keeps PROJ's
  bytes in the list of errors, the log and the strict-mode failure (`WktParser::failure_bytes`,
  `projinfo::Report::warning_bytes`).
- CRS are read back as PROJ reads them: the axes of a polar `stere` or `laea` (`NORTH_POLE`,
  `SOUTH_POLE`), a CRS on the WGS 84 ensemble (`+datum=WGS84`), the orientation of a WKT1 Krovak,
  and the unit of a parameter in PROJJSON. The PROJ string of the WKT of all 13,719 EPSG CRS is
  libproj's.
- The 541 EPSG operations with a grid, read back from their WKT, export to a PROJ string: PROJ
  finds a parameter without an identifier by its name (`OperationParameter::getEPSGCode`), and so
  does `Parameter::epsg_code`. The 21,342 WKT of CRS and operations round-trip identically.
- A WKT1 projection that lacks a parameter is built as PROJ builds it: `UTM zone N` only with the
  four UTM parameters, and a polar stereographic with every parameter of its variant.
- Fixed: `projinfo` and the identification of a CRS panicked on a name with a multi-byte character
  (`Référence éé`), where a name was sliced at a byte index inside a character.

## 1.1.0

- The C library is tried against real clients, with their own test suites run once on libproj
  9.9.0 and once on proj-rs: pyproj 3.8.0 (`tools/clients/pyproj.sh`,
  [docs/CLIENTS-pyproj.md](docs/CLIENTS-pyproj.md)), and QGIS 3.34.4 and GDAL 3.13.3. Every pyproj
  test that passes on libproj passes; QGIS gives the same result test by test; GDAL's `osr` tests
  too, except three that point `PROJ_DATA` or the search path at another `proj.db`, which proj-rs
  embeds (a deliberate difference: [docs/PORTING-database-open.md](docs/PORTING-database-open.md)).
- About seventy fixes of the C API get there, each compared with libproj 9.9.0 by
  `capi/tests/run.sh` (33 comparisons): `proj_create` reads any object (URN, WKT and PROJJSON of
  operations, datums, ensembles, ellipsoids, coordinate systems) and every object exports to WKT
  and PROJJSON; a PROJ string without `+type=crs` is an operation; PROJ strings are cut and read as
  PROJ reads them (`pj_shrink` words, DMS angles, `+init=file:section`, `+init=AUTH:CODE` with other
  parameters, `+proj=latlon`, known ellipsoids, unread keys dropped); `proj_create_crs_to_crs`
  builds `ONLY_BEST`, `AUTHORITY`, the area of interest, two coordinate epochs and the `init=` rules
  of the context, and returns the single operation of a pair itself; `proj_pj_info` gives
  `pj_get_def`'s definition, in the authority axis order until normalized; `proj_trans` logs the
  `<step>: Invalid latitude` line of a refused point and keeps the error of PROJ's fallback; a
  PROJ-based operation has type 24; derived and temporal CRS, coordinate systems, grids and
  network availability answer as PROJ's do; WKT1 GDAL and ESRI details, CRS equivalence and
  `identify` follow PROJ.
- `set_allowed_intermediate_crs` no longer reads past the end of its array (it crashed pyproj).
- The C library archives carry `share/proj/proj.db`, for clients that look for the file (pyproj).

- The C library archives carry `lib/pkgconfig/proj.pc` and `lib/cmake/proj/proj-config.cmake`,
  as PROJ installs them: `pkg-config proj` and CMake's `find_package(PROJ 9 CONFIG)` (target
  `PROJ::proj`) find the library and report version 9.9.0. Both are relocatable.
- Two more release platforms: `linux-aarch64` (the tools and the C library, glibc 2.35) and
  `linux-x86_64-musl` (the tools only, one static executable for any Linux).
- The C library exports the geodesic API of PROJ: `geodesic.h` and its 21 `geod_*` functions
  (direct and inverse problems, lines, polygons), with the structures in the layout of PROJ 9.9.0.
  PROJ's `geodtest.c` passes against it. pyproj needs it to compile (`docs/CLIENTS-pyproj.md`).
- `Transformer` builds its candidates at their first use. A pair with several candidates on grids
  no longer reads every grid at `build()`: `EPSG:6364` to `EPSG:8801` with the parity grids builds
  in 0.55 s instead of 11.8 s in a dev build (the first transform then reads the grids it uses,
  3.4 s), and the peak memory of the build drops from 140 MB to 22 MB. On the eight points checked,
  the results are bit for bit those of the previous build, and the parity grids are unchanged. The
  release bench's median over its 214 cases is unchanged; one batch case moves by +3.9 % with no
  change to its code (see [docs/PORTING-transformer-build.md](docs/PORTING-transformer-build.md)).
- The AVX2 batch path has no `unsafe` left (57 gone from `src/simd/`): the intrinsics and the
  dispatch into code compiled with `avx2,fma` go through the safe API of `pulp` 0.22 (MIT, builds
  with Rust 1.83). Same instructions, same bits (`tests/simd_bits.rs`, 28 digests fixed before the
  change), and the batch cases of `proj-rs-bench` within -2.1 % to +1.3 % of the old code on their
  minimum: see [docs/PORTING-simd.md](docs/PORTING-simd.md).
- `proj-rs-bench` no longer calls libproj in-process (25 `unsafe` gone): `build.rs` compiles
  `src/bin/support/libproj_timer.c` against the libproj it finds, and the bench sends it the same
  points and reads back the same timings and images. Cases, names and history are unchanged; the
  libproj times agree with the old bench within the noise: see
  [docs/BENCHMARK.md](docs/BENCHMARK.md).
- No `unsafe` for the writability of `$HOME`: `access(2)` goes through `rustix::fs::access`, the
  same system call behind a safe API (Unix). The user directory is compared with PROJ's
  `projinfo` for a home without write permission, a home that is a file and a read-only mount:
  see [docs/PORTING-data-dirs.md](docs/PORTING-data-dirs.md).
- No `unsafe` left outside `capi/` for `atanh`: `projmath::atanh` no longer calls the C libm through
  `extern "C"`. Beyond the series domain it uses glibc's `__ieee754_atanh` formula over
  `f64::ln_1p`, bit for bit equal to glibc's `atanh` on 14 million inputs (edge cases included), and
  slightly faster (11.3 against 11.9 ns per call). On macOS and Windows it is no longer the
  platform's own `atanh`, within one ULP: see [docs/PORTING-simd.md](docs/PORTING-simd.md).
- `Transformer` is `Send + Sync`: several threads convert through one `&Transformer`, without a
  clone per thread. On the tested pairs and points, the results are bit for bit those of one thread.
  The state shared between points (the operation of the last point, and the pending warning of a
  failing candidate under the default `OnlyBest`) is atomic. Under several threads the order of the
  points is not defined: the documentation of `Transformer` and
  [docs/PORTING-transformer-sync.md](docs/PORTING-transformer-sync.md) say what that changes. Measured
  on one machine over 16 alternating series, `forward` and `forward_slice` stay within 1.7 % of the
  reference, on the median and the minimum. `clone` of a transformer with several candidates is about
  3 % slower on the minimum (4 % on the median); it is not a per-point path.
- Stable catalogue, database metadata and PROJ version on the native façade, so that an application
  no longer needs `proj_rs::unstable` for them. `Context::crs_catalog()` returns a `CrsCatalog`;
  `CrsCatalog::list(&CrsFilter)` lists the CRS of the database by `CatalogKind` (geographic 2D and
  3D, geocentric, projected, derived projected, vertical, compound, engineering), by authority, and
  with the deprecated ones only on `DeprecatedCrs::Include` (excluded by default). Each `CrsEntry`
  is one CRS and one of its areas of use, as `projinfo --list-crs` prints it: 17 EPSG CRS have two.
  `Context::database_metadata()` gives the layout version, `EPSG.VERSION`, `PROJ.VERSION` and
  `PROJ_DATA.VERSION` of `proj.db`; `proj_version()` gives the PROJ version ported (9.9.0). A
  database that cannot be read is `Error::Database`. The grid cache keeps `Cache`, already stable.
  The `unstable` module is unchanged. See [docs/API-v1.md](docs/API-v1.md) and
  `tests/stable_catalog.rs`.
- `Context::builder().hermetic()` builds a context that reads nothing from the machine: not
  `PROJ_NETWORK`, `PROJ_NETWORK_ENDPOINT` nor `PROJ_ONLY_BEST_DEFAULT`, no `proj.ini` wherever PROJ
  would look, no `HOME` for `~/` names, no working directory for a bare grid name. Its sources are
  its search path, its user directory and its own settings; the embedded `proj.db` is still used.
  Downloads and the chunk cache go only to the user directory the builder set. Open points:
  `PROJ_AUX_DB` and `PROJ_IGNORE_CELESTIAL_BODY` are still read by the database layer. See
  [docs/PORTING-context-hermetic.md](docs/PORTING-context-hermetic.md).
- A non-hermetic `Context` reads `proj.ini` from its search path and its user directory, as PROJ
  does once the search path is set, and not only from the default places.
- An unset `ONLY_BEST` (`OnlyBest::Default`) takes the context's default, as
  `proj_create_crs_to_crs` does: `PROJ_ONLY_BEST_DEFAULT=YES` (or `only_best_default = on` in
  `proj.ini`) makes a missing grid fail the transformer, as `cs2cs` 9.9.0 does. It was always the
  warning default.
- `Transformer` accepts a vertical CRS alone as source or target (`EPSG:4979` to `EPSG:3855` or
  `EPSG:5773`), as `proj_create_crs_to_crs` does: it refused the pair with `has no geodetic base to
  prepare its candidates`. Such a CRS has no horizontal coordinates, so its candidates are not
  reprojected, as for a geocentric CRS. With the grid the value is the one of `EPSG:4326+5773`;
  without it the ballpark operation is kept, as `cs2cs` 9.9.0 does.
- All of Karney's geodesic library is Rust, called by PROJ or not: the area `S12`, the polygons
  (`geod_polygon_*`, `geod_polygonarea`), `geod_inverseline`, `geod_directline`. The public
  `proj_rs::geodesic` module has `Geodesic::wgs84()`, `Geodesic::polygon_area(&[(lat, lon)])`
  returning the area and the perimeter, and `Polygon` for the incremental calls. Checked against the
  C library on 1 981 cases. See [docs/PORTING-geodesic.md](docs/PORTING-geodesic.md).
- `Transformer::last_used_operation()` names the single operation of a transformer (name,
  accuracy, ballpark flag) instead of returning it without a name, and `is_ballpark()` is true
  when a ballpark operation was the one chosen among several: it was always false. An application
  can refuse an approximate conversion by reading it after the conversion.
- `Transformer` finds the grids of its context's search path when one candidate operation is left
  (for instance `EPSG:4979` to `EPSG:4326+5773` with `Ballpark::Forbidden`): the operation was
  created outside the context and failed with `illegal value for +grids`.
- `Ballpark::Forbidden` no longer lets a ballpark operation through when the grid is missing: the
  `DiscardIfMissing` rerun re-added the operations the filter had dropped. The build now fails, as
  PROJ's `--no-ballpark` does.
- Minimum supported Rust version back to 1.83, the measured floor (it was declared 1.100 in
  1.0.0 because the code used newer standard-library methods; `src/compat.rs` now holds their
  equivalents). The release is still built with 1.100. A project on Rust 1.83 to 1.99 compiles
  the crate without `--ignore-rust-version`.
- The geodesics (`geod`, `invgeod`, the `aeqd` and `gnom` projections) are Rust: Charles Karney's C
  library is ported, and no longer compiled. `cargo build` needs a C compiler for SQLite only. The
  results are the same bits as the C code's on the same math library. See
  [docs/PORTING-geodesic.md](docs/PORTING-geodesic.md).
- `Proj::convert_array` and `Proj::convert_iter` convert fewer than 8 points one at a time instead
  of through the vector path, which costs more than it saves there: a lone point cost two to five
  times as much as `convert`, and now costs the same. From 8 points the vector path wins. The result
  is `convert`'s, bit for bit under 8. See
  [docs/PORTING-convert-iter.md](docs/PORTING-convert-iter.md).
- `Proj::convert_iter` converts the points of an iterator in blocks, through the vector path of
  `convert_array`: about twice as fast as `convert` one point at a time. The items are those of
  `convert`, errors included. See [docs/PORTING-convert-iter.md](docs/PORTING-convert-iter.md).

## 1.0.0

The first release. PROJ 9.9.0, ported to Rust.

- Native Rust API (`proj-rs`), drop-in for the georust `proj` 0.31 crate (`proj-rs-georust`) and
  the C API of `proj.h` (`proj-rs-capi`: 292 functions, as a replacement for libproj 9.9.0).
- Same results as PROJ 9.9.0 to 1 µm on linear coordinates and 1e-11 degree on angles, checked
  against PROJ's own `gie` suite, C++ unit tests and command-line cases.
- `proj.db` embedded: EPSG codes and the operation catalogue need no file. No TLS library
  unless the `network` feature is on.
- Command-line tools (`cct`, `cs2cs`, `proj`, `invproj`, `geod`, `invgeod`, `gie`, `projinfo`)
  in one executable, `proj-rs`.
- Release archives for Linux x86_64, macOS arm64 and x86_64, Windows x86_64: the tools, and the
  C library with its headers, with `SHA256SUMS`. See
  [docs/release-notes/v1.0.0.md](docs/release-notes/v1.0.0.md).
- Minimum supported Rust version: 1.100.
