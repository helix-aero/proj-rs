# Correctifs de PROJ 9.9.1 : modèle ISO 19111 et outils

Référence : PROJ 9.9.1, sources et binaires `proj`, `cs2cs`, `projinfo`, `libproj`. Tri d'origine :
[issue 405](https://github.com/helix-aero/proj-rs/issues/405). Les correctifs de projection, de
grille et de réseau ont leur propre fiche (`PORTING-krovak.md`, `PORTING-ortho.md`,
`PORTING-tmerc.md`, `PORTING-gridshift.md`, `PORTING-network.md`).

| Lot | Règle de PROJ 9.9.1 | Code | Test |
|---|---|---|---|
| U4 | `TOWGS84` pris sur une transformation inverse : ce sont les paramètres de l'inverse approchée | `bound.rs` `towgs84_strict` | `unit_crs_bound_to_wgs84.rs` |
| U5 | PROJJSON d'une Helmert inverse : l'inverse approchée, comme en WKT | `json.rs` `write_transformation` | `approx_inverse_export.rs` |
| U6 | WKT1_ESRI des méthodes équivalentes sphériques (EPSG 1027 et 9834) | `esri_parammap.rs` | `export_wkt1_esri_registered_text.rs` |
| U7 | `promoteTo3D` et `demoteTo2D` d'un CRS d'ingénierie | `identify.rs`, `crs_ops.rs` | `test_crs.rs` |
| U8 | Deux hauteurs d'un même datum dans deux unités : un changement d'unité, sans grille | `equiv.rs` `same_datum`, `compound.rs` | `compound_candidate_set.rs` |
| U9 | Une opération construite depuis un export PROJ écrit `set v_4` dans son inversion, sans échanger ses époques ; son inverse n'a plus d'époque | `transform_export.rs`, `buildop.rs` `inverse` | `unit_op_compound_epoch_ht2.rs`, `unit_op_geog_point_motion_ctx.rs` |
| U10 | `normalizeForVisualization` : un CRS vertical n'a pas d'axe horizontal, il suit l'autre extrémité ; les époques sont gardées | `normalize.rs` | `unit_op_normalize_for_visualization.rs` |
| `CRS@époque` | Le texte entier est lu d'abord, puis coupé au premier `@` | `json.rs` `create_object_from_user_input_with_init_rules` | `cli_yaml/test_cs2cs_various.yaml`, `cli_yaml/test_projinfo.yaml`, `capi/tests/normalize_operation.c` |
| `proj` | Étiquettes de `-V` : direction des axes, ou leur nom sur un CRS polaire | `proj_cli.rs` `CrsAxes` | `cli_yaml/test_proj.yaml` |

## Axes de `proj`

`proj` traitait seulement l'ordre des axes, et seulement à l'écriture du texte. Le signe des axes sud
et ouest, l'entrée de `-I`, la sortie binaire et les CRS polaires suivaient l'ordre est, nord. La
projection rend maintenant les coordonnées dans les axes du CRS (`ProjectedCRS::axis_order`, la règle
de `addUnitConvertAndAxisSwap`), et l'inverse les lit ainsi. Les axes sont ceux du CRS que la recherche
d'opération retient (`CoordinateOperationContext::resolved_crs`, `getResolvedCRS` de PROJ) : un WKT
sans identifiant prend ceux du CRS de même nom dans la base quand les deux sont équivalents.

Mesure contre la référence : 19 CRS avec `-V`, `-S`, `-V -s` et sans option, identiques ; 8 CRS à
l'inverse avec 6 jeux d'options, identiques sauf le dernier bit de la sortie binaire de `EPSG:2065`.

## Opérations en plusieurs étapes dans l'API C

Une `ConcatenatedOperation` listée par `proj_create_operations` ne porte pas toujours sa paire de CRS.
`proj_get_source_crs`, `proj_get_target_crs`, `proj_normalize_for_visualization` et
`proj_get_suggested_operation` la lisent alors sur la première et la dernière étape
(`ConcatenatedOperation::crs_pair`), au lieu de rendre NULL. Mesure : `normalize_operation.c`.

## Époques, noms et texte des opérations

| Règle de PROJ 9.9.1 | Code | Test |
|---|---|---|
| Une paire dont un seul côté porte une époque : elle remplace le temps de chaque point (`hasCoordinateEpoch`) | `proj_iso.rs` `map`, `capi/src/trans.rs` | `dated_vertical_pairs.c` |
| Deux époques sur un même CRS : `noop` dans l'ordre du CRS, `set v_4` à chaque bout après normalisation | `proj_iso.rs` | `crs_to_crs_two_epochs.rs` |
| La dernière opération utilisée est l'objet ISO, avec son nom, ses époques et ses exports | `proj/raw.rs` `last_used_as` | `dated_vertical_pairs.c` |
| Nom de l'inverse, texte de la précision, étapes orientées d'une opération en plusieurs étapes | `buildop.rs`, `geodetic_ops.rs`, `json.rs` | `dated_vertical_pairs.c` |
| `applyAxisOrderReversal` rend un nouveau système de coordonnées, sans identifiant, y compris pour un CRS polaire (`EPSG:5482`) | `normalize.rs` | `unit_op_normalize_for_visualization.rs` |
| Un système de coordonnées écrit son `id` en PROJJSON quand son CRS n'en a pas | `json.rs` `write_cs` | `unit_io_lot_remaining.rs` |

## Chaînes PROJ

`createFromPROJString` construit l'opération avant d'accepter la chaîne d'un CRS, sauf la recherche
des grilles. Les refus et leurs textes suivent donc `pj_init` (`projstring.rs` `proj_string_refusal`,
`proj_string_crs_frame_check.rs`). Une méthode qui n'a qu'une forme PROJ s'applique sans son drapeau
(`+proj=mill`, `+proj=vandg`).

`proj_words.rs` coupe les mots d'une chaîne pour le moteur et pour le modèle ISO : un guillemet n'ouvre
une valeur qu'après `=`. Le moteur retirait tous les guillemets et refusait `+lat_ts=45d30'30"N`.

`cs2cs` ajoute `+type=crs` à ses deux côtés. Un côté illisible écrit son erreur, puis compte comme
absent : l'autre côté, s'il est projeté, donne sa base géographique (`cli_yaml/test_cs2cs_sides.yaml`).

## Écarts ouverts

- `cs2cs EPSG:8254@2002 EPSG:8254@2010` sans la grille canadienne : mêmes coordonnées, mais PROJ écrit
  en plus deux fois `deformation: could not find required grid(s).`
- `+proj=tmerczoned` sans `+width` : PROJ rend des coordonnées absurdes (-2·10¹⁵ m), proj-rs refuse.
- `EPSG:32632` vers `EPSG:5776` hors du mode `ONLY_BEST=NO` : PROJ échoue avec
  `Inconsistent chaining of CRS in operations`, proj-rs rend l'opération enregistrée.
- `cs2cs EPSG:4326 +proj=utm +zone=31`, sans `+to` : PROJ refuse, proj-rs répond.
- Une opération qui n'est pas une projection (`geoc`, `set`, `unitconvert`, `topocentric`...) donnée
  comme CRS n'a pas toujours le même sort ni le même export.
- Le texte de refus de quelques projections (`bonne`, `chamb`, `lsat`, `tpeqd`...) nomme le paramètre
  autrement ; le refus et son code sont les mêmes.
- `proj -I -o EPSG:2065` : dernier bit de la sortie binaire, par l'inverse en série de `krovak`
  (`PORTING-conformal-inverse.md`).
