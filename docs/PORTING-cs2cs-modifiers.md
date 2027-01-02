# Paramètres lus autour de toute opération

Référence PROJ 9.9.1 : `init.cpp` (`pj_init_ctx_with_allow_init_epsg`), `ellps.cpp`,
`create.cpp` (`cs2cs_emulation_setup`), `fwd.cpp`, `inv.cpp`, `projections/ob_tran.cpp`,
`apps/cct.cpp`. Trouvé par comparaison au hasard avec `cct` de PROJ (paramètres bizarres, puis
modificateurs `cs2cs` sur une quarantaine d'opérations). Tests : `tests/cs2cs_modifiers.rs`,
`tests/pj_init_params.rs`, `tests/boolean_params.rs`, valeurs prises dans `cct -d 9` de PROJ.

## Défauts corrigés

| Cas | Avant | Maintenant, comme PROJ |
|---|---|---|
| `+inv` sur une opération seule | ignoré : calcul dans le mauvais sens | l'opération est une chaîne d'une étape inversée (`PROJStringParser`) ; l'app `proj` l'ignore, comme PROJ |
| `+towgs84`, `+nadgrids`, `+geoidgrids`, `+axis` sur `cart`, `molodensky`, `hgridshift`, `noop`, `unitconvert`… | ignorés sans message (100 m sur `cart +towgs84=100,0,0`) | appliqués autour de l'étape ; une grille absente est un refus |
| `+lon_0`, `+pm`, `+geoc`, `+z_0`, `+vto_meter`, `+lon_wrap` sur un décalage par grille ; `+to_meter` sur `topocentric` | ignorés | appliqués |
| `+geoc` avec un changement de datum | latitude convertie après le datum | avant |
| `+geoc` sur une projection qui force une sphère | latitude convertie (jusqu'à 20 km) | laissée telle quelle |
| `+datum=NAD27 +towgs84=…` | `towgs84` gagnait | `nadgrids` gagne (`pj_datum_set`) |
| `ob_tran` | axes et datum appliqués deux fois, faux est de la cible ajouté, `+lat_1` de la cible refusé, degrés pour `+o_proj=longlat` | noyau nu de la cible (`link->fwd`), cadre de `ob_tran`, radians |
| `+no_defs` ou `+rf`, `+es`, `+b` sans demi-grand axe | sphère ou GRS80 par défaut | refus |
| Clé sans valeur (`+zone`, `+to_meter`, `+k_0`) | valeur par défaut | 0, donc refus là où 0 est refusé |
| `+x_0=1_000` | 1000 | refus (PROJ lit 1) |
| `+pm` en radians (`0.5r`) | refus | lu en radians |
| `s2 +geoc`, inverse | latitude géographique | latitude géocentrique |
| Inverse de `lcc` quand Newton ne converge pas (aplatissement extrême) | dernière valeur calculée | refus |
| Angles en DMS : `12d30'r`, `-12d30mn`, `10°30'W` | 12 radians, +12,5°, refus | lus par `dms::dmstor`, le même code que l'entrée des points ; une fin de texte que PROJ ignore est refusée, sauf `m`, `mn` et `r` |
| `calcofi` avec `+units` ou `+to_meter` | ignorés | appliqués |
| `nzmg +geoc`, inverse | latitude géographique | latitude géocentrique |
| `+omit_fwd`, `+omit_inv` sur une opération seule | ignorés | l'opération est une chaîne d'une étape |
| Grille `CTABLE V2` avec un autre neuvième octet | refusée | lue : PROJ compare neuf octets, le dernier est nul |
| `cct` | `*` à chaque refus, pas de `-c`, `-s`, commentaires perdus, `-I` sans inverse accepté | texte et codes de sortie de PROJ |

## Écarts volontaires

- **Refus plutôt qu'une valeur surprenante.** PROJ lit `0x10` comme 16, `inf` et `nan` comme des
  nombres, `1_000` comme 1 : ici ce sont des valeurs refusées. Même règle pour une clé inconnue et
  pour `tmerczoned` sans `+width` (PROJ divise par zéro et rend `-2147483644422034`).
- **`+proj=geocent +towgs84=…` en opération.** PROJ ne crée pas le `cart` WGS84 dans ce cas et donne
  des angles à Helmert : le résultat n'a pas de sens (`-0 0 -541`). Le datum est laissé de côté. Un
  CRS `+proj=geocent +towgs84` passe par `cs2cs` et n'est pas touché.
- **`ob_tran` d'une cible qui remplace `P->a` seul** (`krovak`, `gs50`) : PROJ multiplie par le `a`
  de `ob_tran` et divise par un autre au retour. Le port garde les deux d'accord.
- **`laea` hors du disque**, cas polaire de l'ellipsoïde : PROJ rend une latitude `nan` sans erreur,
  le port refuse le point.
- **Étapes qui s'annulent.** `PROJStringFormatter` retire `cart` suivi de `+inv cart` : PROJ rend
  alors un point dont la latitude dépasse 90°, le port le refuse.
