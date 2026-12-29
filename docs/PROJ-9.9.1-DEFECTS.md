# Défauts de PROJ 9.9.1 que le port reproduit

Sauf mention contraire, le port donne la même réponse que PROJ, même quand elle est fausse. Cette page liste les cas connus,
trouvés par les preuves Lean (branche `claude/formal`), par comparaison au hasard et par calcul indépendant. Aucun n'est corrigé ici : le
faire serait un écart volontaire, à décider cas par cas. Les théorèmes cités sont dans
`formal/lean/ProjProofs/` de cette branche.

## Réponse fausse, sans erreur

Commande : `echo "<point> 0 0" | cct <proj> | cct -I <proj>`. Le point rendu devrait être le point donné.

| Projection | Point | Rendu | Théorème |
|---|---|---|---|
| `+proj=laea +R=1 +lat_0=50` (`aeqd` aussi) | `90 56` | `0 56` | `Laea.back_oblique`, `Aeqd.back_oblique` |
| `+proj=ccon +lat_1=-45 +R=6371000` | `10 -30` | `115.44 -111.21` | `Ccon.south_wrong` |
| `+proj=lcca +lat_0=-40 +ellps=GRS80` | `3 -38` | `82.97 -134.94` | `Lcca.south_wrong` |
| `+proj=geos +h=35785831 +R=6378137` | `120 10` | `45.95 8.33` | `Geos.sphere_sees_through` |
| `+proj=krovak +ellps=GRS80` | `15 50` | `15.000908 50.001189` | `Krovak.inverse_ignores_scale` |
| `+proj=tmerczoned +ellps=GRS80 +width=12` | `1 0` | `-2.026 0` | `zone_missed` |
| `+proj=misrsom +path=1 +ellps=GRS80` | `31.5 -5` | `16.036560 -11.550807` | mesuré, pas prouvé |

- `laea` et `aeqd` : seuls les méridiens à 90° du centre sont touchés, sur la sphère.
- `tmerczoned` : dès que l'abscisse locale dépasse 500 km.
- `hammer` avec `+M` différent de 1 : l'inverse ne rend pas le point.
- `bipc` : un arc cosinus hors bornes donne 1 rad.
- `tissot` : l'origine n'a pas pour image (0, 0).
- `robin` : la longitude n'est pas vérifiée sur la ligne du pôle.
- `poly` : l'inverse ellipsoïdal peut rendre une latitude impossible.
- `mbt_fps`, `hatano` : la convergence de l'inverse n'est pas vérifiée.
- `molobadekas` avec une échelle de −1000000 : l'inverse divise par zéro.
- `ctable2` : le bord nord de la grille est testé avec le pas en longitude.

## Usage courant : réponse fausse d'un système officiel

Trouvés en comparant PROJ à une valeur calculée à part, sans son code (formule publiée en haute précision, aller-retour,
facteurs par différences finies). Reproduits avec les binaires de PROJ 9.9.1 et du port.

| Système | Exemple | PROJ et le port | Valeur juste | Cause |
|---|---|---|---|---|
| Belge Lambert 72, `EPSG:31300`, et toute méthode EPSG 9803 | `EPSG:4313`, 50.6795725 N 5.8073703 E | 252508.511, 153048.640 | 251763.204, 153034.133 | la rotation de 29,2985″ de la variante belge est oubliée : 745 m. `EPSG:31370`, le même système écrit en Lambert ordinaire, est juste |
| Lambert zones de Paris, `EPSG:27561` à `27574` | `proj -V EPSG:27561`, 2.33722917 49.5 | convergence 1° 46′ 38″ | 0 | les facteurs (`proj -S`, `-V`, `proj_factors`) oublient `+pm`. Les coordonnées sont justes |
| Perspective verticale, EPSG 9838 | exemple de la note EPSG 7-2 | −188468.62, −128568.27 | −188878.77, −128550.09 | traduite en `nsper`, qui est sphérique et ignore la hauteur de l'origine : 410 m |

### Un système exporté en texte, puis relu

- `EPSG:9311` (US National Atlas, azimutal équivalent sur la sphère) écrit en `WKT1_ESRI` ou `WKT1_GDAL` est relu comme ellipsoïdal :
  NAD27 `-90 40` donne 852122.91, −503875.77 au lieu de 850045.55, −504360.11, soit 2,1 km. La chaîne PROJ, le WKT2 et le PROJJSON sont
  justes. Le port relit bien le `WKT1_GDAL` tant que son code EPSG y figure.
- `EPSG:8044` et `8045` (Cassini, axes sud puis ouest) : la chaîne PROJ et le `WKT1_GDAL` perdent le sens des axes. `48 31.7` donne
  −7771.41, −4270.36 au lieu de 4270.36, 7771.41.

### Une opération EPSG entre une hauteur et une profondeur

`EPSG:5400`, 5402, 5405, 5413, 5414, 5441, 5442, 5446, 5453, 5454 et 5455, demandées par leur code : l'axe n'est pas inversé.
`2 48 100` avec 5400 donne 72 au lieu de −128. Les onze codes sont dépréciés ; `EPSG:5705` vers `EPSG:5706` est juste.

## Projections : réponse fausse, sans erreur

| Définition | Point | PROJ et le port | Valeur juste | Cause |
|---|---|---|---|---|
| `+proj=omerc +lat_0=30 +lonc=10 +alpha=-90 +ellps=GRS80` (270 aussi) | `10 30`, le centre | 20003804.543, 0 | 0, 0 | sur `cos(B·λ) = 0`, `u = A·λ` perd le signe |
| `+proj=omerc +lat_0=0.5 +lonc=10 +alpha=90 +ellps=GRS80` | `10 0.5`, le centre | −10.121, 0 | 0, 0 | arc sinus pris au voisinage de 1 |
| `+proj=tpeqd +lon_1=170 +lat_1=-30 +lon_2=-160 +lat_2=-50 +R=6371000` | `170 -30` | 9685249.702, −7001407.818 | −1673728.122, 0 | milieu pris du mauvais côté de l'antiméridien ; juste avec `+lon_2=200` |
| `+proj=bipc +R=6371000` | `-80 9`, aller-retour | `-78.501926 10.455344` | `-80 9` | à l'aller, la seconde tangente est oubliée : environ 225 km |
| `+proj=gs48`, `lee_os`, `mil_os` | `-96 39`, le centre de `gs48` | 0, −20670.771 | 0, 0 | `es` est mis à zéro mais pas `e` ; juste avec `+R=6370997` |
| `+proj=merc +ellps=GRS80 +R_C +lat_0=45` | `2 45` | rayon 6356752 | rayon 6378101 | la sphère conforme est calculée avant que `lat_0` soit lu |
| `+proj=weren +R=6371000`, `putp4p` | `30 90`, aller-retour | latitude 89.998268 | 90 | constantes tronquées à neuf chiffres : 193 m au pôle, 3 mm à 45° |
| `+proj=gs48`, `alsk`, `gs50` | `-121 27`, aller-retour de `gs48` | `-120.976124 27.015960` | `-121 27` | l'inverse divise par un autre demi-grand axe |
| `+proj=somerc +R=6371000` | `170 10` | le même point que `10 10` | x = 18903137.530 | la carte se replie au-delà de 90° |
| `+proj=molodensky` au pôle | `10 90` | longitude −31337545992134 | −63.435 par le passage cartésien, ou un refus | la division par `cos(90°)` n'est pas arrêtée |
| `+proj=krovak +R=6377397.155`, facteurs | `15 50` | h = 0.993236 | h = 0.999909 | les facteurs gardent l'ellipsoïde écrit |

- `geocent` avec un datum à décalage (`+proj=geocent +datum=carthage`, `2 45`) : PROJ donne l'angle à Helmert comme si c'était un
  XYZ et rend `0 0 -331`. Le port laisse le décalage de côté et rend le XYZ local.
- `gridshift` avec une grille de hauteur seule (`VERTICAL_OFFSET_*`, `ELLIPSOIDAL_HEIGHT_OFFSET`) : près d'un nœud sans donnée, la
  hauteur ressort inchangée, sans erreur. `vgridshift` pondère les nœuds restants du même fichier.
- `hgridshift` applique la valeur « sans donnée » d'une grille GeoTIFF comme un décalage (−9999″, soit 2,8°) ; `gridshift` refuse
  le même fichier.
- `healpix` et `rhealpix` sur un ellipsoïde : les facteurs sont trop grands de 0,11 % en longueur et 0,22 % en surface, car
  `setup` remplace `a` par le rayon de la sphère de même surface.
- `tmerczoned` sans `+width` rend x = −2147483646842306 au lieu d'un refus (division par zéro). Le port refuse.
- `peirce_q` : l'inverse refuse 16 % des points de l'hémisphère sud que l'aller a rendus (0,65 % avec `+shape=square`).
- `unitconvert` : une date avant 1859 est fausse. 18000101 en `yyyymmdd` donne le `mjd` 45 au lieu de −21504, 1800.0 en
  `decimalyear` donne −21490. Un `mjd` négatif vers `yyyymmdd` donne une date absurde ou ne finit pas (le port rend 0). Et `mjd`
  60000.6 donne le 26 février 2023 au lieu du 25, car le jour est arrondi.
- `tinshift` peut refuser un point placé exactement sur le bord du dernier triangle, selon l'ordre de ses sommets.
- Un aplatissement donné en plus de `+ellps` est ignoré sans message quand la chaîne est lue comme un système (`cs2cs`,
  `projinfo`), et appliqué quand elle est lue comme une opération (`cct`) : `+f` avec `+ellps=GRS80`, `+rf` avec un ellipsoïde
  défini par ses deux axes (`clrk66`). `+proj=merc +ellps=GRS80 +f=0.01` à 45° : 5591295,918 par `cs2cs`, 5531472,551 par
  `cct`. `+rf`, `+a` et `+b` avec `+ellps=GRS80` sont bien lus.

Vus et écartés, car hors du domaine de la projection : `gstmerc` au-delà de 90° du méridien central, `sterea` à moins de 0,3° de
l'antiméridien du centre, `s2` sur la face opposée.

## Point refusé ou accepté à tort

- `som`, `lsat`, `misrsom` : le test d'arrêt lit `l == 0`, alors qu'une boucle non convergée finit à
  `l = -1`. Une convergence au dernier tour est refusée, une non-convergence est acceptée. Mesuré, pas
  prouvé : 48 points sur 1,5 million pour `lsat`.
- `imw_p` avec `+lat_2=0` et `lat_1` au sud : l'inverse refuse tout point hors de l'équateur
  (`Imw.inverse_south_of_equator`).
- `moll`, `hammer`, `robin` : l'inverse refuse le méridien 180°.
- `+inv` sur l'en-tête d'un pipeline dont les étapes ont des unités : `+proj=pipeline +inv +step +proj=unitconvert +xy_in=deg
  +xy_out=rad +step +proj=utm +zone=31` est refusé (« Mismatched units between step 1 and 2 »). Le port l'accepte et rend le même
  point que `cct -I` sur le pipeline sans `+inv`.
- `cs2cs EPSG:5789 EPSG:7979`, profondeur vers hauteur du même niveau : PROJ refuse (« CRS has no geodetic CRS »), le port rend −100
  pour 100, la bonne valeur. Même refus pour 5614 vers 7979.
- Une latitude 1e-11° au-delà du pôle sud est refusée, alors qu'au nord elle est ramenée à 90°.

## Autres

- Chaîne `tmerc +axis=swu` puis `+inv tmerc` : la simplification de Krovak retire les deux étapes et
  rend l'axe à l'envers. `cct` de PROJ donne `-50 -10` pour `10 50`. Le calcul du port est juste, mais
  son texte PROJ écrit la même simplification.
- L'ordre des opérations candidates (`SortFunction`) n'est pas un ordre : trois candidats peuvent former
  un cercle. Le résultat dépend alors de l'algorithme de tri de libstdc++, que le port reproduit.
- `unitconvert` de `mjd` 0 vers `yyyymmdd` : PROJ rend 18580421. Le port rend 18581117, la bonne date.

## Écarts du port, sans gravité

- Les 21 codes EPSG dont la méthode n'est pas programmée (9816, 9817, 9826, 9828, 9830) : le port les refuse à la création, PROJ les
  accepte et rend `* * inf` à chaque point.
- `cct` avec deux colonnes (`2 45`) : PROJ refuse presque toutes les opérations, le port rend les bonnes coordonnées suivies de
  `inf inf`. Avec `-z 0`, les deux répondent pareil.
- PROJ simplifie une chaîne avant de la calculer : deux étapes inverses l'une de l'autre et `noop` disparaissent. Le port calcule la
  chaîne telle qu'elle est écrite. Sur une chaîne qui contient une telle paire, il peut rendre 200° pour −160°, ou refuser le point
  si la paire est en grades (`grad` vers `rad` puis `rad` vers `grad`, suivi de `longlat`).
- Au dernier bit près, sur une frontière (`robin`, `wag4`, `wag5` au méridien 180, coutures de `peirce_q`), l'un peut accepter un
  point que l'autre refuse.
