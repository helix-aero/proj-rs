# Défauts de PROJ 9.9.1 corrigés dans proj-rs

proj-rs suit sa propre voie : quand PROJ se trompe, proj-rs donne la bonne réponse (`CLAUDE.md`, « PROJ est une référence, pas
un modèle »). Cette page liste les défauts trouvés dans PROJ 9.9.1, ce que proj-rs répond, et ce qui reste ouvert. Ils viennent des
preuves Lean (`formal/`), de comparaisons au hasard et de calculs indépendants (formule publiée en haute précision, aller-retour,
différences finies).

Chaque correction a son test dans `tests/proj_defects_fixed.rs`, dont la valeur attendue ne vient ni de PROJ ni du code testé. Les
suites reprises de PROJ gardent ses valeurs ; un cas où elles sont fausses est nommé avec sa raison : `CORRECTED` dans
`tests/gie_run.rs`, `tests/parity/known.tsv` pour les corpus.

## Systèmes officiels

| Système | Exemple | PROJ 9.9.1 | proj-rs | Cause |
|---|---|---|---|---|
| Belge Lambert 72, `EPSG:31300`, et toute méthode EPSG 9803 | `EPSG:4313`, 50.6795725 N 5.8073703 E | 252508.511, 153048.640 | 251763.206, 153034.133 | la rotation de 29,2985″ de la variante belge était oubliée : 745 m |
| Perspective verticale, EPSG 9838 | exemple de la note EPSG 7-2 | −188468.62, −128568.27 | −188878.77, −128550.09 | traduite en `nsper`, sphérique et sans la hauteur de l'origine : 410 m |
| Lambert zones de Paris, `EPSG:27561` à `27574` | `proj -V`, 2.33722917 49.5 | convergence 1° 46′ 38″ | 0 | les facteurs oubliaient `+pm` ; les coordonnées étaient justes |
| `EPSG:9311` relu depuis son `WKT1` | NAD27 `-90 40` | 852122.91, −503875.77 | 850045.55, −504360.11 | le WKT1 ne distingue pas la méthode sphérique : 2,1 km |
| `EPSG:8044` et `8045` relus depuis leur chaîne PROJ ou leur `WKT1_GDAL` | `48 31.7` | −7771.41, −4270.36 | 4270.36, 7771.41 | le sens des axes était perdu |
| `EPSG:5400` et dix autres opérations entre hauteur et profondeur, demandées par leur code | `2 48 100` | 72 | −128 | l'axe vertical n'était pas inversé |

- **Perspective verticale sur l'ellipsoïde** : proj-rs ajoute `+proj=nsper +ellipsoidal +h=<hauteur du point de vue> [+h_0=<hauteur de
  l'origine>]`. PROJ ignore `+ellipsoidal` et calcule la version sphérique : la chaîne n'est pas portable. Sans `+ellipsoidal`,
  `nsper` ne change pas. Un point en hauteur est dessiné tant que l'ellipsoïde ne le cache pas, donc aussi au-delà de son propre horizon.
- **Belge 9803** : la conversion s'écrit en `+proj=lcc` avec `lon_0` décalé. Le décalage dépend de l'ellipsoïde : une conversion seule,
  sans CRS, est refusée en chaîne PROJ.
- **`EPSG:9311`** : le `WKT1_GDAL` porte la définition dans `EXTENSION["PROJ4"]` ; le `WKT1_ESRI`, qui n'a pas de place pour elle, est
  refusé.
- **5405 et 5414** : l'EPSG a publié pour ces deux codes un décalage du signe opposé, puis les a remplacés par 5454 et 5455. proj-rs
  applique la valeur publiée.

## Projections

L'aller-retour est `echo "<point> 0 0" | cct <proj> | cct -I <proj>`.

| Définition | Point | PROJ 9.9.1 | proj-rs |
|---|---|---|---|
| `laea`, `aeqd` sur la sphère, à 90° du centre | `90 56`, aller-retour | `0 56` | `90 56` |
| `ccon +lat_1=-45` | `10 -30`, aller-retour | `115.44 -111.21` | `10 -30` ; un point au-delà du sommet du cône est refusé |
| `lcca +lat_0=-40` | `3 -38`, aller-retour | `82.97 -134.94` | `3 -38` |
| `geos` sur la sphère, face cachée | `120 10` | `45.95 8.33` au retour | refus |
| `krovak` avec un autre ellipsoïde que Bessel | `15 50`, aller-retour | `15.000908 50.001189` | `15 50` |
| `tmerczoned +width=12` | `3 50`, aller-retour | une autre zone | `3 50` ; un point de deux zones est refusé |
| `misrsom +path=1`, comme `som` | `26.350858 -7.715603`, aller-retour | `22.157450 -8.981994`, dessiné 15 000 km plus loin | refus |
| `omerc` à 90° ou 270° d'azimut | `10 30`, le centre | 20003804.543, 0 | 0, 0 |
| `omerc +lat_0=0.5 +alpha=90` | `10 0.5`, le centre | −10.121, 0 | 0, 0 |
| `tpeqd` à cheval sur l'antiméridien | `170 -30` | 9685249.702, −7001407.818 | −1673728.122, 0 |
| `bipc` | `-80 9`, aller-retour | `-78.501926 10.455344` | `-80 9` |
| `bipc` dans le Pacifique sud | `-132.8358 -55.4071`, aller-retour | `-146.1709 -23.5796` | `-132.8358 -55.4071`, ou un refus sur la couture des deux cônes |
| `gs48`, `lee_os`, `mil_os` avec un ellipsoïde | `-96 39`, le centre de `gs48` | 0, −20670.771 | 0, 0 |
| `gs48`, `alsk`, `gs50` | `-121 27`, aller-retour de `gs48` | `-120.976124 27.015960` | `-121 27` |
| `merc +R_C +lat_0=45` | rayon de la sphère, GRS80 | 6356752 | 6378101 |
| `weren`, `putp4p` | `30 90`, aller-retour | latitude 89.998268 | 90 |
| `somerc` au-delà de 90° | `170 10` | le même point que `10 10` | x = 18903137.530 |
| `tissot` | `0 0` | 0, 0.51 m ; 55 km au nord et 169 km au sud pour un degré | 0, 0 ; 111,6 km des deux côtés |
| `molodensky` au pôle | `10 90` | longitude −31337545992134 | refus |
| `krovak +R=…`, facteurs | `15 50` | h = 0.993236 | h = 0.999909 |
| `healpix`, `rhealpix`, facteurs sur un ellipsoïde | échelle des surfaces | 1.18074 | 3π/8 = 1.17810 |
| `wag5 +R=1` | `10 40` | 0.136953, 0.835046 | 0.141650, 0.745629 |
| toute projection, coordonnée à moins l'infini (`proj_trans`, pas `cct`) | `merc` ou `lcc`, ordonnée −∞ au retour | le pôle Sud, sans erreur | refus, comme pour plus l'infini |
| toute autre opération, coordonnée à moins l'infini (`proj_trans`) | `cart`, X à −∞ au retour | `180 nan nan`, sans erreur | refus, comme pour plus l'infini |
| `unitconvert`, latitude ou ordonnée à plus l'infini (longitude à plus l'infini : refusée par PROJ) | `+xy_in=m +xy_out=km`, `1000 inf` | `1 inf`, sans erreur | refus. Une hauteur infinie, donc absente, passe, comme dans PROJ |
| `ortho +ellps=WGS84 +lat_0=30`, au bord du disque | `0 -60`, aller-retour | refus : l'itération ne converge pas | `0 -59.99999915`, redessiné au même point. L'inverse est une formule |
| `tmerc +approx`, `utm +approx`, retour | `411885.317541768 5780365.447515811`, dessiné par l'algorithme exact pour `6 52` | `5.9999999953 51.9999999956`, 0,5 mm au sud : un terme de la série manque | `5.9999999953 52.0000000002`, 0,02 mm. Écart de 7 µm à 3° du méridien central |
| `unitconvert`, date hors du calendrier : année décimale au-delà de ±10000, jour julien modifié au-delà de ±1e8, `yyyymmdd` d'une année hors de −10000 à 1000000 | `+t_in=decimalyear +t_out=mjd`, heure `20000` | heure 0, le 17 novembre 1858, sans erreur ; PROJ ne répond jamais pour un jour de 1e300 | refus. Une heure infinie, donc absente, passe |
| `vertoffset +lat_0=-17 +lon_0=178 +slope_lon=1`, retour | `-179 -17 1.548774` | hauteur 185.853 | hauteur 0 |
| `vertoffset +slope_lon=1 +lon_wrap=180`, sur le méridien opposé à `+lon_0` | `-180 0 0` aller puis retour | hauteur −194,289 m | 0 : ce méridien a une seule hauteur, qu'il s'écrive −180 ou 180 |
| `eqc +R=1`, retour, et 41 autres projections (`sinu`, `eqdc`, `cass`, `gall`, `mill`, `eck1`, `eck3`, `eck5`, `fouc`, `kav5`, `kav7`, `wag2`, `wag3`, `wag6`, `natearth`, les coniques `euler`, `murd1`, `murd3`, `vitk1`…) | `0 30` | latitude 1718,87°, sans erreur | refus : le point est au-delà du bord de la carte. À 1e-9 rad du pôle ou moins (6 mm), la latitude est le pôle |
| `wintri +R=1`, retour | `0.25 5.703` | latitude 147,4°, sans erreur | refus |

- `hammer` avec `+M` ou `+W`, `poly`, `mbt_fps`, `hatano`, `robin` : l'inverse rend le point, ou refuse.
- `moll`, `hammer`, `robin` acceptent le méridien 180° ; `imw_p` avec un parallèle à l'équateur rend les points du sud.
- `wink2` au-delà de 89,92° de latitude : PROJ s'arrête après 10 tours et prend le pôle. À `180 89.95` avec `+R=6400000`, x vaut
  10053096 au lieu de 10150055, soit 97 km. Près du pôle, l'équation se résout en colatitude.
- `igh`, `igh_o`, `imoll`, `imoll_o` : l'inverse refusait l'image du pôle Sud, la tolérance de la borne étant du mauvais côté.
- `peirce_q` : l'inverse refusait 16 % des points de l'hémisphère sud ; il les rend.
- `wag5` : la formule de Wagner V est `2t + sin 2t = 3,00896 sin(0,8855 φ)` (Snyder et Voxland). PROJ oublie 0,8855 : la carte n'est
  plus deux fois plus large que haute, et l'échelle des surfaces à l'équateur est 1,13 au lieu de 1.
- `vertoffset` avec une pente en longitude, dans le sens inverse : PROJ prend `lon - lon_0` sans le ramener à un tour. De l'autre côté de
  l'antiméridien, ou avec `+lon_wrap` (avec `+over` ou non), la hauteur est fausse d'un tour de pente. Aller-retour de `-5 47 100` avec une pente de −0,032″ et
  `+lon_wrap=180` : 104,248 m.
- Une latitude à 1e-11° au-delà d'un pôle est ramenée au pôle, au sud comme au nord.

## Grilles, dates, chaînes

- `hgridshift` prenait la valeur « sans donnée » d'une grille GeoTIFF pour un décalage de −9999″ : le point est refusé.
- `gridshift` avec une grille de hauteur seule laissait la hauteur inchangée près d'un nœud sans donnée : les nœuds restants la
  donnent, comme dans `vgridshift`, et le point est refusé s'il n'en reste pas.
- Un système tourné (`ob_tran +o_proj=longlat`) avec `+nadgrids` : PROJ lit la grille aux coordonnées tournées. La rotation est défaite
  avant la grille.
- `ctable2` : le bord nord se calculait avec le pas en longitude.
- `deformation` moyennait la valeur « sans donnée » d'une grille de vitesses horizontales : le point est refusé quand un nœud qui
  compte n'a pas de donnée.
- `deformation`, dans le sens inverse : chaque tour ajoute l'écart au lieu de le retrancher, et la hauteur géocentrique n'est pas
  itérée. Avec la grille NKG et `+dt=100`, l'aller-retour manque le point de 0,13 mm ; il le rend maintenant.
- GeoTIFF de vitesses (`deformation`, `defmodel`) coupé au milieu de ses métadonnées, de sa valeur « sans donnée » ou de ses clés
  géographiques : proj-rs lisait le fichier sans l'échelle, sans un mot. Le fichier est refusé (test dans `tests/lean_findings.rs`). Pas
  comparé à PROJ : la référence est compilée sans TIFF.
- `tinshift` : un point sur le bord d'un triangle est accepté quel que soit l'ordre des sommets.
- `unitconvert` : les dates avant 1859 étaient fausses, et `mjd` 60000.6 donnait le lendemain. Une année décimale à moins d'une
  demi-unité de sa quatrième décimale avant minuit reste arrondie au jour qui commence (`2022.0027` est le 2 janvier).
- `unitconvert` d'un point sans heure : PROJ rend l'heure 0, une vraie date. L'heure reste absente.
- `affine` dont le déterminant dépasse le plus grand nombre (`+s11=1e200 +s22=1e200`) : l'inverse de PROJ rend `0 0 nan`. Il est refusé.
- `molobadekas` avec une échelle de −1000000 est refusé : l'inverse divisait par zéro.
- `+f`, `+rf` avec `+ellps` : appliqués aussi quand la chaîne est lue comme un système (`cs2cs`), comme par `cct`.
- `+proj=tmerc +axis=swu` puis `+inv +proj=tmerc` n'est plus réduit à un échange d'axes.
- PROJJSON : PROJ écrit une version `1.` telle quelle, ce qui n'est pas du JSON (RFC 8259), et change le code `0123` en `123`, un autre
  code. proj-rs les écrit entre guillemets.
- `nicol` à plus de 90° du méridien central : la carte est un disque qui couvre un hémisphère, et PROJ rend des points au-delà qui
  retombent dedans (`120 70` et `82.025505 64.480023` ont la même image). proj-rs les refuse ; les pôles restent acceptés.
- `cs2cs` et l'API (`proj_create_crs_to_crs`) avec un axe vers le bas (`+axis=end`, `+axis=ned`…) : PROJ n'en lit que les deux premières lettres pour un CRS et rend la
  hauteur (`2 49 100` vers `+proj=utm +zone=31 +axis=end` : 100). proj-rs rend −100, comme `cct` des deux programmes, et lit une telle
  valeur comme une profondeur.
- `projsync --bbox` : PROJ compare les longitudes telles qu'elles sont écrites. La grille de l'Alaska (170 à 230) n'est pas trouvée pour
  `-150,60,-140,65`. proj-rs compare à un tour près (test dans `tests/unit_projsync.rs`).
- `projinfo -o SQL` d'un objet à deux `USAGE` nouveaux : PROJ donne deux fois le même code et échoue. proj-rs numérote le second.
- Quatre méthodes EPSG sans projection dans PROJ, qui accepte leurs CRS et rend `* * inf` à chaque point : 9826 (Lambert à axe ouest,
  Groenland, Islande, Féroé), 9817 (Lambert conique presque conforme, Levant), 9828 (Bonne à axes sud et ouest, Portugal) et 9830 (stéréographique
  polaire variante C, terre Adélie). proj-rs les écrit avec `lcc`, `lcca`, `bonne` et `stere`, et rend les exemples de la note 7-2 de
  l'IOGP au centimètre. `EPSG:2985`, `EPSG:5017`, `EPSG:22700` et 22 autres CRS fonctionnent.
- Similitude EPSG 9621 relue d'un WKT2 ou d'un PROJJSON sans identifiant : PROJ écrit `+proj=affine` avec six coefficients nuls, sans
  message. proj-rs retrouve les paramètres par leur nom.
- Deux unités de même nom et de longueurs différentes sont égales pour PROJ (`UnitOfMeasure::operator==` ne compare que le nom).
  proj-rs compare aussi la longueur, à 1e-10 près. Aucune coordonnée ne change.
- L'égalité de deux objets dépend de leur ordre dans PROJ : une valeur est comparée à 1e-10 près de la première des deux, et
  `x _IntlFeet` est le nom `x_Feet` mais pas l'inverse. `A` peut donc valoir `B` sans que `B` vaille `A`. proj-rs compare à la plus grande
  des deux valeurs et lit les noms dans les deux ordres. `Clarke 1880 mod.` garde sa tolérance plus large.
  Deux autres cas de PROJ dépendent de l'ordre, et n'en dépendent plus ici : sous `EQUIVALENT_EXCEPT_AXIS_ORDER_GEOGCRS`, un CRS
  longitude-latitude avec `+lon_wrap` ou `+over` vaut un CRS latitude-longitude sans option, mais pas l'inverse (proj-rs dit non dans les
  deux ordres, comme pour les deux autres critères) ; et les variantes A et B de Mercator ne sont comparées qu'après conversion de la
  première. Théorèmes `z2_crs_comm`, `z2_crs_db_comm` et `z2_operation_comm`, test `tests/equivalence_symmetric.rs`.
- Deux emprises qui se touchent sur l'antiméridien et s'écrivent `170..-180` et `180..-170` : PROJ dit qu'elles se croisent, avec une
  partie commune sans largeur. Écrites `170..180` et `-180..-170`, il dit non. proj-rs dit non dans les deux cas.
- `EPSG:7421` vers `IGNF:ED50G.IGN69` : des opérations ont dans leur nom à la fois `NTF (Paris) to NTF (1)` et `(2)`, et `SortFunction`
  place alors chacune avant l'autre. `std::sort` n'admet pas une telle comparaison (comportement indéfini).
- **L'ordre des opérations candidates** (`SortFunction`) n'en est pas un : trois critères regardent les deux opérations à la fois, et
  trois candidats peuvent former un cercle (A avant B, B avant C, C avant A). La première opération, celle que `cs2cs` applique, dépend
  alors de l'ordre où la base les rend et de l'algorithme de tri de libstdc++. Dans proj-rs, chaque critère donne un rang à une
  opération seule : le passage par l'ensemble ETRS89 plutôt que par ETRF2000, le nombre d'étapes, le nom d'une transformation approchée
  entre deux systèmes sans rapport, la variante `NTF (Paris) to NTF (2)`. L'ordre est transitif et ne dépend plus de l'ordre d'arrivée
  (théorèmes `precedes_trans` et `sort_any_order`). La première opération change pour 4 paires de réalisations nationales d'ETRS89 sur
  1 200, dont `EPSG:11047` vers `EPSG:11053`, qui passe par ETRF2000 comme le demande la note 373-07-7 de l'IOGP ; pour aucune des 200
  paires géographiques et des 100 paires projetées essayées.
- `gie` rend le nombre d'échecs comme code de sortie, dont le système garde huit bits : 256 échecs donnent 0, le code du succès.
  proj-rs rend 255 au plus.
- Grille distante dont la première réponse est coupée : PROJ garde ce début comme premier bloc du fichier, en mémoire et dans
  `cache.db`, et ne demande jamais la suite. Les points qui en ont besoin échouent, même après un redémarrage. proj-rs redemande le
  bloc quand une lecture va plus loin que ce qu'il tient (test dans `tests/network_file_versions.rs`).
- `cs2cs EPSG:4326 IGNF:TAHI79` : PROJ réunit une transformation nulle et une transformation à sept paramètres, et n'en garde que les
  trois translations. La rotation de 2,4″ et l'échelle de 11,5 ppm sont perdues : 75 m. proj-rs garde les sept.
  `IGNF:RGAF09UTM20.GUAD2008LD` ou `.GUAD88MG` vers `IGNF:GUADANNUTM20.GUAD88` perd de même la rotation de `GUADELOUPE - STE ANNE vers WGS 84` : 3,4 m, et
  13,6 m en hauteur. PROJ l'a corrigé après la 9.9.1 : son `master` du 2027-01-01 (`3fe83f7`) garde les sept paramètres et rend les mêmes
  points que proj-rs.
- Paramètres d'une conversion Esri lus dans la base : PROJ les coupe à 15 chiffres et écrit `+x_0=500000.000000001` là où proj-rs écrit
  `+x_0=500000` (`ESRI:102638` et une centaine d'autres). Un nanomètre.

## Reste ouvert

- **La carte se replie** loin du domaine de `gs48`, `alsk`, `gs50`, `lee_os`, `mil_os`, `imw_p`, `omerc`, `somerc` et `krovak` : deux
  points de la Terre ont la même image. L'inverse en rend un. Ce n'est pas un défaut du calcul.
- `gstmerc` au-delà de 90° du méridien central, `sterea` à moins de 0,3° de l'antiméridien du centre, `s2` sur la face opposée : hors
  du domaine de la projection.
- `nsper +ellipsoidal` d'un point en hauteur : deux points de même hauteur, l'un avant l'horizon, l'autre après, peuvent être sur la même
  ligne de vue. Ils ont la même image, et l'inverse rend le plus proche.

## Autres différences avec PROJ

- `EPSG:22300` (Tunisie, méthode EPSG 9816) : ni PROJ ni proj-rs n'ont cette projection. proj-rs refuse le code à la création, PROJ
  l'accepte et rend `* * inf` à chaque point.
- `cct` avec deux colonnes (`2 45`) : PROJ refuse presque toutes les opérations, proj-rs rend les bonnes coordonnées suivies de
  `inf inf`. Avec `-z 0`, les deux répondent pareil.
- PROJ simplifie une chaîne avant de la calculer : deux étapes inverses l'une de l'autre et `noop` disparaissent. proj-rs calcule la
  chaîne telle qu'elle est écrite. Sur une chaîne qui contient une telle paire, il peut rendre 200° pour −160°, ou refuser le point
  si la paire est en grades (`grad` vers `rad` puis `rad` vers `grad`, suivi de `longlat`).
- `+inv` sur l'en-tête d'un pipeline dont les étapes ont des unités (`+proj=pipeline +inv +step +proj=unitconvert +xy_in=deg +xy_out=rad
  +step +proj=utm +zone=31`) : PROJ refuse, proj-rs rend le même point que `cct -I` sur le pipeline sans `+inv`.
- `cs2cs EPSG:5789 EPSG:7979` (et 5614 vers 7979), profondeur vers hauteur du même niveau : PROJ refuse, proj-rs rend −100 pour 100.
- `+proj=geocent +datum=carthage`, `2 45` : PROJ donne l'angle à Helmert comme si c'était un XYZ et rend `0 0 -331`. proj-rs laisse le
  décalage de côté et rend le XYZ local.
- `IGNF:RGAF09GDD.GUAD88SB` vers `IGNF:GUADFMUTM20.GUAD88SB`, `IGNF:RGWF96GEO.WALLIS96` vers `IGNF:RGWF96UTM1S.WALLIS96`, et les CRS en
  `GUAD88SM` et `BORA01` : PROJ s'arrête sur une erreur interne (`Missing required parameter values in transformation`), proj-rs rend le point.
- `EPSG:5828` (DB_REF géocentrique) vers `EPSG:8403` (ETRF2014) : avec `PROJ_ONLY_BEST_DEFAULT` posé, même vide, PROJ garde la hauteur
  au-dessus de l'ellipsoïde de Bessel, -1,63 m au lieu de 50 m. Sans cette variable il rend 50 m, comme proj-rs dans tous les cas.
- `tmerczoned` sans `+width` : PROJ divise par zéro, proj-rs refuse.
- Au dernier bit près, sur une frontière (`robin`, `wag4`, `wag5` au méridien 180, coutures de `peirce_q`), l'un peut accepter un
  point que l'autre refuse.
