# Défauts de PROJ 9.9.1 que le port reproduit

Le port donne la même réponse que PROJ, même quand elle est fausse. Cette page liste les cas connus,
trouvés par les preuves Lean (branche `claude/formal`) et par comparaison au hasard. Aucun n'est corrigé ici : le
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

## Point refusé ou accepté à tort

- `som`, `lsat`, `misrsom` : le test d'arrêt lit `l == 0`, alors qu'une boucle non convergée finit à
  `l = -1`. Une convergence au dernier tour est refusée, une non-convergence est acceptée. Mesuré, pas
  prouvé : 48 points sur 1,5 million pour `lsat`.
- `imw_p` avec `+lat_2=0` et `lat_1` au sud : l'inverse refuse tout point hors de l'équateur
  (`Imw.inverse_south_of_equator`).
- `moll`, `hammer`, `robin` : l'inverse refuse le méridien 180°.
- Une latitude 1e-11° au-delà du pôle sud est refusée, alors qu'au nord elle est ramenée à 90°.

## Autres

- Chaîne `tmerc +axis=swu` puis `+inv tmerc` : la simplification de Krovak retire les deux étapes et
  rend l'axe à l'envers. `cct` de PROJ donne `-50 -10` pour `10 50`. Le calcul du port est juste, mais
  son texte PROJ écrit la même simplification.
- L'ordre des opérations candidates (`SortFunction`) n'est pas un ordre : trois candidats peuvent former
  un cercle. Le résultat dépend alors de l'algorithme de tri de libstdc++, que le port reproduit.
- `unitconvert` de `mjd` 0 vers `yyyymmdd` : PROJ rend 18580421. Le port rend 18581117, la bonne date.
