# Port — krovak : écart avec PROJ 9.9.0

Source : PROJ 9.9.1, `src/projections/krovak.cpp` (PR 4915).

L'inverse avec `+czech` (easting/northing) retire `x_0` de x et `y_0` de y. PROJ 9.9.0
les croisait quand `x_0` ≠ `y_0`, et proj-rs aussi (écart de 282 m sur
`+x_0=100 +y_0=200`). proj-rs suit 9.9.1 : `Krovak::inverse`.

Cas : `tests/gie/builtins.gie` (3 cas krovak ajoutés par 9.9.1). La référence de la CI reste
9.9.0, qui donne l'ancien résultat sur ces cas.
