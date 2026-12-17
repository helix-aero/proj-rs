# Port — ortho : écart avec PROJ 9.9.0

Source : PROJ 9.9.1, `src/projections/ortho.cpp` (PR 4916).

L'inverse ellipsoïdal oblique part d'une estimation sphérique. 9.9.0 lui appliquait la
rotation `alpha` et le facteur `k` une seconde fois, après `rotate_inv`. proj-rs suit 9.9.1 :
`sphere_inverse_unrotated` est le cœur sans rotation, appelé par l'estimation ; `sphere_inverse`
(cas sphérique) fait la rotation puis l'appelle.

Cas : `tests/gie/builtins.gie` (3 cas ortho ajoutés par 9.9.1, `+alpha=27.79 +k=0.9999968`).
La référence de la CI reste 9.9.0, qui donne l'ancien résultat sur ces cas.
