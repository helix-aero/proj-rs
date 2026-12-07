# Extensions : des API que PROJ n'a pas

Statut : **accepté** (2026-12-07, décision de l'administrateur ; proposé le 2026-12-02). Rien n'est
implémenté : les lots en fin de note restent à faire. Ce document fixe où vont les API qui
s'écartent du port fidèle, et à quelles règles elles obéissent, avant d'en écrire une.

## Le problème

`proj-rs` promet le résultat de PROJ 9.9.0 sur chaque opération portée, à la tolérance de
[`PARITY.md`](PARITY.md). Cette promesse est vérifiée par la suite `gie`, les registres de parité et
les suites de logiciels tiers (GRASS, PostGIS, PDAL, pyproj...). C'est l'argument du projet.

On veut maintenant ajouter des API que PROJ n'offre pas, pour aller plus vite ou faire des choses
que PROJ ne fait pas. Sans règle, deux risques :

- une API qui rend d'autres nombres que PROJ devient joignable par un chemin qui promettait la
  parité (`Backend::Auto`, `Crs::from_user_input`, une chaîne `+proj=`, la façade georust, `proj.h`),
  et la promesse « mêmes nombres que PROJ » cesse d'être vraie sans que personne le voie ;
- une API expérimentale arrive à la racine du crate et se fige sous semver avant d'avoir servi.

## Ce qui existe déjà

La façade native contient déjà des API absentes de PROJ : `forward_slice` et `inverse_slice` (lots
AVX2, AVX-512, NEON), `Transformer` partageable entre threads (`Send + Sync`),
`Context::builder().hermetic()`, `Backend` (`#[non_exhaustive]`, prévu pour `Simd` et `Gpu`), et
`Proj::convert_iter` côté georust. Toutes rendent les nombres de PROJ (le chemin par lots à 11 nm
près, [`PORTING-simd.md`](PORTING-simd.md)). Elles ne posent pas le problème : elles changent la
manière d'obtenir le résultat, pas le résultat.

## Décision

On classe une nouvelle API selon ce qu'elle promet sur le résultat, pas selon qu'elle existe ou non
dans PROJ.

### Catégorie 1 : même résultat que PROJ

Plus rapide, plus commode, plus sûr, mais le même nombre à la tolérance de `PARITY.md` : lots,
GPU, transformation de grilles entières, pré-calcul d'un pipeline, API sans allocation, API
asynchrone.

- **Où** : la façade native, à la racine de `proj-rs`, comme les API listées plus haut.
- **Contrat** : celui de la façade (`docs/API-v1.md`). Un écart au scalaire se borne et se mesure
  dans sa fiche, comme les 11 nm du chemin par lots.
- **Preuve** : les registres de parité s'appliquent. Un test compare l'API au chemin scalaire sur
  les cas de `gie` qu'elle couvre.
- **Stabilité** : elle naît dans `unstable` si sa forme n'est pas sûre, sinon directement en
  stable, avec `cargo semver-checks` comme aujourd'hui.

### Catégorie 2 : autre résultat, ou fonction que PROJ n'a pas

Approximation rapide à erreur bornée, nouvelle méthode de projection, opération ou format que PROJ
ne connaît pas.

- **Où** : le module `proj_rs::ext`, derrière la fonctionnalité Cargo `ext` (désactivée par
  défaut). Une extension qui tire une dépendance lourde (GPU) ajoute sa propre fonctionnalité,
  `ext-<nom>`, qui active `ext`.
- **Opt-in explicite** : une extension ne s'atteint que par son nom. Jamais par `Backend::Auto`,
  par `Crs::from_user_input`, par une chaîne `+proj=` ou `+init=`, par la sélection d'opérations
  ou par une variable d'environnement. Une chaîne PROJ qui désigne une méthode inconnue reste une
  erreur à la création.
- **Contrat** : chaque extension a une fiche `docs/EXT-<nom>.md` qui dit ce qu'elle calcule, sa
  référence (article, autre logiciel, formule), et son écart à PROJ quand PROJ sait faire la même
  chose : borne mesurée, méthode, cas. Sa documentation Rust renvoie à la fiche.
- **Preuve** : ses tests ont leur propre référence, jamais le code testé. Ils ne comptent pas dans
  `tests/gie/passing.txt` ni dans les autres registres de parité, et une extension ne modifie aucun
  de ces registres.
- **Stabilité** : `ext` est hors semver tant qu'une extension n'a pas été déclarée stable dans sa
  fiche. Le passage en stable se fait par une PR qui le dit et l'ajoute à `cargo semver-checks`.
- **Moteur** : une extension s'appuie sur le moteur commun. Elle ne modifie pas le comportement
  d'une fonction existante ; si elle a besoin d'un point d'entrée dans le moteur, ce point est
  privé (`pub(crate)`) et sans effet sur les chemins existants.

### Façade georust

Aucune extension. `proj-rs-georust` promet les noms et signatures de `proj` 0.31, rien de plus. Un
utilisateur georust qui veut une extension ajoute `proj-rs` à ses dépendances et l'appelle
directement.

### API C

Rien dans `proj.h`, ni dans les autres en-têtes de PROJ copiés dans `capi/include/` : la
bibliothèque se fait passer pour `libproj.so.25`, un programme qui ne lit que `proj.h` ne doit rien
voir de différent.

Une extension exposée en C l'est par un en-tête séparé, `capi/include/proj_rs.h`, livré à côté de
`proj.h` dans la même bibliothèque :

- fonctions préfixées `proj_rs_`, pour ne jamais entrer en collision avec une fonction que PROJ
  ajouterait (PROJ réserve `proj_`, `pj_` et `geod_`) ;
- elles prennent les types de `proj.h` (`PJ_CONTEXT *`, `PJ *`, `PJ_COORD`) plutôt que d'en
  définir de nouveaux, pour qu'un programme puisse mélanger les deux en-têtes ;
- `proj_rs_version()` donne la version de `proj-rs`, pour qu'un programme sache s'il tourne sur
  `proj-rs` ou sur PROJ avant d'appeler une extension.

Ces fonctions suivent les mêmes règles que le reste de `capi/` (`util::guard`, `// SAFETY:`).

## Exemple

```rust
// Catégorie 1, à la racine : même résultat que `forward`, sur une grille de points.
t.forward_grid(&mut grid)?;

// Catégorie 2, sous `ext` : un résultat que PROJ ne donne pas, demandé par son nom.
#[cfg(feature = "ext")]
let fast = proj_rs::ext::ApproxTmerc::new(&zone, proj_rs::ext::MaxError::Micrometres(10))?;
```

```c
#include <proj.h>
#include <proj_rs.h>

if (proj_rs_version() != NULL) {
    proj_rs_trans_grid(P, PJ_FWD, &grid);   /* hypothétique : une extension en C */
}
```

## Ce qui n'est pas une extension

Les outils du dépôt (binaires de `src/bin/`, comme un serveur de conversion local) n'ajoutent pas
d'API : ils appellent la façade native. Ils ne relèvent pas de ce document.

## Alternatives écartées

- **Une crate `proj-rs-ext` séparée.** Elle aurait son propre numéro de version, mais elle n'aurait
  accès qu'à l'API publique et à `unstable` : chaque point d'entrée dont elle a besoin deviendrait
  public. Le module derrière une fonctionnalité garde ces points privés. On pourra sortir le module
  en crate le jour où une extension aura assez d'utilisateurs pour justifier un cycle de version
  propre.
- **Des extensions mélangées à la façade native, signalées par la documentation.** Rien
  n'empêcherait alors une extension d'être atteinte par un chemin qui promet la parité.
- **Des fonctions ajoutées à `proj.h`.** Un programme compilé contre `proj-rs` ne se relierait plus
  à PROJ, et une future fonction de PROJ du même nom casserait l'ABI.

## Publication de `proj-rs-capi` sur crates.io

Décision inchangée (`docs/PUBLISHING.md`) : pas de publication. Les programmes C lient la
bibliothèque des archives de release ; les projets Rust prennent `proj-rs`. La crate actuelle
produit `libproj_rs_capi`, que seul `capi/tests/dist.sh` renomme en `libproj` ; publiée, elle
ferait aussi de ses 292 fonctions une surface Rust soumise à semver, sans utilisateur.

À reconsidérer si un projet Rust a besoin de lier statiquement une bibliothèque C qui appelle
PROJ (GDAL, par exemple) sans libproj système. La réponse serait alors une crate dédiée de type
`-sys`, qui déclare `links = "proj"`, et non la publication de la crate actuelle.

## Lots pour implémenter

1. La fonctionnalité `ext`, le module vide `proj_rs::ext`, sa documentation qui renvoie ici, et un
   test qui vérifie qu'aucun chemin public hors `ext` n'atteint une extension.
2. `capi/include/proj_rs.h` avec `proj_rs_version()` seule, et sa vérification d'ABI.
3. La première extension, avec sa fiche `docs/EXT-<nom>.md`.
