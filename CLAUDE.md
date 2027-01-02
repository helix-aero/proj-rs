# CLAUDE.md

Bibliothèque Rust de conversion de coordonnées (projections, pipelines, proj.db embarquée). Née d'un port de
PROJ 9.9.1, elle suit maintenant sa propre voie. Lire
[CONTRIBUTING.md](CONTRIBUTING.md) pour le processus de lot et de PR, et
[ROADMAP.md](ROADMAP.md) pour les sujets ouverts.

## Commandes

```bash
cargo fmt --check
cargo clippy --all-targets --all-features -- -D warnings
cargo test --all-features
```

Les tests de référence comparent au `cs2cs` de PROJ 9.9.1. Pour l'utiliser en
local, pointer `PROJ_RS_LIBPROJ_DIR` vers la lib de PROJ 9.9.1 (`build.rs`).
La CI définit aussi `PROJ_CS2CS_REQUIRED=1` et
`PROJ_SKIP_READ_USER_WRITABLE_DIRECTORY=YES`.

Sans PROJ installé (session cloud), `tools/build-reference.sh` compile
`cs2cs` et `projinfo` 9.9.1 depuis les sources du tag (2 min environ) pour
comparer n'importe quelle paire au vrai PROJ, pas seulement les cas des yaml.

## PROJ est une référence, pas un modèle

Décision du 2026-12-29.

- **La bonne réponse passe avant celle de PROJ.** Un bug que PROJ a aussi se corrige ici. « PROJ fait pareil » n'est pas une
  raison de le garder.
- **Là où PROJ a raison, on donne son résultat.** Un écart se justifie par une preuve indépendante : formule publiée (EPSG 7-2,
  Snyder), calcul en haute précision, aller-retour, théorème Lean. Sans preuve, un écart est un bug à nous.
- **Un défaut corrigé** a son test dans `tests/proj_defects_fixed.rs` et sa ligne dans `docs/PROJ-9.9.1-DEFECTS.md`.
- **Un cas repris de PROJ dont la valeur est fausse** garde la valeur de PROJ dans son fichier et se nomme avec sa raison
  (`CORRECTED` dans `tests/gie_run.rs`, `tests/parity/known.tsv`). On ne le supprime pas, on n'élargit pas sa tolérance.
- **De temps en temps, on lit ce que PROJ ajoute et corrige**, et on reprend ce qui nous concerne
  ([docs/PROJ-UPSTREAM.md](docs/PROJ-UPSTREAM.md)). Rien n'oblige à tout reprendre.
- On peut ajouter ce que PROJ n'a pas.

## Règles de travail

- Personne ne pousse sur `main`, sauf l'administrateur du dépôt (Maxime Randazzo, avec ses
  droits admin). Tout autre changement passe par une branche et une PR. Ne pas fusionner :
  le mainteneur est seul à fusionner. Exception : quand l'administrateur le demande
  explicitement, Claude fusionne la PR dont la CI est verte (squash). Claude ne pousse
  jamais sur `main` lui-même et ne contourne aucun ruleset : un push direct refusé se
  règle par une PR. Seconde exception, décidée par l'administrateur : le flux d'agents fusionne
  seul une PR `claude/issue-*` à risque faible (preuve tenue, CI verte, relecture OK, diff
  sans fichier sensible ni test retiré), selon [docs/AGENTS.md](docs/AGENTS.md). Un agent ne
  fusionne jamais lui-même.
- Claude travaille sur des branches `claude/<sujet>` (une par lot ou par test) et peut les
  créer sans demander.
- Un lot = une PR, un seul sujet. Ne pas mélanger deux lots dans une branche.
- Un port commence par les tests qui caractérisent le comportement PROJ, puis
  l'implémentation. Les valeurs attendues viennent de PROJ 9.9.1 ou d'un calcul
  indépendant, jamais du code testé. Pas de mock de l'unité testée.
- Un écart volontaire avec PROJ se justifie dans `docs/PROJ-9.9.1-DEFECTS.md` (PROJ se
  trompe) ou `docs/PORTING-<module>.md` (choix de conception).
- Ne jamais renommer un cas de benchmark existant : `bench/history.jsonl` est
  indexé par nom.
- **Code modifié, preuve mise à jour dans la même PR.** Tout `src/` a sa preuve dans `formal/` (Lean, et selon la fonction
  Kani, Verus ou TLA+). Après un changement : `formal/check.sh --write`, réparer ce qui ne tient plus, puis
  `formal/check.sh --stale`. La CI (`formal.yml`) rejoue les preuves. Ne pas affaiblir ni retirer un théorème pour passer
  sans le dire dans la PR. Détail : [formal/README.md](formal/README.md).
- Flux d'agents automatiques (étiquettes `agent:*`, GitHub Actions) : [docs/AGENTS.md](docs/AGENTS.md). Leurs
  consignes sont dans `.github/agents/`.

## Fichiers générés

Ne pas éditer à la main les chiffres de `README.md` et `ROADMAP.md`, ni
`docs/UNIT-TRIAGE.md`. Après avoir retiré des lignes de
`docs/UNPORTED-UNIT.md` ou `docs/UNPORTED-CLI.md` :

```bash
UPDATE_DOCS=1 cargo test --test docs_in_sync
cargo test --test docs_in_sync
```

## RÈGLE BLOQUANTE : aucun `unsafe`

**Le dépôt n'a aucun `unsafe`, sauf `capi/` (l'API C).** Ne jamais en écrire un nouveau, sous
aucun prétexte, hors de `capi/` : pas de bloc `unsafe`, pas de `unsafe fn`, `unsafe impl`,
`unsafe extern`, `#[unsafe(no_mangle)]`, pas de `#[allow(unsafe_code)]`. Elle vaut pour le code,
les tests, les benchs et les outils, et aussi pour les agents (sous-agents compris) : leur donner
cette règle dans leur consigne.

- **Seule exception : `capi/`.** Une bibliothèque C ne s'écrit pas sans `unsafe` (`extern "C"`,
  pointeurs bruts, `#[unsafe(no_mangle)]`). Chaque bloc y garde son commentaire `// SAFETY:` (lints
  `undocumented_unsafe_blocks`). Rien d'autre n'en hérite : `capi/` ne sert pas de prétexte pour
  mettre un `unsafe` ailleurs, et la crate principale ne dépend pas de ses `unsafe`.
- Un besoin qui semble exiger `unsafe` (intrinsèques, FFI, mémoire non initialisée, `Sync` sur un
  type à états internes) se résout autrement, **sans rien perdre** (ni fonctionnalité, ni
  vitesse mesurée, ni mémoire) : API sûre de la bibliothèque standard, structure de données sûre
  (atomiques, `Mutex`, `OnceLock`), ou crate tierce dont l'API est sûre. Une crate tierce se
  justifie dans la PR (licence compatible, MSRV 1.89, maintenance, chiffres avant/après), c'est la
  sienne qui porte alors le `unsafe`, pas le dépôt. Ne jamais ajouter `unsafe impl Send/Sync`.
- Le `unsafe` qui existait hors de `capi/` quand la règle a été posée est une dette, listée par
  fichier dans `tools/unsafe-debt.txt`. `cargo test --test no_unsafe` échoue (CI rouge, PR non
  fusionnable) si un fichier a un `unsafe` de plus que sa ligne, ou s'il n'est pas dans la liste. La
  dette ne fait que baisser : quand on retire un `unsafe`, on baisse la ligne
  (`UPDATE_UNSAFE_DEBT=1 cargo test --test no_unsafe`) dans la même PR, et le diff de la liste ne
  doit jamais montrer un nombre qui monte. Retirer de la dette est bienvenu, un sujet à la fois, avec
  les preuves de non-régression (tests de parité, benchs `proj-rs-bench` avant/après).

## Conventions de code

- Pas de `unwrap()` hors tests. `expect()` est autorisé.
- Pas de paramètre `bool` dans une signature publique : utiliser une enum.
- Les lints sont dans `Cargo.toml` (`[lints]`) et `clippy.toml`. Ne pas les
  désactiver avec `#[allow]` sans raison écrite.
- Pas de `print_stdout` ni `print_stderr` hors binaires CLI.
