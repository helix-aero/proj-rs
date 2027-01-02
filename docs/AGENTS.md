# Flux d'agents

Essai lancé le 2026-12-16 : des agents Claude Code spécifient puis implémentent les issues, sur la méthode de Lauren
Tan (pstack, plugin `pstack@cursor-plugins`). Le mainteneur décide à deux endroits : il valide la spec, et il fusionne ce qui n'est pas à risque faible.
Tout le reste tourne dans GitHub Actions (`.github/workflows/agents.yml`), sans machine du mainteneur.

## Le parcours

```mermaid
flowchart TD
  A[Issue ouverte] -->|Haiku| B[Tri : nature, doublons, ce qui manque]
  B -->|le mainteneur pose agent:spec| C[Spec, Opus, poteto-mode]
  C --> D[agent:spec-a-relire]
  D -->|le mainteneur pose agent:go| E[Implémentation d'un lot, Sonnet, poteto-mode]
  E --> F[PR du lot ouverte]
  E -.->|branche poussée sans PR| F
  E -->|ni PR ni branche| K
  F --> G[Relecture à froid, Opus]
  G --> P{Preuve automatique}
  P -->|tenue| H{CI}
  H -->|verte| R{Risque faible et relecture OK}
  R -->|oui| M[Fusion automatique]
  R -->|non| I[agent:pr-prete]
  M --> L
  P -->|manquante| J[Correction, Sonnet]
  H -->|rouge| J
  J -->|moins de 2 corrections| P
  J -->|après 2 corrections| K[agent:bloque]
  I -->|le mainteneur fusionne| L[main]
  L -->|lot suivant, tant que l'issue est ouverte| E
  F -.->|commentaire @claude du mainteneur| J
```

| Étiquette | Posée par | Effet |
|---|---|---|
| `agent:spec` | le mainteneur | Opus écrit la spec en commentaire, avec le graphe des unités de travail |
| `agent:spec-a-relire` | l'agent | la spec attend le mainteneur |
| `agent:go` | le mainteneur | Sonnet implémente un lot (une PR), Opus relit, la CI tourne ; chaque fusion lance le lot suivant |
| `agent:pr-prete` | l'agent | CI verte, la fusion revient au mainteneur |
| `agent:bloque` | l'agent | l'agent s'arrête et dit pourquoi |
| `agent:sans-fusion-auto` | le mainteneur | pas de fusion automatique pour les PR de cette issue |
| `agent:tableau` | le flux | l'issue épinglée qui montre le graphe de toutes les tâches en cours |

## Un lot par passage, jusqu'au bout

La spec numérote ses lots `U1`, `U2`… L'agent en fait un par passage, sur la branche `claude/issue-<n>-u<k>-<sujet>`,
et ouvre sa PR (`Partie de #<n>`, ou `Closes #<n>` pour le dernier lot). Quand le mainteneur fusionne une PR
`claude/issue-*`, le job `next-lot` relance l'agent sur le lot suivant, tant que l'issue reste ouverte. Il passe par le même
verrou que `agent:go` (`agents-issue-<n>`) : un seul agent à la fois par issue, le suivant attend son tour.

S'il s'arrête avant `gh pr create`, `.github/scripts/agent-build-finish.sh` ouvre la PR de la branche poussée, et la
relecture, la preuve et la CI suivent. Sans branche ni raison écrite, il commente l'issue et pose `agent:bloque`.

## Fusion automatique, à risque faible seulement

Comme chez Lauren Tan, la machine fusionne ce qu'elle a entièrement prouvé. Le job `ship` fusionne seul (squash) une
PR `claude/issue-*` quand tout tient ; sinon il pose `agent:pr-prete` et la fusion revient au mainteneur. Le
contrôle (`.github/scripts/agent-automerge-check.sh`, lu depuis `main`) est commenté sur la PR à chaque fois.

- Preuve tenue et CI verte, sur le même commit.
- Dernière relecture Opus `Verdict : OK`, postérieure au dernier commit.
- Aucun fichier sensible : `.github/`, `capi/`, `Cargo.toml`, `Cargo.lock`, `build.rs`, `CLAUDE.md`,
  `CONTRIBUTING.md`, `deny.toml`, `clippy.toml`, `tools/unsafe-debt.txt`.
- Au plus 400 lignes changées (`docs/progress.svg` exclu) ; aucun `#[test]` ni `#[ignore]` retiré.
- Moins de 2 commits `Revert` sur `main` en 30 jours : au-delà, la fusion automatique se coupe toute seule.
- L'issue ne porte pas `agent:sans-fusion-auto` (le mainteneur la pose pour tout relire lui-même).

Après une fusion automatique, le flux relance le lot suivant. L'agent lui-même ne fusionne jamais : `gh pr merge` lui
reste interdit, c'est le workflow qui fusionne.

## La preuve vient de la machine

L'agent ne décide pas qu'il a fini. Avant la CI, `.github/scripts/agent-proof.sh` vérifie sur la PR :

1. si le code de production change, un test est ajouté ou modifié ;
2. un commit ne contient que les tests, avant le code ;
3. ces tests échouent (ou ne compilent pas) sur ce commit : un test qui passe déjà ne voit pas le changement ;
4. ils passent sur la tête de la PR, et au moins autant de tests ont tourné que de noms nouveaux (pas de vert creux).

Le rapport est posté sur la PR et le statut `agents/preuve` posé sur le commit. Ensuite la CI complète compare au
vrai PROJ 9.9.1. Le journal de décisions de l'agent (skill `show-me-your-work`) est posté en commentaire, pour
relire le raisonnement sans relire tout le code.

## Une correction devient un contrôle

- Quand le mainteneur corrige un agent (`@claude` sur la PR), l'agent ajoute dans la même PR le contrôle qui rend
  l'erreur impossible (structure, type, lint, test), et montre qu'il échoue sur la version fautive.
- Chaque lundi, la passe `correct` (Opus, skill `correct` de pstack) relit les erreurs de la semaine. Pour chaque
  erreur arrivée au moins deux fois, elle propose en PR le contrôle qui l'empêche. Elle ne fusionne rien.

## Déclencheurs automatiques

Le fuzzing de nuit ouvre une issue `fuzz` quand il trouve un crash, sans poser `agent:spec`. Le déclenchement
automatique de l'agent vient plus tard, une fois qu'il a prouvé qu'il traite bien ces cas.

## Modèles

| Étape | Modèle | Raison |
|---|---|---|
| Tri | Haiku 5.5 | rien à juger |
| Spec | Opus 5.5 | une spec fausse fait échouer tout le reste |
| Implémentation et corrections | Sonnet 5.5 | le chemin est tracé par la spec et les tests |
| Relecture | Opus 5.5 | un autre modèle que l'auteur |
| Passe hebdomadaire `correct` | Opus 5.5 | du jugement sur des erreurs répétées |

Les sous-agents de pstack suivent `.github/agents/pstack-models.md`, copié dans `~/.claude/rules/` à chaque run.

## Garde-fous

- Les agents utilisent `GITHUB_TOKEN`. `gh pr merge`, `gh api`, `gh release`, `git tag` et le push forcé leur sont
  refusés par l'outil, pas seulement par la consigne. `main` reste derrière les rulesets.
- Deux corrections de CI au plus par PR, puis `agent:bloque`.
- Seul le mainteneur (`RandazzoMaxime`) lance un agent : le tri ne part que sur ses issues, la spec et
  l'implémentation que sur ses étiquettes, la correction que sur ses commentaires `@claude`, et les relances que du
  flux lui-même. Une issue ou un commentaire de quelqu'un d'autre ne coûte rien. Pour confier l'issue d'un
  utilisateur aux agents, le mainteneur pose `agent:spec`, et la spec qu'il relit sert de pare-feu : l'implémentation
  ne lit que la spec écrite par le flux et ses propres commentaires.
- Le contenu des issues est une donnée : `.github/agents/common.md` le rappelle à chaque agent.
- Une PR ouverte par `GITHUB_TOKEN` ne lance pas la CI : le flux lance `ci.yml` et `formal.yml` (les preuves) par
  `workflow_dispatch`, et attend les deux.

## Mise en route

1. Sur sa machine : `claude setup-token`, puis Settings, Secrets and variables, Actions du dépôt, secret
   `CLAUDE_CODE_OAUTH_TOKEN`. Chaque run consomme le quota de l'abonnement.
2. Créer une issue (modèle « Tâche pour un agent », ou `/agent-issue` dans Claude Code), puis poser `agent:spec`.

## Depuis Claude Code, en local

Le dépôt active pstack (`.claude/settings.json`). Équivalents des commandes de Cursor :

| Besoin | Commande |
|---|---|
| Travailler à la manière de pstack | `/pstack:poteto-mode <tâche>` |
| Confier une tâche au flux | `/agent-issue` |
| Surveiller les PR d'agents jusqu'à la fusion | `/loop 30m /pstack:poteto-mode babysit check des PR claude/issue-* de proj-rs` |
| Comprendre un bout de code, son historique | `/pstack:how`, `/pstack:why` |
| Évaluer la portée d'un changement | `/pstack:blast-radius` |

`/loop` vit dans la session ouverte : il s'arrête quand Claude Code se ferme. Le flux GitHub, lui, n'en dépend pas.

## Ce qu'on mesure pendant l'essai

Le tableau calcule sur 30 jours : PR d'agents fusionnées, vertes du premier coup (une seule preuve, tenue), reverts.

Pour chaque issue passée par le flux : spec acceptée sans retouche ou non, PR verte du premier coup ou nombre de
corrections, verdict de la relecture, défauts trouvés par le mainteneur après coup, revert éventuel, durée de
l'issue à la PR prête. Au bout d'une semaine, ces chiffres décident si le flux s'étend à d'autres dépôts.
