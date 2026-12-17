# Flux d'agents

Essai lancé le 2026-12-16 : des agents Claude Code spécifient puis implémentent les issues, sur la méthode de Lauren
Tan (pstack, plugin `pstack@cursor-plugins`). Le mainteneur décide à deux endroits : il valide la spec, et il fusionne.
Tout le reste tourne dans GitHub Actions (`.github/workflows/agents.yml`), sans machine du mainteneur.

## Le parcours

```mermaid
flowchart TD
  A[Issue ouverte] -->|Haiku| B[Tri : nature, doublons, ce qui manque]
  B -->|le mainteneur pose agent:spec| C[Spec, Opus, poteto-mode]
  C --> D[agent:spec-a-relire]
  D -->|le mainteneur pose agent:go| E[Implémentation, Sonnet, poteto-mode]
  E --> F[PR ouverte]
  F --> G[Relecture à froid, Opus]
  G --> H{CI}
  H -->|verte| I[agent:pr-prete]
  H -->|rouge, moins de 2 corrections| J[Correction, Sonnet]
  J --> H
  H -->|rouge après 2 corrections| K[agent:bloque]
  I -->|le mainteneur fusionne| L[main]
  F -.->|commentaire @claude du mainteneur| J
```

| Étiquette | Posée par | Effet |
|---|---|---|
| `agent:spec` | le mainteneur | Opus écrit la spec en commentaire, avec le graphe des unités de travail |
| `agent:spec-a-relire` | l'agent | la spec attend le mainteneur |
| `agent:go` | le mainteneur | Sonnet implémente, Opus relit, la CI tourne |
| `agent:pr-prete` | l'agent | CI verte, la fusion revient au mainteneur |
| `agent:bloque` | l'agent | l'agent s'arrête et dit pourquoi |
| `agent:tableau` | le flux | l'issue épinglée qui montre le graphe de toutes les tâches en cours |

## Modèles

| Étape | Modèle | Raison |
|---|---|---|
| Tri | Haiku 5.5 | rien à juger |
| Spec | Opus 5.5 | une spec fausse fait échouer tout le reste |
| Implémentation et corrections | Sonnet 5.5 | le chemin est tracé par la spec et les tests |
| Relecture | Opus 5.5 | un autre modèle que l'auteur |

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
- Une PR ouverte par `GITHUB_TOKEN` ne lance pas la CI : le flux la lance par `workflow_dispatch`.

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

Pour chaque issue passée par le flux : spec acceptée sans retouche ou non, PR verte du premier coup ou nombre de
corrections, verdict de la relecture, défauts trouvés par le mainteneur après coup, revert éventuel, durée de
l'issue à la PR prête. Au bout d'une semaine, ces chiffres décident si le flux s'étend à d'autres dépôts.
