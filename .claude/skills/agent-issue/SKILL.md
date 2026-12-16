---
name: agent-issue
description: Crée une issue proj-rs prête pour le flux d'agents (docs/AGENTS.md), à partir de ce dont on vient de parler. Use when the maintainer asks to hand a task to the agents, or types /agent-issue.
---

# Confier une tâche aux agents

1. Résume la tâche avec les trois champs du modèle `.github/ISSUE_TEMPLATE/agent.yml` : Objectif, Cas d'entrée et référence PROJ 9.9.0, Hors périmètre. Lance `cs2cs` ou `projinfo` si une valeur de référence manque et qu'ils sont disponibles.
2. Montre le titre et le corps au mainteneur, puis crée l'issue : `gh issue create -R helix-aero/proj-rs --title … --body-file …`.
3. Si le mainteneur l'a demandé, pose `agent:spec` (`gh issue edit <n> --add-label agent:spec`). Sinon, rappelle que poser `agent:spec` lance la spec, et `agent:go` l'implémentation une fois la spec relue.
4. Donne le lien de l'issue et celui du tableau (issue `agent:tableau`).
