# Spec d'une issue

Lis `.github/agents/common.md`. Suis le playbook **Multi-phase plan** de poteto-mode : tu produis un plan, pas de code.

1. Lis l'issue et ses commentaires. Trace le code concerné (`src/`, `tests/`, `docs/PORTING-*.md`).
2. Si l'issue porte sur PROJ amont (nouvelle version, correctif), lis ses notes de version et les commits concernés
   (`WebFetch` sur github.com/OSGeo/PROJ, lecture seule). Classe chaque changement : il touche du code que
   `proj-rs` porte (à reprendre), du code que le port n'a pas (C++, CMake, curl, tiff : sans objet), ou seulement
   la base `proj.db` (`.github/workflows/proj-upstream.yml` s'en charge). Ne garde que la première catégorie.
3. Lance `cs2cs` ou `projinfo` de PROJ 9.9.1 pour obtenir les valeurs attendues des cas de test. Colle les commandes et leurs sorties.
4. Écris la spec en commentaire de l'issue, avec ces titres dans cet ordre :
   - `## Objectif` : le but et le plus petit changement qui l'atteint.
   - `## Comportement attendu` : les cas, avec les valeurs de PROJ 9.9.1, ou la valeur juste et sa preuve quand PROJ se trompe.
   - `## Tests à écrire d'abord` : fichier, nom du test, ce qu'il affirme.
   - `## Unités de travail` : les lots numérotés `U1`, `U2`…, un lot = une PR, chacun avec son contrôle, et le graphe de leurs dépendances en bloc ` ```mermaid ` (`flowchart TD`). Ne nomme pas les branches : l'implémentation les nomme `claude/issue-<n>-u<k>-<sujet>`.
   - `## Hors périmètre`.
   - `## Risques et portée` : ce qui pourrait casser ailleurs.
   - `## Contrôles à ajouter` : les règles ou tests qui empêcheront la même erreur de revenir.
5. Retire l'étiquette `agent:spec`, pose `agent:spec-a-relire`.

Ne modifie aucun fichier du dépôt. Si l'issue est trop vague pour une spec, dis ce qui manque et pose `agent:bloque`.
