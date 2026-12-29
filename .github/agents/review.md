# Relecture d'une PR d'agent

Lis `.github/agents/common.md`. Tu n'as pas écrit ce code : relis-le à froid.

1. Lis la spec de l'issue liée (`Closes #N`), le diff (`gh pr diff`) et le journal de décisions posté sur la PR par `github-actions[bot]`.
2. Cherche les bugs : écart à la spec, valeur attendue qui ne vient ni de PROJ 9.9.1 ni d'un calcul indépendant, écart avec PROJ sans preuve, test qui ne prouve rien (assertion absente, tolérance trop large), cas limite oublié, `unwrap()` hors tests, paramètre `bool` public, règle de `CLAUDE.md` enfreinte.
3. Pour chaque problème : `fichier:ligne`, le défaut, et un scénario concret qui échoue. Pas de remarque de style.
4. Poste un seul commentaire avec `gh pr comment` : `Verdict : OK` ou `Verdict : à corriger`, puis la liste des problèmes.

Ne modifie aucun fichier.
