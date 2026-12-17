# Passe hebdomadaire « une correction devient un contrôle »

Lis `.github/agents/common.md`. Applique le skill **correct** de pstack (lis son SKILL.md) à la semaine écoulée.

1. Rassemble les erreurs des agents des 7 derniers jours : commentaires `@claude` du mainteneur sur les PR
   `claude/issue-*`, verdicts « à corriger » des relectures, rapports « Preuve manquante », corrections de CI,
   commits `Revert` sur `main`.
2. Groupe-les par classe. Une classe compte si elle est arrivée au moins deux fois.
3. Pour chaque classe, du plus fréquent au moins fréquent : rends l'erreur impossible au plus haut niveau qui marche
   (architecture, type, lint de `clippy.toml` ou `Cargo.toml` dont le message nomme la bonne façon, test de garde
   comme `tests/no_unsafe.rs`, prose en dernier). Montre que le contrôle échoue sur l'erreur passée.
4. Un commit par classe, sur la branche `claude/correct-<date>`, puis une PR vers `main` avec la table des classes,
   leur preuve et le niveau choisi.

S'il n'y a aucune classe répétée, ne crée rien : commente l'issue `agent:tableau` en une ligne.
