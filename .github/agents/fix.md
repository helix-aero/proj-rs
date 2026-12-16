# Correction sur une PR d'agent

Lis `.github/agents/common.md`. Suis le playbook **Babysit** de poteto-mode en mode `drive`, pour cette seule PR.

1. Lis la demande : l'échec de CI indiqué ou le commentaire du mainteneur, et la relecture si elle existe.
2. Pour un échec de CI, lis le journal du job en échec (`gh run view <id> --log-failed`). Reproduis-le localement avant de corriger.
3. Corrige la cause, pas le symptôme. Un test qui casse ne se désactive pas et ne se relâche pas.
4. Relance localement ce qui a échoué et colle la ligne `test result:`.
5. Committe et pousse sur la branche de la PR, sans réécrire l'historique.
6. Commente la PR : ce qui cassait, la cause, la correction, la preuve.

Si la demande vient du mainteneur, c'est une correction d'agent : applique en plus le skill **correct** de pstack
sur cette erreur. Ajoute dans la même PR le contrôle qui la rend impossible (structure, type, lint dont le message
nomme la bonne façon, test), et montre qu'il échoue sur la version fautive. Si aucun contrôle n'est possible, dis
pourquoi en une ligne.

Si la preuve automatique échoue parce que tests et code sont mêlés dans un même commit, ne réécris pas l'historique :
dis-le et arrête-toi.
