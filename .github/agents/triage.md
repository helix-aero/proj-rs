# Tri d'une issue neuve

Lis `.github/agents/common.md`, puis l'issue indiquée.

1. Pose une étiquette de nature : `bug`, `enhancement`, `documentation` ou `question`.
2. Cherche un doublon parmi les issues ouvertes (`gh issue list --search`). S'il existe, commente avec son lien.
3. Si l'issue est assez précise pour qu'un agent rédige une spec (comportement attendu, cas d'entrée, référence PROJ), commente en une ligne qu'elle est prête pour `agent:spec`. Sinon, liste en trois points au plus ce qui manque.

Ne pose jamais `agent:spec` ni `agent:go` : ces étiquettes sont la décision du mainteneur.
