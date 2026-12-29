# Fichiers de grilles remplacés pendant leur lecture

Écarts volontaires avec PROJ 9.9.1 (`networkfilemanager.cpp`), trouvés par les modèles TLA+ de
la branche `claude/formal` (`formal/tla`) et couverts par `tests/network_file_versions.rs`. Règle : une réponse ne mélange jamais
deux versions d'un fichier, et une grille lisible finit par être relue.

| Cas | PROJ 9.9.1 | Ici |
|---|---|---|
| Blocs d'une autre version trouvés en mémoire ou dans `cache.db` | servis sans contrôle | la version du cache est comparée à celle du fichier ouvert ; si elle diffère, la grille est rechargée avant toute requête |
| Bloc reçu pour une version que le cache n'a plus | rangé sous les propriétés de l'autre version | rendu à l'appelant, pas rangé |
| `.gsb`, `.gtx`, `.ct2` lus entiers pendant un remplacement | début d'une version, fin de l'autre | relus, trois fois au plus |
| Tuile qui ne se décode plus | `hasChanged` est testé avant l'échec | pareil (corrigé : la grille n'était jamais rechargée) |
| Tuile lue après le changement | rangée dans la grille, que PROJ réserve à un thread | gardée pour le point en cours seulement |
| Réponse courte, plusieurs fois de suite (fichier remplacé par un plus court) | échec à chaque point | la deuxième fait redemander la version au serveur, puis recharger |
| Plage refusée par `416`, ou réponse d'une autre plage que celle demandée (serveur qui ignore `Range`) | octets du début du fichier pris pour ceux de la plage | `416` compte comme une réponse courte, l'autre est une erreur |
| En-têtes après un changement | plus demandés | demandés, pour ranger la réponse sous la bonne version |
| Téléchargement d'un fichier déjà présent | l'ancien est supprimé avant le renommage | remplacé d'un coup ; avec les fonctions de fichiers d'une application, ordre de PROJ |
| Morceaux de deux versions dans un téléchargement | assemblés | erreur réseau |
| Relevé « absente » écrit pendant le téléchargement d'une grille | gardé | oublié à la fin du téléchargement |

Un point dont les tuiles dépassent le budget mémoire d'une image (`CHUNK_BUDGET`, propre à ce port)
garde les siennes jusqu'à sa réponse.
