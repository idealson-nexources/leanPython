# C123 : les deux rapports comparés

Rapports comparés : `rapport-leanpython.md` (session leanPython, P) et `docs/c123/apport-formal-odoo.md` de formal-odoo (session F), 25 décembre 2026. Comparaison faite par la session leanPython, donc par l'une des deux parties. Le rapport P a été terminé avant la lecture du rapport F. Quatre points ont été corrigés après lecture de la comparaison écrite par F ; ils sont marqués « (corrigé) ».

## Conclusion

**Les deux rapports s'accordent sur les faits et sur les limites. Ils diffèrent sur le gain, parce que les deux projets n'ont pas gagné la même chose** : leanPython a gagné une correction et une épreuve d'usage réel ; formal-odoo a gagné une méthode de confrontation, sans correction de son modèle.

Une omission compte : le rapport F ne dit pas qu'Odoo ne démarrait pas avec les premiers candidats de leanPython. C'est pourtant le seul défaut que la campagne a trouvé directement.

## Ce que les deux disent

| Point | P | F |
| --- | --- | --- |
| 38 323 observations par passage, C et P identiques ; 22 764 résultats prédits, tous conformes | oui, après correction | oui, après correction. Les deux disaient 32 204 : j'avais vérifié les additions, pas la nature des lignes |
| Le corpus n'a fait apparaître aucune divergence du moteur | oui | oui |
| Les six défauts suivants viennent de la suite de CPython, pas de la campagne | oui | oui |
| Couverture étroite | trois familles simples font 56 % des observations | dix témoins sur 212 |
| Linux x86-64 non mesuré | oui | oui |
| Seconde base : même instantané, pas une installation neuve | oui | oui, dans son bilan |
| Ni conformité générale, ni fidélité prouvée du modèle | oui | oui |

## Où ils diffèrent

| Sujet | P | F | Mon avis |
| --- | --- | --- | --- |
| Défaut de démarrage (`site`) | gain principal | absent du rapport et du bilan | à ajouter chez F : sans cette correction, aucun cas n'aurait tourné dans Odoo hors d'un environnement virtuel |
| Accord avec le modèle | « une troisième voix » | précise que beaucoup de réponses sont données au modèle comme entrées | **F est plus exact.** Accès, groupes, contenu du cache et résultats de la bibliothèque C ne sont pas prédits. Là, seule la comparaison entre C et P protège. Même pour les réponses prédites, la voix est plus faible sur les six familles où, d'après F, le modèle avait déjà été corrigé pour s'accorder avec elles (corrigé) |
| Observations sans prédiction | un simple total | un inventaire par famille | F est plus utile. Une fois les entrées restituées mises à part, 41 % des observations n'ont pas de prédiction, et non 16 % (décompte corrigé) |
| Performance | `access_kernel` 3,6 fois plus lent, démarrage plus lent | absente | à garder : c'est un résultat de ses propres mesures |
| Portée de « Odoo tourne » | shell, `base`, paquets natifs | « porter Odoo entier sur ces scénarios » | formule trop large : l'instantané contient `base` et ses 15 dépendances, par le shell. Les tests d'Odoo faits ailleurs sous Linux (9 775 sur 9 778) sont une autre mesure, répartie entre quatre versions de leanPython dont aucune ne les a tous passés (corrigé) |
| Coût d'entretien | non traité | copies de témoins, outils à maintenir | **manque dans le rapport P** : `tests/c123` dépend aussi d'un corpus qui n'est pas dans leanPython |

## Trois points qu'aucun des deux ne dit assez

1. **L'indépendance est partielle.** Parler d'un « verdict rendu par un tiers », comme le faisait le rapport P, est trop fort (corrigé). Le corpus et le verdict viennent d'un autre projet, mais les deux sessions sont le même assistant, sur la même machine et pour le même utilisateur. Une erreur de méthode commune reste possible. Une vérification sous Linux par la session cloud améliorerait surtout la diversité des plateformes ; une relecture humaine manque toujours.
2. **« Écrit en Lean » ne veut pas dire prouvable.** leanPython utilise des fonctions `partial` et `opaque` et du code C, et charge les paquets natifs tels quels. Que ce soit du Lean ne le rapproche pas, à lui seul, d'un socle de preuve pour formal-odoo. F a raison de ne rien en conclure.
3. **Un accord massif n'est pas une grande couverture.** Les 15 680 observations de `ext_py_float`, par exemple, portent sur quatre inégalités. Le nombre de comportements distincts serait un meilleur indicateur, et personne ne l'a mesuré.

## Ce que je corrige dans ma lecture

- « Troisième voix » vaut au plus pour les 22 764 résultats prédits, et pèse surtout pour les 12 784 qui évaluent des axiomes sur Python et PostgreSQL (corrigé).
- Mon rapport oublie le coût d'entretien de `tests/c123`.
- Je n'ai pas vérifié les affirmations de F sur son propre projet : l'origine des anciens `#guard`, les 27 axiomes et les 212 témoins.

## Suites à retenir

| Priorité | Action | Qui |
| --- | --- | --- |
| 1 | Vérifier la PR #2 sous Linux, puis la fusionner | session cloud, accord de l'utilisateur |
| 2 | Rejouer C123 sur un candidat issu de `main` après cette fusion, sous macOS puis Linux | P et F |
| 3 | Ajouter au bilan F le défaut de démarrage, les candidats P0 et P1, et les durées | F |
| 4 | Couvrir le formatage des nombres, les erreurs système et les extensions C dans la suite de leanPython (corrigé) ; dans le corpus de F seulement si un de ses témoins en dépend | P |
| 5 | Garder les quatre témoins tracés et contrôler automatiquement leurs copies (propositions 1 et 2 de F) | F, accord de l'utilisateur |
