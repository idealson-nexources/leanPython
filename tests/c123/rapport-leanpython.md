# Ce que la confrontation C123 a apporté à leanPython

Rapport de la session leanPython (rôle P), 25 décembre 2026. Il a été écrit sans lire celui de la session formal-odoo (rôle F), pour que la comparaison des deux ait un sens. Quatre points ont été corrigés ensuite, après lecture de la comparaison de F ; ils sont marqués « (corrigé) » et listés à la fin.

## En bref

La confrontation a apporté à leanPython **un défaut réel trouvé et corrigé**, **une preuve d'accord étroite mais solide** avec CPython dans Odoo réel, et **une façon reproductible de mesurer un candidat**.

Elle n'a révélé **aucune erreur de calcul** du moteur : le corpus lui-même n'a jamais fait diverger leanPython de CPython. C'est rassurant sur ce que le corpus couvre, et cela ne dit rien du reste. Le même jour, la suite de tests de CPython a trouvé six autres défauts que la campagne n'avait pas vus.

## 1. Ce qui a été comparé

Trois réponses à un même programme : CPython 3.12.16 (C), leanPython (P) et le modèle Lean de formal-odoo (M). Tout a été mesuré sur un Mac M1 Pro (macOS arm64), avec Odoo Community `530bc278`.

| Candidat | Commit | Ce qui change | Résultat |
| --- | --- | --- | --- |
| P0 | `f069eec` | portage sur macOS | le serveur d'Odoo ne démarre pas hors d'un environnement virtuel |
| P1 | `07244e1` | `main` du 25 décembre | même défaut |
| P2 | `a32c946` | `site` chargé au démarrage | pilote conforme |
| P3 | `db6b74b` | adresse exacte dans `repr` | pilote et extension conformes |

Pour P3, `runtime.json` indique `6c96127` : ce commit suit `db6b74b` et ne change que des tests. Le moteur et le binaire (`ec5e061e…`) sont ceux de `db6b74b`.

Verdict officiel de F sur P3, avec PostgreSQL 17 et deux passages :

| Mesure dans Odoo réel | C et P | Résultats prédits par le modèle |
| --- | --- | --- |
| Pilote : six cas | 26 observations sur 26 | 10 sur 10 (décompte corrigé) |
| Extension : dix familles, par passage | 38 323 sur 38 323 | 22 764 sur 22 764, soit 59,4 % des observations (décompte corrigé) |

Le résultat est le même sur une seconde restauration du même instantané de la base. Six erreurs injectées exprès ont été détectées : le comparateur sait donc voir un écart.

## 2. Les défauts : qui a trouvé quoi

| Défaut | Trouvé par | Dû à la campagne ? |
| --- | --- | --- |
| `site` absent de `sys.modules` au démarrage : Odoo ne posait jamais `odoo.evented`, et son serveur s'arrêtait | le démarrage d'Odoo réel, avant même le premier cas | **oui, directement** |
| `hex(id(x)) in repr(x)` faux : l'adresse était complétée par des zéros | un test de l'API C du dépôt, relancé pour valider P2 | **indirectement** : aucun cas du corpus n'en dépendait |
| six défauts, dont `"%.3g" % 1505.0` qui rendait `1.50e+03`, et un débordement de tableau dans `PyFrame_New` | la suite de CPython, sur la branche `macos-check` | **non** |

**Le premier défaut est le gain le plus net.** Les tests d'Odoo Community faits auparavant sous Linux ne l'avaient pas signalé : 9 775 sur 9 778 y donnaient le résultat de CPython, mais répartis entre quatre versions successives de leanPython, dont aucune ne les a tous passés (`docs/odoo.md`) (corrigé). La campagne l'a rendu visible parce qu'elle lançait Odoo autrement : interpréteur nu, environnement vide, paquets donnés par `PYTHONPATH`. La correction est générale : elle suit CPython et ne contient rien de propre à Odoo.

**Une différence était due à l'environnement.** Un PDF de `reportlab` n'avait pas les mêmes octets, parce que le CPython de comparaison utilise la zlib d'Apple. Son contenu décompressé était identique. Le moteur n'a donc pas été modifié.

## 3. Ce que le projet a gagné d'autre

- **Une vérification extérieure au projet, mais pas indépendante** (corrigé). Le corpus, le modèle et le verdict appartiennent à un autre projet, et leanPython ne les a pas écrits. Mais les deux sessions sont le même assistant, sur la même machine, pour le même utilisateur, et personne d'autre n'a relu.
- **Une troisième voix, de force inégale** (corrigé). Elle ne compte que pour les 22 764 résultats prédits. Elle pèse surtout pour les 12 784 qui évaluent des axiomes sur Python et PostgreSQL. Pour les 9 980 autres, elle est plus faible : d'après F, le modèle avait déjà été corrigé pour s'accorder avec ces six familles.
- **Des candidats identifiables.** Chacun a son commit, l'empreinte de son binaire, sa recette et ses limites (`runtime.json`). P2 et P3 sont conservés, et un résultat n'est jamais reporté de l'un à l'autre.
- **Un outillage réutilisable** (`tests/c123`) : lancement en environnement vide, passage dans un shell Odoo, 14 étapes sur des paquets natifs.
- **Le portage sur macOS éprouvé en usage réel** : Odoo, PostgreSQL et les paquets natifs y fonctionnent ensemble. Avant la campagne, Odoo n'y avait pas été lancé avec leanPython.
- **Un point de performance** : la famille `access_kernel` prend 76 s sous P3 contre 21 s sous CPython, soit 3,6 fois plus (mesure de F). Un shell Odoo s'ouvre en 5 à 7 s contre 1 à 2 s, avec le cache de code compilé désactivé par la recette. La campagne le constate ; elle ne l'explique pas.

## 4. Ce qu'elle ne montre pas

- **Rien sur Linux x86-64**, premier hôte proposé par le plan. Aucune conclusion ne vaut pour deux plateformes.
- **Une couverture étroite.** 21 481 des 38 323 observations viennent de trois familles qui n'ont pas besoin d'Odoo (dictionnaires, tri, nombres). Le grand nombre d'observations ne mesure pas l'étendue du langage couverte.
- **Presque rien** sur les threads, les signaux, les processus, les extensions C au-delà des paquets utilisés, ni sur la mémoire dans la durée. Cinq des six défauts trouvés ensuite par la suite de CPython relèvent justement du système ou de l'API C.
- **Un défaut de calcul lui a échappé** : `%.3g` est un formatage de nombre, un domaine proche des familles sur les flottants, mais aucun cas n'écrivait un nombre ainsi.
- **La seconde base n'est pas une installation neuve** : elle vient du même instantané.
- Elle n'établit ni la conformité générale de leanPython à Python, ni la fidélité du modèle Lean.

## 5. Mes erreurs pendant ce travail

- Le binaire de P1 a été écrasé en construisant P2. Il faut le reconstruire pour le rejouer. P2 et P3 ont ensuite été conservés à part.
- J'ai affirmé, lors du portage, que tous les échecs de la suite de CPython avaient une raison connue. C'était faux : mon script de contrôle ne détectait rien. La campagne n'a pas révélé cette erreur ; c'est la vérification de `macos-check` qui l'a fait.
- **Leçon commune aux deux** : un contrôle doit être vu en échec avant d'être cru. La campagne l'appliquait à son comparateur avec les erreurs injectées ; je ne l'appliquais pas à mon script.

## 6. État et suite

Les deux corrections de la campagne sont sur `c123-p` et dans la PR #2 (`macos-check`), **pas encore dans `main`**. Le binaire de `macos-check` diffère de P3 : les résultats de F ne le couvrent pas.

Par ordre d'intérêt pour leanPython :

1. Vérifier la PR #2 sous Linux x86-64, puis la fusionner.
2. Rejouer le pilote et l'extension sous Linux, avec un candidat issu de `main` après cette fusion.
3. Couvrir ce que la campagne ne voit pas (formatage de nombres, extensions C, processus, threads) dans la suite de leanPython, où c'est à sa place, et non dans le corpus de F (corrigé). La PR #2 ajoute déjà des tests pour les défauts trouvés.
4. Chercher pourquoi `access_kernel` est 3,6 fois plus lent.

## 7. Jugement

**Utile, surtout comme épreuve d'usage réel.** Pour trouver des défauts, la suite de CPython reste bien plus productive : six défauts contre un. La confrontation apporte ce que cette suite ne donne pas : un vrai logiciel lancé dans des conditions différentes, et une comparaison avec un modèle écrit pour un autre projet (corrigé). Les deux se complètent ; aucune ne remplace l'autre.

## Corrections après lecture de la comparaison de F

1. La « troisième voix » était présentée sans dire que le modèle avait déjà été ajusté sur six des dix familles. Point apporté par F ; je n'ai pas vérifié cette histoire dans son dépôt.
2. Le verdict « rendu par un tiers » et la « preuve indépendante » étaient trop forts.
3. Les 9 775 tests d'Odoo étaient cités sans dire que quatre versions se les partageaient.
4. L'élargissement du corpus était présenté comme une suite de la campagne ; il relève de la suite de leanPython.

## Décompte des prédictions, corrigé ensuite

Les premières versions des rapports P et F donnaient 32 204 prédictions par passage, et 22 sur 22 au pilote. Ces nombres comptaient des entrées que le script Lean relit et restitue : ce ne sont pas des prédictions. L'erreur a été relevée par un auditeur externe et transmise par F. Je l'ai recomptée dans ses fichiers de résultats (`diff-ext1.jsonl`, `08b5afb2…` ; `diff.jsonl`, `a722e90e…`).

| Par passage, dans Odoo | Extension | Pilote |
| --- | --- | --- |
| Résultats prédits par une loi (axiome) | 12 784 | 2 |
| Résultats prédits par une définition | 9 980 | 8 |
| Entrées restituées, conditions | 9 440 | 12 |
| Comparées entre C et P seulement, provenance | 6 118 | 4 |
| Hors domaine | 1 | 0 |
| **Total, identique entre C et P** | **38 323** | **26** |

L'accord entre CPython et leanPython ne change pas.
