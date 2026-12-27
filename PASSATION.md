# Passation

*26 décembre 2026.* Pour reprendre leanPython : où en est le projet, ce qui reste, par où commencer. La version détaillée est en anglais, comme le reste du dépôt : [HANDOFF.md](HANDOFF.md).

## Où en est le projet

- **La mesure finale est faite**, sur la branche `claude/epic-bohr-mbysyk` et dans `main`. `ba0a921` et `5c54401` (la même, avec le portage sur macOS) sont mesurées ; `c9c3b39` aussi, avec trois lots de plus (plus bas) et ce que leur mesure a demandé : des collectes qui relisaient tout le tas pour toujours après un `__class__ =` (tests d'Odoo 2,7 fois plus lents), le rythme des collectes quand du code C tient beaucoup d'objets, les références que `sys.getrefcount` montre pour certaines classes, et trois plantages avec du code C : une classe connue de C disparaît (`uvloop`), une capsule faite par Lean est rendue par C (`gevent`), un conteneur connu de C finit dans un cycle qui passe par une exception. La demande de fusion n° 2, venue du Mac, a suivi (`be05579`) : `site` chargé avant chaque programme, l'adresse dans un `repr`, les cadres faits par `PyFrame_New`. **La version finale est `e30da26`** : la même avec les trois derniers lots ; toutes les mesures qui restent se font sur elle, une seule fois.
- **Un premier gel**, `acc1534`, a été mesuré : 99,39 % des 42 871 tests de CPython donnent le même résultat. Odoo a ensuite montré des défauts qu'aucun autre test n'avait vus ; le code a donc été rouvert pour les corriger, réduire la mémoire et gagner en vitesse.
- **Le second gel**, `ed43d48`, a été mesuré le 24 décembre par trois sessions, chacune sur sa machine : la suite de CPython (99,41 % des tests comme CPython, aucun plantage), les paquets, Odoo. Chacune pousse ses résultats sur sa branche (`claude/mesure-suite`, `claude/mesure-paquets`, `claude/mesure-odoo`).
- **Le lot corrigé**, `1a99570`, supprime les défauts trouvés : mémoire perdue avec des extensions en C, des vues de tampons ou des tâches `gevent` arrêtées ; références comptées par deux threads à la fois ; `gevent` qui s'arrêtait après 10 000 tâches ; trois défauts vus avec `pandas`. Sa mesure a trouvé un plantage qu'il avait apporté (un type déclaré dans une classe, après un `exec` avec un dictionnaire spécial).
- **La dernière correction**, `b13c388`, supprime ce plantage, et le ramasse-miettes passe enfin de lui-même sous `greenlet` et `gevent`. Mesurée par la suite entière de CPython : 667 parties sur 669 comme `ed43d48`, deux meilleures, aucune moins bonne.
- **Deux plantages et un mélange de données entre threads, corrigés ensuite, dans `ba0a921`.** Un ancien : le ramasse-miettes ne vérifiait pas que le système lui donnait la mémoire demandée ; près de la limite, le processus s'arrêtait (trouvé par les tests du site web d'Odoo, après 31 minutes). Et un apporté par `1a99570` : un thread qui finissait relisait une adresse déjà rendue, environ une fois sur cinquante dans un test de `multiprocessing`. Un essai rare ne se voit pas dans une suite qui ne passe qu'une fois : les tests de threads et de processus sont maintenant répétés. Ils ont aussitôt montré un troisième défaut, ancien et silencieux : `threading.local` pouvait donner à un thread les valeurs d'un autre. Les mêmes sessions mesurent cette version, et leurs chiffres remplaceront ceux du README.
- **macOS sur processeur Apple** : porté par la demande de fusion n° 1, vérifiée sous Linux puis fusionnée le 25 décembre. Mêmes sources pour les deux systèmes. Sur Mac, 126 tests de CPython sur 41 922 échouent, chacun avec sa raison, et neuf paquets natifs sur dix sont vérifiés (le dixième demande un serveur PostgreSQL). Détails : [docs/macos.md](docs/macos.md).
- **Trois lots du 25 décembre**, mesurés sous `c9c3b39` (99,49 % des tests de CPython comme lui) : un ramasse-miettes qui passe à temps et respecte les limites de mémoire ; 25 écarts du langage, `os.fork` et les threads, l'API C ; les cycles qui passent par du code C et n'étaient jamais libérés. Chacun a été contrôlé seul, puis les trois ensemble. **Les trois derniers lots**, réunis dans `e30da26` : les références faibles qui retenaient des cycles et les tas que seule une fonction en cours tient ; `msgspec`, la mémoire que le système refuse à du code C, et le tour (le GIL), qu'un thread rend maintenant quand un autre le demande ; les références, les positions et les cadres comme dans CPython là où les paquets et les débogueurs montraient un écart. Les nouveaux sujets vont aux deux sessions durables.
- **Odoo Community** est terminé : 24 groupes de tests, 9 775 résultats sur 9 778 comme CPython, avec quatre versions successives (décision du 25 décembre : pas de dernier contrôle sur la version finale). `website`, rejoué sur `c9c3b39`, passe entièrement sous les limites de mémoire d'Odoo : 456 sur 456, 1 015 Mo au plus.
- **Odoo Enterprise** est terminé : 21 groupes, 4 146 tests sur 4 147 comme CPython, en 2,8 fois son temps ; la base (352 modules), 2 275 réponses du serveur et 58 étapes dans un navigateur. Le seul test qui diffère est un parcours de `knowledge` : les mêmes réponses arrivent dans un autre ordre, sans doute parce que le serveur est plus lent (non prouvé). Ce dépôt est public et ce code est propriétaire : on ne pousse que des nombres, des noms et les écarts décrits avec nos mots.
- **Odoo 20** tourne : une base avec 34 applications et leurs données de démonstration, 1 839 réponses du serveur et 40 étapes dans un navigateur comme avec CPython ; les tests d'Odoo prennent 2,7 fois le temps de CPython ([docs/odoo.md](docs/odoo.md)).
- **Paquets** : les 133 paquets de notre liste s'installent avec `pip` et donnent la sortie de CPython. Dix paquets avec du code natif sont vérifiés en profondeur.
- **Vitesse** : 2,8 fois le temps de CPython en moyenne sur 64 programmes, et 2,30 fois ses instructions, mesuré sur `e30da26`.
- **Mesure finale**, sur `e30da26` : 99,49 % des 42 871 tests de CPython donnent son résultat, sans plantage ni test perdu ; 97 tests échouent ici seulement, chacun avec sa raison. Depuis, `b25a4ef` (26 décembre, `is` par l'adresse) : 99,66 %, 25 tests échouent ici seulement, dont un dû à la machine de mesure ; 122 sont sautés ici seulement ; 3 boucles sur 180 prennent de la mémoire autrement que CPython (15 avant). `a169d97`, le même jour : plus que 20 tests, rien de moins bon ; `fb0a086` (27 décembre) : les mêmes 20 ; `e281e6d`, le même jour, avec les surrogates : 17, [en liste](tests/final/results/e281e6d/here_only.txt), et rien à corriger sur Mac. Paquets : 133 sur 133 ; suites de `gevent`, `greenlet`, `uvloop` et `msgspec` faites. Point faible : quand la mémoire est presque épuisée, 14 cas sur 60 s'arrêtent là où CPython continue.

## Ce qui reste

**Pour clore le projet**

1. Une dernière mesure de la version réunie : la suite entière de CPython, Odoo, et macOS (session du Mac ; `5bba825` l'a été, demande de fusion n° 11).

Les substituts dans les textes, dernier défaut connu qui donnait une réponse fausse à un programme ordinaire, sont faits depuis le 27 décembre ([docs/texts.md](docs/texts.md)).

**Le dernier assemblage du 26 décembre** réunit les lots des sessions : `gc.collect()` au-delà de 16 millions d'objets (il ne finissait pas), les champs que les paquets natifs lisent sans fonction (`simplejson`, `contourpy` et les énumérations de pybind11), `vars()` des classes intégrées, le lecteur de JSON et l'encodeur des sources en Lean, un démarrage avec 22 % d'instructions en moins, `count` et `split` prouvés.

**Le lot suivant (nuit du 26 au 27 décembre)** réunit : les valeurs qui finissent dans l'ordre de CPython, les fonctions publiques de l'API C qui manquaient, `libpython3.12.a` qui trouve son installation, les longues chaînes d'exceptions, des appels et des enregistrements plus rapides, et un fil qui démarre quand la mémoire manque ([JOURNAL.md](JOURNAL.md)).

Les sessions se mettent en veille quand leur liste est finie ; ce qui reste est ci-dessous.

**Juste après**

| Travail | État |
| --- | --- |
| Créer un million d'objets d'un coup : 1,4 s, contre 0,9 s avec CPython ; le ramasse-miettes passe deux fois | mesuré ; une idée dans `docs/next-speed.md` |
| Valeurs lues avant un appel à du code Python et écrites après (25 cas) | 22 corrigés ; restent des threads qui partagent `iter(x)` ou `reversed(x)` d'un objet à `__getitem__`, et un cas de `csv` |
| Mémoire du serveur d'Odoo | corrigée : `website` passe sous les limites d'Odoo. Reste : 1,6 fois la mémoire de CPython à la fin, et 2 190 Mo d'adresses pour une limite de 2 560 dans `sign` d'Enterprise |

Trois branches de GitHub, `stay` (`numba`), `watchers` (observateurs) et `wt/vitesse-gen`, sont dépassées : leur contenu est livré, sous une autre forme.

**Sans fin prévue** : la vitesse et les derniers écarts avec CPython, version après version. Leurs listes : [docs/next-speed.md](docs/next-speed.md) et [docs/next-language.md](docs/next-language.md).

## Échecs attendus

`test_embed` (programmes en C qui embarquent l'interpréteur) n'en a plus sous Linux : la graine de hachage peut venir de `PyConfig`. Sous macOS, il n'a pas été relancé depuis. Les échecs attendus de la suite de CPython ont chacun leur raison dans [`tests/cpython/known.txt`](tests/cpython/known.txt).

## Par où commencer

1. `lake build`, `lake test`, `./test_conformance.sh`.
2. [CLAUDE.md](CLAUDE.md) : structure du code, commandes et règles.
3. La page du sujet, dans [`docs/`](docs) : langage, exécution (mémoire, threads), API C, paquets, vitesse.
4. [JOURNAL.md](JOURNAL.md) : ce qui a été fait, jour par jour, et pourquoi.
5. [tests/final/README.md](tests/final/README.md) : refaire la mesure finale.

**Trois règles à garder** : CPython 3.12.16 est la référence ; ce qui n'est pas pris en charge lève une erreur claire, jamais un résultat inventé ; l'ancien moteur reste dans le dépôt.
