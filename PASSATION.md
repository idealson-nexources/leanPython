# Passation

*25 décembre 2026.* Pour reprendre leanPython : où en est le projet, ce qui reste, par où commencer. La version détaillée est en anglais, comme le reste du dépôt : [HANDOFF.md](HANDOFF.md).

## Où en est le projet

- **Le code est gelé**, branche `claude/epic-bohr-mbysyk` : seules y entrent les corrections de ce que la mesure finale trouve. `ba0a921` et `5c54401` (la même, avec le portage sur macOS) sont mesurées ; `c9c3b39` aussi, avec trois lots de plus (plus bas) et ce que leur mesure a demandé : des collectes qui relisaient tout le tas pour toujours après un `__class__ =` (tests d'Odoo 2,7 fois plus lents), le rythme des collectes quand du code C tient beaucoup d'objets, les références que `sys.getrefcount` montre pour certaines classes, et trois plantages avec du code C : une classe connue de C disparaît (`uvloop`), une capsule faite par Lean est rendue par C (`gevent`), un conteneur connu de C finit dans un cycle qui passe par une exception. La demande de fusion n° 2, venue du Mac, a suivi (`be05579`) : `site` chargé avant chaque programme, l'adresse dans un `repr`, les cadres faits par `PyFrame_New`. **La version finale est `e30da26`** : la même avec les trois derniers lots ; toutes les mesures qui restent se font sur elle, une seule fois.
- **Un premier gel**, `acc1534`, a été mesuré : 99,39 % des 42 871 tests de CPython donnent le même résultat. Odoo a ensuite montré des défauts qu'aucun autre test n'avait vus ; le code a donc été rouvert pour les corriger, réduire la mémoire et gagner en vitesse.
- **Le second gel**, `ed43d48`, a été mesuré le 24 décembre par trois sessions, chacune sur sa machine : la suite de CPython (99,41 % des tests comme CPython, aucun plantage), les paquets, Odoo. Chacune pousse ses résultats sur sa branche (`claude/mesure-suite`, `claude/mesure-paquets`, `claude/mesure-odoo`).
- **Le lot corrigé**, `1a99570`, supprime les défauts trouvés : mémoire perdue avec des extensions en C, des vues de tampons ou des tâches `gevent` arrêtées ; références comptées par deux threads à la fois ; `gevent` qui s'arrêtait après 10 000 tâches ; trois défauts vus avec `pandas`. Sa mesure a trouvé un plantage qu'il avait apporté (un type déclaré dans une classe, après un `exec` avec un dictionnaire spécial).
- **La dernière correction**, `b13c388`, supprime ce plantage, et le ramasse-miettes passe enfin de lui-même sous `greenlet` et `gevent`. Mesurée par la suite entière de CPython : 667 parties sur 669 comme `ed43d48`, deux meilleures, aucune moins bonne.
- **Deux plantages et un mélange de données entre threads, corrigés ensuite, dans `ba0a921`.** Un ancien : le ramasse-miettes ne vérifiait pas que le système lui donnait la mémoire demandée ; près de la limite, le processus s'arrêtait (trouvé par les tests du site web d'Odoo, après 31 minutes). Et un apporté par `1a99570` : un thread qui finissait relisait une adresse déjà rendue, environ une fois sur cinquante dans un test de `multiprocessing`. Un essai rare ne se voit pas dans une suite qui ne passe qu'une fois : les tests de threads et de processus sont maintenant répétés. Ils ont aussitôt montré un troisième défaut, ancien et silencieux : `threading.local` pouvait donner à un thread les valeurs d'un autre. Les mêmes sessions mesurent cette version, et leurs chiffres remplaceront ceux du README.
- **macOS sur processeur Apple** : porté par la demande de fusion n° 1, vérifiée sous Linux puis fusionnée le 25 décembre. Mêmes sources pour les deux systèmes. Sur Mac, 126 tests de CPython sur 41 922 échouent, chacun avec sa raison, et neuf paquets natifs sur dix sont vérifiés (le dixième demande un serveur PostgreSQL). Détails : [docs/macos.md](docs/macos.md).
- **Trois lots du 25 décembre**, mesurés sous `c9c3b39` (99,49 % des tests de CPython comme lui) : un ramasse-miettes qui passe à temps et respecte les limites de mémoire ; 25 écarts du langage, `os.fork` et les threads, l'API C ; les cycles qui passent par du code C et n'étaient jamais libérés. Chacun a été contrôlé seul, puis les trois ensemble. **Les trois derniers lots**, réunis dans `e30da26` : les références faibles qui retenaient des cycles et les tas que seule une fonction en cours tient ; `msgspec`, la mémoire que le système refuse à du code C, et le tour (le GIL), qu'un thread rend maintenant quand un autre le demande ; les références, les positions et les cadres comme dans CPython là où les paquets et les débogueurs montraient un écart. Les nouveaux sujets vont aux deux sessions durables.
- **Odoo Community** est terminé : 24 groupes de tests, 9 775 résultats sur 9 778 comme CPython, avec quatre versions successives (décision du 25 décembre : pas de dernier contrôle sur la version finale). `website` est rejoué une fois, seulement pour voir l'effet des corrections de mémoire. La suite est Odoo Enterprise, dans la même session : la base (352 modules, avec les données de démonstration) est équivalente à celle de CPython, et 2 271 réponses du serveur sur 2 275 sont identiques, sans faute de notre part dans les autres ; restent le navigateur et 21 groupes de tests. Les modules d'Enterprise s'ajoutent à ceux de Community. Ce dépôt est public et ce code est propriétaire : on ne pousse que des nombres, des noms et les écarts décrits avec nos mots.
- **Odoo 20** tourne : une base avec 34 applications et leurs données de démonstration, 1 839 réponses du serveur et 40 étapes dans un navigateur comme avec CPython ; les tests d'Odoo prennent 2,7 fois le temps de CPython ([docs/odoo.md](docs/odoo.md)).
- **Paquets** : les 133 paquets de notre liste s'installent avec `pip` et donnent la sortie de CPython. Dix paquets avec du code natif sont vérifiés en profondeur.
- **Vitesse** : 2,8 fois le temps de CPython en moyenne sur 64 programmes, et 2,30 fois ses instructions, mesuré sur `e30da26`.
- **Mesure finale**, sur `e30da26` : 99,49 % des 42 871 tests de CPython donnent son résultat, sans plantage ni test perdu ; 97 tests échouent ici seulement, chacun avec sa raison. Paquets : 133 sur 133 ; suites de `gevent`, `greenlet`, `uvloop` et `msgspec` faites. Point faible : quand la mémoire est presque épuisée, 14 cas sur 60 s'arrêtent là où CPython continue.

## Ce qui reste

**Pour clore le projet**

1. Finir les derniers groupes de tests d'Odoo Enterprise, et mettre leurs chiffres dans le README et dans [docs/odoo.md](docs/odoo.md).
2. Ouvrir les deux sessions durables, vitesse et langage.

**Juste après**

| Travail | État |
| --- | --- |
| Créer un million d'objets d'un coup : 1,4 s, contre 0,9 s avec CPython ; le ramasse-miettes passe deux fois | mesuré ; une idée dans `docs/next-speed.md` |
| Valeurs lues avant un appel à du code Python et écrites après (25 cas) | 22 corrigés ; restent des threads qui partagent `iter(x)` ou `reversed(x)` d'un objet à `__getitem__`, et un cas de `csv` |
| Mémoire du serveur d'Odoo pendant les tests de `website` : 2,2 Go en 45 minutes, au-delà de la limite qu'Odoo fixe ; CPython en demande 0,54 | trois causes corrigées : le ramasse-miettes passait trop tard quand le programme est gros ; il ne trouvait pas de place près d'une limite d'adresses ; une liste, une fonction, une cellule ou une classe qui fait partie d'un cycle et qui a été donnée une fois à du code C n'était plus jamais libérée. Les tests d'Odoo sont à refaire avec les trois |
| `pyvenv.cfg` à côté d'un programme qui embarque l'interpréteur | pas commencé |

Trois branches de GitHub, `stay` (`numba`), `watchers` (observateurs) et `wt/vitesse-gen`, sont dépassées : leur contenu est livré, sous une autre forme.

**Sans fin prévue** : la vitesse et les derniers écarts avec CPython, version après version, dans deux sessions durables. Leurs listes : [docs/next-speed.md](docs/next-speed.md) et [docs/next-language.md](docs/next-language.md).

## Les 10 échecs attendus de `test_embed`

Ils ne concernent que les programmes en C qui embarquent l'interpréteur (`libpython3.12`), jamais la commande `leanPython`. La mesure finale donne exactement ces 10 échecs sur 71 tests.

| Cause | Tests | Que faire dans un programme |
| --- | --- | --- |
| La graine de hachage est fixée au chargement de la bibliothèque, avant la lecture de `PyConfig` | `test_init_compat_env`, `test_init_from_config`, `test_init_python_env` | définir `PYTHONHASHSEED` avant de lancer le programme |
| La bibliothèque Python est dans le binaire : `pybuilddir.txt` et `pyvenv.cfg` ne sont pas cherchés, `home` ne la déplace pas | `test_init_is_python_build_with_home`, `test_init_pybuilddir`, `test_init_pyvenv_cfg`, `test_init_setpythonhome` | ajouter ses dossiers à `module_search_paths` |
| La structure interne `_PyRuntime` n'existe pas | `test_init_isolated_config`, `test_preinit_isolated_config` | lire les réglages par `PyConfig_Read` ou `sys.flags` |
| Le bytecode n'est spécialisé que sur demande | `test_specialized_static_code_gets_unspecialized_at_Py_FINALIZE` | `-X adaptive`, seulement pour l'observer |

Le détail est dans le [README](README.md#the-10-tests-of-test_embed-that-fail). Les autres échecs attendus de la suite de CPython ont chacun leur raison dans [`tests/cpython/known.txt`](tests/cpython/known.txt).

## Par où commencer

1. `lake build`, `lake test`, `./test_conformance.sh`.
2. [CLAUDE.md](CLAUDE.md) : structure du code, commandes et règles.
3. La page du sujet, dans [`docs/`](docs) : langage, exécution (mémoire, threads), API C, paquets, vitesse.
4. [JOURNAL.md](JOURNAL.md) : ce qui a été fait, jour par jour, et pourquoi.
5. [tests/final/README.md](tests/final/README.md) : refaire la mesure finale.

**Trois règles à garder** : CPython 3.12.16 est la référence ; ce qui n'est pas pris en charge lève une erreur claire, jamais un résultat inventé ; l'ancien moteur reste dans le dépôt.
