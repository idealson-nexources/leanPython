# Vitesse et mémoire : inventaire et programme (25 décembre 2026)

Version mesurée : `ff81fb6`, avant toute correction ; l'avancement est au point 2. Le détail technique de chaque sujet, avec ce qui a déjà été essayé, est dans [next-speed.md](next-speed.md) ; ce qu'il ne faut pas casser est dans [speed.md](speed.md).

**Conditions.** Mac M1 Pro, macOS 27.3, contre le CPython 3.12.16 de Homebrew (PGO et LTO). La machine n'était pas tout à fait au repos (charge de 4 à 6), d'où l'emploi des cycles et des instructions du processus plutôt que du temps écoulé. Deux passages des 64 programmes donnent la même moyenne à 1 % près.

## 1. Inventaire

### Ensemble

| Mesure | CPython | leanPython | Rapport |
| --- | --- | --- | --- |
| 64 programmes, cycles (moyenne géométrique) | | | **2,60** |
| 64 programmes, instructions | | | 2,41 (2,32 sous Linux sur `5c54401`) |
| Démarrage à vide, processeur | 15 ms | 12 ms | 0,8 |
| Démarrage avec `asyncio`, `unittest`, `json` | 56 ms | 84 ms | 1,5 (5,7 sans cache de code) |
| Shell Odoo, processeur | 0,8 s | 2,1 s | 2,6 (4,3 s sans cache, 8,1 s quand il se remplit) |
| Shell Odoo, mémoire au plus haut | 101 Mo | 265 Mo | **2,6** (315 Mo sans cache) |
| `access_kernel` dans Odoo, processeur | 10,1 s | 36,9 s | **3,7** (40,3 s sans cache) |

Les durées d'Odoo sont celles d'un seul passage chacune. La campagne C123 coupait le cache de code : ses temps de démarrage étaient donc pires que l'usage normal.

### Où passe le temps

Échantillon de 12 s pendant `access_kernel`, attentes exclues (3 715 échantillons, classés par nom de fonction, donc à quelques points près) :

| Famille | Part |
| --- | --- |
| Créer, libérer et compter les objets | 21 % |
| Évaluation elle-même | 19 % |
| Appels de fonctions | 14 % |
| Recherche d'attributs (dont 9 % dans la seule `attrOp`) | 13 % |
| Dictionnaires, ensembles, comparaisons, hachage | 9 % |
| Fermetures et tableaux de Lean | 8 % |
| Adresses propres à chaque thread (`_tlv_get_addr`) | 4 % |
| Générateurs et itérateurs | 3 % |
| API C | 2 % |
| Ramasse-miettes | 1 % |
| Autres | 7 % |

Le profil est plat : aucune correction ne suffira seule. `_tlv_get_addr` est une fonction de macOS et n'était pas dans la liste du projet.

### Les opérations les plus lentes

| Opération | Rapport | Opération | Rapport |
| --- | --- | --- | --- |
| `WeakKeyDictionary[k]` | 15 | `decimal` | 7,1 |
| remonter 40 cadres (`f_back`) | 12 | SHA-256 | 6,7 |
| `ast.walk` | 10 | `not r` avec `__bool__` en Python | 6,7 |
| `yield from` sur 400 niveaux | 10 | `json.dumps(indent=1)` | 6,1 |
| `property(attrgetter)` | 9 | `str.format` | 6,0 |
| générateur de 10 valeurs | 8 | `re.compile` | 5,9 |

Plus rapide que CPython : tri (0,6), `re.sub` (0,5), `re.findall` (0,2), très grands entiers (0,1 à 0,7).

### Où passe la mémoire

| Octets par objet | CPython | leanPython | Rapport |
| --- | --- | --- | --- |
| référence faible | 80 | 419 | **5,2** |
| instance à 10 attributs | 161 | 907 | **5,6** |
| instance à 5 attributs | 112 | 425 | 3,8 |
| instance avec `__slots__`, 5 | 80 | 168 | 2,1 |
| dictionnaire de 20 clés | 474 | 1 374 | 2,9 |
| dictionnaire de 5 clés | 193 | 329 | 1,7 |
| listes, tuples, nombres, ensembles, classes | | | 0,4 à 1,3 |

- **Code compilé** : 275 des 516 Mo vivants du serveur Odoo sous Linux (recensement du projet), environ 60 avec CPython. C'est le premier poste. J'ai vérifié dans `Tree.decode` que chaque corps non décodé garde encore la liste des codes de son module.
- **Ramasse-miettes** : 300 000 instances occupent 148 Mo, et jusqu'à 217 Mo pendant une collecte. Une boucle qui ne fait que des cycles monte à 120 Mo, contre 6.

### Ce que coûte chaque opération

Cycles par tour de boucle, boucle comprise (`tests/speed/mac/micro.py`) :

| Proche de CPython | Rapport | Loin de CPython | Rapport |
| --- | --- | --- | --- |
| boucle vide | 0,8 | `next(générateur)` | **6,6** |
| `i + 1`, flottants | 0,9 à 1,1 | lire un `__slots__` | **3,8** |
| `L[2]`, `if` | 1,3 | `len(L)` | **3,7** |
| variable globale, `a < b` | 1,5 | `o.m()` | **3,6** |
| `D['a']`, `o.x` | 1,7 | `f(i)` | **3,1** |
| `L.append(i)`, `(i, i)` | 1,8 à 1,9 | `o.x = i` | **3,0** |
| | | `A(i)` | **2,7** |

**Conclusion** : l'évaluateur n'est pas le problème. L'écart vient des appels, des générateurs et des instances.

## 2. Programme

**Objectif** : au plus **1,2 fois le temps** et **1,5 fois la mémoire** de CPython.

### Avancement

| | Départ | Maintenant | Objectif |
| --- | --- | --- | --- |
| 64 programmes, cycles | 2,60 | **2,25** | 1,2 |
| 64 programmes, instructions | 2,38 | **2,23** | |
| `access_kernel` dans Odoo, instructions | 3,8 | **3,6** | 1,2 |
| Shell Odoo, mémoire au plus haut | 2,6 (260 Mo) | **1,9** (193 Mo) | 1,5 (153 Mo) |
| Une cinquantaine de modules importés, mémoire | 1,7 | **1,2** | 1,5 |

- **Fait : un corps ne garde que ses propres codes** (`Tree.lean`). Shell Odoo chargé : 241 → 193 Mo. Une cinquantaine de modules : 57,7 → 40,8 Mo.
- **Fait : la réserve du ramasse-miettes n'est plus effacée** (`Gc.lean`). `calloc` de macOS reprenait 64 Mo déjà utilisés et les effaçait à chaque collecte. Petite collecte : 7,6 fois plus rapide ; pic : 67 Mo de moins. L'effet sous Linux est à mesurer, sans doute nul.

- **Fait, B1 : attributs et `__slots__`** (`slotPutPrim`, `putAtPrim`, `shareText`). Lire un `__slots__` : 3,8 → 1,6. `o.x = i` : 3,1 → 2,7. `o.x` : 1,7 → 1,4. Les noms égaux sont un seul objet, ce qui fait une partie de A1.
- **Fait, B2 : `len` et `isinstance` sans tableau d'arguments** (`NFn.one`, `NFn.two`). `len(L)` : 3,6 → 2,2. Les autres fonctions natives passent encore par un tableau.
- **Fait, B3 : la mémoire des cadres d'appel sert de nouveau** (`lp_pool_`, `openFrame`). `f(i)` : 3,1 → 2,1. `o.m()` : 3,6 → 2,5. `A(i)` : 2,8 → 2,6.

**Ce que ces trois corrections ont appris** : un appel coûte un tiers de moins, mais la moyenne des 64 programmes ne baisse que de 1 à 2 %. Peu d'entre eux passent leur temps dans des appels simples. Leur profil commun donne près de 30 % du temps à l'allocation et à la libération d'objets, le reste étant réparti entre des dizaines de fonctions.

### La suite, une correction à la fois

| | Correction | Vise | Travail | Risque |
| --- | --- | --- | --- | --- |
| **A1** | Noms et textes courts partagés ; source relue au besoin | mémoire | moyen | faible |
| **A2** | Références faibles : 419 octets par objet | mémoire, `WeakKeyDictionary` | moyen | moyen |
| **B1** (fait) | Lecture et écriture d'attributs et de `__slots__` ; la table garde la valeur | 3 à 3,8 → 1,5 | moyen | moyen |
| **B2** (fait) | Appels de fonctions natives (`len`) sans tableau d'arguments | 3,7 → 1,5 | moyen | faible |
| **B3** (fait) | Cadres d'appel réutilisés : un appel crée 5 objets | 3,1 à 3,6 → 1,5 | grand | élevé |
| **B4** | Générateurs sur les mêmes cadres, `yield from` direct | 6,6 → 2 | grand | élevé |
| **C1** | Instances dont les clés appartiennent à la classe | mémoire (425 octets → 150) et attributs | grand | élevé |
| **C2** | Création d'instances ; classes qui héritent d'une classe C | 2,7 → 1,5 | moyen | moyen |
| **D1** | Extensions C : méthodes Cython sans objet intermédiaire | lxml, psycopg2 | petit | faible |
| **D2** | Lenteurs isolées : `format`, `json`, `decimal`, SHA-256, `re.compile`, `combinations` | 5 à 7 → 2 | petites, une par une | faible |
| **E1** | Profil donné à clang | 15 % du temps, mesuré sous Linux | petit | faible |
| **E2** | Accès aux variables de thread et test de la pile | 4 % sur macOS | petit | faible |

### Ce qui est atteignable

- **Mémoire, 1,5** : réaliste. A1, A2 et C1 visent les postes connus.
- **Vitesse, 1,2** : non démontré. Si B, C et D réussissent, la moyenne serait vers 1,6 à 1,8, et vers 1,4 à 1,5 avec le profil (estimation, non mesurée). Le reste demanderait un autre moteur d'exécution, par exemple du code machine produit à la volée ou des opérations spécialisées selon les types.
- **Point de décision atteint** : `f(i)` est à 2,1, au-dessus du seuil de 1,8 fixé d'avance. Le profil d'un appel est maintenant plat : aucune fonction n'y dépasse 20 %. Rien n'indique que l'évaluation actuelle, un arbre parcouru par Lean, puisse descendre à 1,2.
- **Ce que donnerait un plafond par programme**, calculé sur les mesures du jour, les autres restant inchangés :

| Aucun programme au-dessus de | Programmes à corriger | Moyenne |
| --- | --- | --- |
| 4 | 18 | 2,07 |
| 3 | 29 | 1,86 |
| 2 | 41 | 1,49 |
| 1,5 | 48 | 1,22 |

L'ordre conseillé devient donc : B4 (générateurs), D2 (lenteurs isolées), E1 (profil donné à clang), puis C1 (instances, pour la mémoire).

### Règle pour chaque correction

1. Mesurer avant, et garder l'ancien binaire.
2. Ajouter un test de comportement si la correction peut changer un résultat.
3. Corriger, puis mesurer après : l'opération visée, les 64 programmes, la mémoire, Odoo.
4. Vérifier : conformité, la même avec `LEANPYTHON_GCCHECK=1`, `lake test`, contrôles du source, fichiers de la suite de CPython concernés, extensions C si `Capi` est touché.
5. **Garder** seulement si le gain dépasse le bruit, si aucun des 64 programmes ne perd plus de 2 % d'instructions sans raison connue et si aucun test ne régresse. **Sinon retirer**, et noter l'essai dans `next-speed.md`.
6. Refaire la mesure sous Linux avant toute fusion.
