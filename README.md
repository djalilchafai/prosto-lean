# prosto-lean

Formalisation en Lean 4 / Mathlib du cours de **processus stochastiques** du
M1 de mathématiques de l'ENS–PSL (Djalil Chafaï) : conditionnement, vecteurs
gaussiens, martingales, chaînes de Markov, processus de Poisson, mouvement
brownien, ainsi que les partiels et examens 2024–2027.

*Lean 4 / Mathlib formalization of the M1 course on stochastic processes at
ENS–PSL, including its exams.*

**PDF du cours** : chaque [release](https://github.com/djalilchafai/prosto-lean/releases)
fournit le PDF des notes de cours, compilé à partir des sources `tex/` de cette
version, précédé d'une page de garde (`tex/github-cover.tex`) qui présente le
dépôt. Page de l'auteur : <https://djalil.chafai.net/>.

## Contenu

| Chemin | Contenu |
|---|---|
| `ProSto/` | Les ~3 960 modules Lean, rangés par chapitre (`Basics`, `Conditioning`, `Gaussian`, `Martingales`, `Markov`, `Poisson`, `Brownian`, `Appendices`, `Exams`) |
| `ProSto.lean` | Point d'entrée : importe tout ce qui est compilé |
| `tex/` | Sources LaTeX du poly et des sujets (version courante, dite v2) |
| `tex/v1/` | Sources figées (v1), auxquelles renvoient les numéros de ligne cités dans les fichiers Lean |
| `tex/v1-to-v2-linemap.json` | Correspondance des numéros de ligne v1 → v2 |
| `scripts/CheckAxioms.lean` | Audit des axiomes utilisés par toutes les déclarations de `ProSto` |

Les docstrings Lean renvoient au poly sous la forme « `ch-markov.tex`, lignes
700–710 » : ces numéros portent sur `tex/v1/`. Les sources ont été débarrassées
de leurs commentaires `%` sans décaler les lignes, donc les renvois restent
exacts.

## Compiler et vérifier

Il faut [elan](https://github.com/leanprover/elan). La version de Lean est fixée
par `lean-toolchain` et celle de Mathlib par `lake-manifest.json`.

```sh
lake exe cache get                     # télécharge les .olean de Mathlib
lake build                             # compile ProSto
lake env lean scripts/CheckAxioms.lean # audit des axiomes
```

`CheckAxioms.lean` échoue si une déclaration de `ProSto` dépend d'un autre axiome
que `propext`, `Classical.choice` et `Quot.sound` : en particulier `sorryAx`
(laissé par `sorry`) ou un `axiom` ajouté. La CI GitHub exécute ces trois étapes
à chaque push.

## Ce qui est formalisé

Chaque affirmation non commentée du poly et des sujets (définitions, énoncés,
étapes de preuve, remarques, exercices) a été recensée, puis soit prouvée en
Lean, soit classée dans l'une des exceptions ci-dessous. Le recensement a fait
l'objet d'un audit d'exhaustivité par relecture à l'aveugle, et chaque
rapprochement énoncé ↔ théorème a été relu indépendamment.

Ce que Lean garantit, c'est que les théorèmes sont prouvés. Que leur énoncé
corresponde fidèlement au texte du poly relève de cette relecture et non de la
vérification mécanique.

### Exceptions

- **Résultats cités sans preuve dont les objets manquent à Mathlib** :
  isopérimétrie sphérique de Lévy et ses extensions (Gromov, couche mince
  log-concave), noyau de la chaleur sur une variété riemannienne compacte. On
  prouve en revanche la concentration de la loi uniforme sur la sphère, la couche
  mince gaussienne, et les analogues euclidien et circulaire du noyau de la
  chaleur.
- **Wright–Fisher** : l'ordre de grandeur Θ(log d) du temps moyen d'extinction
  est prouvé, mais pas la constante asymptotique 2 de l'heuristique
  m(x) ≈ 2 log d.
- **Principe d'invariance** : la convergence fini-dimensionnelle de la marche
  simple renormalisée vers le mouvement brownien est prouvée pour tout d ≥ 1, et
  la convergence trajectorielle seulement pour d = 1.
- **Propriété de Markov forte du mouvement brownien** : sans filtration
  complétée, B_T peut ne pas être mesurable. On formalise cette limite
  (`actual_Brownian_raw_strong_Markov_boundary`) plutôt que l'énoncé littéral.
- **Énoncés faux pris à la lettre** (89) : pour chacun, on formalise un
  contre-exemple, puis un énoncé corrigé, explicitement étiqueté comme tel.
- **Deux passages ambigus**, tranchés par une interprétation documentée, et
  quelques éléments purement éditoriaux.

## Provenance

Cette formalisation a été produite avec l'aide d'agents d'IA, sous la
direction de l'auteur du cours. Chaque rapprochement énoncé ↔ théorème a été
relu par un agent distinct de celui qui l'avait écrit. Le code est vérifié par le noyau de Lean, mais
il a été écrit pour couvrir le cours, pas pour être intégré à Mathlib : il est
long, souvent redondant, et les noms suivent la structure du poly.

## Licence

- Code Lean (`ProSto/`, `ProSto.lean`, `scripts/`, fichiers de configuration) :
  [Apache 2.0](LICENSE), comme Mathlib.
- Sources LaTeX (`tex/`) : © Djalil Chafaï,
  [CC BY 4.0](tex/LICENSE)
  ([résumé](https://creativecommons.org/licenses/by/4.0/deed.fr)). Toute
  réutilisation doit citer l'auteur.
