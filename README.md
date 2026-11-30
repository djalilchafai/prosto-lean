# Processus stochastiques : un cours de M1 formalisé en Lean

[![CI](https://github.com/djalilchafai/prosto-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/djalilchafai/prosto-lean/actions/workflows/ci.yml)
[![Lean](https://img.shields.io/badge/Lean-v4.35.0--rc2-blue)](https://lean-lang.org/)
[![Code: Apache 2.0](https://img.shields.io/badge/code-Apache%202.0-green)](LICENSE)
[![Texte: CC BY 4.0](https://img.shields.io/badge/texte-CC%20BY%204.0-lightgrey)](tex/LICENSE)

Ce dépôt contient la **formalisation intégrale, en [Lean 4](https://lean-lang.org/)
et [Mathlib](https://github.com/leanprover-community/mathlib4), des notes du cours
de processus stochastiques** du M1 de mathématiques de l'École normale
supérieure – PSL, ainsi que de ses partiels et examens (2024–2027). Il contient
aussi les sources LaTeX du cours.

Chaque affirmation du cours (définitions, théorèmes, étapes de preuve,
remarques, exercices) a été recensée, puis prouvée en Lean, à quelques
exceptions près, explicites et justifiées ([voir plus bas](#exceptions)). Les
preuves sont vérifiées par le noyau de Lean, et un audit automatique garantit
qu'aucune ne repose sur `sorry` ni sur un axiome ajouté.

- 📄 **Notes de cours (PDF)** : [dernière release](https://github.com/djalilchafai/prosto-lean/releases/latest)
- 👤 **Auteur** : Djalil Chafaï, <https://djalil.chafai.net/>
- 🧮 **Lean** : <https://lean-lang.org/> · **Mathlib** : <https://github.com/leanprover-community/mathlib4>

*English summary: a complete Lean 4 / Mathlib formalization of the lecture notes
(in French) of the M1 course on stochastic processes at ENS–PSL, including its
exams. Every claim of the notes is either proved in Lean or listed as an
explicit exception; no `sorry` and no extra axioms.*

## Ce que couvre le cours

| Chapitre du cours | Fichier source | Dossier Lean | Modules |
|---|---|---|---:|
| Rappels de probabilités | `ch-rappels.tex` | `ProSto/Basics` | 675 |
| Conditionnement | `ch-conditionnement.tex` | `ProSto/Conditioning` | 324 |
| Vecteurs gaussiens | `ch-gaussiennes.tex` | `ProSto/Gaussian` | 425 |
| Martingales | `ch-martingales.tex` | `ProSto/Martingales` | 598 |
| Chaînes de Markov | `ch-markov.tex` | `ProSto/Markov` | 672 |
| Processus de Poisson | `ch-poisson.tex` | `ProSto/Poisson` | 462 |
| Mouvement brownien (texte français et version anglaise) | `ch-brownien.tex`, `ch-brownien-en.tex` | `ProSto/Brownian` | 766 |
| Annexes | `ch-appendices.tex` | `ProSto/Appendices` | 23 |
| Partiels et examens | `partiel-*.tex`, `examen-*.tex` | `ProSto/Exams` et chapitres | 13 |

Au total : environ 3 960 modules, 15 600 théorèmes et lemmes, 3 300 définitions
et 406 000 lignes de Lean.

## Un exemple : le principe de réflexion

L'identité en loi sup_{s≤t} B_s = |B_t|, qui figure sur la page de titre du
poly, est démontrée pour un mouvement brownien réel B défini sur un espace
probabilisé quelconque :

```lean
theorem english_original_reflection_principle {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) (t : ℝ≥0) :
    (∀ a b : ℝ, 0 ≤ a → b ≤ a →
      (P {ω | brownianLevelHittingTime B a ω ≤ t ∧ B t ω-a ≤ -(a-b)} =
        P {ω | brownianLevelHittingTime B a ω ≤ t ∧ a-b ≤ B t ω-a}) ∧
      (P {ω | a ≤ pathSupremum (B := B) t ω ∧ B t ω ≤ b} = P {ω | 2*a-b ≤ B t ω})) ∧
    P.map (pathSupremum (B := B) t) = P.map (fun ω => |B t ω|)
```

([`ProSto/Brownian/EnglishReflectionPrinciple.lean`](ProSto/Brownian/EnglishReflectionPrinciple.lean))

Les docstrings des fichiers Lean renvoient au passage correspondant du cours :
nom du fichier `.tex`, label LaTeX et numéros de ligne.

## Garanties et limites

**Ce qui est vérifié mécaniquement.** Lean vérifie toutes les preuves, et
[`scripts/CheckAxioms.lean`](scripts/CheckAxioms.lean) contrôle chaque
déclaration de la bibliothèque : seuls les trois axiomes standard de Mathlib
(`propext`, `Classical.choice`, `Quot.sound`) sont utilisés. La CI GitHub
refait les deux vérifications à chaque modification.

**Ce qui relève de la relecture.** Une machine ne peut pas vérifier qu'un énoncé
Lean dit bien la même chose que le texte du cours. Le recensement des
affirmations du cours a été soumis à un audit d'exhaustivité par relecture à
l'aveugle. Chaque rapprochement entre une affirmation et un théorème Lean a
ensuite été relu par un relecteur distinct de son auteur.

### Exceptions

- **Résultats cités sans preuve dont les objets manquent à Mathlib** :
  isopérimétrie sphérique de Lévy et ses extensions (Gromov, couche mince
  log-concave), noyau de la chaleur sur une variété riemannienne compacte. Sont
  prouvés en revanche la concentration de la loi uniforme sur la sphère, la
  couche mince gaussienne, et les analogues euclidien et circulaire du noyau de
  la chaleur.
- **Wright–Fisher** : l'ordre de grandeur Θ(log d) du temps moyen d'extinction
  est prouvé, mais pas la constante asymptotique 2 de l'heuristique
  m(x) ≈ 2 log d.
- **Principe d'invariance** : la convergence fini-dimensionnelle de la marche
  simple renormalisée vers le mouvement brownien est prouvée pour tout d ≥ 1, et
  la convergence trajectorielle pour d = 1 seulement.
- **Propriété de Markov forte du mouvement brownien** : sans filtration
  complétée, B_T peut ne pas être mesurable. On formalise cette limite
  (`actual_Brownian_raw_strong_Markov_boundary`) plutôt que l'énoncé littéral.
- **Deux passages ambigus**, tranchés par une interprétation documentée, et
  quelques éléments purement éditoriaux.

## Compiler et vérifier

Il faut [elan](https://github.com/leanprover/elan). La version de Lean est fixée
par `lean-toolchain` et celle de Mathlib par `lake-manifest.json`.

```sh
git clone https://github.com/djalilchafai/prosto-lean.git
cd prosto-lean
lake exe cache get                     # télécharge les .olean de Mathlib
lake build                             # compile ProSto (plusieurs heures)
lake env lean scripts/CheckAxioms.lean # audit des axiomes
```

## Organisation du dépôt

| Chemin | Contenu |
|---|---|
| `ProSto/` | Les modules Lean, rangés par chapitre |
| `ProSto.lean` | Point d'entrée : importe toute la bibliothèque |
| `scripts/CheckAxioms.lean` | Audit des axiomes |
| `tex/` | Sources LaTeX du cours et des sujets (version courante, v2) |
| `tex/v1/` | Sources figées (v1), auxquelles renvoient les numéros de ligne cités dans le Lean |
| `tex/v1-to-v2-linemap.json` | Correspondance des numéros de ligne v1 → v2 |

La formalisation a aussi servi de relecture : les énoncés de la v1 qu'elle a
révélés faux pris à la lettre ont été corrigés dans la v2. Le Lean, écrit sur
la v1, conserve pour chacun un contre-exemple à la lettre de la v1 et l'énoncé
corrigé, étiqueté comme tel.

Les sources LaTeX sont publiées sans leurs commentaires `%`, mais les numéros
de ligne n'ont pas bougé : les renvois du Lean restent exacts. Les figures ne
sont pas incluses. Le PDF compilé est joint à chaque
[release](https://github.com/djalilchafai/prosto-lean/releases).

## Provenance

Cette formalisation a été produite avec l'aide d'agents d'IA, sous la
direction de l'auteur du cours. Le code est vérifié par le noyau de Lean, mais
il a été écrit pour couvrir le cours, pas pour être intégré à Mathlib : il est
volumineux, souvent redondant, et ses noms suivent la structure du poly.

## Licence

- **Code Lean** (`ProSto/`, `ProSto.lean`, `scripts/`, fichiers de
  configuration) : [Apache 2.0](LICENSE), comme Mathlib.
- **Texte du cours** (`tex/` et PDF des releases) : © Djalil Chafaï,
  [CC BY 4.0](tex/LICENSE)
  ([résumé en français](https://creativecommons.org/licenses/by/4.0/deed.fr)).
  Toute réutilisation doit citer l'auteur. Les images reproduites dans le PDF
  (photographies, logo) restent soumises aux droits de leurs auteurs.
