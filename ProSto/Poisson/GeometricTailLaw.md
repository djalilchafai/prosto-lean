# Trace de formalisation : lemme d'absence de mémoire géométrique

Source : `ch-poisson.tex`, Lemma `geomem`, preuve lignes 81–86.

## Pas formalisés

- `ConditionalLawToTail.lean` spécialise l'égalité des lois conditionnelles à
  l'événement de queue et obtient le quotient des queues. Le modèle est une
  mesure de probabilité sur `ℕ` sans masse en zéro, représentation de la loi
  d'attente sur `ℕ*` après translation.
- `MemorylessnessToTail.lean` déduit l'identité multiplicative des queues du
  quotient, sous la positivité requise pour conditionner.
- `GeometricMemorylessness.lean` démontre par induction la formule
  `G n = G 1 ^ n`.
- `GeometricTailLaw.lean` développe la dernière implication condensée par
  « d'où » : depuis une mesure de probabilité sur les nombres d'échecs dont les
  queues valent `q^n`, il dérive `0 < q < 1` et identifie la mesure à la loi
  géométrique de paramètre `1-q`. Il utilise la partition d'une queue en un
  singleton et la queue suivante, puis l'égalité des mesures sur les
  singletons.

Les étapes développées par la formalisation, telles que la partition des queues
et la limite des queues vers zéro, sont des détails pour rendre explicite le
« d'où » du cours; elles ne sont pas présentées comme des lignes déjà écrites.
Mathlib compte le nombre d'échecs sur `ℕ`, alors que le cours compte la durée
d'attente sur `ℕ*`; le décalage `X ↦ X - 1` est explicite dans le modèle.

## État du lemme `geomem`

Les deux implications du lemme sont maintenant formalisées au niveau de la
loi : `GeometricMemorylessnessForward.lean` établit l'implication directe et
`GeometricMemorylessnessReverse.lean` la réciproque. Dans les deux modules,
une durée d'attente strictement positive est représentée par une loi `μ` sur
`ℕ` sans masse en zéro; son décalage `x ↦ x - 1` est la loi du nombre d'échecs.
La réciproque suppose explicitement un paramètre géométrique strictement entre
zéro et un, ce qui garantit que les événements de conditionnement ont une
probabilité positive.

Le raccord restant concerne seulement la présentation au niveau d'une
variable aléatoire sur un espace probabilisé concret : les théorèmes Lean sont
formulés en termes de sa loi, et non d'une variable `X : Ω → ℕ*` avec toutes
les données de l'espace et de sa tribu.
