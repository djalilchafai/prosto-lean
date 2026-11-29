import Mathlib.Probability.Process.Stopping

/-!
# Minimum and maximum of stopping times

Source: `ch-martingales.tex`, lemma “Propriétés des temps d'arrêt et tribu
d'arrêt”, item (i), lines 1216–1219. The proof uses the sublevel events
explicitly: `{S ∧ T ≤ n}` is the union of `{S ≤ n}` and `{T ≤ n}`, while
`{S ∨ T ≤ n}` is their intersection. The stopping-time convention is Mathlib's
`Ω → WithTop ℕ` with measurability of `{ω | T ω ≤ n}` in `ℱ n`.
-/

open MeasureTheory WithTop

namespace ProSto.Martingales

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)

/-- The pointwise minimum of two stopping times is a stopping time, by the
union formula for its sublevel event. -/
theorem isStoppingTime_min
    (S T : Ω → WithTop ℕ) (hS : IsStoppingTime ℱ S) (hT : IsStoppingTime ℱ T) :
    IsStoppingTime ℱ (fun ω => min (S ω) (T ω)) := by
  intro n
  have hSublevel : {ω : Ω | min (S ω) (T ω) ≤ n} =
      {ω | S ω ≤ n} ∪ {ω | T ω ≤ n} := by
    ext ω
    simp [min_le_iff]
  change MeasurableSet[ℱ n] {ω | min (S ω) (T ω) ≤ n}
  rw [hSublevel]
  exact (hS n).union (hT n)

/-- The pointwise maximum of two stopping times is a stopping time, by the
intersection formula for its sublevel event. -/
theorem isStoppingTime_max
    (S T : Ω → WithTop ℕ) (hS : IsStoppingTime ℱ S) (hT : IsStoppingTime ℱ T) :
    IsStoppingTime ℱ (fun ω => max (S ω) (T ω)) := by
  intro n
  have hSublevel : {ω : Ω | max (S ω) (T ω) ≤ n} =
      {ω | S ω ≤ n} ∩ {ω | T ω ≤ n} := by
    ext ω
    simp
  change MeasurableSet[ℱ n] {ω | max (S ω) (T ω) ≤ n}
  rw [hSublevel]
  exact (hS n).inter (hT n)

end ProSto.Martingales
