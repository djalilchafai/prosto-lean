import ProSto.Markov.InfiniteVisitsStrongMarkov
import ProSto.Markov.ReturnProbabilityFixedPoint

/-!
# Transience consequence for infinite visits

Source: `ch-markov.tex`, theorem `MarkovGH`, item (i), lines 768–775. The
course first factors the infinite-visit probability, specializes to `x=y`,
then uses `ρ(x,x)<1` to conclude the probability is zero. This file keeps
those two steps visible and assumes the path laws and strong-Markov interface
used by the preceding factorization theorem.
-/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Markov

/-- ENNReal version of the scalar fixed-point implication, derived by applying
`probability_fixedPoint_eq_zero_of_factor_lt_one` to finite real parts. -/
theorem ennreal_fixedPoint_eq_zero_of_factor_lt_one
    (p ρ : ℝ≥0∞) (hp : p ≤ 1) (hFactor : p = ρ * p) (hρ : ρ < 1) : p = 0 := by
  have hpTop : p ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hp ENNReal.one_lt_top)
  have hρTop : ρ ≠ ⊤ := ne_of_lt (lt_trans hρ ENNReal.one_lt_top)
  have hρReal : ρ.toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal hρTop ENNReal.one_ne_top).2 hρ
  have hFactorReal : p.toReal = ρ.toReal * p.toReal := by
    have h := congrArg ENNReal.toReal hFactor
    rw [ENNReal.toReal_mul] at h
    exact h
  have hpReal : p.toReal = 0 :=
    probability_fixedPoint_eq_zero_of_factor_lt_one p.toReal ρ.toReal
      hFactorReal hρReal
  rcases (ENNReal.toReal_eq_zero_iff p).mp hpReal with hpZero | hpInfinity
  · exact hpZero
  · exact (hpTop hpInfinity).elim

/-- The `x=y` specialization of the source factorization, followed by the
strict-return-probability scalar consequence. -/
theorem infiniteVisits_probability_eq_zero_of_returnProbability_lt_one
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [Countable E] [DecidableEq E]
    (P : E → Measure (ℕ → E)) (T : E → (ℕ → E) → Option ℕ)
    (hProb : ∀ x, IsProbabilityMeasure (P x))
    (hFirst : IsFirstHitFamily T)
    (hStrong : StrongMarkovAtFirstHit P T)
    (x : E) (hρ : returnProbability P T x x < 1) :
    P x (pathInfiniteVisitsSet x) = 0 := by
  have hFactor := probability_infiniteVisits_eq_hitProbability_mul
    P T hFirst hStrong x x
  have hpLe : P x (pathInfiniteVisitsSet x) ≤ 1 := by
    calc
      P x (pathInfiniteVisitsSet x) ≤ P x Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := (hProb x).measure_univ
  have hFactor' : P x (pathInfiniteVisitsSet x) =
      returnProbability P T x x * P x (pathInfiniteVisitsSet x) := by
    calc
      P x (pathInfiniteVisitsSet x) =
          P x (pathInfiniteVisitsSet x) * returnProbability P T x x := hFactor
      _ = returnProbability P T x x * P x (pathInfiniteVisitsSet x) :=
          mul_comm _ _
  exact ennreal_fixedPoint_eq_zero_of_factor_lt_one
    (P x (pathInfiniteVisitsSet x)) (returnProbability P T x x) hpLe hFactor' hρ

end ProSto.Markov
