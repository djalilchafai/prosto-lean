import ProSto.Markov.GreenPotentialReturnCorollaries
import ProSto.Markov.InfiniteReturnsRecurrence
import ProSto.Markov.VisitCountLayerCake
import ProSto.Markov.SuccessiveReturnMarkovFromFirstHit
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Geometric return-count tails

Source: `ch-markov.tex`, lines 824–827. Iterating the strong Markov property at
successive returns gives `Pˣ(N*_x ≥ n) = ρ(x,x)^n`, where `N*_x` counts
strictly positive-time returns. The resulting tail series is the mean number
of positive-time returns and sums to `ρ/(1-ρ)`. The path-law
interface supplies the discrete layer-cake bridge from its pathwise visit
count to threshold probabilities. The iterated strong-Markov recurrence at
successive returns remains an explicit contract; it is not derived here.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace ProSto.Markov

/-- The source recurrence for the stage probabilities, proved by induction
from the iterated-return Markov contract. -/
theorem successiveReturnStage_probability_eq_pow
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [DecidableEq E]
    (P : E → Measure (ℕ → E)) (T : E → (ℕ → E) → Option ℕ) (x : E)
    (hProb : IsProbabilityMeasure (P x))
    (hFirst : IsFirstHitFamily T)
    (hStrong : StrongMarkovAtFirstHit P T)
    (n : ℕ) :
    P x (successiveReturnStage x n) =
      (returnProbability P T x x) ^ n := by
  let hReturn := successiveReturnMarkovContract_of_strongMarkovAtFirstHit
    P T hFirst hStrong x
  induction n with
  | zero =>
      have hzero : successiveReturnStage x 0 = Set.univ := by
        ext ω
        simp [successiveReturnStage]
      rw [hzero, hProb.measure_univ]
      simp
  | succ n ih =>
      calc
        P x (successiveReturnStage x (n + 1)) =
            returnProbability P T x x * P x (successiveReturnStage x n) :=
          hReturn.step n
        _ = returnProbability P T x x *
            (returnProbability P T x x) ^ n := by rw [ih]
        _ = (returnProbability P T x x) ^ (n + 1) := by
          rw [pow_succ]
          ac_rfl

/-- The source's geometric tail sum for the number of strictly positive
returns. -/
theorem successiveReturnTailSeries_eq_geometric
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [DecidableEq E]
    (P : E → Measure (ℕ → E)) (T : E → (ℕ → E) → Option ℕ) (x : E)
    (hProb : IsProbabilityMeasure (P x))
    (hFirst : IsFirstHitFamily T)
    (hStrong : StrongMarkovAtFirstHit P T) :
    (∑' n : ℕ, P x (successiveReturnStage x (n + 1))) =
      returnProbability P T x x *
        (1 - returnProbability P T x x)⁻¹ := by
  let ρ := returnProbability P T x x
  calc
    (∑' n : ℕ, P x (successiveReturnStage x (n + 1))) =
        ∑' n : ℕ, ρ ^ (n + 1) := by
          apply tsum_congr
          intro n
          simpa [ρ] using
            successiveReturnStage_probability_eq_pow P T x hProb hFirst hStrong (n + 1)
    _ = ρ * (1 - ρ)⁻¹ := ENNReal.tsum_geometric_add_one ρ

/-- Threshold events for `pathVisitCountAfterZero` are exactly the successive
return stages, with the course's stage index shifted by one. -/
theorem successiveReturnStage_succ_eq_visitCountTail
    {E : Type*} [DecidableEq E] (x : E) (n : ℕ) :
    successiveReturnStage x (n + 1) =
      {ω | pathVisitCountAfterZeroAtLeast x n ω} := by
  ext ω
  simp [successiveReturnStage, pathVisitCountAfterZeroAtLeast]

/-- The source layer-cake/Tonelli theorem and positive-time marginals yield
the exact bridge from `G*` to the successive-return tail series. -/
theorem kernelGreenPotentialStar_eq_successiveReturnTailSeries
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [DecidableEq E] [Countable E]
    (K : E → E → ℝ≥0∞) (P : E → Measure (ℕ → E))
    (hMarginal : ∀ x n y, P x {ω | ω n = y} = countableKernelPower K n x y)
    (x : E) :
    kernelGreenPotentialStar K x x =
      ∑' n : ℕ, P x (successiveReturnStage x (n + 1)) := by
  rw [kernelGreenPotentialStar_eq_tsum_visitCount_tailProbability
    K P hMarginal x x]
  apply tsum_congr
  intro n
  rw [successiveReturnStage_succ_eq_visitCountTail]

/-- The geometric tail calculation gives the positive-time Green potential
and proves it finite when `ρ<1`. The marginal identities provide the
occupation-to-tail bridge; the iterated-return Markov contract remains
explicit. -/
theorem kernelGreenPotentialStar_eq_geometric_return_mean
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [DecidableEq E] [Countable E]
    (K : E → E → ℝ≥0∞) (P : E → Measure (ℕ → E))
    (T : E → (ℕ → E) → Option ℕ)
    (x : E)
    (hProb : IsProbabilityMeasure (P x))
    (hFirst : IsFirstHitFamily T)
    (hStrong : StrongMarkovAtFirstHit P T)
    (hMarginal : ∀ x n y,
      P x {ω | ω n = y} = countableKernelPower K n x y)
    (hρ : returnProbability P T x x < 1) :
    kernelGreenPotentialStar K x x =
        returnProbability P T x x *
          (1 - returnProbability P T x x)⁻¹ ∧
      kernelGreenPotentialStar K x x < ⊤ := by
  have hLayerCake := kernelGreenPotentialStar_eq_successiveReturnTailSeries
    K P hMarginal x
  constructor
  · rw [hLayerCake]
    exact successiveReturnTailSeries_eq_geometric P T x hProb hFirst hStrong
  · rw [hLayerCake, successiveReturnTailSeries_eq_geometric P T x hProb hFirst hStrong]
    rw [← ENNReal.tsum_geometric_add_one]
    calc
      (∑' n : ℕ, (returnProbability P T x x) ^ (n + 1)) ≤
          ∑' n : ℕ, (returnProbability P T x x) ^ n :=
            ENNReal.tsum_le_tsum fun n => by
            rw [pow_succ]
            calc
              (returnProbability P T x x) ^ n * returnProbability P T x x ≤
                  (returnProbability P T x x) ^ n * 1 :=
                    mul_le_mul_of_nonneg_left hρ.le (by positivity)
              _ = _ := by simp
      _ < ⊤ := (tsum_geometric_lt_top).2 hρ

/-- Including the time-zero visit, the course's formula for the mean total
number of visits is the total Green potential `1/(1-ρ)`. -/
theorem kernelGreenPotential_eq_geometric_return_mean
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [DecidableEq E] [Countable E]
    (K : E → E → ℝ≥0∞) (P : E → Measure (ℕ → E))
    (T : E → (ℕ → E) → Option ℕ)
    (x : E)
    (hProb : IsProbabilityMeasure (P x))
    (hFirst : IsFirstHitFamily T)
    (hStrong : StrongMarkovAtFirstHit P T)
    (hMarginal : ∀ x n y,
      P x {ω | ω n = y} = countableKernelPower K n x y)
    (hρ : returnProbability P T x x < 1) :
    kernelGreenPotential K x x =
      (1 - returnProbability P T x x)⁻¹ := by
  rw [kernelGreenPotential_diag_eq_one_add_star]
  have hStar := (kernelGreenPotentialStar_eq_geometric_return_mean
    K P T x hProb hFirst hStrong hMarginal hρ).1
  rw [hStar]
  -- The source decomposition `1 + ρ/(1-ρ) = 1/(1-ρ)` is ENNReal algebra.
  have hρle : returnProbability P T x x ≤ 1 :=
    (hρ.le)
  have hden : 1 - returnProbability P T x x ≠ 0 :=
    ne_of_gt (tsub_pos_iff_lt.mpr hρ)
  have hsub : returnProbability P T x x +
      (1 - returnProbability P T x x) = 1 := by
    exact add_tsub_cancel_of_le hρle
  have hdenTop : 1 - returnProbability P T x x ≠ ⊤ :=
    ENNReal.sub_ne_top ENNReal.one_ne_top
  have hmul : (1 - returnProbability P T x x) *
      (1 - returnProbability P T x x)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel hden hdenTop
  have hsum : (1 - returnProbability P T x x) +
      returnProbability P T x x = 1 := by
    exact tsub_add_cancel_of_le hρle
  calc
    1 + returnProbability P T x x *
        (1 - returnProbability P T x x)⁻¹ =
        (1 - returnProbability P T x x) *
            (1 - returnProbability P T x x)⁻¹ +
          returnProbability P T x x *
            (1 - returnProbability P T x x)⁻¹ := by
              exact congrArg (fun z : ℝ≥0∞ => z +
                returnProbability P T x x *
                  (1 - returnProbability P T x x)⁻¹) hmul.symm
    _ = ((1 - returnProbability P T x x) +
        returnProbability P T x x) *
          (1 - returnProbability P T x x)⁻¹ := by rw [← add_mul]
    _ = (1 - returnProbability P T x x)⁻¹ := by rw [hsum, one_mul]

end ProSto.Markov
