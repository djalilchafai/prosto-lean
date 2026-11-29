import ProSto.Markov.ConstructCmGeneralStoppingTimeShiftedLaw

/-!
# Normalizing the stopped-path law when the conditioning event has positive mass

Source: `ch-markov.tex:634–649`, final sentence: divide the scalarized
identity by `P(T<∞ and X_T=x)`; for the law, take `A=Ω`. The positive-mass
assumption is explicit because division is used only in that case, as in the
text. This file normalizes the already derived canonical-path measure identity;
it does not supply an alternative proof of the cylinder formula.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace ProSto.Markov

variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E]

/-- Divide the scalarized image measure on `A∩{T<∞,X_T=x}` by the positive
conditioning mass. The result is the corresponding conditional factor times
the canonical path law started at `x`, exactly as obtained by dividing the
source cylinder identity by `P(T<∞,X_T=x)`. -/
theorem constructCm_conditionalStoppedPathLaw_factorization
    (ν : E → ℝ≥0∞) (hν : ∑' y, ν y = 1)
    (K : E → E → ℝ≥0∞) (hK : ∀ y, ∑' z, K y z = 1)
    (default x : E) (T : (ℕ → E) → WithTop ℕ)
    (hT : IsStoppingTime (constructCmNaturalPathFiltration (E := E)) T)
    (A : Set (ℕ → E)) (hA : MeasurableSet[hT.measurableSpace] A)
    (_hPositive : (ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default)
      (constructCmFiniteStoppedEndpoint T x) ≠ 0) :
    ((ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default
        (constructCmFiniteStoppedEndpoint T x))⁻¹) •
      Measure.map (constructCmRandomTimeShift T x)
        ((ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default).restrict
          (constructCmStoppedAtEndpoint T A x)) =
      ((ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default
          (constructCmStoppedAtEndpoint T A x)) *
        (ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default
          (constructCmFiniteStoppedEndpoint T x))⁻¹) •
        (ProSto.Poisson.nonExplosionConstructCmPathLaw
          (constructCmPointInitialLaw x) (constructCmPointInitialLaw_sum x)
          K hK default) := by
  let μ := ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default
  let G := constructCmFiniteStoppedEndpoint T x
  let Hx := constructCmStoppedAtEndpoint T A x
  let shift := constructCmRandomTimeShift T x
  let δlaw := ProSto.Poisson.nonExplosionConstructCmPathLaw
    (constructCmPointInitialLaw x) (constructCmPointInitialLaw_sum x) K hK default
  have hImage := constructCmGeneralStoppingTime_shiftedPathMeasure
    ν hν K hK default x T hT A hA
  have hImage' : Measure.map shift (μ.restrict Hx) = μ Hx • δlaw := by
    simpa [μ, Hx, shift, δlaw, constructCmStoppedAtEndpoint] using hImage
  have hScale :
      (μ G)⁻¹ • (Measure.map shift (μ.restrict Hx)) =
        ((μ Hx) * (μ G)⁻¹) • δlaw := by
    rw [hImage']
    rw [smul_smul]
    exact congrArg (fun r : ℝ≥0∞ => r • δlaw) (mul_comm _ _)
  simpa [μ, G, Hx, shift, δlaw] using hScale

/-- Taking `A=Ω` in the source identity and dividing by the positive event
mass gives the conditional law of the shifted path, namely the canonical law
started at `x`. -/
theorem constructCm_conditionalStoppedPathLaw
    (ν : E → ℝ≥0∞) (hν : ∑' y, ν y = 1)
    (K : E → E → ℝ≥0∞) (hK : ∀ y, ∑' z, K y z = 1)
    (default x : E) (T : (ℕ → E) → WithTop ℕ)
    (hT : IsStoppingTime (constructCmNaturalPathFiltration (E := E)) T)
    (hPositive : (ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default)
      (constructCmFiniteStoppedEndpoint T x) ≠ 0) :
    ((ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default
        (constructCmFiniteStoppedEndpoint T x))⁻¹) •
      Measure.map (constructCmRandomTimeShift T x)
        ((ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default).restrict
          (constructCmFiniteStoppedEndpoint T x)) =
      ProSto.Poisson.nonExplosionConstructCmPathLaw
        (constructCmPointInitialLaw x) (constructCmPointInitialLaw_sum x)
        K hK default := by
  have hFactor := constructCm_conditionalStoppedPathLaw_factorization
    ν hν K hK default x T hT Set.univ MeasurableSet.univ hPositive
  have hTop :
      (ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default)
        (constructCmFiniteStoppedEndpoint T x) ≠ ⊤ := by
    have hBound :
        (ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default)
          (constructCmFiniteStoppedEndpoint T x) ≤ 1 := by
      calc
        _ ≤ (ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default)
            Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    exact ne_of_lt (lt_of_le_of_lt hBound (by norm_num))
  have hCancel := ENNReal.mul_inv_cancel hPositive hTop
  have hFactor' :
      ((ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default
        (constructCmFiniteStoppedEndpoint T x))⁻¹) •
        Measure.map (constructCmRandomTimeShift T x)
          ((ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default).restrict
            (constructCmFiniteStoppedEndpoint T x)) =
      ((ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default
        (constructCmFiniteStoppedEndpoint T x)) *
        (ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default
          (constructCmFiniteStoppedEndpoint T x))⁻¹) •
        ProSto.Poisson.nonExplosionConstructCmPathLaw
          (constructCmPointInitialLaw x) (constructCmPointInitialLaw_sum x) K hK default := by
    simpa [constructCmStoppedAtEndpoint, Set.univ_inter] using hFactor
  rw [hCancel] at hFactor'
  simpa using hFactor'

end ProSto.Markov
