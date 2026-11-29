import ProSto.Markov.GeneralProcessMarkovToPathLaw
import ProSto.Markov.ConstructCmGeneralSpaceConditionalShiftedLaw

/-!
# Strong-Markov stopped-shift law on a general process space

Source: `ch-markov.tex:105–127, 191–214, 634–651`. This assembles two already
proved links: the finite-history homogeneous Markov rule makes the trajectory
image law equal to `construct-cm`, and the positive-mass stopped-shift theorem
normalizes the endpoint-restricted image measure. The conclusion is the
conditional marginal law of the shifted path. The stronger independence
factorization with every event in `F_T` is not asserted by this module.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace ProSto.Markov

variable {Ω : Type*} [MeasurableSpace Ω]
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E]

/-- Under the course's initial-law and homogeneous finite-history Markov
assumptions, the shifted process conditioned on a positive-mass event
`{T<∞, X_T=x}` has exactly the canonical `construct-cm` law started at x.
The stopping time is for the natural filtration of X. -/
theorem generalProcess_strongMarkov_shiftedPathLaw
    (X : Ω → ℕ → E) (hX : Measurable X)
    (hXcoord : ∀ i, Measurable (fun ω => X ω i))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : E → ℝ≥0∞) (hν : ∑' z, ν z = 1)
    (P : E → E → ℝ≥0∞) (hP : ∀ z, ∑' y, P z y = 1)
    (hInitial : ∀ z, μ {ω | X ω 0 = z} = ν z)
    (hMarkov : ∀ (n : ℕ) (a : Fin (n + 1) → E) (y : E),
      μ {ω | ∀ i : Fin (n + 1), X ω i.val = a i} ≠ 0 →
        μ {ω | (∀ i : Fin (n + 1), X ω i.val = a i) ∧
              X ω (n + 1) = y} /
          μ {ω | ∀ i : Fin (n + 1), X ω i.val = a i} =
            P (a (Fin.last n)) y)
    (default x : E) (T : Ω → WithTop ℕ)
    (hT : IsStoppingTime (generalPathNaturalFiltration X hXcoord) T)
    (hPositive : μ (generalPathStoppedAtEndpoint X T Set.univ x) ≠ 0) :
    (μ (generalPathStoppedAtEndpoint X T Set.univ x))⁻¹ •
      Measure.map (generalPathRandomTimeShift X T default)
        (μ.restrict (generalPathStoppedAtEndpoint X T Set.univ x)) =
      ProSto.Poisson.nonExplosionConstructCmPathLaw
        (constructCmPointInitialLaw x) (constructCmPointInitialLaw_sum x)
        P hP default := by
  have hPathLaw := generalProcess_map_eq_constructCm_of_markovCondition
    X hX μ ν hν P hP hInitial hMarkov default
  exact generalPath_conditionalStoppedShift_law X hXcoord hX μ
    (Measure.map X μ) ν hν P hP default x rfl hPathLaw T hT hPositive

end ProSto.Markov
