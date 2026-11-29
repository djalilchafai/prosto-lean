import ProSto.Markov.ConstructCmGeneralSpaceShiftedPathMeasure
import ProSto.Markov.ConstructCmStoppingTimeConditionalPathLaw

/-!
# Normalization of the general-space stopped shift

Source: `ch-markov.tex:634–649`, the final division by
`P(T<∞, X_T=x)`. We apply it only when that mass is strictly positive. The
unnormalized image identity comes from the audited full path-measure theorem;
the target is exactly the canonical `construct-cm` path law started at `x`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace ProSto.Markov

variable {Ω : Type*} [MeasurableSpace Ω]
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E]

/-- The normalized image of the path restricted to its finite endpoint event
is the canonical path law from `x`. The positive-mass premise is precisely
the condition needed to divide by the conditioning event. -/
theorem generalPath_conditionalStoppedShift_law
    (X : Ω → ℕ → E) (hXcoord : ∀ i, Measurable (fun ω => X ω i))
    (hX : Measurable X) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (μpath : Measure (ℕ → E)) (ν : E → ℝ≥0∞) (hν : ∑' y, ν y = 1)
    (K : E → E → ℝ≥0∞) (hK : ∀ y, ∑' z, K y z = 1)
    (default x : E) (hLaw : Measure.map X μ = μpath)
    (hPathLaw : μpath =
      ProSto.Poisson.nonExplosionConstructCmPathLaw ν hν K hK default)
    (T : Ω → WithTop ℕ)
    (hT : IsStoppingTime (generalPathNaturalFiltration X hXcoord) T)
    (hPositive : μ (generalPathStoppedAtEndpoint X T Set.univ x) ≠ 0) :
    (μ (generalPathStoppedAtEndpoint X T Set.univ x))⁻¹ •
      Measure.map (generalPathRandomTimeShift X T default)
        (μ.restrict (generalPathStoppedAtEndpoint X T Set.univ x)) =
      ProSto.Poisson.nonExplosionConstructCmPathLaw
        (constructCmPointInitialLaw x) (constructCmPointInitialLaw_sum x)
        K hK default := by
  let H := generalPathStoppedAtEndpoint X T Set.univ x
  let shift := generalPathRandomTimeShift X T default
  let source := ProSto.Poisson.nonExplosionConstructCmPathLaw
    (constructCmPointInitialLaw x) (constructCmPointInitialLaw_sum x)
    K hK default
  have hImage := generalPathStoppedShift_measure_eq X hXcoord hX μ μpath ν hν
    K hK default x hLaw hPathLaw T hT Set.univ MeasurableSet.univ
  have hImage' : Measure.map shift (μ.restrict H) = μ H • source := by
    simpa [H, shift, source] using hImage
  have hTop : μ H ≠ ⊤ := by
    have hBound : μ H ≤ 1 := by
      calc
        μ H ≤ μ Set.univ := measure_mono (Set.subset_univ H)
        _ = 1 := measure_univ
    exact ne_of_lt (lt_of_le_of_lt hBound (by norm_num))
  have hCancel := ENNReal.mul_inv_cancel hPositive hTop
  calc
    (μ H)⁻¹ • Measure.map shift (μ.restrict H) =
        (μ H)⁻¹ • (μ H • source) := by rw [hImage']
    _ = ((μ H)⁻¹ * μ H) • source := by rw [smul_smul]
    _ = source := by rw [ENNReal.inv_mul_cancel hPositive hTop, one_smul]
  
end ProSto.Markov
