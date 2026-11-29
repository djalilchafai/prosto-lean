import ProSto.Basics.StableLevyOriginalLargeJumpMixtureLaw
import ProSto.Basics.StableDomainOfAttractionRestrictedFourierLimit
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-! Actual thinning characteristic identity, including zero/one event
probabilities. The conditional mark convention is multiplied by its
actual mass, so a zero-mass normalization is never treated as an actual
positive-probability jump law. -/
open MeasureTheory ProbabilityTheory Real Set Filter BoundedContinuousFunction
open scoped Topology NNReal ENNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyOriginalLargeTransformLaw_characteristic (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) (θ : ℝ) :
    charFun (stableLevyOriginalLargeTransformLaw μ a ε n) θ =
      1-(stableLevyRareJumpProbability μ a ε n : ℝ)+
        ((stableLevyRareJumpProbability μ a ε n : ℝ) : ℂ)*
          charFun (stableLevyLargeJumpMarkProbability μ a ε n) θ := by
  let A := stableLevyLargeJumpEvent (a n) ε
  have hA : MeasurableSet A := stableLevyLargeJumpEvent_measurable _ _
  haveI : IsFiniteMeasure (μ Aᶜ • Measure.dirac (0 : ℝ)) := by
    constructor
    simpa only [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one] using measure_lt_top μ Aᶜ
  have hadd : charFun (μ Aᶜ • Measure.dirac (0 : ℝ)+(stableLevyLargeJumpMarkFiniteMeasure μ a ε n : Measure ℝ)) θ =
      charFun (μ Aᶜ • Measure.dirac (0 : ℝ)) θ+
        charFun (stableLevyLargeJumpMarkFiniteMeasure μ a ε n : Measure ℝ) θ := by
    simp only [charFun_eq_integral_innerProbChar]
    exact integral_add_measure ((innerProbChar θ).integrable _) ((innerProbChar θ).integrable _)
  rw [stableLevyOriginalLargeTransformLaw_mixture]
  change charFun (μ Aᶜ • Measure.dirac (0 : ℝ)+(stableLevyLargeJumpMarkFiniteMeasure μ a ε n : Measure ℝ)) θ = _
  rw [hadd]
  have hzero : charFun (μ Aᶜ • Measure.dirac (0 : ℝ)) θ = ((μ.real Aᶜ : ℝ) : ℂ) := by
    rw [charFun_apply_real,integral_smul_measure,integral_dirac]
    simp [Complex.real_smul,measureReal_def]
  have hmark : charFun (stableLevyLargeJumpMarkFiniteMeasure μ a ε n : Measure ℝ) θ =
      ((stableLevyRareJumpProbability μ a ε n : ℝ) : ℂ)*charFun (stableLevyLargeJumpMarkProbability μ a ε n) θ := by
    rw [charFun_eq_integral_innerProbChar,stableDomain_finite_integral_normalize,
      stableLevyLargeJumpMarkFiniteMeasure_mass]
    rfl
  rw [hzero,hmark,probReal_compl_eq_one_sub hA]
  change (((1-(stableLevyRareJumpProbability μ a ε n : ℝ)) : ℝ) : ℂ)+_ = _
  push_cast
  rfl

end ProSto.Basics
