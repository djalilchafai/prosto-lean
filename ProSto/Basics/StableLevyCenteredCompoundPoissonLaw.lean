import ProSto.Basics.StableLevyCompoundPoissonLaw
import ProSto.Basics.StableDomainOfAttractionFourierIdentity

/-! Canonically compensated actual compound-Poisson laws. The centering
is the actual bounded truncated mean, even when the jump-law mean does
not exist. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyCenteredCompoundPoissonLaw (μ : Measure ℝ) (r : ℝ≥0) : Measure ℝ :=
  (stableLevyCompoundPoissonLaw μ r).map
    (fun x => x-((r : ℝ)*stableDomainTruncatedMean μ 1))

instance stableLevyCenteredCompoundPoissonLaw_probability (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (r : ℝ≥0) :
    IsProbabilityMeasure (stableLevyCenteredCompoundPoissonLaw μ r) := by
  unfold stableLevyCenteredCompoundPoissonLaw
  infer_instance

theorem stableLevyCenteredCompoundPoissonLaw_characteristic (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (r : ℝ≥0) (t : ℝ) :
    charFun (stableLevyCenteredCompoundPoissonLaw μ r) t =
      Complex.exp ((r : ℂ)*(∫ x, stableLevyCharacteristicKernel t x ∂μ)) := by
  unfold stableLevyCenteredCompoundPoissonLaw
  change charFun ((stableLevyCompoundPoissonLaw μ r).map
    (· + -((r : ℝ)*stableDomainTruncatedMean μ 1))) t = _
  rw [charFun_map_add_const,stableLevyCompoundPoissonLaw_characteristic,
    ← Complex.exp_add,stableDomain_compensated_fourier_identity]
  congr 1
  simp only [Real.inner_apply,starRingEnd_apply,star_trivial]
  push_cast
  ring

end ProSto.Basics
