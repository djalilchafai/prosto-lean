import ProSto.Poisson.InsuranceCompoundPoissonSourceCharacteristic
import ProSto.Poisson.InsuranceCompoundPoissonExponentLimit
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! Continuous-time compound-Poisson CLT on the original insurance space.
The actual characteristic exponent is derived first; its finite-second-moment
Taylor limit and Lévy's theorem give exactly variance rate * second moment.
No iid CLT, random-index CLT, exponential moment, or desired limit is a premise. -/
open MeasureTheory ProbabilityTheory Filter Complex
open scoped Topology NNReal
noncomputable section
namespace ProSto.Poisson

def insuranceCompoundPoissonFluctuationLaw
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E X : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i)) (hX : ∀ i, Measurable (X i))
    (rate mean : ℝ) (t : ℝ≥0) : ProbabilityMeasure ℝ :=
  ⟨P.map (insuranceCompoundPoissonFluctuation E X rate mean t),
    (Measure.isProbabilityMeasure_map_iff
      (insuranceCompoundPoissonFluctuation_measurable E X hE hX rate mean t).aemeasurable).2
      inferInstance⟩

theorem InsurancePoissonRuinDriftModel.compound_centralLimit_seq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E X : ℕ → Ω → ℝ} {rate mean second capital premium : ℝ}
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium)
    (t : ℕ → ℝ≥0) (ht : Tendsto t atTop atTop) :
    Tendsto (fun n => insuranceCompoundPoissonFluctuationLaw P E X
      h.wait_measurable h.claim_measurable rate mean (t n)) atTop
      (𝓝 (gaussianReal 0 (Real.toNNReal (rate * second))).toProbabilityMeasure) := by
  have hν : MemLp id 2 (P.map (X 0)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id (h.claim_measurable 0).aemeasurable).2
      h.claim_memLp_two
  have hm : (∫ x, x ∂P.map (X 0)) = mean :=
    (integral_map (h.claim_measurable 0).aemeasurable aestronglyMeasurable_id).trans h.claim_mean
  have ha : (∫ x, x^2 ∂P.map (X 0)) = second :=
    (integral_map (h.claim_measurable 0).aemeasurable (by fun_prop)).trans h.claim_second
  haveI : IsProbabilityMeasure (P.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (h.claim_measurable 0).aemeasurable).2 inferInstance
  have hsecond : 0 < second := by nlinarith [h.claim_variance_pos, sq_nonneg mean]
  have hrs : 0 ≤ rate * second := mul_nonneg h.rate_pos.le hsecond.le
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro ξ
  have htR : Tendsto (fun n => (t n : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr ht
  have hexp := (Complex.continuous_exp.continuousAt.tendsto.comp
    (insuranceCompoundPoisson_exponent_limit (P.map (X 0)) hν rate ξ _ htR))
  simp only [hm, ha] at hexp
  have htarget : charFun (gaussianReal 0 (Real.toNNReal (rate * second))) ξ =
      Complex.exp (-(rate * second * ξ^2 : ℝ)/2 : ℂ) := by
    rw [charFun_gaussianReal, Real.coe_toNNReal _ hrs]
    push_cast
    congr 1
    ring
  change Tendsto (fun n => charFun (P.map (insuranceCompoundPoissonFluctuation E X rate mean (t n))) ξ)
    atTop (𝓝 (charFun (gaussianReal 0 (Real.toNNReal (rate * second))) ξ))
  rw [htarget]
  apply hexp.congr'
  filter_upwards [ht.eventually_gt_atTop 0] with n hn
  exact (h.compound_fluctuation_charFun (t n) hn ξ).symm

theorem InsurancePoissonRuinDriftModel.compound_centralLimit
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E X : ℕ → Ω → ℝ} {rate mean second capital premium : ℝ}
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium) :
    Tendsto (fun t : ℝ≥0 => insuranceCompoundPoissonFluctuationLaw P E X
      h.wait_measurable h.claim_measurable rate mean t) atTop
      (𝓝 (gaussianReal 0 (Real.toNNReal (rate * second))).toProbabilityMeasure) := by
  rw [Filter.tendsto_iff_seq_tendsto]
  intro t ht
  exact h.compound_centralLimit_seq t ht

end ProSto.Poisson
