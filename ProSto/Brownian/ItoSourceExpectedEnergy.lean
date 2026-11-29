import ProSto.Brownian.ItoSourceCadlagJointMeasurability
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-! The global-L2 part of the source domain: finite expected energy on
bounded horizons. This class is distinguished from merely pathwise local
energy and from per-time square integrability; no full Itô construction
is asserted by these domain interfaces. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]

def itoSourceTimeProbability (P : Measure Ω) (T : ℝ≥0) : Measure (ℝ × Ω) :=
  ((volume : Measure ℝ).restrict (Ioc 0 (T : ℝ))).prod P

instance itoSourceTimeProbability_finite (P : Measure Ω) [IsFiniteMeasure P] (T : ℝ≥0) :
    IsFiniteMeasure (itoSourceTimeProbability P T) := by
  haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 (T : ℝ))) :=
    ⟨by simp only [Measure.restrict_apply_univ, Real.volume_Ioc, ENNReal.ofReal_lt_top]⟩
  unfold itoSourceTimeProbability
  infer_instance

def itoSourceExpectedEnergy (P : Measure Ω) (H : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ r in Ioc 0 (T : ℝ), ∫⁻ ω, ENNReal.ofReal ((H (Real.toNNReal r) ω)^2) ∂P

/-- Finite expected time×probability energy on every bounded horizon. This
is the mean-square domain, not the unrestricted source-local domain. -/
def ItoSourceLocallyFiniteExpectedEnergy (P : Measure Ω) (H : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ T : ℝ≥0, itoSourceExpectedEnergy P H T < ∞

lemma itoSourceExpectedEnergy_zero (P : Measure Ω) (H : ℝ≥0 → Ω → ℝ) :
    itoSourceExpectedEnergy P H 0 = 0 := by simp [itoSourceExpectedEnergy]

variable (P : Measure Ω) [IsProbabilityMeasure P] (H : ℝ≥0 → Ω → ℝ)
    (hH : ∀ t, Measurable (H t)) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => H t ω))

include hH hc

lemma itoSourceTimeProbability_aemeasurable (T : ℝ≥0) :
    AEMeasurable (fun p : ℝ × Ω => H (Real.toNNReal p.1) p.2) (itoSourceTimeProbability P T) :=
  itoSource_cadlag_joint_aemeasurable ((volume : Measure ℝ).restrict (Ioc 0 (T : ℝ))) P H
    hH hc Real.toNNReal measurable_real_toNNReal

lemma itoSourceExpectedEnergy_eq_product (T : ℝ≥0) :
    itoSourceExpectedEnergy P H T =
      ∫⁻ p : ℝ × Ω, ENNReal.ofReal ((H (Real.toNNReal p.1) p.2)^2) ∂itoSourceTimeProbability P T := by
  exact (lintegral_prod _ (ENNReal.measurable_ofReal.comp_aemeasurable
    ((itoSourceTimeProbability_aemeasurable P H hH hc T).pow_const 2))).symm

/-- Equality with the actual expectation of pathwise time energy. Both
orders of integration are derived using the source path hypotheses. -/
lemma itoSourceExpectedEnergy_eq_expectation (T : ℝ≥0) :
    itoSourceExpectedEnergy P H T =
      ∫⁻ ω, (∫⁻ r in Ioc 0 (T : ℝ), ENNReal.ofReal ((H (Real.toNNReal r) ω)^2) ∂(volume : Measure ℝ)) ∂P := by
  rw [itoSourceExpectedEnergy_eq_product P H hH hc T]
  exact lintegral_prod_symm _ (ENNReal.measurable_ofReal.comp_aemeasurable
    ((itoSourceTimeProbability_aemeasurable P H hH hc T).pow_const 2))

/-- Exact equivalence between finite expected energy and membership in the
actual product-measure L2 space; joint measurability is derived, not added. -/
theorem itoSourceExpectedEnergy_iff_memLp (T : ℝ≥0) :
    itoSourceExpectedEnergy P H T < ∞ ↔
      MemLp (fun p : ℝ × Ω => H (Real.toNNReal p.1) p.2) 2 (itoSourceTimeProbability P T) := by
  have hm := itoSourceTimeProbability_aemeasurable P H hH hc T
  have hnonneg : 0 ≤ᵐ[itoSourceTimeProbability P T]
      (fun p : ℝ × Ω => (H (Real.toNNReal p.1) p.2)^2) :=
    Filter.Eventually.of_forall (fun p => sq_nonneg _)
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  rw [itoSourceExpectedEnergy_eq_product P H hH hc T]
  constructor
  · intro h
    exact ⟨(hm.pow_const 2).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnonneg).mpr h⟩
  · intro h
    exact (hasFiniteIntegral_iff_ofReal hnonneg).mp h.hasFiniteIntegral

end
end ProSto.Brownian
