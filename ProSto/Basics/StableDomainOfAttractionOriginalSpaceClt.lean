import ProSto.Basics.StableDomainOfAttractionCharacteristicPowerLimit
import ProSto.Basics.StableDomainOfAttractionContinuousOriginalSums
import ProSto.Basics.StableDomainOfAttractionNormalizationExists
import ProSto.Basics.StableLevyContinuousExponentLaw
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! Corrected scalar original-space attraction theorem: actual iid sums
converge to the constructed asymmetric power-law exponent law. Both
normalization and centering are actual functions of the original law.
The stable-law scaling identities and functional Lévy limit remain
separate obligations, not claimed by this scalar endpoint. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

theorem stableDomain_original_space_exponent_clt {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (X k)) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hi : iIndepFun X P) (hl : ∀ k, HasLaw (X k) μ P)
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (a : ℕ → ℝ)
    (ha : StableDomainOfAttractionNormalization μ a) :
    TendstoInDistribution (stableDomainContinuousNormalizedSum X μ a) atTop id
      (fun _ => P) (stableLevyContinuousExponentLaw α p h.alpha_pos h.alpha_lt_two
        h.balance_nonneg h.balance_le_one : Measure ℝ) := by
  apply TendstoInDistribution.of_tendsto_charFun
  · intro n
    exact (stableDomainContinuousNormalizedSum_measurable X hm μ a n).aemeasurable
  · exact measurable_id.aemeasurable
  · intro t
    rw [Measure.map_id,stableLevyContinuousExponentLaw_characteristic α p t h.alpha_pos
      h.alpha_lt_two h.balance_nonneg h.balance_le_one]
    simp_rw [stableDomainContinuousNormalizedSum_characteristic P X hm μ hi hl a]
    exact stableDomain_characteristic_power_limit μ h a ha t

theorem stableDomain_original_space_canonical_exponent_clt {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (X k)) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hi : iIndepFun X P) (hl : ∀ k, HasLaw (X k) μ P)
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) :
    TendstoInDistribution (stableDomainContinuousNormalizedSum X μ (stableDomainIntegerNormalization μ))
      atTop id (fun _ => P) (stableLevyContinuousExponentLaw α p h.alpha_pos h.alpha_lt_two
        h.balance_nonneg h.balance_le_one : Measure ℝ) :=
  stableDomain_original_space_exponent_clt P X hm μ hi hl h (stableDomainIntegerNormalization μ)
    (stableDomain_normalization_from_tails μ h)

end ProSto.Basics
