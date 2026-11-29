import ProSto.Poisson.CtmcSourceFiniteHistoryTransform
import ProSto.Poisson.NonExplosionBoundedRates

/-! The infinite transform and probability criterion for the source's actual
global-step array, with the finite-history hypotheses derived above. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson
variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  [Countable S] [MeasurableSingletonClass S]

theorem sourceCtmc_finite_prefix_transform (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → S) (hZ : ∀ k, Measurable (Z k))
    (A : S × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q))
    (rate : S → ℝ) (hr : ∀ s, 0 < rate s)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) P) (hiA : iIndepFun A P)
    (hZA : IndepFun (fun ω k => Z k ω) (fun ω q => A q ω) P)
    (θ : ℝ) (hθ : 0 < θ) (n : ℕ) :
    (∫⁻ ω, nonExplosionLaplaceWeight θ
      (nonExplosionPartialTime (sourceCtmcHolding Z A) n ω) ∂P) =
      ∫⁻ ω, nonExplosionFiniteLaplaceProduct θ rate Z n ω ∂P := by
  have h := sourceCtmc_finite_transform P Z hZ A hA rate hr hlaw hiA hZA θ hθ (n+1)
  simp only [sourceCtmcFiniteWeight, sourceCtmcWaitVector, sourceCtmcHolding,
    sourceCtmcFiniteRateProduct, sourceCtmcHistory, nonExplosionPartialTime,
    nonExplosionFiniteLaplaceProduct] at h ⊢
  have hs (ω : Ω) := Fin.sum_univ_eq_sum_range (fun k => ENNReal.ofReal (sourceCtmcWait Z A k ω)) (n+1)
  have hp (ω : Ω) := Fin.prod_univ_eq_prod_range (fun k => ENNReal.ofReal ((1+θ/rate (Z k ω))⁻¹)) (n+1)
  simpa only [hs, hp] using h

theorem sourceCtmc_infinite_transform (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → S) (hZ : ∀ k, Measurable (Z k))
    (A : S × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q))
    (rate : S → ℝ) (hr : ∀ s, 0 < rate s)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) P) (hiA : iIndepFun A P)
    (hZA : IndepFun (fun ω k => Z k ω) (fun ω q => A q ω) P)
    (θ : ℝ) (hθ : 0 < θ) :
    (∫⁻ ω, nonExplosionLaplaceWeight θ
      (nonExplosionTotalTime (sourceCtmcHolding Z A) ω) ∂P) =
      ∫⁻ ω, nonExplosionRateLaplaceProduct θ (fun k => rate (Z k ω)) ∂P := by
  have hm (n : ℕ) : Measurable (nonExplosionPartialTime (sourceCtmcHolding Z A) n) := by
    unfold nonExplosionPartialTime
    exact Finset.measurable_sum _ (fun k _ => sourceCtmcHolding_measurable Z hZ A hA k)
  have hp (n : ℕ) : Measurable (nonExplosionFiniteLaplaceProduct θ rate Z n) := by
    unfold nonExplosionFiniteLaplaceProduct
    fun_prop
  have h := nonExplosion_laplaceTransform_of_holdingTimeSums P θ hθ rate Z
    (sourceCtmcHolding Z A) hr
    (fun n => (sourceCtmc_laplaceWeight_measurable θ).comp (hm n)) hp
    (sourceCtmc_finite_prefix_transform P Z hZ A hA rate hr hlaw hiA hZA θ hθ)
  simpa only [nonExplosion_prefixProduct_iInf_eq_rateLaplaceProduct θ hθ rate Z hr] using h

theorem sourceCtmc_finite_probability (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → S) (hZ : ∀ k, Measurable (Z k))
    (A : S × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q))
    (rate : S → ℝ) (hr : ∀ s, 0 < rate s)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) P) (hiA : iIndepFun A P)
    (hZA : IndepFun (fun ω k => Z k ω) (fun ω q => A q ω) P) :
    P {ω | nonExplosionTotalTime (sourceCtmcHolding Z A) ω ≠ ∞} =
      P {ω | Summable (fun k => 1 / rate (Z k ω))} := by
  exact nonExplosion_probability_eq_summableReciprocalRates_of_finitePrefix P
    (sourceCtmcHolding Z A) Z rate hr
    (sourceCtmcHolding_measurable Z hZ A hA) hZ (measurable_of_countable rate)
    (sourceCtmc_finite_prefix_transform P Z hZ A hA rate hr hlaw hiA hZA)

end ProSto.Poisson
