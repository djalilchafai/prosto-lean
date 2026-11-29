import ProSto.Basics.StableLevyVaryingCharacteristicPowers
import ProSto.Basics.StableDomainOfAttractionContinuousOriginalSums
import ProSto.Basics.StableLevyProcessSemigroupLaws
import ProSto.Brownian.DonskerFloorClock

/-! Actual original-space walk marginals at every nonnegative time. The
normalization and compensation use the row index n, while the number of
increments is floor(n t). This is a marginal limit, not a trajectory limit. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal BigOperators
noncomputable section
namespace ProSto.Basics

def stableLevyOriginalWalk {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (a : ℕ → ℝ) (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (∑ k ∈ Finset.range (ProSto.Brownian.donskerFloorClock n t), X k ω)/a n-
    (ProSto.Brownian.donskerFloorClock n t : ℝ)*stableDomainContinuousCenteringMean μ a n

theorem stableLevyOriginalWalk_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (X k)) (μ : Measure ℝ)
    (a : ℕ → ℝ) (n : ℕ) (t : ℝ≥0) : Measurable (stableLevyOriginalWalk X μ a n t) :=
  ((Finset.measurable_sum _ (fun k _ => hm k)).div_const _).sub_const _

theorem stableLevyOriginalWalk_zero_time {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (a : ℕ → ℝ) (n : ℕ) (ω : Ω) : stableLevyOriginalWalk X μ a n 0 ω = 0 := by
  simp [stableLevyOriginalWalk,ProSto.Brownian.donskerFloorClock]

theorem stableLevyOriginalWalk_zero_row {Ω : Type*} (X : ℕ → Ω → ℝ) (μ : Measure ℝ)
    (a : ℕ → ℝ) (t : ℝ≥0) (ω : Ω) : stableLevyOriginalWalk X μ a 0 t ω = 0 := by
  simp [stableLevyOriginalWalk,ProSto.Brownian.donskerFloorClock]

theorem stableLevyOriginalWalk_characteristic {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (X k)) (μ : Measure ℝ)
    (hi : iIndepFun X P) (hl : ∀ k, HasLaw (X k) μ P) (a : ℕ → ℝ)
    (n : ℕ) (t : ℝ≥0) (θ : ℝ) :
    charFun (P.map (stableLevyOriginalWalk X μ a n t)) θ =
      (Complex.exp (-((θ*stableDomainContinuousCenteringMean μ a n : ℝ) : ℂ)*Complex.I)*
        charFun μ (θ/a n))^(ProSto.Brownian.donskerFloorClock n t) := by
  exact stableDomainContinuousNormalizedSum_characteristic P X hm μ hi hl
    (fun _ => a n) (ProSto.Brownian.donskerFloorClock n t) θ

theorem stableLevy_original_walk_marginal_limit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (X k)) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hi : iIndepFun X P) (hl : ∀ k, HasLaw (X k) μ P)
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (a : ℕ → ℝ)
    (ha : StableDomainOfAttractionNormalization μ a) (t : ℝ≥0) :
    TendstoInDistribution (fun n => stableLevyOriginalWalk X μ a n t) atTop id
      (fun _ => P) (stableLevyProcessMarginal α p h.alpha_pos h.alpha_lt_two
        h.balance_nonneg h.balance_le_one t) := by
  apply TendstoInDistribution.of_tendsto_charFun
  · intro n
    exact (stableLevyOriginalWalk_measurable X hm μ a n t).aemeasurable
  · exact measurable_id.aemeasurable
  · intro θ
    rw [Measure.map_id,stableLevyProcessMarginal_characteristic]
    simp_rw [stableLevyOriginalWalk_characteristic P X hm μ hi hl a]
    have hχ := stableDomain_fourier_exponent_limit μ h a ha θ
    simp_rw [stableDomain_scaled_continuous_fourier_identity] at hχ
    have hcenter := stableDomain_characteristic_centering_limit
      (fun n => charFun μ (θ/a n)) (stableDomainContinuousCenteringMean μ a) θ
      (stableLevyContinuousCharacteristicExponent α p θ)
      (stableDomainContinuousCenteringMean_tendsto_zero μ a ha.diverges)
      (stableDomainContinuousCenteringMean_square_zero μ h a ha) hχ
    exact stableLevy_varying_characteristic_powers _ _ _ _ hcenter
      (ProSto.Brownian.donsker_floor_ratio t)

end ProSto.Basics
