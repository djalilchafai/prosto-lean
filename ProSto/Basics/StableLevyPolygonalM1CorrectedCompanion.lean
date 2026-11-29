import ProSto.Basics.StableLevyM1OriginalPolygonProbability

/-! Corrected stable-Levy scaling companion to ch-brownien194–197.
For actual iid increments on their arbitrary original probability space,
explicit asymmetric regular-varying tails derive the normalization,
canonical centering, and genuine whole-half-line M1 weak limit of the
literal printed continuous polygonal interpolation. The target is the
actual constructed cadlag stable Levy process. No extra moment, density,
symmetry, tightness, desired path law or coupling error is assumed.
The false unrestricted infinite-variance/nonGaussian reading remains
separately resolved by the accepted original-law Gaussian-boundary
counterexample; this theorem explicitly retains its corrected domain. -/
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableDomain_original_space_polygonal_half_line_M1 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hi : iIndepFun X P) (hl : ∀ k,HasLaw (X k) μ P)
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) :
    TendstoInDistribution
      (fun n => stableLevyOriginalPolygonalLocalM1Trajectory X μ (stableDomainIntegerNormalization μ) n) atTop
      (stableLevyCanonicalLocalM1Trajectory α p h.alpha_pos h.alpha_lt_two h.balance_nonneg h.balance_le_one)
      (fun _ => P) (stableLevyCanonicalLaw α p h.alpha_pos h.alpha_lt_two h.balance_nonneg h.balance_le_one) := by
  apply stableLevy_distribution_coupled_metric_transfer (fun _ => P)
    (stableLevyCanonicalLaw α p h.alpha_pos h.alpha_lt_two h.balance_nonneg h.balance_le_one)
    (fun n => stableLevyOriginalLocalM1Trajectory X μ (stableDomainIntegerNormalization μ) n)
    (fun n => stableLevyOriginalPolygonalLocalM1Trajectory X μ (stableDomainIntegerNormalization μ) n)
    _ (stableDomain_original_space_step_half_line_M1 P X hm μ hi hl h)
    (fun n => stableLevyOriginalLocalM1Trajectory_measurable X hm μ _ n)
    (fun n => stableLevyOriginalPolygonalLocalM1Trajectory_measurable X hm μ _ n)
  intro r hr
  exact stableLevyM1_original_polygon_probability_tendsto_zero P X hm μ hl _
    (stableDomain_normalization_from_tails μ h).diverges r hr

/-- Both actual full trajectory limits, with their distinct source-faithful
path conventions and topologies, under the primitive corrected domain. -/
theorem stableLevy_original_space_trajectory_corrected_companion {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hi : iIndepFun X P) (hl : ∀ k,HasLaw (X k) μ P)
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) :
    TendstoInDistribution
      (fun n => stableLevyOriginalPhysicalLocalJ1Trajectory X μ (stableDomainIntegerNormalization μ) n) atTop
      (stableLevyCanonicalPhysicalLocalJ1Trajectory α p h.alpha_pos h.alpha_lt_two h.balance_nonneg h.balance_le_one)
      (fun _ => P) (stableLevyCanonicalLaw α p h.alpha_pos h.alpha_lt_two h.balance_nonneg h.balance_le_one) ∧
    TendstoInDistribution
      (fun n => stableLevyOriginalPolygonalLocalM1Trajectory X μ (stableDomainIntegerNormalization μ) n) atTop
      (stableLevyCanonicalLocalM1Trajectory α p h.alpha_pos h.alpha_lt_two h.balance_nonneg h.balance_le_one)
      (fun _ => P) (stableLevyCanonicalLaw α p h.alpha_pos h.alpha_lt_two h.balance_nonneg h.balance_le_one) :=
  ⟨stableDomain_original_space_step_half_line_J1 P X hm μ hi hl h,
    stableDomain_original_space_polygonal_half_line_M1 P X hm μ hi hl h⟩

end ProSto.Basics
