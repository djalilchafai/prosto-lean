import ProSto.Basics.StableLevySeriesFiniteObservationLaws
import ProSto.Basics.StableLevyOriginalWalkArbitraryObservations
import ProSto.Basics.StableDomainOfAttractionNormalizationExists

/-! Genuine original-space finite-dimensional stable scaling limits to
the actual constructed independent-band càdlàg Lévy process. Normalization and
centering are derived from the original law. This stage does not assert
weak convergence of trajectory laws in a Skorokhod topology. -/
open MeasureTheory ProbabilityTheory Real Set Filter WithLp
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableDomain_original_space_series_process_fdd {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hm : ∀ k, Measurable (X k)) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hi : iIndepFun X P) (hl : ∀ k, HasLaw (X k) μ P)
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (v : ι → ℝ≥0) (I : Finset ι) :
    letI := stableLevySeriesProcessInput_probability α p h.alpha_pos h.balance_nonneg h.balance_le_one
    TendstoInDistribution
      (fun n ω => toLp 2 (fun j : I => stableLevyOriginalWalk X μ (stableDomainIntegerNormalization μ) n (v j.val) ω))
      atTop (fun z : StableLevySeriesProcessSample => toLp 2 (fun j : I =>
        stableLevySeriesProcess α p (v j.val) z))
      (fun _ => P) (stableLevySeriesProcessInput α p) := by
  haveI := stableLevySeriesProcessInput_probability α p h.alpha_pos h.balance_nonneg h.balance_le_one
  have horig := stableLevy_original_walk_arbitrary_fdd P X hm μ hi hl h (stableDomainIntegerNormalization μ)
    (stableDomain_normalization_from_tails μ h) v I
  have hraw := stableLevySeriesProcess_finite_observation_law α p h.alpha_pos h.alpha_lt_two
    h.balance_nonneg h.balance_le_one v I
  have hφ : HasLaw (toLp 2 : (I → ℝ) → EuclideanSpace ℝ I)
      ((stableLevyFiniteObservationLaw α p h.alpha_pos h.alpha_lt_two h.balance_nonneg h.balance_le_one v I).map (toLp 2))
      (stableLevyFiniteObservationLaw α p h.alpha_pos h.alpha_lt_two h.balance_nonneg h.balance_le_one v I) :=
    ⟨(PiLp.continuous_toLp 2 (fun _ : I => ℝ)).measurable.aemeasurable,rfl⟩
  have hlimit := hφ.fun_comp hraw
  refine ⟨horig.forall_aemeasurable,hlimit.aemeasurable,?_⟩
  have he : (⟨(stableLevySeriesProcessInput α p).map
      (fun z : StableLevySeriesProcessSample => toLp 2 (fun j : I => stableLevySeriesProcess α p (v j.val) z)),inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ I)) =
      ⟨(stableLevyFiniteObservationLaw α p h.alpha_pos h.alpha_lt_two h.balance_nonneg h.balance_le_one v I).map (toLp 2),inferInstance⟩ :=
    Subtype.ext hlimit.map_eq
  rw [he]
  exact horig.tendsto

end ProSto.Basics
