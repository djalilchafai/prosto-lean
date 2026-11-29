import ProSto.Basics.StableLevyOriginalSpaceSeriesFiniteDimensional
import ProSto.Basics.StableLevyPolygonalRemainder
import ProSto.Basics.StableLevyFiniteVectorInMeasure

/-! All finite-dimensional limits of the actual printed polygonal walk,
with the derived stable normalization and canonical linear compensation.
The original probability space is retained. Repeated/zero times and empty
observation sets are included. This is still not a trajectory limit. -/
open MeasureTheory ProbabilityTheory Real Set Filter WithLp
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableDomain_original_polygonal_series_process_fdd {Ω ι : Type*}
    [MeasurableSpace Ω] [DecidableEq ι] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (X k))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hi : iIndepFun X P) (hl : ∀ k, HasLaw (X k) μ P)
    {α p : ℝ} (h : StableDomainOfAttractionTails μ α p) (v : ι → ℝ≥0) (I : Finset ι) :
    letI := stableLevySeriesProcessInput_probability α p h.alpha_pos h.balance_nonneg h.balance_le_one
    TendstoInDistribution
      (fun n ω => toLp 2 (fun j : I =>
        stableLevyOriginalPolygonalWalk X μ (stableDomainIntegerNormalization μ) n (v j.val) ω))
      atTop (fun z : StableLevySeriesProcessSample => toLp 2 (fun j : I =>
        stableLevySeriesProcess α p (v j.val) z))
      (fun _ => P) (stableLevySeriesProcessInput α p) := by
  haveI := stableLevySeriesProcessInput_probability α p h.alpha_pos h.balance_nonneg h.balance_le_one
  let a := stableDomainIntegerNormalization μ
  let Y := fun n ω => toLp 2 (fun j : I => stableLevyOriginalPolygonalWalk X μ a n (v j.val) ω)
  let S := fun n ω => toLp 2 (fun j : I => stableLevyOriginalWalk X μ a n (v j.val) ω)
  have hs := stableDomain_original_space_series_process_fdd P X hm μ hi hl h v I
  have hr : TendstoInMeasure P (Y-S) atTop 0 := by
    have hh := stableLevy_finite_vector_inMeasure_zero P
      (fun (j : I) n ω => stableLevyOriginalPolygonalWalk X μ a n (v j.val) ω-
        stableLevyOriginalWalk X μ a n (v j.val) ω)
      (fun j => stableLevy_original_polygonal_remainder_inMeasure P X hm μ hl a
        (stableDomain_normalization_from_tails μ h) (v j.val))
    have he : (Y-S) = (fun n ω => toLp 2 (fun j : I =>
        stableLevyOriginalPolygonalWalk X μ a n (v j.val) ω-
        stableLevyOriginalWalk X μ a n (v j.val) ω)) := by
      funext n ω
      ext j
      rfl
    rw [he]
    exact hh
  apply tendstoInDistribution_of_tendstoInMeasure_sub Y _ hs hr
  intro n
  exact ((PiLp.continuous_toLp 2 (fun _ : I => ℝ)).measurable.comp
    (measurable_pi_iff.mpr (fun j => stableLevyOriginalPolygonalWalk_measurable X hm μ a n (v j.val)))).aemeasurable

end ProSto.Basics
