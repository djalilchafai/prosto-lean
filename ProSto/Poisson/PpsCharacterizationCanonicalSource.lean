import ProSto.Poisson.PpsCharacterizationCountingToIncrements
import ProSto.Poisson.SourcePoissonNaturalPast
import ProSto.Poisson.SourcePoissonCountGlobalRightContinuity

/-! The genuine original iid counting model used in the source uniqueness
argument. Its increment structure is derived through implication (i)⇒(ii),
not supplied as a canonical-law hypothesis. -/
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Poisson

def ppsCanonicalCount (w : ℕ → ℝ) (t : ℝ) : ℕ := sourcePoissonCount w t

theorem ppsCanonicalCount_measurable (t : ℝ) : Measurable (fun w => ppsCanonicalCount w t) :=
  measurable_sourcePoissonCount t

theorem ppsCanonicalCount_rightContinuous (w : ℕ → ℝ) (t : ℝ) :
    ContinuousWithinAt (ppsCanonicalCount w) (Set.Ici t) t := by
  obtain ⟨b, hb, hconst⟩ := sourcePoissonCount_rightLocallyConstant w t
  apply tendsto_const_nhds.congr'
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hb), self_mem_nhdsWithin] with u hu htu
  exact (hconst u htu hu).symm

theorem ppsCanonicalCount_source_counting (rate : ℝ) (hr : 0 < rate) :
    PpsSourceCounting (sourcePoissonWaitLaw rate) ppsCanonicalCount rate := by
  refine ⟨fun i w => w i, fun i => measurable_pi_apply i,
    sourcePoissonWaitLaw_coordinate_law rate hr, sourcePoissonWaitLaw_independent rate hr, ?_⟩
  exact Filter.Eventually.of_forall fun _ _ _ => rfl

theorem ppsCanonicalCount_initial_zero (rate : ℝ) (hr : 0 < rate) :
    ∀ᵐ w ∂sourcePoissonWaitLaw rate, ppsCanonicalCount w 0 = 0 := by
  filter_upwards [sourcePoissonWaitLaw_good_ae rate hr] with w hw
  exact sourcePoissonCount_zero w hw.1 hw.2

theorem ppsCanonicalCount_monotone (rate : ℝ) (hr : 0 < rate) :
    ∀ᵐ w ∂sourcePoissonWaitLaw rate, ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      ppsCanonicalCount w s ≤ ppsCanonicalCount w t := by
  filter_upwards [sourcePoissonWaitLaw_good_ae rate hr] with w hw
  exact fun s t hs hst => sourcePoissonCount_mono w s t hs hst hw.1 hw.2

theorem ppsCanonicalCount_poisson_increments (rate : ℝ) (hr : 0 < rate) :
    PpsSourcePoissonIncrements (sourcePoissonWaitLaw rate) ppsCanonicalCount rate := by
  let : IsProbabilityMeasure (sourcePoissonWaitLaw rate) := sourcePoissonWaitLaw_isProbability rate hr
  exact pps_source_counting_implies_poisson_increments (sourcePoissonWaitLaw rate)
    ppsCanonicalCount rate hr (ppsCanonicalCount_source_counting rate hr)

theorem ppsCanonicalCount_path_law (rate : ℝ) :
    (sourcePoissonWaitLaw rate).map (fun w (t : ℝ≥0) => ppsCanonicalCount w t) =
      sourcePoissonProcessLaw rate := rfl

end ProSto.Poisson
