import ProSto.Brownian.LevyCorrectedCDF

/-! Formal refutation and explicitly labelled correction of the commented
CDF formula at ch-brownien.tex:1236–1237. No source text is edited. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
namespace ProSto.Brownian

def levyArchivedCandidateCDF (a t : ℝ) : ℝ := cdf (gaussianReal 0 1) (Real.sqrt (a^2/(2*t)))

theorem levyArchivedCandidateCDF_atTop (a : ℝ) :
    Tendsto (levyArchivedCandidateCDF a) atTop (𝓝 (1/2 : ℝ)) := by
  have htime : Tendsto (fun t : ℝ => 2*t) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ)<2)
  have hd := htime.const_div_atTop (a^2)
  have hs : Tendsto (fun t : ℝ => Real.sqrt (a^2/(2*t))) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hd
  have hw : Tendsto (fun t : ℝ => Real.sqrt (a^2/(2*t))) atTop (𝓝[Ici (0 : ℝ)] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hs, Eventually.of_forall (fun t => Real.sqrt_nonneg _)⟩
  have hc := ((cdf (gaussianReal 0 1)).right_continuous 0).tendsto.comp hw
  rw [levyGaussian_cdf_zero] at hc
  exact hc

/-- The archived expression cannot be the CDF of ANY probability law, even
when its asserted formula is restricted to positive times. -/
theorem levyArchivedCandidateCDF_not_probability_cdf (a : ℝ) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] : ¬ ∀ t : ℝ, 0<t → cdf ν t = levyArchivedCandidateCDF a t := by
  intro h
  have hc : Tendsto (levyArchivedCandidateCDF a) atTop (𝓝 1) := by
    apply (tendsto_cdf_atTop ν).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact h t ht
  have he := tendsto_nhds_unique hc (levyArchivedCandidateCDF_atTop a)
  norm_num at he

/-- A concrete genuine nondegenerate Levy probability law refutes the archive.
Its printed density is identified, and a positive time of disagreement exists. -/
theorem archivedLevyCDF_source_counterexample :
    IsProbabilityMeasure (levyGaussianInverseLaw 1) ∧
    levyGaussianInverseLaw 1 = volume.withDensity (brownianLevyDensity 1) ∧
    ∃ t : ℝ, 0<t ∧ cdf (levyGaussianInverseLaw 1) t ≠ levyArchivedCandidateCDF 1 t := by
  refine ⟨inferInstance, gaussianInverseSquare_map_eq_levyDensity (by norm_num), ?_⟩
  have h := levyArchivedCandidateCDF_not_probability_cdf 1 (levyGaussianInverseLaw 1)
  push Not at h
  exact h

/-- Full archive resolution: explicit false-formula counterexample and the
corrected CDF of the actual inverse-square family at every real level/time. -/
theorem archivedLevyCDF_resolved_with_corrected_companion :
    (∃ t : ℝ, 0<t ∧ cdf (levyGaussianInverseLaw 1) t ≠ levyArchivedCandidateCDF 1 t) ∧
    (∀ a t : ℝ, cdf (levyGaussianInverseLaw a) t = levyCorrectedCDF a t) ∧
    levyGaussianInverseLaw 0 = Measure.dirac (0 : ℝ) :=
  ⟨archivedLevyCDF_source_counterexample.2.2, levyGaussianInverseLaw_cdf, levyGaussianInverseLaw_zero⟩

end ProSto.Brownian
