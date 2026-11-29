import ProSto.Gaussian.SourceGaussianARSubcriticalSeriesCandidate

/-! Companion candidate proving convergence of the source AR marginals to the
law of the genuine geometric innovation series. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace ProSto.Gaussian

theorem sourceGaussianARProcess_subcritical_tendsto_geometricSeries
    (d : ℕ) (θ : ℝ) (y₀ : SourceGaussianARState d) (hθ : |θ| < 1) :
    Tendsto (fun n => ((sourceGaussianARLaw d).map
      (sourceGaussianARProcess d θ y₀ n)).toProbabilityMeasure) atTop
      (𝓝 (((sourceGaussianARLaw d).map
        (sourceGaussianARGeometricSeries d θ)).toProbabilityMeasure)) := by
  have hm : Tendsto (fun n : ℕ => (θ ^ n) • y₀) atTop (𝓝 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hθ
    simpa using hp.smul_const y₀
  have hv := sourceGaussianARVarianceSum_subcritical_tendsto θ hθ
  have hAffine := sourceGaussianARAffineLaw_tendsto
    (fun n => (θ ^ n) • y₀) 0 (sourceGaussianARVarianceSum θ)
    (1 / (1 - θ ^ 2)) hm hv
  have hMarginal (n : ℕ) := sourceGaussianAR_process_marginal_law d θ y₀ n
  have hSeries := sourceGaussianARGeometricSeries_law d θ hθ
  have hEq (n : ℕ) :
      ((sourceGaussianARLaw d).map (sourceGaussianARProcess d θ y₀ n)).toProbabilityMeasure =
        (sourceGaussianARAffineLaw ((θ ^ n) • y₀)
          (sourceGaussianARVarianceSum θ n)).toProbabilityMeasure := by
    apply Subtype.ext
    exact hMarginal n
  have hTarget :
      ((sourceGaussianARLaw d).map (sourceGaussianARGeometricSeries d θ)).toProbabilityMeasure =
        (sourceGaussianARAffineLaw 0 (1 / (1 - θ ^ 2))).toProbabilityMeasure := by
    apply Subtype.ext
    exact hSeries
  rw [hTarget]
  exact hAffine.congr fun n => (hEq n).symm

end ProSto.Gaussian
