import ProSto.Brownian.VectorTimeInversionSourceCovariance

/-! Vector time inversion: first the actual joint Gaussian, centered and
covariance calculation, then the coordinate strong-law continuity at zero.
This follows the order of the printed proof of bmt. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

def sourceVectorTimeInversion {Ω : Type*} {d : ℕ}
    (B : ℝ≥0 → Ω → Fin d → ℝ) (t : ℝ≥0) (ω : Ω) : Fin d → ℝ :=
  (t : ℝ) • B t⁻¹ ω

theorem sourceVectorTimeInversion_zero {Ω : Type*} {d : ℕ}
    (B : ℝ≥0 → Ω → Fin d → ℝ) (ω : Ω) : sourceVectorTimeInversion B 0 ω=0 := by
  simp [sourceVectorTimeInversion]

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ}

theorem sourceVectorTimeInversion_measurable
    (hm : ∀ t, Measurable (B t)) (t : ℝ≥0) : Measurable (sourceVectorTimeInversion B t) := by
  unfold sourceVectorTimeInversion
  exact (measurable_const : Measurable (fun _ : Ω => (t : ℝ))).smul (hm t⁻¹)

theorem IsEnglishSourceBrownian.timeInversion_isGaussianProcess
    (hB : IsEnglishSourceBrownian d P B) (h0 : ∀ᵐ ω ∂P, B 0 ω=0) :
    IsGaussianProcess (sourceVectorTimeInversion B) P := by
  exact ((hB.zeroStart_isGaussianProcess h0).comp_right (fun t : ℝ≥0 => t⁻¹)).comp_left
    (fun t : ℝ≥0 => (t : ℝ) • ContinuousLinearMap.id ℝ (Fin d → ℝ))

theorem IsEnglishSourceBrownian.timeInversion_jointGaussian
    (hB : IsEnglishSourceBrownian d P B) (h0 : ∀ᵐ ω ∂P, B 0 ω=0) :
    IsGaussianProcess (fun p : Fin d × ℝ≥0 => fun ω => sourceVectorTimeInversion B p.2 ω p.1) P := by
  have h := ((hB.zeroStart_jointCoordinatesGaussian h0).comp_right
    (fun p : Fin d × ℝ≥0 => (p.1,p.2⁻¹))).comp_left
      (fun p : Fin d × ℝ≥0 => (p.2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
  exact h

theorem IsEnglishSourceBrownian.timeInversion_mean_zero
    (hB : IsEnglishSourceBrownian d P B) (h0 : ∀ᵐ ω ∂P, B 0 ω=0) (t : ℝ≥0) (i : Fin d) :
    (∫ ω,sourceVectorTimeInversion B t ω i ∂P) = 0 :=
  timeInverted_mean_zero (hB.zeroStart_coordinate_isBrownianReal h0 i).toIsPreBrownianReal t

theorem IsEnglishSourceBrownian.timeInversion_coordinate_covariance
    (hB : IsEnglishSourceBrownian d P B) (h0 : ∀ᵐ ω ∂P, B 0 ω=0)
    (i j : Fin d) (s t : ℝ≥0) :
    covariance (fun ω => sourceVectorTimeInversion B s ω i)
      (fun ω => sourceVectorTimeInversion B t ω j) P = if i=j then min (s : ℝ) t else 0 := by
  classical
  by_cases hij : i=j
  · subst j
    rw [ite_eq_left rfl]
    exact timeInverted_covariance (hB.zeroStart_coordinate_isBrownianReal h0 i).toIsPreBrownianReal s t
  rw [ite_eq_right hij]
  change covariance (fun ω => (s : ℝ)*B s⁻¹ ω i) (fun ω => (t : ℝ)*B t⁻¹ ω j) P = 0
  rw [covariance_const_mul_left,covariance_const_mul_right,
    hB.zeroStart_coordinate_covariance h0 i j,ite_eq_right hij,mul_zero,mul_zero]

/-- No ratio/path-limit contract is assumed: this is the accepted Brownian
strong law applied to each actual scalar coordinate. -/
theorem IsEnglishSourceBrownian.zeroStart_coordinate_ratio_strongLaw
    (hB : IsEnglishSourceBrownian d P B) (h0 : ∀ᵐ ω ∂P, B 0 ω=0) :
    ∀ᵐ ω ∂P, ∀ i : Fin d, Tendsto (fun t : ℝ≥0 => B t ω i/(t : ℝ)) atTop (𝓝 0) :=
  ae_all_iff.mpr (fun i => ae_brownian_ratio_tendsto_zero_of_rational_block_bounds
    (hB.zeroStart_coordinate_isBrownianReal h0 i))

theorem IsEnglishSourceBrownian.timeInversion_continuous_ae
    (hB : IsEnglishSourceBrownian d P B) (h0 : ∀ᵐ ω ∂P, B 0 ω=0) :
    ∀ᵐ ω ∂P, Continuous (fun t => sourceVectorTimeInversion B t ω) := by
  have hc (i : Fin d) : ∀ᵐ ω ∂P, Continuous (fun t => sourceVectorTimeInversion B t ω i) :=
    timeInvertedPath_continuous_ae (fun t ω => B t ω i)
      (hB.zeroStart_coordinate_isBrownianReal h0 i).cont
      (ae_brownian_ratio_tendsto_zero_of_rational_block_bounds (hB.zeroStart_coordinate_isBrownianReal h0 i))
  filter_upwards [ae_all_iff.mpr hc] with ω hω
  exact continuous_pi hω

end ProSto.Brownian
