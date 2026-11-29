import ProSto.Brownian.HittingLawRemarksMedian
import ProSto.Brownian.HittingLawRemarksMode

/-! Archived median-versus-mode claim, and the archived plot's distinct
parameter curves. These are derived from the actual Gaussian square law. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false
namespace ProSto.Brownian

theorem levyGaussianInverseLaw_one_cdf_mode_bound :
    cdf (levyGaussianInverseLaw 1) (1/3:ℝ) ≤ 1/3 := by
  have hi : Integrable (fun x : ℝ => x^2) (gaussianReal 0 1) := (memLp_id_gaussianReal 2).integrable_sq
  have hs : (∫ x : ℝ, x^2 ∂gaussianReal 0 1)=1 := by
    have hv := variance_eq_integral (μ := gaussianReal 0 1) (X := id) measurable_id.aemeasurable
    rw [variance_id_gaussianReal] at hv
    simpa [integral_id_gaussianReal] using hv.symm
  have hb := mul_meas_ge_le_integral_of_nonneg (ae_of_all (gaussianReal 0 1) (fun x : ℝ => sq_nonneg x)) hi 3
  rw [hs] at hb
  have he : (levyInverseSquare 1) ⁻¹' Iic (1/3:ℝ) =ᵐ[gaussianReal 0 1] {x : ℝ | 3 ≤ x^2} := by
    filter_upwards [levyGaussian_nonzero_ae] with x hx
    apply propext
    change (1:ℝ)^2/x^2 ≤ 1/3 ↔ 3 ≤ x^2
    rw [div_le_iff₀ (sq_pos_of_ne_zero hx)]
    constructor <;> intro h <;> nlinarith
  rw [cdf_eq_real,levyGaussianInverseLaw,
    map_measureReal_apply (by unfold levyInverseSquare;fun_prop) measurableSet_Iic,measureReal_congr he]
  linarith

theorem levyGaussianInverseLaw_one_median_gt_mode (m : ℝ)
    (hm : hittingLawIsMedian (levyGaussianInverseLaw 1) m) : (1/3:ℝ) < m := by
  let : NullSingletonClass (levyGaussianInverseLaw 1) := levyGaussianInverseLaw_no_atoms 1 (by norm_num)
  have hc := (hittingLawIsMedian_iff_cdf _ m).mp hm
  by_contra h
  have hle := monotone_cdf (levyGaussianInverseLaw 1) (le_of_not_gt h)
  rw [hc] at hle
  linarith [levyGaussianInverseLaw_one_cdf_mode_bound]

/-- The commented a=3 curve cannot correctly be labelled a=5. -/
theorem hitting_density_archived_three_five_plot_labels_differ :
    brownianLevyDensityReal 3 ≠ brownianLevyDensityReal 5 := by
  intro he
  have h3 := brownianLevyDensityReal_unique_mode 3 (by norm_num) (5^2/3) (by norm_num)
  have h5 := brownianLevyDensityReal_unique_mode 5 (by norm_num) (3^2/3) (by norm_num)
  rw [he] at h3
  linarith

end ProSto.Brownian
