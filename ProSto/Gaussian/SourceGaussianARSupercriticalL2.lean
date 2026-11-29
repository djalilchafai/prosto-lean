import ProSto.Gaussian.SourceGaussianARMarginalLaw
import ProSto.Gaussian.CochranChiSquareMean
import ProSto.Gaussian.HeatSourceGaussianQuadratic

/-! Exact L² interpretation of claim195 for the canonical Gaussian AR
process: if `d ≥ 1` and `|θ| > 1`, then `E‖Yₙ‖² → +∞`. The proof uses the
actual finite-time process law, not a detached variance premise. -/

open MeasureTheory ProbabilityTheory Filter
noncomputable section
namespace ProSto.Gaussian

def sourceGaussianARNormSqMoment (d : ℕ) (θ : ℝ)
    (y₀ : SourceGaussianARState d) (n : ℕ) : ℝ :=
  ∫ ω, ‖sourceGaussianARProcess d θ y₀ n ω‖ ^ 2 ∂sourceGaussianARLaw d

private theorem sourceGaussianAR_standard_norm_sq_integral (d : ℕ) :
    (∫ z : SourceGaussianARState d, ‖z‖ ^ 2 ∂stdGaussian _) = (d : ℝ) := by
  have h := integral_id_chiSquareLaw d
  rw [chiSquareLaw] at h
  rw [integral_map (by fun_prop) (by fun_prop)] at h
  exact h

private theorem sourceGaussianARAffineLaw_normSq_integral {d : ℕ}
    (m : SourceGaussianARState d) (v : ℝ) (hv : 0 ≤ v) :
    (∫ x : SourceGaussianARState d, ‖x‖ ^ 2 ∂sourceGaussianARAffineLaw m v) =
      ‖m‖ ^ 2 + v * (d : ℝ) := by
  let E := SourceGaussianARState d
  let c := Real.sqrt v
  let G : E → E := fun z => m + c • z
  let μ := stdGaussian E
  letI : IsGaussian μ := isGaussian_stdGaussian
  have hstd : HasGaussianLaw (id : E → E) μ := IsGaussian.hasGaussianLaw_id
  have hGmeas : Measurable G := by fun_prop
  have hnorm : Integrable (fun z : E => ‖z‖ ^ 2) μ :=
    sourceHeatGaussian_norm_sq_integrable d
  have hcross : Integrable (fun z : E => inner ℝ m z) μ :=
    (hstd.memLp_two.const_inner m).integrable (by norm_num)
  have hcrossScaled : Integrable (fun z : E => 2 * c * inner ℝ m z) μ := by
    simpa [mul_assoc] using hcross.const_mul (2 * c)
  have hnormScaled : Integrable (fun z : E => c ^ 2 * ‖z‖ ^ 2) μ :=
    hnorm.const_mul (c ^ 2)
  have hExpand (z : E) : ‖G z‖ ^ 2 =
      ‖m‖ ^ 2 + 2 * c * inner ℝ m z + c ^ 2 * ‖z‖ ^ 2 := by
    change ‖m + c • z‖ ^ 2 = _
    rw [norm_add_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, inner_smul_right]
    rw [mul_pow, sq_abs]
    ring
  have hGint : Integrable (fun z : E => ‖G z‖ ^ 2) μ := by
    have hrhs : Integrable
        (fun z : E => ‖m‖ ^ 2 + 2 * c * inner ℝ m z + c ^ 2 * ‖z‖ ^ 2) μ :=
      (integrable_const _ |>.add hcrossScaled).add hnormScaled
    convert hrhs using 1
    funext z
    exact hExpand z
  calc
    (∫ x : E, ‖x‖ ^ 2 ∂sourceGaussianARAffineLaw m v) =
        ∫ z : E, ‖G z‖ ^ 2 ∂μ := by
          rw [sourceGaussianARAffineLaw]
          exact integral_map hGmeas.aemeasurable (by fun_prop)
    _ = ‖m‖ ^ 2 + 2 * c * (∫ z : E, inner ℝ m z ∂μ) +
        c ^ 2 * (∫ z : E, ‖z‖ ^ 2 ∂μ) := by
          calc
            (∫ z : E, ‖G z‖ ^ 2 ∂μ) =
                ∫ z : E, (‖m‖ ^ 2 + 2 * c * inner ℝ m z) +
                  c ^ 2 * ‖z‖ ^ 2 ∂μ := by
                    apply integral_congr_ae
                    exact Filter.Eventually.of_forall fun z => by
                      exact hExpand z
            _ = (∫ z : E, ‖m‖ ^ 2 + 2 * c * inner ℝ m z ∂μ) +
                ∫ z : E, c ^ 2 * ‖z‖ ^ 2 ∂μ :=
                  integral_add (integrable_const _ |>.add hcrossScaled) hnormScaled
            _ = _ := by
                  rw [integral_add (integrable_const _) hcrossScaled,
                    integral_const_mul, integral_const_mul]
                  simp [MeasureTheory.integral_const]
    _ = ‖m‖ ^ 2 + v * (d : ℝ) := by
          have hmean : ∫ z : E, z ∂μ = 0 := integral_id_stdGaussian
          have hcross : ∫ z : E, inner ℝ m z ∂μ = 0 := by
            change (∫ z : E, inner ℝ m (id z) ∂μ) = 0
            rw [integral_inner hstd.integrable m]
            change inner ℝ m (∫ z : E, z ∂μ) = 0
            rw [hmean]
            simp
          rw [hcross, sourceGaussianAR_standard_norm_sq_integral]
          simp [c, Real.sq_sqrt hv]

theorem sourceGaussianAR_normSqMoment_eq (d : ℕ) (θ : ℝ)
    (y₀ : SourceGaussianARState d) (n : ℕ) :
    sourceGaussianARNormSqMoment d θ y₀ n =
      ‖(θ ^ n) • y₀‖ ^ 2 + sourceGaussianARVarianceSum θ n * (d : ℝ) := by
  rw [sourceGaussianARNormSqMoment]
  have hLaw := sourceGaussianAR_process_marginal_law d θ y₀ n
  calc
    (∫ ω, ‖sourceGaussianARProcess d θ y₀ n ω‖ ^ 2 ∂sourceGaussianARLaw d) =
        ∫ x, ‖x‖ ^ 2 ∂(sourceGaussianARLaw d).map
          (sourceGaussianARProcess d θ y₀ n) := by
      symm
      exact integral_map
        (sourceGaussianARProcess_measurable d θ y₀ n).aemeasurable
        (by fun_prop)
    _ = ‖(θ ^ n) • y₀‖ ^ 2 + sourceGaussianARVarianceSum θ n * (d : ℝ) := by
      rw [hLaw]
      exact sourceGaussianARAffineLaw_normSq_integral
        ((θ ^ n) • y₀) (sourceGaussianARVarianceSum θ n)
        (sourceGaussianARVarianceSum_nonneg θ n)

theorem sourceGaussianAR_normSqMoment_supercritical_tendsto
    (d : ℕ) (hd : 1 ≤ d) (θ : ℝ) (y₀ : SourceGaussianARState d)
    (hθ : 1 < |θ|) :
    Tendsto (sourceGaussianARNormSqMoment d θ y₀) atTop atTop := by
  have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hvar := sourceGaussianARVarianceSum_supercritical_tendsto θ hθ
  rw [Filter.tendsto_atTop]
  intro b
  have hev : ∀ᶠ n in atTop, b < sourceGaussianARVarianceSum θ n :=
    hvar.eventually (eventually_gt_atTop b)
  filter_upwards [hev] with n hn
  have hmoment := sourceGaussianAR_normSqMoment_eq d θ y₀ n
  have hvarNonneg := sourceGaussianARVarianceSum_nonneg θ n
  rw [hmoment]
  have hnorm : 0 ≤ ‖(θ ^ n) • y₀‖ ^ 2 := sq_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hd' hvarNonneg
  nlinarith

end ProSto.Gaussian
