import ProSto.Gaussian.SourceGaussianARModel
import ProSto.Gaussian.HeatSourceScaling
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Supporting limit calculations for the Gaussian AR source paragraph
(`ch-conditionnement.tex:1333–1351`). These prove the analytic parameter
limits for the geometric variance and for affine Gaussian laws. They do not
by themselves identify the law of the AR process at each time; that process
law is a separate required bridge before claiming source atom 196 closed. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction
noncomputable section
namespace ProSto.Gaussian

/-- Variance accumulated from `n` standard Gaussian innovations under the
AR(1) coefficient `θ`. -/
def sourceGaussianARVarianceSum (θ : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, θ ^ (2 * k)

/-- In the subcritical regime, the accumulated innovation variance tends to
the geometric-series variance of the stationary Gaussian limit. -/
theorem sourceGaussianARVarianceSum_subcritical_tendsto (θ : ℝ)
    (hθ : |θ| < 1) :
    Tendsto (sourceGaussianARVarianceSum θ) atTop
      (𝓝 (1 / (1 - θ ^ 2))) := by
  have hq : ‖θ ^ 2‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg θ)]
    exact (sq_lt_one_iff_abs_lt_one θ).mpr hθ
  have hsum := (hasSum_geometric_of_norm_lt_one hq).tendsto_sum_nat
  change Tendsto (fun n => ∑ k ∈ Finset.range n, θ ^ (2 * k)) atTop
    (𝓝 (1 / (1 - θ ^ 2)))
  simpa only [← pow_mul, one_div] using hsum

/-- In the supercritical regime, the sum of innovation variances diverges.
This is the deterministic geometric-series component of the source's `L²`
explosion heuristic. -/
theorem sourceGaussianARVarianceSum_supercritical_tendsto (θ : ℝ)
    (hθ : 1 < |θ|) :
    Tendsto (sourceGaussianARVarianceSum θ) atTop atTop := by
  have hq : 1 < θ ^ 2 := by
    exact (one_lt_sq_iff_one_lt_abs θ).mpr hθ
  have hp : Tendsto (fun n : ℕ => (θ ^ 2) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hq
  rw [Filter.tendsto_atTop]
  intro b
  have hev : ∀ᶠ n in atTop, b < (θ ^ 2) ^ n :=
    hp.eventually (eventually_gt_atTop b)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  filter_upwards [eventually_ge_atTop (N + 1)] with m hm
  have hterm_nonneg (k : ℕ) : 0 ≤ θ ^ (2 * k) := by
    rw [show 2 * k = k * 2 by omega, pow_mul]
    exact sq_nonneg _
  have hterm_le : θ ^ (2 * N) ≤ sourceGaussianARVarianceSum θ m := by
    unfold sourceGaussianARVarianceSum
    apply Finset.single_le_sum (fun k hk => hterm_nonneg k)
    simp only [Finset.mem_range]
    omega
  have hpow : (θ ^ 2) ^ N = θ ^ (2 * N) := by rw [← pow_mul]
  have hlt : b < sourceGaussianARVarianceSum θ m := calc
    b < (θ ^ 2) ^ N := hN N le_rfl
    _ = θ ^ (2 * N) := hpow
    _ ≤ sourceGaussianARVarianceSum θ m := hterm_le
  exact hlt.le

/-- Affine standard-Gaussian laws depend continuously, in weak convergence,
on a convergent mean and nonnegative variance parameter. This is a reusable
dominated-convergence step for the subcritical AR law limit. -/
def sourceGaussianARAffineLaw {d : ℕ}
    (m : SourceGaussianARState d) (v : ℝ) : Measure (SourceGaussianARState d) :=
  (stdGaussian (SourceGaussianARState d)).map
    (fun z => m + Real.sqrt v • z)

instance sourceGaussianARAffineLaw_isProbability {d : ℕ}
    (m : SourceGaussianARState d) (v : ℝ) :
    IsProbabilityMeasure (sourceGaussianARAffineLaw m v) := by
  unfold sourceGaussianARAffineLaw
  infer_instance

theorem sourceGaussianARAffineLaw_tendsto {d : ℕ}
    (m : ℕ → SourceGaussianARState d) (mLimit : SourceGaussianARState d)
    (v : ℕ → ℝ) (vLimit : ℝ)
    (hm : Tendsto m atTop (𝓝 mLimit))
    (hv : Tendsto v atTop (𝓝 vLimit)) :
    Tendsto (fun n => (sourceGaussianARAffineLaw (m n) (v n)).toProbabilityMeasure)
      atTop
      (𝓝 (sourceGaussianARAffineLaw mLimit vLimit).toProbabilityMeasure) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hsqrt : Tendsto (fun n => Real.sqrt (v n)) atTop
      (𝓝 (Real.sqrt vLimit)) := by
    exact Real.continuous_sqrt.continuousAt.tendsto.comp hv
  have hpoint (z : SourceGaussianARState d) :
      Tendsto (fun n => f (m n + Real.sqrt (v n) • z)) atTop
        (𝓝 (f (mLimit + Real.sqrt vLimit • z))) := by
    apply f.continuous.continuousAt.tendsto.comp
    have hsmul : Tendsto (fun n => Real.sqrt (v n) • z) atTop
        (𝓝 (Real.sqrt vLimit • z)) := hsqrt.smul_const z
    exact hm.add hsmul
  have hDCT := tendsto_integral_of_dominated_convergence
    (μ := stdGaussian (SourceGaussianARState d))
    (F := fun n z => f (m n + Real.sqrt (v n) • z))
    (f := fun z => f (mLimit + Real.sqrt vLimit • z))
    (fun _ => ‖f‖)
    (fun n => (f.continuous.comp (by fun_prop : Continuous
      (fun z : SourceGaussianARState d => m n + Real.sqrt (v n) • z))).aestronglyMeasurable)
    (integrable_const ‖f‖)
    (fun n => Filter.Eventually.of_forall fun z => f.norm_coe_le_norm _)
    (Filter.Eventually.of_forall hpoint)
  have hmap (a : ℕ) :
      ∫ x, f x ∂sourceGaussianARAffineLaw (m a) (v a) =
        ∫ z, f (m a + Real.sqrt (v a) • z) ∂stdGaussian _ := by
    rw [sourceGaussianARAffineLaw]
    exact integral_map (by fun_prop : Measurable
      (fun z : SourceGaussianARState d => m a + Real.sqrt (v a) • z)).aemeasurable
      f.continuous.aestronglyMeasurable
  have htarget :
      ∫ x, f x ∂sourceGaussianARAffineLaw mLimit vLimit =
      ∫ z, f (mLimit + Real.sqrt vLimit • z) ∂stdGaussian _ := by
    rw [sourceGaussianARAffineLaw]
    exact integral_map (by fun_prop : Measurable
      (fun z : SourceGaussianARState d => mLimit + Real.sqrt vLimit • z)).aemeasurable
      f.continuous.aestronglyMeasurable
  have hDCT' : Tendsto (fun n => ∫ x, f x ∂sourceGaussianARAffineLaw (m n) (v n))
      atTop (𝓝 (∫ x, f x ∂sourceGaussianARAffineLaw mLimit vLimit)) := by
    rw [htarget]
    apply hDCT.congr'
    filter_upwards [] with n
    exact (hmap n).symm
  simpa only [Measure.coe_toProbabilityMeasure] using hDCT'

end ProSto.Gaussian
