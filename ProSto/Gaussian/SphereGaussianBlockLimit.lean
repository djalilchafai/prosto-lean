import ProSto.Gaussian.SphereGaussianStrongLaw
import ProSto.Gaussian.GaussianSimulationSourceLaw
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! Fixed coordinate blocks in the source's single infinite iid coupling.
The normalized block tends almost surely (hence in probability) to its actual
Gaussian block. No denominator limit or Gaussian block law is assumed. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators
noncomputable section
namespace ProSto.Gaussian

def sphereGaussianBlock (Z : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun i => Z i ω)

def sphereGaussianNormalizedBlock (Z : ℕ → Ω → ℝ) (k n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin k) :=
  (Real.sqrt (sphereGaussianSquareAverage Z n ω))⁻¹ • sphereGaussianBlock Z k ω

theorem sphereGaussianBlock_measurable
    {Ω : Type*} [MeasurableSpace Ω] (Z : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (Z i))
    (k : ℕ) : Measurable (sphereGaussianBlock Z k) := by
  unfold sphereGaussianBlock
  fun_prop

theorem sphereGaussianNormalizedBlock_measurable
    {Ω : Type*} [MeasurableSpace Ω] (Z : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (Z i))
    (k n : ℕ) : Measurable (sphereGaussianNormalizedBlock Z k n) := by
  unfold sphereGaussianNormalizedBlock sphereGaussianSquareAverage
  exact ((Measurable.sqrt ((Finset.measurable_sum _ (fun i _ => (hm i).pow_const 2)).div_const n)).inv).smul
    (sphereGaussianBlock_measurable Z hm k)

theorem sphereGaussian_block_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (hi : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) (k : ℕ) :
    HasLaw (sphereGaussianBlock Z k)
      (multivariateGaussian 0 (1 : Matrix (Fin k) (Fin k) ℝ)) P :=
  gaussianSimulation_scalar_input_vector_law P (fun i : Fin k => Z i)
    (hi.precomp Fin.val_injective) (fun i => hZ i)

theorem sphereGaussian_block_ae_limit
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (Z i)) (hi : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) (k : ℕ) :
    ∀ᵐ ω ∂P, Tendsto (fun n => sphereGaussianNormalizedBlock Z k n ω)
      atTop (𝓝 (sphereGaussianBlock Z k ω)) := by
  filter_upwards [sphereGaussian_radial_normalizer_strongLaw P Z hm hi hZ] with ω hω
  have h := (hω.inv₀ (by norm_num : (1 : ℝ) ≠ 0)).smul
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => sphereGaussianBlock Z k ω) atTop
      (𝓝 (sphereGaussianBlock Z k ω)))
  simpa only [inv_one, one_smul, sphereGaussianNormalizedBlock] using h

theorem sphereGaussian_block_inMeasure_limit
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (Z i)) (hi : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) (k : ℕ) :
    TendstoInMeasure P (sphereGaussianNormalizedBlock Z k) atTop (sphereGaussianBlock Z k) :=
  tendstoInMeasure_of_tendsto_ae
    (fun n => (sphereGaussianNormalizedBlock_measurable Z hm k n).aestronglyMeasurable)
    (sphereGaussian_block_ae_limit P Z hm hi hZ k)

end ProSto.Gaussian
