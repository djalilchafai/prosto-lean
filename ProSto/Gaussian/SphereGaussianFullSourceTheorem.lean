import ProSto.Gaussian.SphereGaussianLawConvergence
import ProSto.Gaussian.SphereGaussianSurfaceSupport

/-! ch-gaussiennes.tex:268–292, including the polar-coordinate footnote:
uniform surface law, exact normalized-Gaussian representation, Gaussian LLN
coupling, and weak convergence of every fixed marginal block on arbitrary
original spaces. This does not formalize the subsequent isoperimetry/thin-shell
research remarks in lines293–303. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace ProSto.Gaussian

theorem sphereGaussian_full_source
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n))
    (hX : ∀ n, HasLaw (X n) (sphereGaussianSurfaceLaw n) P) :
    (∀ n, (stdGaussian (EuclideanSpace ℝ (Fin n))).map
      (sphereGaussianScaledDirection n) = sphereGaussianSurfaceLaw n) ∧
    (∀ n, ∀ᵐ ω ∂P, ‖X n ω‖ = Real.sqrt n) ∧
    (∀ k, TendstoInDistribution (fun n ω => sphereGaussianProjection k n (X n ω))
      atTop id (fun _ => P) (multivariateGaussian 0 (1 : Matrix (Fin k) (Fin k) ℝ))) := by
  refine ⟨sphereGaussian_scaled_direction_law, ?_, fun k =>
    sphereGaussian_original_projection_limit P X hX k⟩
  intro n
  exact ae_of_ae_map (hX n).aemeasurable
    ((hX n).map_eq ▸ sphereGaussian_surface_norm_ae n)

/-- The source's displayed convergence in probability uses an actual common
iid Gaussian coupling; it is not asserted for arbitrary across-dimension
couplings of uniform sphere vectors. -/
theorem sphereGaussian_source_iid_coupling
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (Z i)) (hi : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) (k : ℕ) :
    HasLaw (sphereGaussianBlock Z k)
      (multivariateGaussian 0 (1 : Matrix (Fin k) (Fin k) ℝ)) P ∧
    (∀ n, HasLaw (fun ω => sphereGaussianScaledDirection n (sphereGaussianBlock Z n ω))
      (sphereGaussianSurfaceLaw n) P) ∧
    TendstoInMeasure P (fun n ω => sphereGaussianProjection k n
      (sphereGaussianScaledDirection n (sphereGaussianBlock Z n ω))) atTop
      (sphereGaussianBlock Z k) := by
  refine ⟨sphereGaussian_block_hasLaw P Z hi hZ k,
    sphereGaussian_normalized_prefix_hasLaw P Z hi hZ, ?_⟩
  apply TendstoInMeasure.congr' _ (Filter.Eventually.of_forall fun _ => rfl)
    (sphereGaussian_block_inMeasure_limit P Z hm hi hZ k)
  filter_upwards [eventually_ge_atTop k] with n hn
  exact Filter.Eventually.of_forall (sphereGaussian_normalized_block_eq_projection Z k n hn)

end ProSto.Gaussian
