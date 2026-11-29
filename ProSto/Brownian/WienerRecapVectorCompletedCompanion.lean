import ProSto.Brownian.WienerRecapVectorLpCompletion
import ProSto.Brownian.WienerRecapIsotropicReadingBoundary

/-! Labelled finite-dimensional completed companion to the archived recap
ch-brownien.tex 2127–2142. The Brownian integrator is scalar, and the vector
integral has covariance Gram matrix, whose trace is the printed scalar energy.
The existing scalar Wiener theorem remains unchanged. No isotropic covariance
interpretation, vector-valued normal notation convention, or source error is
silently imposed. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace BigOperators Topology
noncomputable section
namespace ProSto.Brownian
variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) {d : ℕ}

lemma wienerRecapVectorLp_raw {g : ℝ → EuclideanSpace ℝ (Fin d)}
    (hg : MemLp g 2 sourceWienerTimeMeasure) :
    wienerRecapVectorLp P B hB (hg.toLp g) =ᵐ[P] wienerRecapVectorIntegral P B hB hg := by
  have he := wienerRecapVectorIntegral_congr P B hB (Lp.memLp (hg.toLp g)) hg hg.coeFn_toLp
  exact (MemLp.coeFn_toLp (wienerRecapVectorIntegral_memLp P B hB (Lp.memLp (hg.toLp g)))).trans
    (Eventually.of_forall (fun ω => congrFun he ω))

/-- Every actual vector-L2 input yields an integral on the SAME original Ω,
with centered joint Gaussian law, full covariance Gram matrix, Euclidean energy
isometry and covariance trace. Singular, correlated and dimension-zero inputs
are included without a positive-definiteness or nonzero-dimension premise. -/
theorem wienerRecap_vector_completed_companion {g : ℝ → EuclideanSpace ℝ (Fin d)}
    (hg : MemLp g 2 sourceWienerTimeMeasure) :
    let I := wienerRecapVectorIntegral P B hB hg
    HasGaussianLaw I P ∧ MemLp I 2 P ∧
    (∀ i : Fin d, (∫ ω, I ω i ∂P)=0) ∧
    (∀ i j : Fin d, covariance (fun ω => I ω i) (fun ω => I ω j) P =
      ∫ t, g t i*g t j ∂sourceWienerTimeMeasure) ∧
    (∫ ω, ‖I ω‖^2 ∂P)=(∫ t, ‖g t‖^2 ∂sourceWienerTimeMeasure) ∧
    (∑ i : Fin d, covariance (fun ω => I ω i) (fun ω => I ω i) P)=
      (∫ t, ‖g t‖^2 ∂sourceWienerTimeMeasure) ∧
    wienerRecapVectorLp P B hB (hg.toLp g) =ᵐ[P] I ∧
    Isometry (wienerRecapVectorLp P B hB (d := d)) := by
  exact ⟨wienerRecapVectorIntegral_gaussian P B hB hg,
    wienerRecapVectorIntegral_memLp P B hB hg,
    wienerRecapVectorIntegral_centered P B hB hg,
    wienerRecapVectorIntegral_covariance P B hB hg,
    wienerRecapVectorIntegral_energy P B hB hg,
    wienerRecapVectorIntegral_trace P B hB hg,
    wienerRecapVectorLp_raw P B hB hg,
    wienerRecapVectorLp_isometry P B hB⟩

end ProSto.Brownian
