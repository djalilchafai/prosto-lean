import ProSto.Brownian.WienerIntegralPropertiesFullSourceTheorem
import ProSto.Gaussian.SourceVectorCovarianceMatrixMoments
import ProSto.Gaussian.GaussianVectorDefinition

/-! The actual multivariate normal law of the Wiener integral vector,
with singular Gram matrices included, and independence on arbitrary subsets. -/
open MeasureTheory ProbabilityTheory Set ProSto.Gaussian
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace ProSto.Brownian

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P)

theorem source_wiener_joint_gram_law {n : ℕ} (f : Fin n → SourceWienerHilbert) :
    let X := fun ω => WithLp.toLp 2 (fun i => sourceWienerVariable P B hB (f i) ω)
    let G : Matrix (Fin n) (Fin n) ℝ := fun i j => inner ℝ (f i) (f j)
    G.PosSemidef ∧ HasLaw X (multivariateGaussian 0 G) P ∧
    (∀ i, (∫ ω, X ω i ∂P) = 0) ∧
    (∀ i j, (∫ ω, X ω i * X ω j ∂P) = G i j) ∧
    (∀ i j, covariance (fun ω => X ω i) (fun ω => X ω j) P = G i j) := by
  let X := fun ω => WithLp.toLp 2 (fun i => sourceWienerVariable P B hB (f i) ω)
  let G : Matrix (Fin n) (Fin n) ℝ := fun i j => inner ℝ (f i) (f j)
  let := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hg : HasGaussianLaw X P := (sourceWienerVariable_finite_gaussian P B hB f).toLp_pi 2
  have hm : Measurable X := (MeasurableEquiv.toLp 2 _).measurable.comp
    (Measurable.of_eval fun i => (Lp.stronglyMeasurable _).measurable)
  let := hg.isGaussian_map
  have hparams := gaussianScalarTests_characteristic (gaussianScalarTests_of_isGaussian (P.map X))
  obtain ⟨hmean,hcov⟩ := gaussianRandomVector_actualParameters P X hm hparams
  have hm0 : (∫ ω, X ω ∂P) = 0 := by
    ext i
    rw [source_vector_mean_coordinate P X hg.integrable]
    exact sourceWienerVariable_integral P B hB (f i)
  have hG : gaussianCovarianceMatrix (P.map X) = G := by
    ext i j
    exact (hcov i j).symm.trans (sourceWienerVariable_covariance P B hB (f i) (f j))
  rw [← hmean, hm0, hG] at hparams
  exact ⟨hparams.1, ⟨hg.aemeasurable, gaussianCharacteristic_canonicalLaw hparams⟩,
    fun i => sourceWienerVariable_integral P B hB (f i),
    fun i j => sourceWienerIntegral_product_integral P B hB (f i) (f j),
    fun i j => sourceWienerVariable_covariance P B hB (f i) (f j)⟩

theorem source_wiener_linear_projection_law {n : ℕ} (f : Fin n → SourceWienerHilbert)
    (a : Fin n → ℝ) :
    let X := sourceWienerVariable P B hB
    (fun ω => ∑ i, a i * X (f i) ω) =ᵐ[P] X (∑ i, a i • f i) ∧
    HasLaw (fun ω => ∑ i, a i * X (f i) ω)
      (gaussianReal 0 (‖∑ i, a i • f i‖₊^2)) P := by
  let I := sourceWienerIntegral P B hB
  have he : (fun ω => ∑ i, a i * (I (f i)) ω) =ᵐ[P] (I (∑ i, a i • f i) : Ω → ℝ) := by
    rw [map_sum]
    simp only [map_smul]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => a i • I (f i)),
      ae_all_iff.mpr (fun i => Lp.coeFn_smul (a i) (I (f i)))] with ω hsum hterm
    rw [hsum]
    exact Finset.sum_congr rfl fun i _ => (hterm i).symm
  exact ⟨he, (sourceWienerVariable_law P B hB _).congr he⟩

theorem source_wiener_orthogonality_criteria (F : Set SourceWienerHilbert)
    (f g : SourceWienerHilbert) :
    (iIndepFun (fun x : F => sourceWienerVariable P B hB x.val) P ↔
      ∀ x y : F, x ≠ y → inner ℝ x.val y.val = 0) ∧
    (IndepFun (sourceWienerVariable P B hB f) (sourceWienerVariable P B hB g) P ↔
      (∫ t in Ici (0 : ℝ), f t * g t) = 0) := by
  refine ⟨sourceWienerVariable_iIndepFun_iff P B hB (fun x : F => x.val), ?_⟩
  rw [sourceWienerVariable_indepFun_iff, sourceWienerHilbert_inner_integral]

theorem source_wiener_original_time_covariance (t : ℝ≥0) (f : SourceWienerHilbert) :
    let g := sourceWienerClosedInterval 0 t
    let X := sourceWienerVariable P B hB
    (∫ ω, B t ω * X f ω ∂P) = (∫ ω, X g ω * X f ω ∂P) ∧
    (∫ ω, X g ω * X f ω ∂P) = (∫ s in Ici (0 : ℝ), g s * f s) ∧
    (∫ s in Ici (0 : ℝ), g s * f s) = ∫ s in Ioc (0 : ℝ) t, f s := by
  have hinner := sourceWienerIntegral_product_integral P B hB (sourceWienerTimeVector t) f
  have htime := sourceWienerHilbert_time_inner t f
  have he : sourceWienerClosedInterval 0 t = sourceWienerTimeVector t := sourceWienerClosedInterval_eq _ _
  dsimp only
  rw [he]
  exact ⟨(sourceWienerVariable_Brownian_product P B hB t f).trans (hinner.trans htime).symm,
    hinner.trans (sourceWienerHilbert_inner_integral _ _), (sourceWienerHilbert_inner_integral _ _).symm.trans htime⟩

end ProSto.Brownian
