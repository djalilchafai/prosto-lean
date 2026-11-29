import ProSto.Gaussian.CochranSampleVariance

/-!
# Independence of the scalar sample mean and variance

Source: `ch-gaussiennes.tex:344–358`. The source obtains this independence by
projecting onto the orthogonal mean and residual spaces, then applying
measurable scalar functions to the independent projection vectors.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

/-- The empirical mean and unbiased empirical variance are independent. This
is obtained by measurable images of the independent mean-line and residual
projections, exactly as in the source proof. -/
theorem cochran_sampleMean_sampleVariance_independent
    {n : ℕ} (hn : 2 ≤ n) (m σ : ℝ) (hσ : 0 < σ) :
    IndepFun (cochranEmpiricalMean n) (cochranSampleVariance hn)
      (multivariateGaussian
        (m • cochranOnesVector n)
        (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := multivariateGaussian
    (m • cochranOnesVector n)
    (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))
  let P₁ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (cochranMeanSubspace n).starProjection
  let P₂ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((cochranMeanSubspace n)ᗮ).starProjection
  let e := EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ e
  rcases cochran_sample_projection_corollary hn m σ hσ with
    ⟨hindep, hmeanProj, hresProj, _⟩
  have hprojIndep : IndepFun P₁ P₂ μ := by
    have hbase :
        (fun x : EuclideanSpace ℝ (Fin n) =>
          (cochranSampleSubspaces n false).starProjection x) ⟂ᵢ[μ]
        (fun x => (cochranSampleSubspaces n true).starProjection x) :=
      hindep.indepFun (show false ≠ true by decide)
    apply hbase.congr
    · exact Filter.Eventually.of_forall fun x => by
        change (cochranSampleSubspaces n false).starProjection x = P₁ x
        simp [P₁, cochranSampleSubspaces]
    · exact Filter.Eventually.of_forall fun x => by
        change (cochranSampleSubspaces n true).starProjection x = P₂ x
        simp [P₂, cochranSampleSubspaces]
  have hscalar :
      IndepFun (fun x : EuclideanSpace ℝ (Fin n) => L (P₁ x))
        (fun x => ‖P₂ x‖ ^ 2 / (n - 1 : ℝ)) μ :=
    hprojIndep.comp (φ := L)
      (ψ := fun y : EuclideanSpace ℝ (Fin n) => ‖y‖ ^ 2 / (n - 1 : ℝ))
      (by fun_prop) (by fun_prop)
  have hmeanEq : (fun x : EuclideanSpace ℝ (Fin n) => L (P₁ x)) =
      cochranEmpiricalMean n := by
    funext x
    change L ((cochranSampleSubspaces n false).starProjection x) = _
    rw [hmeanProj x]
    simp [L, e, innerSL_apply_apply, cochranOnesVector_apply, PiLp.inner_apply]
  have hvarianceEq :
      (fun x : EuclideanSpace ℝ (Fin n) => ‖P₂ x‖ ^ 2 / (n - 1 : ℝ)) =
        cochranSampleVariance hn := by
    funext x
    change ‖(cochranSampleSubspaces n true).starProjection x‖ ^ 2 / _ = _
    rw [hresProj x]
    rfl
  have hscalar' := hscalar.congr
    (Filter.Eventually.of_forall fun x => congrFun hmeanEq x)
    (Filter.Eventually.of_forall fun x => congrFun hvarianceEq x)
  simpa [μ] using hscalar'

end ProSto.Gaussian
