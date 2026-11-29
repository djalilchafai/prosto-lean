import ProSto.Gaussian.SourceConditionalGaussianSchurLaw

/-! French line 737. A covariance-kernel direction has zero centered
projection almost surely and annihilates the cross-covariance block. -/

open MeasureTheory ProbabilityTheory Matrix

namespace ProSto.Gaussian

/-- The singular-kernel argument only needs square integrability of both
blocks. All means and covariance entries refer to the original space. -/
theorem source_gaussian_covariance_kernel_annihilation
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {p q : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin p)) (Y : Ω → EuclideanSpace ℝ (Fin q))
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (u : Fin p → ℝ)
    (hu : (sourceGaussianCovarianceBlock P X X).mulVec u = 0) :
    let K := sourceGaussianCovarianceBlock P X X
    let C := sourceGaussianCovarianceBlock P X Y
    let U := fun ω => u ⬝ᵥ (X ω).ofLp
    variance U P = u ⬝ᵥ K.mulVec u ∧ variance U P = 0 ∧
      (∀ᵐ ω ∂P, u ⬝ᵥ (X ω - ∫ z, X z ∂P).ofLp = 0) ∧ C.transpose.mulVec u = 0 := by
  let U := fun ω => u ⬝ᵥ (X ω).ofLp
  have hx (i : Fin p) : MemLp (fun ω => X ω i) 2 P :=
    hX.continuousLinearMap_comp (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ)
  have hy (j : Fin q) : MemLp (fun ω => Y ω j) 2 P :=
    hY.continuousLinearMap_comp (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin q) →L[ℝ] ℝ)
  let Z := fun (i : Fin p) ω => u i * X ω i
  have hz (i : Fin p) : MemLp (Z i) 2 P := (hx i).const_mul _
  have hU : MemLp U 2 P := by
    change MemLp (fun ω => ∑ i, Z i ω) 2 P
    exact memLp_finsetSum Finset.univ (fun i _ => hz i)
  have hrow (i : Fin p) : covariance (fun ω => X ω i) U P = 0 := by
    change covariance (fun ω => X ω i) (fun ω => ∑ k, Z k ω) P = 0
    rw [covariance_fun_sum_right hz (hx i)]
    simpa only [Z, covariance_const_mul_right, mul_comm, sourceGaussianCovarianceBlock,
      Matrix.mulVec, dotProduct, Pi.zero_apply] using congrFun hu i
  have hvar : variance U P = 0 := by
    rw [← covariance_self hU.aestronglyMeasurable.aemeasurable]
    change covariance (fun ω => ∑ k, Z k ω) U P = 0
    rw [covariance_fun_sum_left hz hU]
    simp only [Z, covariance_const_mul_left, hrow, mul_zero, Finset.sum_const_zero]
  have he := ae_eq_integral_of_variance_eq_zero hU hvar
  have hmean : (∫ ω, U ω ∂P) = u ⬝ᵥ (∫ ω, X ω ∂P).ofLp := by
    change (∫ ω, ∑ i, Z i ω ∂P) = ∑ i, u i * (∫ ω, X ω ∂P) i
    rw [integral_finsetSum _ (fun i _ => (hz i).integrable (by norm_num))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (∫ ω, X ω ∂P) i = ∫ ω, X ω i ∂P from
      ((EuclideanSpace.proj i).integral_comp_comm (hX.integrable (by norm_num))).symm]
    exact integral_const_mul _ _
  refine ⟨by rw [hu, dotProduct_zero]; exact hvar, hvar, ?_, ?_⟩
  · filter_upwards [he] with ω hω
    change u ⬝ᵥ ((X ω).ofLp - (∫ z, X z ∂P).ofLp) = 0
    rw [dotProduct_sub, sub_eq_zero]
    exact hω.trans hmean
  · funext j
    have hc : covariance U (fun ω => Y ω j) P = 0 := by
      unfold covariance
      apply integral_eq_zero_of_ae
      filter_upwards [he] with ω hω
      simp only [hω, sub_self, zero_mul, Pi.zero_apply]
    change covariance (fun ω => ∑ i, Z i ω) (fun ω => Y ω j) P = 0 at hc
    rw [covariance_fun_sum_left hz (hy j)] at hc
    simpa only [Z, covariance_const_mul_left, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      sourceGaussianCovarianceBlock, Pi.zero_apply, mul_comm] using hc

end ProSto.Gaussian
