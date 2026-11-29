import ProSto.Gaussian.CochranSampleCorollary

/-!
# Scalar Gaussian law of the empirical mean

Source: `ch-gaussiennes.tex:354–358`. The mean is read from the projection
onto `ℝ 1ₙ`; its scalar Gaussian parameters follow from the mean and covariance
of that projected vector.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

/-- The empirical mean of an isotropic Gaussian sample has the normal law
`N(m, σ²/n)`. The proof extracts one coordinate of the mean-line projection;
the source's projection decomposition supplies its Gaussian law and
covariance. -/
theorem cochran_empiricalMean_law
    {n : ℕ} (hn : 2 ≤ n) (m σ : ℝ) (hσ : 0 < σ) :
    (multivariateGaussian
      (m • cochranOnesVector n)
      (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))).map
        (cochranEmpiricalMean n) =
      gaussianReal m ((σ ^ 2 / n : ℝ).toNNReal) := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := multivariateGaussian
    (m • cochranOnesVector n)
    (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))
  let K := cochranMeanSubspace n
  let P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    K.starProjection
  let i : Fin n := ⟨0, by omega⟩
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ e
  have hn0 : 0 < n := by omega
  have hdata := cochran_from_orthogonal_subspace_decomposition
    n (cochranSampleSubspaces n)
    (cochran_sampleSubspaces_orthogonalFamily n)
    cochran_sampleSubspaces_iSup_eq_top
    (m • cochranOnesVector n) σ hσ
  rcases hdata with ⟨_, hgauss, hmean, hcov, _⟩
  have hPmean : HasGaussianLaw (fun x : EuclideanSpace ℝ (Fin n) => P x) μ := by
    simpa [μ, P, K, cochranSampleSubspaces] using hgauss false
  have hscalar : HasGaussianLaw (fun x : EuclideanSpace ℝ (Fin n) => L (P x)) μ :=
    hPmean.map L
  have hmem : MemLp id 2 (μ.map P) := by
    exact hPmean.isGaussian_map.memLp_two_id
  have hadj : L.adjoint (1 : ℝ) = e := by
    apply ext_inner_left ℝ
    intro z
    calc
      inner ℝ z (L.adjoint 1) = inner ℝ (L.adjoint 1) z := by rw [real_inner_comm]
      _ = inner ℝ 1 (L z) := by rw [ContinuousLinearMap.adjoint_inner_left]
      _ = inner ℝ e z := by simp [L, e, innerSL_apply_apply]
      _ = inner ℝ z e := by rw [real_inner_comm]
  have hPform (x : EuclideanSpace ℝ (Fin n)) :
      P x = cochranEmpiricalMean n x • cochranOnesVector n := by
    simpa [P, K] using cochran_meanSubspace_starProjection_eq_empiricalMean hn0 x
  have hLform (x : EuclideanSpace ℝ (Fin n)) : L (P x) = cochranEmpiricalMean n x := by
    rw [hPform]
    simp [L, e, innerSL_apply_apply, cochranOnesVector_apply, PiLp.inner_apply]
  have hmeanP : ∫ y, y ∂μ.map P = P (m • cochranOnesVector n) := by
    simpa [μ, P, K, cochranSampleSubspaces] using hmean false
  have hcovP (u v : EuclideanSpace ℝ (Fin n)) :
      covarianceBilin (μ.map P) u v = σ ^ 2 * inner ℝ u (P v) := by
    simpa [μ, P, K, cochranSampleSubspaces] using hcov false u v
  have hscalarMean : μ[fun x : EuclideanSpace ℝ (Fin n) => L (P x)] = m := by
    calc
      μ[fun x : EuclideanSpace ℝ (Fin n) => L (P x)] =
          ∫ y, L y ∂μ.map P := by
            rw [← integral_map hPmean.aemeasurable (by fun_prop)]
      _ = L (∫ y, y ∂μ.map P) := by
            exact L.integral_comp_comm
              (hPmean.isGaussian_map.memLp_two_id.integrable (by simp))
      _ = L (P (m • cochranOnesVector n)) := by rw [hmeanP]
      _ = m := by
            rw [hPform]
            simp [L, e, innerSL_apply_apply, cochranOnesVector_apply,
              cochranEmpiricalMean_smul_ones hn0, PiLp.inner_apply]
  have hscalarVariance :
      Var[fun x : EuclideanSpace ℝ (Fin n) => L (P x); μ] = σ ^ 2 / n := by
    have heproject : P e = (n : ℝ)⁻¹ • cochranOnesVector n := by
      rw [hPform]
      have hemean : cochranEmpiricalMean n e = (n : ℝ)⁻¹ := by
        simp [cochranEmpiricalMean, e]
      rw [hemean]
    have hinner : inner ℝ e ((n : ℝ)⁻¹ • cochranOnesVector n) = (n : ℝ)⁻¹ := by
      simp [e, cochranOnesVector_apply, PiLp.inner_apply]
    calc
      Var[fun x : EuclideanSpace ℝ (Fin n) => L (P x); μ] =
          Var[L; μ.map P] := by
            symm
            exact variance_map (X := L) (by fun_prop) hPmean.aemeasurable
      _ = Var[id; (μ.map P).map L] := by
            symm
            exact variance_map (X := id) (by fun_prop) (by fun_prop)
      _ = covarianceBilin ((μ.map P).map L) 1 1 := by
            rw [covarianceBilin_real_self (μ := (μ.map P).map L) (1 : ℝ)]
            norm_num
      _ = covarianceBilin (μ.map P) (L.adjoint 1) (L.adjoint 1) :=
            covarianceBilin_map hmem L 1 1
      _ = σ ^ 2 * inner ℝ e (P e) := by rw [hadj, hcovP e e]
      _ = σ ^ 2 / n := by
            rw [heproject, hinner]
            field_simp
  have hlaw := hscalar.map_eq_gaussianReal
  rw [hscalarMean, hscalarVariance] at hlaw
  have hmap : μ.map (fun x : EuclideanSpace ℝ (Fin n) => L (P x)) =
      μ.map (cochranEmpiricalMean n) := by
    apply Measure.map_congr
    exact Filter.Eventually.of_forall hLform
  rw [hmap] at hlaw
  simpa [μ] using hlaw

end ProSto.Gaussian
