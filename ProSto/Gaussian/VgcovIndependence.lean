import ProSto.Gaussian.DiagonalCharacteristicIndependence
import ProSto.Gaussian.IndependenceImpliesUncorrelated

/-!
# Independence clauses of `vgcov`

This module formalizes the real, finite-family assertion in `vgcov` (ii),
following the source proof: the general implication from mutual to pairwise
independence and the elementary covariance implication are combined with the
characteristic-function factorization proved in
`DiagonalCharacteristicIndependence`. Banach-valued block formulations are
not asserted here; see the scope note at the end.
-/

open MeasureTheory ProbabilityTheory ContinuousLinearMap
open scoped ProbabilityTheory

namespace ProSto.Gaussian

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A scalar zero covariance is exactly the cross-covariance condition on all
continuous linear tests of the two real coordinates. This is the diagonal
covariance hypothesis used by the source's characteristic-function proof. -/
theorem scalar_covariance_zero_iff_dual_cross_covariance_zero
    {i j : ι} {X : ι → Ω → ℝ} :
    covariance (X i) (X j) P = 0 ↔
      ∀ (L₁ L₂ : StrongDual ℝ ℝ),
        covariance (fun ω ↦ L₁ (X i ω)) (fun ω ↦ L₂ (X j ω)) P = 0 := by
  constructor
  · intro h L₁ L₂
    have h₁ : (fun ω ↦ L₁ (X i ω)) = fun ω ↦ (L₁ 1) * X i ω := by
      funext ω
      have hs := L₁.map_smul (X i ω) (1 : ℝ)
      simpa [smul_eq_mul, mul_comm] using hs
    have h₂ : (fun ω ↦ L₂ (X j ω)) = fun ω ↦ (L₂ 1) * X j ω := by
      funext ω
      have hs := L₂.map_smul (X j ω) (1 : ℝ)
      simpa [smul_eq_mul, mul_comm] using hs
    rw [h₁, h₂, covariance_const_mul_left, covariance_const_mul_right, h]
    simp
  · intro h
    let L : StrongDual ℝ ℝ := LinearMap.toContinuousLinearMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
    have h' := h L L
    simpa [L] using h'

variable [Fintype ι] [DecidableEq ι]
variable {X : ι → Ω → ℝ}

/-- For a jointly Gaussian finite family of real variables, mutual independence,
pairwise independence, and diagonal scalar covariance are equivalent. The
reverse implication is proved by factoring the characteristic function, as in
`ch-gaussiennes.tex`, rather than by a packaged Gaussian-independence result.

Source: `vgcov` (ii), especially lines 206–215. -/
theorem vgcov_real_coordinates
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P) :
    (iIndepFun X P ↔ ∀ i j, i ≠ j → IndepFun (X i) (X j) P) ∧
    ((∀ i j, i ≠ j → IndepFun (X i) (X j) P) ↔
      ∀ i j, i ≠ j → covariance (X i) (X j) P = 0) ∧
    (iIndepFun X P ↔ ∀ i j, i ≠ j → covariance (X i) (X j) P = 0) := by
  have hprob := hX.isProbabilityMeasure
  have hIndepCov : iIndepFun X P ↔
      ∀ i j, i ≠ j → covariance (X i) (X j) P = 0 := by
    constructor
    · intro hI i j hij
      exact covariance_eq_zero_of_independent (hI.indepFun hij)
        (hX.eval i).memLp_two (hX.eval j).memLp_two
    · intro hCov
      apply jointGaussian_iIndep_of_diagonalCovariance hX
      intro i j hij L₁ L₂
      exact (scalar_covariance_zero_iff_dual_cross_covariance_zero (X := X)).1
        (hCov i j hij) L₁ L₂
  have hPairCov :
      (∀ i j, i ≠ j → IndepFun (X i) (X j) P) ↔
        ∀ i j, i ≠ j → covariance (X i) (X j) P = 0 := by
    constructor
    · intro hPair i j hij
      exact covariance_eq_zero_of_independent (hPair i j hij)
        (hX.eval i).memLp_two (hX.eval j).memLp_two
    · intro hCov i j hij
      exact (hIndepCov.mpr hCov).indepFun hij
  refine ⟨?_, hPairCov, hIndepCov⟩
  constructor
  · intro hI i j hij
    exact hI.indepFun hij
  · intro hPair
    exact hIndepCov.mpr (hPairCov.mp hPair)

/-! The scalar finite-family theorem above is the coordinate version of (ii).
Here is the corresponding finite family of Banach blocks. It is also the
two-block statement of (iii) when the index type is `Fin 2`; each `X i` is
then one whole block, and the covariance condition quantifies over every
continuous linear test on each block. The proof is the same source
characteristic-function factorization, with the converse supplied by the
general independent-implies-uncorrelated calculation. -/
theorem vgcov_finite_blocks
    {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    [∀ i, SecondCountableTopology (E i)] [∀ i, CompleteSpace (E i)]
    {X : Π i, Ω → E i}
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P) :
    iIndepFun X P ↔
      ∀ i j, i ≠ j → ∀ (L₁ : StrongDual ℝ (E i)) (L₂ : StrongDual ℝ (E j)),
        covariance (fun ω ↦ L₁ (X i ω)) (fun ω ↦ L₂ (X j ω)) P = 0 := by
  have hprob := hX.isProbabilityMeasure
  constructor
  · intro hI i j hij L₁ L₂
    have hind : IndepFun (X i) (X j) P := hI.indepFun hij
    have hscalar : IndepFun (fun ω ↦ L₁ (X i ω)) (fun ω ↦ L₂ (X j ω)) P :=
      hind.comp (by fun_prop) (by fun_prop)
    exact covariance_eq_zero_of_independent hscalar
      ((hX.eval i).map L₁).memLp_two ((hX.eval j).map L₂).memLp_two
  · intro hCov
    exact jointGaussian_iIndep_of_diagonalCovariance hX hCov

/-- The two-block specialization of `vgcov` (iii), indexed by `Fin 2`.
`iIndepFun` is mutual independence of the two block-valued coordinates. For
the source's centered jointly Gaussian pair, use its joint law as `hX`; the
proof does not need centeredness, so this stronger formulation applies to any
jointly Gaussian pair. -/
theorem vgcov_two_blocks
    {E : Fin 2 → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    [∀ i, SecondCountableTopology (E i)] [∀ i, CompleteSpace (E i)]
    {X : Π i : Fin 2, Ω → E i}
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P) :
    iIndepFun X P ↔
      ∀ (L₁ : StrongDual ℝ (E 0)) (L₂ : StrongDual ℝ (E 1)),
        covariance (fun ω ↦ L₁ (X 0 ω)) (fun ω ↦ L₂ (X 1 ω)) P = 0 := by
  rw [vgcov_finite_blocks hX]
  constructor
  · intro h L₁ L₂
    exact h 0 1 (by decide) L₁ L₂
  · intro h i j hij L₁ L₂
    fin_cases i <;> fin_cases j <;> simp_all
    · have hs := h L₂ L₁
      simpa [covariance_comm] using hs

/- Exact remaining representational limit: `vgcov_two_blocks` states mutual
independence of the two Banach block-valued coordinates as `iIndepFun` on
`Fin 2`. It does not yet package that family as the conventional single
`IndepFun X Y` over a product codomain, nor realize arbitrary disjoint subsets
of a single coordinate family as these two blocks via explicit product
reindexing. The equivalence above is proved for the two-member family itself;
the source's centered case is covered by it. -/

end ProSto.Gaussian
