import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Diagonal covariance and characteristic-function factorization

This is the probabilistic completion of the displayed calculation in
`ch-gaussiennes.tex`, proof of Theorem `vgcov`, (ii)⇒(a), lines 207–215.
For a jointly Gaussian finite family, a diagonal covariance is expressed by
vanishing cross-covariances of continuous linear coordinates. The proof below
uses the Gaussian characteristic-function formula, factors its exponent by
the vanishing cross terms, and concludes through the general characteristic-
function criterion for independence. It does not call Mathlib's Gaussian
independence theorem.

The theorem is stated for Banach-valued coordinates to match the available
general API. For the course's real coordinates, take each `E i = ℝ`; the
cross-covariance hypothesis then specializes to the off-diagonal entries of
the covariance matrix.
-/

open MeasureTheory WithLp Complex Finset ContinuousLinearMap
open scoped ENNReal NNReal RealInnerProductSpace
open ProbabilityTheory

namespace ProSto.Gaussian

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable [Fintype ι] [DecidableEq ι]
variable {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
variable [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
variable [∀ i, SecondCountableTopology (E i)]
variable {X : Π i, Ω → E i}

/-- The source's characteristic-function product identity for jointly Gaussian
coordinates with diagonal covariance. This is the identity used by the generic
characteristic-function criterion, before concluding independence. -/
theorem jointGaussian_charFunDual_factors
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P)
    (h : ∀ i j, i ≠ j → ∀ (L₁ : StrongDual ℝ (E i)) (L₂ : StrongDual ℝ (E j)),
      ProbabilityTheory.covariance (fun ω ↦ L₁ (X i ω)) (fun ω ↦ L₂ (X j ω)) P = 0) :
    ∀ L : StrongDual ℝ (Π i, E i),
      charFunDual (P.map (fun ω ↦ fun i ↦ X i ω)) L =
        ∏ i, charFunDual (P.map (X i)) (L.comp (.single ℝ E i)) := by
  classical
  have hprob := hX.isProbabilityMeasure
  intro L
  simp_rw [hX.charFunDual_map_eq_fun, fun i ↦ (hX.eval i).charFunDual_map_eq_fun,
    ← Complex.exp_sum, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have this ω : L (X · ω) = ∑ i, (L ∘L (single ℝ E i)) (X i ω) := by
    simp [← map_sum, LinearMap.sum_single_apply]
  simp_rw [this]
  congr
  · simp_rw [← Complex.ofReal_sum]
    rw [integral_finsetSum _ fun i _ ↦ ((hX.eval i).map_fun _).integrable.ofReal]
  · rw [variance_fun_sum fun i ↦ ((hX.eval i).map_fun _).memLp_two]
    simp only [← Finset.sum_div, ← Complex.ofReal_sum, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, div_left_inj', Complex.ofReal_inj]
    congr with i
    rw [Finset.sum_eq_single_of_mem i (by grind)
      (fun j _ hij ↦ h i j hij.symm _ _),
      covariance_self ((hX.eval i).map_fun _).aemeasurable]

/-- A jointly Gaussian family with diagonal covariance is independent. The
independence step is the general characteristic-function criterion, as in the
last equality and conclusion of `ch-gaussiennes.tex:213–215`. -/
theorem jointGaussian_iIndep_of_diagonalCovariance
    [∀ i, CompleteSpace (E i)]
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P)
    (h : ∀ i j, i ≠ j → ∀ (L₁ : StrongDual ℝ (E i)) (L₂ : StrongDual ℝ (E j)),
      ProbabilityTheory.covariance (fun ω ↦ L₁ (X i ω)) (fun ω ↦ L₂ (X j ω)) P = 0) :
    iIndepFun X P := by
  have hprob := hX.isProbabilityMeasure
  rw [iIndepFun_iff_charFunDual_pi fun i ↦ hX.aemeasurable.eval i]
  exact jointGaussian_charFunDual_factors hX h

end ProSto.Gaussian
