import ProSto.Gaussian.VgcovSourceIndependence
import Mathlib.Tactic.TFAE

/-! The three component-independence conditions in `ch-gaussiennes.tex`,
lines 168–174, with the diagonal matrix of the actual coordinate variances. -/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace ProSto.Gaussian

/-- For a Gaussian random vector, mutual independence, pairwise independence,
and equality of the covariance with the diagonal matrix of its marginal
variances on the original probability space are equivalent. -/
theorem gaussian_coordinate_independence_diagonal_variances
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] {P : Measure Ω}
    (X : Ω → EuclideanSpace ℝ ι) (m : EuclideanSpace ℝ ι)
    (K : Matrix ι ι ℝ) (hK : K.PosSemidef) (hX : HasLaw X (multivariateGaussian m K) P) :
    let C := fun i ω => X ω i
    [iIndepFun C P, ∀ i j, i ≠ j → IndepFun (C i) (C j) P,
      K = Matrix.diagonal (fun i => Var[C i; P])].TFAE := by
  dsimp only
  have h := vgcov_source_coordinate_equivalences X m K hK hX
  tfae_have 1 → 2 := h.1.mp
  tfae_have 2 → 3 := by
    intro hp
    ext i j
    by_cases hij : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq,
        ← canonicalGaussian_coordinate_covariance X m K hK hX i i]
      exact covariance_self ((canonicalGaussian_coordinate_gaussian X hX.hasGaussianLaw).eval i).aemeasurable
    · rw [Matrix.diagonal_apply_ne _ hij]
      exact h.2.1.mp hp i j hij
  tfae_have 3 → 1 := by
    intro hd
    apply h.2.2.mpr
    intro i j hij
    rw [hd, Matrix.diagonal_apply_ne _ hij]
  tfae_finish

end ProSto.Gaussian
