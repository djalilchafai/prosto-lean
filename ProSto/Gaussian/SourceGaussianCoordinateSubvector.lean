import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! Gaussian coordinate subvectors in `ch-gaussiennes.tex`, lines 112–115. -/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

/-- Selecting coordinates of a Gaussian random vector restricts its mean and
selects the corresponding principal submatrix of its covariance. -/
theorem gaussian_coordinate_subvector_hasLaw
    {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι] {P : Measure Ω}
    {I J : Finset ι} (hJI : J ⊆ I) {X : Ω → EuclideanSpace ℝ I}
    {m : EuclideanSpace ℝ I} {K : Matrix I I ℝ} (hK : K.PosSemidef)
    (hX : HasLaw X (multivariateGaussian m K) P) :
    HasLaw (fun ω ↦ (X ω).restrict₂ hJI)
      (multivariateGaussian (m.restrict₂ hJI)
        (K.submatrix (fun i : J ↦ ⟨i.val, hJI i.prop⟩)
          (fun i : J ↦ ⟨i.val, hJI i.prop⟩))) P :=
  (measurePreserving_restrict₂_multivariateGaussian hK hJI).fun_comp_hasLaw hX

end ProSto.Gaussian
