import ProSto.Brownian.TimeInversionPathContinuity
import ProSto.Brownian.MBSLLNDyadicRationalPathwiseLimit

/-!
# Time inversion preserves Brownian motion

Source: `ch-brownien.tex`, proof of Corollary `bmt`, lines 949–954. The
Gaussian, centering and covariance calculations are established in
`TimeInversionGaussianCovariance.lean`. The source then proves path continuity
at zero by applying `MBSLLN` to `B_u/u` with `u=1/t`; this file supplies that
exact strong-law conclusion and closes the conditional continuity assembly.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ProSto.Brownian

/-- The source's time-inverted process is Brownian: the pre-Brownian
finite-dimensional properties and the path-continuity argument at zero are
assembled in the order used in Corollary `bmt`. -/
theorem timeInverted_isBrownianReal
    {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsBrownianReal B P) :
    IsBrownianReal (timeInvertedPath B) P := by
  exact timeInverted_isBrownianReal_of_ae_ratio_tendsto hB
    (ae_brownian_ratio_tendsto_zero_of_rational_block_bounds hB)

end ProSto.Brownian
