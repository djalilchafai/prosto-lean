import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw

/-!
# Scaling a standard real Gaussian

Source: `ch-brownien.tex`, proof of `bmvar`, item (i), lines 524–527. The
course states that if `Z` has law `N(0,1)`, then `√t Z` has law `N(0,t)`.
This file specializes Mathlib's `gaussianReal_const_mul`; it does not
reconstruct the Gaussian scaling law by a separate argument.
-/

namespace ProSto.Brownian

open MeasureTheory ProbabilityTheory

/-- If `Z` has the standard real Gaussian law and `t ≥ 0`, then `√t Z` has
Gaussian law with mean zero and variance `t`, as stated in `bmvar` (i). -/
theorem sqrt_mul_standard_gaussian_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → ℝ)
    (hZ : HasLaw Z (gaussianReal 0 1) P)
    (t : ℝ) (ht : 0 ≤ t) :
    HasLaw (fun ω => Real.sqrt t * Z ω)
      (gaussianReal 0 t.toNNReal) P := by
  have hscaled := gaussianReal_const_mul hZ (Real.sqrt t)
  simpa [Real.sq_sqrt ht, ← Real.toNNReal_of_nonneg ht] using hscaled

end ProSto.Brownian
