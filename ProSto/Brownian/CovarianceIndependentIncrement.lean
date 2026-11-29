import Mathlib.Probability.BrownianMotion.Basic

/-!
# Covariance computation from an independent Brownian increment

Source: `ch-brownien.tex`, proof of Theorem `bmcov`, lines 290–296. The course
decomposes `X_t = X_s + (X_t - X_s)`, uses independence and centering to make
the cross term vanish, and uses `E(X_s^2) = s`. This module formalizes exactly
that calculation as a lemma about two random variables; it does not formalize
the full Brownian characterization.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Brownian

/-- If `U` is centered with second moment `s`, and `V` is an independent
centered increment, then the source's decomposition gives
`E[U (U + V)] = s`. The product-integrability assumptions are stated
explicitly so the displayed integral decomposition is valid. -/
theorem covariance_from_independent_centered_increment
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (U V : Ω → ℝ) (s : ℝ)
    (h_indep : U ⟂ᵢ[P] V)
    (hU : Integrable U P) (hV : Integrable V P)
    (hUV : Integrable (fun ω => U ω * V ω) P)
    (hUsq : Integrable (fun ω => U ω * U ω) P)
    (hV_centered : ∫ ω, V ω ∂P = 0)
    (hUsq_value : ∫ ω, U ω * U ω ∂P = s) :
    ∫ ω, U ω * (U ω + V ω) ∂P = s := by
  have h_cross : ∫ ω, U ω * V ω ∂P = 0 := by
    have h_factor := h_indep.integral_mul_eq_mul_integral
      hU.aestronglyMeasurable hV.aestronglyMeasurable
    simpa [hV_centered] using h_factor
  calc
    ∫ ω, U ω * (U ω + V ω) ∂P
        = (∫ ω, U ω * V ω ∂P) + (∫ ω, U ω * U ω ∂P) := by
          rw [show (fun ω => U ω * (U ω + V ω)) =
            (fun ω => U ω * V ω + U ω * U ω) by
              funext ω
              ring]
          exact integral_add hUV hUsq
    _ = s := by rw [h_cross, hUsq_value]; simp

end ProSto.Brownian
