import ProSto.Gaussian.DarmoisSkitovichDifferenceOrderLowering
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! Local finite-difference vanishing implies the corresponding derivative
vanishes for genuinely smooth functions. This is an analytic stage, not a
smoothness assumption on the source distribution. -/
open Filter
open scoped Topology ContDiff
noncomputable section
namespace ProSto.Gaussian

theorem darmoisSkitovich_smooth_derivative_vanishing (n : ℕ) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f)
    (hz : ∀ᶠ z : ℝ × (Fin n → ℝ) in 𝓝 (0,0),
      darmoisSkitovichIteratedDifference (List.ofFn z.2) f z.1 = 0) :
    ∀ᶠ x in 𝓝 (0 : ℝ), iteratedDeriv n f x = 0 := by
  induction n generalizing f with
  | zero =>
      have hp : Tendsto (fun x : ℝ => (x,(0 : Fin 0 → ℝ)))
          (𝓝 0) (𝓝 (0,0)) := by
        have hc : Continuous (fun x : ℝ => (x,(0 : Fin 0 → ℝ))) := by fun_prop
        exact hc.tendsto 0
      simpa only [List.ofFn_zero, darmoisSkitovichIteratedDifference_nil,
        iteratedDeriv_zero] using hp.eventually hz
  | succ n ih =>
      have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
      have hderiv : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
      have hlower := darmoisSkitovichDifference_order_lowering f (deriv f)
        (fun x => (hdiff x).hasDerivAt) n hz
      simpa only [iteratedDeriv_succ'] using ih (deriv f) hderiv hlower

end ProSto.Gaussian
