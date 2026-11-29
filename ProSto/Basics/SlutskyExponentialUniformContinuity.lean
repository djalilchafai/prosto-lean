import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Uniform modulus for the characteristic exponential

Source: `ch-rappels.tex:601–604`. The course invokes Heine's theorem for
`u ↦ exp(iu)`. We use Mathlib's uniform continuity of the complex exponential
on the half-plane `Re z ≤ 0` (which contains the imaginary axis), then compose
with the frequency-scaled affine map `u ↦ (s u) I`.
-/

open Topology

namespace ProSto.Basics

/-- At every fixed real frequency, `u ↦ exp(i s u)` has the uniform modulus
needed in the source's near-event estimate. -/
theorem characteristic_exponential_uniform_modulus (s ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ u v : ℝ, |u - v| < η →
      ‖Complex.exp ((s * u : ℝ) * Complex.I) -
        Complex.exp ((s * v : ℝ) * Complex.I)‖ ≤ ε := by
  have huc : UniformContinuousOn Complex.exp {z : ℂ | z.re ≤ 0} :=
    UniformContinuousOn.cexp 0
  obtain ⟨δ, hδ, hmod⟩ :=
    (Metric.uniformContinuousOn_iff.mp huc) ε hε
  let η := δ / (|s| + 1)
  have hη : 0 < η := by
    dsimp [η]
    positivity
  refine ⟨η, hη, ?_⟩
  intro u v huv
  have hU : ((s * u : ℝ) * Complex.I).re ≤ 0 := by simp
  have hV : ((s * v : ℝ) * Complex.I).re ≤ 0 := by simp
  have hArg : dist ((s * u : ℝ) * Complex.I) ((s * v : ℝ) * Complex.I) < δ := by
    rw [dist_eq_norm]
    have hdiff : ((s * u : ℝ) * Complex.I) - ((s * v : ℝ) * Complex.I) =
        ((s * (u - v) : ℝ) * Complex.I) := by push_cast; ring
    rw [hdiff, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, abs_mul]
    dsimp [η] at huv
    have hden : 0 < |s| + 1 := by positivity
    have hscale : |s| * (δ / (|s| + 1)) < δ := by
      have hfac : |s| / (|s| + 1) < 1 :=
        (div_lt_one hden).2 (by linarith [abs_nonneg s])
      calc
        |s| * (δ / (|s| + 1)) = δ * (|s| / (|s| + 1)) := by ring
        _ < δ * 1 := mul_lt_mul_of_pos_left hfac hδ
        _ = δ := by ring
    by_cases hs : |s| = 0
    · simp [hs]
      exact hδ
    · have hspos : 0 < |s| := lt_of_le_of_ne (abs_nonneg s) (Ne.symm hs)
      exact (mul_lt_mul_of_pos_left huv hspos).trans hscale
  have hdist := hmod _ hU _ hV hArg
  exact le_of_lt (by simpa [Complex.dist_eq] using hdist)

end ProSto.Basics
