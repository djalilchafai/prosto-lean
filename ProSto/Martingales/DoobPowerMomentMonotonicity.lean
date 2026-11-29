import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Martingale.Basic

/-!
# Monotonicity of positive submartingale moments

Source: `ch-martingales.tex`, proof of `doobmaxineq` (ii), lines 1554–1558.
For `p > 1`, the source combines the submartingale inequality with conditional
Jensen to obtain `E[X_k^p] ≤ E[X_n^p]` when `k ≤ n` and the terminal moment is
finite. We apply Mathlib's conditional Jensen inequality for `‖·‖^p` directly
to this one pair of indices. The general transformation result in
`ConvexTransformSubmartingale` requires integrability of every transformed
coordinate, a stronger premise than the source's terminal-moment assumption.
-/

open MeasureTheory

namespace ProSto.Martingales

/-- A nonnegative submartingale's `p`th moment is nondecreasing in time, for
`p > 1`, provided the later moment is integrable. The proof follows the
source's order step and conditional Jensen step. -/
theorem positive_submartingale_rpow_moment_mono
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hX : Submartingale X ℱ μ)
    (hXnonneg : ∀ j, 0 ≤ᵐ[μ] X j)
    (p : ℝ) (hp : 1 < p)
    (k n : ℕ) (hkn : k ≤ n)
    (hMomentN : Integrable (fun ω => X n ω ^ p) μ) :
    Integrable (fun ω => X k ω ^ p) μ ∧
      ∫ ω, X k ω ^ p ∂μ ≤ ∫ ω, X n ω ^ p ∂μ := by
  have hp1 : 1 ≤ p := le_of_lt hp
  have hp0 : 0 ≤ p := by linarith
  have hXkPowMeas : AEStronglyMeasurable (fun ω => X k ω ^ p) μ := by
    have hXkMeas : Measurable (X k) := (hX.1 k).mono (ℱ.le k) |>.measurable
    exact ((Real.continuous_rpow_const hp0).measurable.comp hXkMeas).aestronglyMeasurable
  have hMomentAbs : Integrable (fun ω => ‖X n ω‖ ^ p) μ := by
    apply hMomentN.congr
    filter_upwards [hXnonneg n] with ω hω
    simp [Real.norm_eq_abs, abs_of_nonneg hω]
  have hJensen := Integrable.norm_condExp_rpow_le
    (μ := μ) (m := ℱ k) (f := X n) hp1 hMomentAbs
  have hSub := hX.2.1 k n hkn
  have hPowerBound : (fun ω => X k ω ^ p) ≤ᵐ[μ]
      (fun ω => μ[(fun ω => ‖X n ω‖ ^ p) | ℱ k] ω) := by
    filter_upwards [hSub, hXnonneg k, hJensen] with ω hOrder hNonneg hJensenω
    have hConditionalNonneg : 0 ≤ μ[X n | ℱ k] ω := le_trans hNonneg hOrder
    simp only [Real.norm_eq_abs, abs_of_nonneg hConditionalNonneg] at hJensenω
    exact (Real.rpow_le_rpow hNonneg hOrder hp0).trans hJensenω
  have hPowerNonneg : 0 ≤ᵐ[μ] fun ω => X k ω ^ p := by
    filter_upwards [hXnonneg k] with ω hω
    exact Real.rpow_nonneg hω p
  have hConditionalMomentIntegrable :
      Integrable (fun ω => μ[(fun ω => ‖X n ω‖ ^ p) | ℱ k] ω) μ := integrable_condExp
  have hMomentKIntegrable : Integrable (fun ω => X k ω ^ p) μ :=
    hConditionalMomentIntegrable.mono_nonneg hXkPowMeas hPowerNonneg hPowerBound
  have hFirstIntegral := integral_mono_ae
    hMomentKIntegrable hConditionalMomentIntegrable hPowerBound
  have hConditionalIntegral :
      (∫ ω, μ[(fun ω => ‖X n ω‖ ^ p) | ℱ k] ω ∂μ) =
        ∫ ω, ‖X n ω‖ ^ p ∂μ := integral_condExp (ℱ.le k)
  have hAbsIntegral :
      (∫ ω, ‖X n ω‖ ^ p ∂μ) = ∫ ω, X n ω ^ p ∂μ := by
    apply integral_congr_ae
    filter_upwards [hXnonneg n] with ω hω
    simp [Real.norm_eq_abs, abs_of_nonneg hω]
  have hFirstMoment :
      (∫ ω, X k ω ^ p ∂μ) ≤ ∫ ω, X n ω ^ p ∂μ := by
    calc
      (∫ ω, X k ω ^ p ∂μ) ≤
          ∫ ω, μ[(fun ω => ‖X n ω‖ ^ p) | ℱ k] ω ∂μ := hFirstIntegral
      _ = ∫ ω, ‖X n ω‖ ^ p ∂μ := hConditionalIntegral
      _ = ∫ ω, X n ω ^ p ∂μ := hAbsIntegral
  exact ⟨hMomentKIntegrable, hFirstMoment⟩

end ProSto.Martingales
