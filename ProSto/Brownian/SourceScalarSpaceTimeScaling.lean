import ProSto.Brownian.BmFourierLaplaceStrictGridBridge
import ProSto.Brownian.ScalingComplete

/-! Brownian space-time scaling from the scalar increment definition in the
French chapter, lines 318–329. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ProSto.Brownian

/-- Scaling a scalar Brownian process given by the source's strict-grid
increment assumptions yields Brownian motion on the original probability
space. The scaled process has continuous paths almost surely, is Gaussian,
and has covariance kernel equal to the minimum. -/
theorem source_scalar_space_time_scaling
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hm : ∀ t, Measurable (B t))
    (h0 : ∀ᵐ ω ∂P, B 0 ω = 0) (hc : ∀ᵐ ω ∂P, Continuous (fun t => B t ω))
    (hi : ∀ n : ℕ, ∀ u : Fin (n+1) → ℝ≥0, u 0 = 0 → StrictMono u →
      iIndepFun (fun i : Fin n => fun ω => B (u i.succ) ω - B (u i.castSucc) ω) P)
    (hl : ∀ s t : ℝ≥0, s ≤ t →
      HasLaw (fun ω => B t ω - B s ω) (gaussianReal 0 (t-s)) P)
    (c : ℝ≥0) (hpos : 0 < c) :
    let Y := fun t ω => (Real.sqrt c)⁻¹ * B (c * t) ω
    IsBrownianReal Y P ∧ (∀ t, Measurable (Y t)) ∧
      (∀ᵐ ω ∂P, Y 0 ω = 0) ∧ (∀ᵐ ω ∂P, Continuous (fun t => Y t ω)) ∧
      IsGaussianProcess Y P ∧ ∀ s t, covariance (Y s) (Y t) P = min (s : ℝ) (t : ℝ) := by
  have hLaw (t : ℝ≥0) : HasLaw (B t) (gaussianReal 0 t) P := by
    have h := hl 0 t zero_le
    rw [tsub_zero] at h
    apply h.congr
    filter_upwards [h0] with ω hω
    simp [hω]
  have hB : IsBrownianReal B P :=
    ⟨(source_strict_zero_grids_hasIndepIncrements P B hm hc hi).isPreBrownianReal_of_hasLaw hLaw, hc⟩
  have hs := space_time_scaled_brownian hB c hpos.ne'
  exact ⟨hs, fun t => measurable_const.mul (hm _), hs.eval_zero_ae_eq_zero, hs.cont,
    hs.isGaussianProcess, hs.covariance_eval⟩

/-- The time dilation associated with a positive spatial dilation by a is
a². In these units the rescaled process has the same Brownian law. -/
theorem brownian_square_time_rescaling
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (a : ℝ≥0) (ha : 0 < a) :
    IsBrownianReal (fun t ω => (a : ℝ)⁻¹ * B (a ^ 2 * t) ω) P := by
  have h := space_time_scaled_brownian hB (a ^ 2) (pow_ne_zero _ ha.ne')
  have hroot : Real.sqrt ((a ^ 2 : ℝ≥0) : ℝ) = (a : ℝ) := by
    rw [NNReal.coe_pow, Real.sqrt_sq (show (0 : ℝ) ≤ a from a.property)]
  simpa only [hroot] using h

end ProSto.Brownian
