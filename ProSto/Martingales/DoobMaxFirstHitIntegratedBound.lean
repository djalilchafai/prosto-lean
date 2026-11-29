import ProSto.Martingales.DoobMaxFirstHitIndicator
import ProSto.Martingales.DoobMaxSubmartingaleConditional
import ProSto.Martingales.DoobMaxFirstHitConditionalPullout

/-!
# Integrated first-hit bound in Doob's maximal inequality

Source: `ch-martingales.tex`, proof of `doobmaxineq` (i), lines 1542–1548.
This module assembles the first-hit threshold bound, the submartingale
conditional inequality, and the conditional-expectation pull-out identity,
then integrates for one fixed `k ≤ n`. It stops at
`r P(T = k) ≤ E[X_n 1_{T=k}]`; it does not sum over `k` or prove the maximal
inequality.
-/

open MeasureTheory

namespace ProSto.Martingales

/-- Integrating the displayed first-hit chain in `doobmaxineq` gives the
probability bound for one fixed time `k`. The event is the explicit first-hit
event `doobFirstHitAt`; no stopping-time replacement is used. -/
theorem doob_first_hit_integrated_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hXadapted : Adapted ℱ X)
    (_hXnonneg : ∀ j, 0 ≤ᵐ[μ] X j)
    (hXsub : Submartingale X ℱ μ)
    (r : ℝ) (_hr : 0 < r) (k n : ℕ) (hkn : k ≤ n)
    (hXn : Integrable (X n) μ) :
    r * μ.real (doobFirstHitAt X r k) ≤
      ∫ ω, X n ω *
        Set.indicator (doobFirstHitAt X r k) (fun _ => (1 : ℝ)) ω ∂μ := by
  let A : Set Ω := doobFirstHitAt X r k
  let I : Ω → ℝ := Set.indicator A (fun _ => (1 : ℝ))
  have hAmeas : MeasurableSet A := by
    exact (ℱ.le k) A (doob_first_hit_event_measurable ℱ X hXadapted r k)
  have hThreshold : (fun ω => r * I ω) ≤ᵐ[μ]
      (fun ω => X k ω * I ω) := by
    filter_upwards with ω
    exact threshold_mul_first_hit_indicator_le X r k ω
  have hConditional :=
    submartingale_first_hit_conditional_product μ ℱ X hXsub r k n hkn
  have hChain : (fun ω => r * I ω) ≤ᵐ[μ]
      (fun ω => μ[X n | ℱ k] ω * I ω) := by
    filter_upwards [hThreshold, hConditional] with ω h₁ h₂
    exact le_trans h₁ h₂
  have hLeftInt : Integrable (fun ω => r * I ω) μ := by
    have hInd : Integrable (Set.indicator A (fun _ => r)) μ :=
      (integrable_const r).indicator hAmeas
    apply hInd.congr
    filter_upwards with ω
    by_cases hω : ω ∈ A <;> simp [I, hω]
  have hCondInt : Integrable (fun ω => μ[X n | ℱ k] ω * I ω) μ := by
    have hCE : Integrable (fun ω => μ[X n | ℱ k] ω) μ := integrable_condExp
    have hInd : Integrable (Set.indicator A (fun ω => μ[X n | ℱ k] ω)) μ :=
      hCE.indicator hAmeas
    apply hInd.congr
    filter_upwards with ω
    by_cases hω : ω ∈ A <;> simp [I, hω]
  have hPullout :=
    condExp_mul_first_hit_indicator μ ℱ X hXadapted r k n hXn
  have hLeftIntegral : (∫ ω, r * I ω ∂μ) = r * μ.real A := by
    calc
      (∫ ω, r * I ω ∂μ) = ∫ ω in A, r ∂μ := by
        rw [show (fun ω => r * I ω) = Set.indicator A (fun _ => r) by
          funext ω
          by_cases hω : ω ∈ A <;> simp [I, hω]]
        exact integral_indicator hAmeas
      _ = r * μ.real A := by
        rw [setIntegral_const]
        simp [smul_eq_mul, mul_comm]
  calc
    r * μ.real A = ∫ ω, r * I ω ∂μ := hLeftIntegral.symm
    _ ≤ ∫ ω, μ[X n | ℱ k] ω * I ω ∂μ :=
      integral_mono_ae hLeftInt hCondInt hChain
    _ = ∫ ω, X n ω * I ω ∂μ := by
      calc
        (∫ ω, μ[X n | ℱ k] ω * I ω ∂μ) =
            ∫ ω, μ[(fun ω => X n ω * I ω) | ℱ k] ω ∂μ :=
          integral_congr_ae hPullout
        _ = ∫ ω, X n ω * I ω ∂μ := integral_condExp (ℱ.le k)

end ProSto.Martingales
