import ProSto.Basics.IidRealLILClockApproximation
import ProSto.Basics.IidRealLILOscillationTransfer

/-! Deterministic LIL transfer along a nondecreasing divergent clock. The
between-epoch excursion hypothesis is essential for transferring the lower
oscillation bounds, and will be derived for the actual embedding. -/

open Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem iidRealLIL_deterministic_time_change (B : ℝ≥0 → ℝ)
    (τ : ℕ → ℝ≥0) (h0 : τ 0 = 0) (hm : Monotone τ)
    (hτ : Tendsto τ atTop atTop) (v : ℝ) (hv : 0 < v)
    (hr : Tendsto (fun n : ℕ => (τ n : ℝ) / n) atTop (𝓝 v))
    (M : ℕ → ℝ)
    (hM : Tendsto (fun n : ℕ => M n / Real.sqrt (n : ℝ)) atTop (𝓝 0))
    (hbetween : ∀ n t, τ n ≤ t → t ≤ τ (n+1) → |B t - B (τ n)| ≤ M n)
    (hi : liminf (fun t => ((B t / iidRealLILRealScale t : ℝ) : EReal)) atTop = -1)
    (hs : limsup (fun t => ((B t / iidRealLILRealScale t : ℝ) : EReal)) atTop = 1) :
    liminf (fun n => ((B (τ n) / iidRealLILWalkScale v n : ℝ) : EReal)) atTop = -1 ∧
    limsup (fun n => ((B (τ n) / iidRealLILWalkScale v n : ℝ) : EReal)) atTop = 1 := by
  have hb := iidRealLIL_eventually_bounded atTop (fun t => B t / iidRealLILRealScale t) hi hs
  exact iidRealLIL_oscillation_transfer atTop (fun t => B t / iidRealLILRealScale t)
    (fun n => B (τ n) / iidRealLILWalkScale v n) τ (iidRealLILClockIndex τ)
    hτ (iidRealLILClockIndex_tendsto τ h0 hm hτ) hi hs
    (iidRealLIL_clock_sample_approximation B τ hτ v hv hr hb)
    (iidRealLIL_clock_inverse_approximation B τ h0 hm hτ v hv hr M hM hbetween hb)

end ProSto.Basics
