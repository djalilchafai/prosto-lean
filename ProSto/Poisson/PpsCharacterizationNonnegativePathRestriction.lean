import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.ContinuousOn

/-! Restrict precisely the source's nonnegative-time path assumptions to
NNReal time. No regularity at negative times is required. -/
open Set
open scoped NNReal Topology
noncomputable section
namespace ProSto.Poisson

theorem pps_nonnegative_path_monotone (p : ℝ → ℕ)
    (hm : ∀ s t : ℝ, 0 ≤ s → s ≤ t → p s ≤ p t) :
    Monotone (fun t : ℝ≥0 => p (t : ℝ)) :=
  fun s t hst => hm s t s.prop (by exact_mod_cast hst)

theorem pps_nonnegative_path_rightContinuous (p : ℝ → ℕ)
    (hc : ∀ t : ℝ, 0 ≤ t → ContinuousWithinAt p (Ici t) t) :
    ∀ t : ℝ≥0, ContinuousWithinAt (fun s : ℝ≥0 => p (s : ℝ)) (Ici t) t := by
  intro t
  exact (hc t t.prop).comp NNReal.continuous_coe.continuousWithinAt
    (fun _ h => by exact_mod_cast h)

end ProSto.Poisson
