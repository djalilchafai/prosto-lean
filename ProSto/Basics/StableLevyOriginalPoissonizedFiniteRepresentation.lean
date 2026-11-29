import ProSto.Basics.StableLevyOriginalPoissonizedTrajectories
import ProSto.Basics.StableLevyCompoundFinitePrefixPaths

/-! Exact finite-jump representation of the original array under its
actual independent clock, on the event that all horizon arrivals fit the
prefix. This event will follow from the derived clock-deviation bound. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics
open ProSto.Poisson

theorem stableLevyOriginalPoissonizedLargeJ1Trajectory_finite_jumps {Ω : Type*}
    (X : ℕ → Ω → ℝ) (μ : Measure ℝ) (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) (hn : 0 < n)
    (T : ℝ≥0) (hT : 0 < T) (k : ℕ) (ω : SourcePoissonGoodClock × Ω)
    (hcount : sourcePoissonCount ω.1.val T ≤ k) :
    stableLevyOriginalPoissonizedLargeJ1Trajectory X μ a ε n T ω =
      stableLevyJ1AddLinearDrift (-(n : ℝ)*stableLevyOriginalLargeMean μ a ε n*(T : ℝ))
        (stableLevyJ1RealFiniteJumpPath
          (fun j : Fin k => sourcePoissonArrival ω.1.val (j.val+1)/(T : ℝ))
          (fun j => stableLevyOriginalLargeTransform a ε n (X j.val ω.2))) := by
  rw [stableLevyOriginalPoissonizedLargeJ1Trajectory,ite_eq_right hn.ne']
  unfold stableLevyCompoundDriftedJ1Trajectory
  have hc : -((n : ℝ)*stableLevyOriginalLargeMean μ a ε n)*(T : ℝ) =
      -(n : ℝ)*stableLevyOriginalLargeMean μ a ε n*(T : ℝ) := by ring
  rw [hc,← stableLevyCompoundFinitePrefixJ1Trajectory_eq k T hT
    (stableLevyOriginalPoissonizationMap X a ε n ω) hcount]
  rfl

end ProSto.Basics
