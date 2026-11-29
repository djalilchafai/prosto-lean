import ProSto.Basics.StableLevyOriginalFiniteClockComparison
import ProSto.Basics.StableLevyOriginalFiniteJumpRepresentation
import ProSto.Basics.StableLevyOriginalPoissonizedFiniteRepresentation

/-! Quantitative J1 comparison of the actual independently clocked
original array and its actual deterministic-clock large walk. The full
paths are reconstructed from their common finite prefix on the derived
good-clock event; no jump near terminal time is silently matched. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics
open ProSto.Poisson ProSto.Brownian

theorem stableLevyOriginal_path_clock_comparison {Ω : Type*}
    (X : ℕ → Ω → ℝ) (μ : Measure ℝ) (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) (hn : 0 < n)
    (T : ℝ≥0) (hT : 0 < T) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (ω : SourcePoissonGoodClock × Ω)
    (hclock : stableLevyOriginalPoissonClockMaximum n (T+1) ω.1 ≤ δ)
    (hbad : ω.2 ∉ stableLevyOriginalFiniteWindowBadEvent X a ε n
      (stableLevyOriginalBoundaryIndexWindow n (T : ℝ) (2*δ))) :
    let k := donskerFloorClock n (T+1)+1
    let A := stableLevyOriginalActiveJumpSet X a ε n k T ω.2
    dist (stableLevyOriginalPoissonizedLargeJ1Trajectory X μ a ε n T ω)
      (stableLevyOriginalLargeLinearJ1Trajectory X μ a ε n T ω.2) ≤
      (1+|-(n : ℝ)*stableLevyOriginalLargeMean μ a ε n*(T : ℝ)|)*
        (3 : ℝ)^A.card*(A.card : ℝ)*(δ/(T : ℝ)) := by
  let k := donskerFloorClock n (T+1)+1
  have hcount := stableLevyOriginalPoissonClock_count_cutoff n hn T ω.1 δ hδ1 hclock
  have hk : donskerFloorClock n T ≤ k :=
    (donskerFloorClock_mono n (by simp : T ≤ T+1)).trans (Nat.le_succ _)
  rw [stableLevyOriginalPoissonizedLargeJ1Trajectory_finite_jumps X μ a ε n hn T hT k ω hcount,
    stableLevyOriginalLargeLinearJ1Trajectory_finite_jumps X μ a ε n hn T hT k hk ω.2]
  have he : (fun j : Fin k => ((j.val : ℝ)+1)/((n : ℝ)*(T : ℝ))) =
      fun j : Fin k => stableLevyOriginalDeterministicJumpTime n j.val/(T : ℝ) := by
    funext j
    exact (div_div _ _ _).symm
  rw [he]
  exact stableLevyOriginal_finite_clock_comparison X a ε n hn T hT δ hδ k le_rfl ω.1 ω.2 hclock hbad _

end ProSto.Basics
