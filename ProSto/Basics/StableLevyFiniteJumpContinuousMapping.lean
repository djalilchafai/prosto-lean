import ProSto.Basics.StableLevyAlmostEverywhereContinuousMapping
import ProSto.Basics.StableLevyJ1RealFiniteJumpContinuity

/-! Finite-prefix parameter convergence transfers to genuine J1 paths
through the proved almost-everywhere continuous mapping theorem. The
exceptional initial and terminal arrivals are explicit. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace ProSto.Basics

theorem stableLevy_finite_jump_J1_distribution_of_parameter_convergence
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (k : ℕ) (P : ℕ → Measure Ω) (Q : Measure Ξ)
    [∀ n,IsProbabilityMeasure (P n)] [IsProbabilityMeasure Q]
    (X : ℕ → Ω → (Fin k → ℝ) × (Fin k → ℝ))
    (Y : Ξ → (Fin k → ℝ) × (Fin k → ℝ))
    (h : TendstoInDistribution X atTop Y P Q)
    (hY : ∀ᵐ ξ ∂Q,StrictMono (Y ξ).1 ∧ (∀ i,0 < (Y ξ).1 i) ∧ (∀ i,(Y ξ).1 i ≠ 1)) :
    TendstoInDistribution
      (fun n ω => stableLevyJ1RealFiniteJumpPath (X n ω).1 (X n ω).2) atTop
      (fun ξ => stableLevyJ1RealFiniteJumpPath (Y ξ).1 (Y ξ).2) P Q := by
  apply stableLevy_tendstoInDistribution_ae_continuous_comp P Q X Y h _
    (stableLevyJ1RealFiniteJumpPath_measurable k)
  filter_upwards [hY] with ξ hξ
  exact stableLevyJ1RealFiniteJumpPath_continuousAt k _ _ hξ.1 hξ.2.1 hξ.2.2

end ProSto.Basics
