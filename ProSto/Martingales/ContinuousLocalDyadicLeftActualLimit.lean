import ProSto.Martingales.ContinuousLocalDyadicLeftL2Completion

/-! The derived L2 completion is realized by its actual original-space
random-variable class, with explicit convergence of the genuine finite sums.
This is terminal completion only, not a supplied bracket or process limit. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

theorem continuousLocal_physicalTerminalLeft_actual_L2_limit {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P)
    (K : ℝ) (hK : 0 ≤ K) (hbM : ∀ᵐ ω ∂P, ∀ t, |M t ω| ≤ K)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (T : ℕ) :
    ∃ Z : Lp ℝ 2 P, Tendsto (fun n => eLpNorm
      (continuousLocal_physicalTerminalLeftSum M T n-(Z : Ω → ℝ)) 2 P) atTop (𝓝 0) := by
  obtain ⟨Z,hZ⟩ := continuousLocal_physicalTerminalLeftLp_exists_limit hM K hK hbM hc T
  refine ⟨Z,?_⟩
  have hh := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'
    (continuousLocal_physicalTerminalLeftLp hM K hK hbM T) Z).1 hZ
  have he (n : ℕ) : eLpNorm
      ((continuousLocal_physicalTerminalLeftLp hM K hK hbM T n : Ω → ℝ)-(Z : Ω → ℝ)) 2 P=
      eLpNorm (continuousLocal_physicalTerminalLeftSum M T n-(Z : Ω → ℝ)) 2 P :=
    eLpNorm_congr_ae ((continuousLocal_physicalTerminalLeftLp_ae hM K hK hbM T n).sub EventuallyEq.rfl)
  simpa only [he] using hh

end
end ProSto.Martingales
