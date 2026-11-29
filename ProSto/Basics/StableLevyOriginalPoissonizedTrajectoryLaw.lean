import ProSto.Basics.StableLevyOriginalPoissonizedTrajectories

/-! Exact path law of the actual independently clocked original large
array. The constructed iid-mark map and the derived thinning identity
identify it; no target compound-process law is an input. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics

theorem stableLevyOriginalPoissonizedLargeJ1Trajectory_law {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (hm : ∀ k,Measurable (X k))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hi : iIndepFun X P) (hl : ∀ k,HasLaw (X k) μ P)
    (a : ℕ → ℝ) (ε : ℝ) (n : ℕ) (hn : 0 < n) (r : ℝ) (hr : 0 < r)
    (hp : 0 < (stableLevyRareJumpProbability μ a ε n : ℝ)) (T : ℝ≥0) :
    (stableLevyOriginalPoissonizationInput P r).map (stableLevyOriginalPoissonizedLargeJ1Trajectory X μ a ε n T) =
      (stableLevyCompoundPathInput (stableLevyLargeJumpMarkProbability μ a ε n)
        (r*(stableLevyRareJumpProbability μ a ε n : ℝ))).map
        (stableLevyCompoundDriftedJ1Trajectory ((n : ℝ)*stableLevyOriginalLargeMean μ a ε n) T) := by
  have hMP := stableLevyOriginalPoissonizationMap_measurePreserving P X hm μ hi hl a ε n r hr
  have hEq : stableLevyOriginalPoissonizedLargeJ1Trajectory X μ a ε n T =
      stableLevyCompoundDriftedJ1Trajectory ((n : ℝ)*stableLevyOriginalLargeMean μ a ε n) T ∘
        stableLevyOriginalPoissonizationMap X a ε n := by
    funext ω
    exact ite_eq_right hn.ne'
  rw [hEq,← Measure.map_map (stableLevyCompoundDriftedJ1Trajectory_measurable _ T) hMP.measurable,hMP.map_eq]
  exact stableLevyOriginal_thinned_drifted_compound_J1_law μ a ε n r hr hp _ T

end ProSto.Basics
