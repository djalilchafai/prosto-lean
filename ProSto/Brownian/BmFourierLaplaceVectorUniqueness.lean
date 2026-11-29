import ProSto.Brownian.BmFourierLaplaceGaussianTests

/-! The printed law-determining scalar tests for an actual finite vector. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem sourceBrownianDot_dual {d : ℕ} (L : StrongDual ℝ (Fin d → ℝ)) (x : Fin d → ℝ) :
    sourceBrownianDot (fun i => L (Pi.single i 1)) x = L x := by
  classical
  have hx : (∑ i : Fin d, x i • (Pi.single i (1 : ℝ) : Fin d → ℝ)) = x := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    _ = ∑ i : Fin d, L (x i • (Pi.single i (1 : ℝ) : Fin d → ℝ)) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [map_smul, smul_eq_mul, mul_comm]
    _ = L (∑ i : Fin d, x i • (Pi.single i (1 : ℝ) : Fin d → ℝ)) := (map_sum L _ _).symm
    _ = _ := congrArg L hx

theorem source_vector_law_eq_of_dot_laws {d : ℕ}
    (μ ν : Measure (Fin d → ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (he : ∀ freq : Fin d → ℝ, μ.map (sourceBrownianDot freq)=ν.map (sourceBrownianDot freq)) :
    μ=ν := by
  apply Measure.ext_of_charFunDual
  funext L
  have hf : sourceBrownianDot (fun i => L (Pi.single i 1)) = L :=
    funext (sourceBrownianDot_dual L)
  have h := he (fun i => L (Pi.single i 1))
  rw [hf] at h
  simpa only [charFunDual_eq_charFun_map_one] using congrArg (fun m : Measure ℝ => charFun m 1) h

end ProSto.Brownian
