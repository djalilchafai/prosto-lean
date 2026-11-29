import ProSto.Basics.StableLevySeriesTruncationJointFourier
import ProSto.Basics.StableLevyJointFourierTrajectoryLawUniqueness
import ProSto.Basics.StableLevySeriesCanonicalTrajectoryLaw

/-! Genuine Borel J1 convergence of actual canonically compensated
compound-Poisson processes as their dyadic cutoff is removed. The
compound law is identified from actual joint Fourier identities and
cadlag models. This remains auxiliary to the original-walk scaling limit. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace ProSto.Basics

def stableLevyLargeJumpJ1Trajectory (α p ε : ℝ) (T : ℝ≥0) : StableLevyCompoundPathSample → StableLevyJ1Path :=
  stableLevyJ1ProcessTrajectory (fun t ω => stableLevyLargeJumpProcess α p ε ω t) (stableLevyLargeJumpProcess_isCadlag α p ε) T

theorem stableLevyLargeJumpJ1Trajectory_measurable (α p ε : ℝ) (T : ℝ≥0) :
    Measurable (stableLevyLargeJumpJ1Trajectory α p ε T) :=
  stableLevyJ1ProcessTrajectory_measurable _ _ (stableLevyLargeJumpProcess_measurable α p ε) T

theorem stableLevySmallJumpPartialSum_zero (α p : ℝ) (N : ℕ) (z : StableLevyBandSeriesSample) :
    stableLevySmallJumpPartialSum α p N z 0 = 0 := by
  unfold stableLevySmallJumpPartialSum
  split_ifs
  · have he (j : ℕ) : stableLevyDyadicBandProcess α p j z 0 = 0 := stableLevyCenteredCompoundPath_zero _ _ _
    simp only [he,Finset.sum_const_zero]
  · rfl

theorem stableLevySeriesTruncation_zero (α p : ℝ) (N : ℕ) (ω : StableLevySeriesProcessSample) :
    stableLevySeriesTruncation α p N 0 ω = 0 := by
  simp only [stableLevySeriesTruncation,stableLevyLargeJumpProcess_zero,stableLevySmallJumpPartialSum_zero,add_zero]

theorem stableLevySeriesTruncation_J1_law_eq_compound (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (N : ℕ) (T : ℝ≥0) :
    (stableLevySeriesProcessInput α p).map (stableLevySeriesTruncationJ1Trajectory α p N T) =
      (stableLevyLargeJumpInput α p (stableLevyDyadicRadius N)).map (stableLevyLargeJumpJ1Trajectory α p (stableLevyDyadicRadius N) T) := by
  haveI := stableLevySeriesProcessInput_probability α p hα hp0 hp1
  haveI := stableLevyLargeJumpInput_probability α p (stableLevyDyadicRadius N) hα hp0 hp1 (stableLevyDyadicRadius_pos N)
  apply stableLevyJ1_process_law_eq_of_joint_fourier
    (stableLevySeriesProcessInput α p) (stableLevyLargeJumpInput α p (stableLevyDyadicRadius N))
    (stableLevySeriesTruncation α p N) (fun t ω => stableLevyLargeJumpProcess α p (stableLevyDyadicRadius N) ω t)
    (fun t => ((stableLevyLargeJumpProcess_measurable α p (1/2) t).comp measurable_fst).add
      ((stableLevySmallJumpPartialSum_measurable α p N t).comp measurable_snd))
    (stableLevyLargeJumpProcess_measurable α p (stableLevyDyadicRadius N))
    (stableLevySeriesTruncation_isCadlag α p N) (stableLevyLargeJumpProcess_isCadlag α p (stableLevyDyadicRadius N))
    (stableLevySeriesTruncation_zero α p N) (stableLevyLargeJumpProcess_zero α p (stableLevyDyadicRadius N))
  intro k u hu θ
  exact (stableLevySeriesTruncation_joint_fourier α p hα hα2 hp0 hp1 N u hu θ).trans
    (stableLevyLargeJumpProcess_joint_fourier α p (stableLevyDyadicRadius N) hα hp0 hp1 (stableLevyDyadicRadius_pos N) u hu θ).symm

theorem stableLevy_dyadic_compound_J1_canonical_distribution (α p : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (T : ℝ≥0) :
    letI (N : ℕ) := stableLevyLargeJumpInput_probability α p (stableLevyDyadicRadius N) hα hp0 hp1 (stableLevyDyadicRadius_pos N)
    TendstoInDistribution (fun N => stableLevyLargeJumpJ1Trajectory α p (stableLevyDyadicRadius N) T) atTop
      (stableLevyCanonicalJ1Trajectory α p hα hα2 hp0 hp1 T)
      (fun N => stableLevyLargeJumpInput α p (stableLevyDyadicRadius N)) (stableLevyCanonicalLaw α p hα hα2 hp0 hp1) := by
  letI (N : ℕ) := stableLevyLargeJumpInput_probability α p (stableLevyDyadicRadius N) hα hp0 hp1 (stableLevyDyadicRadius_pos N)
  haveI := stableLevySeriesProcessInput_probability α p hα hp0 hp1
  have hs := stableLevySeriesTruncation_J1_canonical_distribution α p hα hα2 hp0 hp1 T
  refine ⟨fun N => (stableLevyLargeJumpJ1Trajectory_measurable α p (stableLevyDyadicRadius N) T).aemeasurable,hs.aemeasurable_limit,?_⟩
  apply hs.tendsto.congr'
  exact Eventually.of_forall (fun N => Subtype.ext (stableLevySeriesTruncation_J1_law_eq_compound α p hα hα2 hp0 hp1 N T))

end ProSto.Basics
