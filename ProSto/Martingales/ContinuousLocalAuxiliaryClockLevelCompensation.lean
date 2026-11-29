import ProSto.Martingales.ContinuousLocalL2QuadraticCompensator
import ProSto.Martingales.ContinuousLocalClockLevelMartingale
import ProSto.Martingales.ContinuousLocalStoppedIntrinsicBracket
import ProSto.Martingales.ContinuousLocalIntrinsicBracketActualQV

/-! The actual clock-level stopped compensated square is a true martingale,
with finite second moments derived from the existing raw auxiliary intrinsic
pair. The finite-time L2 compensation theorem discharges the actual stopped
compensation conclusion; no desired moment or martingale contract is added. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

 theorem continuousLocal_auxiliaryClockLevel_compensation {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {M A : ℝ≥0 → Ω → ℝ} (hF : BrownianCompleteFiltration P F)
    (hA : IsSourceContinuousBracket F P M A)
    (hcM : ∀ ω, Continuous (fun t => M t ω)) (hM0 : ∀ ω, M 0 ω=0)
    (hcA : ∀ ω, Continuous (fun t => A t ω)) (hA0 : ∀ ω, A 0 ω=0) (n : ℕ) :
    Martingale (stoppedProcess (fun t ω => (M t ω)^2-A t ω)
      (brownianLevelHittingTime A ((n : ℝ)+1))) F P := by
  let τ := brownianLevelHittingTime A ((n : ℝ)+1)
  have hτ : IsStoppingTime F τ := brownianLevelHittingTime_isStoppingTime P F hF A
    (fun t => (hA.adapted t).measurable) (Eventually.of_forall hcA) _
  have hPair := continuousLocal_raw_stopped_intrinsicBracket hA hcM hcA τ hτ
  have hQ := continuousLocal_intrinsicBracket_actualQV P F _ _ hPair
  have hM := continuousLocal_clockLevel_martingale hF hA hcM hM0 hcA hA0 n
  have h2 (t : ℝ≥0) := (continuousLocal_clockLevel_secondMoment hF hA hcM hM0 hcA hA0 n t).1
  have hc : ∀ᵐ ω ∂P, Continuous (fun t => stoppedProcess M τ t ω) :=
    Eventually.of_forall (continuousLocal_raw_stopped_continuous M hcM τ)
  convert (continuousLocal_true_l2_actualQV_compensators P F _ _ hM hc h2 hQ).2.2 using 1
  rfl

end
end ProSto.Martingales
