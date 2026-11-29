import ProSto.Basics.StableLevyJointFourierFiniteLawUniqueness
import ProSto.Basics.StableLevyJ1CylindricalLawUniqueness
import ProSto.Basics.StableLevyJ1FiniteHorizonPaths

/-! Actual Borel J1 trajectory law uniqueness from derived joint Fourier
identities, zero starts, measurable coordinates and cadlag paths. This
provides a proved reconstruction step for the actual auxiliary models. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace ProSto.Basics

def stableLevyJ1ProcessTrajectory {Ω : Type*} (X : ℝ≥0 → Ω → ℝ)
    (hCad : ∀ ω,IsCadlag (fun t => X t ω)) (T : ℝ≥0) (ω : Ω) : StableLevyJ1Path :=
  ⟨(fun t => X t ω) ∘ stableLevyJ1ScaledTime T,stableLevy_isCadlag_scaled_time (hCad ω) T⟩

theorem stableLevyJ1ProcessTrajectory_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ≥0 → Ω → ℝ) (hCad : ∀ ω,IsCadlag (fun t => X t ω))
    (hX : ∀ t,Measurable (X t)) (T : ℝ≥0) : Measurable (stableLevyJ1ProcessTrajectory X hCad T) :=
  stableLevyJ1Path_measurable_of_coordinates _ (fun t => hX _)

theorem stableLevyJ1_process_law_eq_of_joint_fourier {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ξ) [IsProbabilityMeasure Q]
    (X : ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Ξ → ℝ) (hX : ∀ t,Measurable (X t)) (hY : ∀ t,Measurable (Y t))
    (hXCad : ∀ ω,IsCadlag (fun t => X t ω)) (hYCad : ∀ ξ,IsCadlag (fun t => Y t ξ))
    (hX0 : ∀ ω,X 0 ω = 0) (hY0 : ∀ ξ,Y 0 ξ = 0)
    (h : ∀ k : ℕ,∀ u : Fin (k+1) → ℝ≥0,Monotone u → ∀ θ : Fin k → ℝ,
      (∫ ω,∏ j : Fin k,Complex.exp ((((X (u j.succ) ω-X (u j.castSucc) ω)*θ j : ℝ) : ℂ)*Complex.I) ∂P) =
      (∫ ξ,∏ j : Fin k,Complex.exp ((((Y (u j.succ) ξ-Y (u j.castSucc) ξ)*θ j : ℝ) : ℂ)*Complex.I) ∂Q)) (T : ℝ≥0) :
    P.map (stableLevyJ1ProcessTrajectory X hXCad T) = Q.map (stableLevyJ1ProcessTrajectory Y hYCad T) := by
  apply stableLevyJ1_coordinate_model_law_unique P Q _ _ (fun t => hX _) (fun t => hY _)
  intro I
  exact stableLevy_finite_observation_law_eq_of_joint_fourier P Q X Y hX hY hX0 hY0 h (stableLevyJ1ScaledTime T) I

end ProSto.Basics
