import ProSto.Martingales.ContinuousLocalL2QuadraticCompensator
import ProSto.Martingales.ContinuousLocalIntrinsicBracketActualQV
import ProSto.Martingales.ContinuousLocalOriginalQuadraticClockConstruction

/-! Original-filtration intrinsic/QV equivalence and existence in the exact
continuous true-L2 martingale domain. This is separate from unrestricted
continuous-local existence. Initial values need not vanish or be deterministic;
classical M²-M₀² compensation and expected quadratic energy retain them. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

 theorem continuousLocal_true_l2_actualQV_mean {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (M A : ℝ≥0 → Ω → ℝ) (hM : Martingale M F P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (h2 : ∀ t, MemLp (M t) 2 P)
    (hA : IsSourceContinuousQuadraticVariation F P M A) (T : ℝ≥0) :
    (∫ ω, A T ω ∂P)=(∫ ω, (M T ω)^2 ∂P)-(∫ ω, (M 0 ω)^2 ∂P) := by
  let V : ℝ≥0 → Ω → ℝ := fun t ω => (M t ω)^2-(M 0 ω)^2-A t ω
  have hV : Martingale V F P := (continuousLocal_true_l2_actualQV_compensators P F M A hM hc h2 hA).2.1
  have h0 : (∫ ω, V 0 ω ∂P)=0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hA.zero_ae] with ω hω
    dsimp only [V]
    simp only [hω, Pi.zero_apply]
    ring
  have he := hV.setIntegral_eq (show (0 : ℝ≥0) ≤ T from bot_le) MeasurableSet.univ
  simp only [Measure.restrict_univ] at he
  rw [h0] at he
  have hAint := continuousLocal_true_l2_actualQV_integrable hM h2 hA T
  have hi : Integrable (fun ω => (M T ω)^2-(M 0 ω)^2) P :=
    (h2 T).integrable_sq.sub (h2 0).integrable_sq
  have ht : (∫ ω, V T ω ∂P)=
      (∫ ω, (M T ω)^2 ∂P)-(∫ ω, (M 0 ω)^2 ∂P)-(∫ ω, A T ω ∂P) := by
    change (∫ ω, (M T ω)^2-(M 0 ω)^2-A T ω ∂P)=_
    rw [integral_sub hi hAint,integral_sub (h2 T).integrable_sq (h2 0).integrable_sq]
  rw [ht] at he
  linarith

 theorem continuousLocal_true_l2_actualQV_intrinsic {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (M A : ℝ≥0 → Ω → ℝ) (hM : Martingale M F P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (h2 : ∀ t, MemLp (M t) 2 P)
    (hA : IsSourceContinuousQuadraticVariation F P M A) : IsSourceContinuousBracket F P M A := by
  have hU := (continuousLocal_true_l2_actualQV_compensators P F M A hM hc h2 hA).1
  have hUc : ∀ᵐ ω ∂P, Continuous (fun t => (M t ω-M 0 ω)^2-A t ω) := by
    filter_upwards [hc,hA.continuous_ae] with ω hm ha
    exact ((hm.sub continuous_const).pow 2).sub ha
  exact ⟨continuousSourceMartingale_isLocal hM hc,hA.adapted,hA.continuous_ae,
    hA.zero_ae,hA.monotone_ae,continuousSourceMartingale_isLocal hU hUc⟩

 theorem continuousLocal_true_l2_intrinsic_iff_actualQV {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (M A : ℝ≥0 → Ω → ℝ) (hM : Martingale M F P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (h2 : ∀ t, MemLp (M t) 2 P) :
    IsSourceContinuousBracket F P M A ↔ IsSourceContinuousQuadraticVariation F P M A :=
  ⟨continuousLocal_intrinsicBracket_actualQV P F M A,
    continuousLocal_true_l2_actualQV_intrinsic P F M A hM hc h2⟩

 theorem continuousLocal_true_l2_bracket_exists {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M F P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω)) (h2 : ∀ t, MemLp (M t) 2 P) :
    ∃ A : ℝ≥0 → Ω → ℝ, IsSourceContinuousBracket F P M A ∧
      IsSourceContinuousQuadraticVariation F P M A ∧
      Martingale (fun t ω => (M t ω)^2-A t ω) F P ∧
      ∀ T, Integrable (A T) P ∧
        (∫ ω, A T ω ∂P)=(∫ ω, (M T ω)^2 ∂P)-(∫ ω, (M 0 ω)^2 ∂P) := by
  obtain ⟨A,hA,_⟩ := continuousLocal_original_quadratic_clock_exists P F M
    (continuousSourceMartingale_isLocal hM hc)
  refine ⟨A,continuousLocal_true_l2_actualQV_intrinsic P F M A hM hc h2 hA,hA,
    (continuousLocal_true_l2_actualQV_compensators P F M A hM hc h2 hA).2.2,?_⟩
  intro T
  exact ⟨continuousLocal_true_l2_actualQV_integrable hM h2 hA T,
    continuousLocal_true_l2_actualQV_mean P F M A hM hc h2 hA T⟩

end
end ProSto.Martingales
