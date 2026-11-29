import ProSto.Martingales.ContinuousLocalSourceMathlibLocalization

/-! The ordinary Mathlib local-martingale property for M itself implies the
centered source class. Integrability of localized initial values is derived
from the actual localizing martingales, so M0 needs no global moment premise. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

omit mΩ in
private lemma continuousLocal_stopped_at_zero (X : ℝ≥0 → Ω → ℝ)
    (τ : Ω → WithTop ℝ≥0) (ω : Ω) : stoppedProcess X τ 0 ω=X 0 ω := by
  unfold stoppedProcess
  rw [min_eq_left (show ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω from bot_le)]
  rw [WithTop.untopA_eq_untop WithTop.coe_ne_top]
  rfl

lemma continuousLocal_stopped_centering_identity (M : ℝ≥0 → Ω → ℝ)
    (τ : Ω → WithTop ℝ≥0) :
    stoppedProcess (fun t ω => M t ω-M 0 ω) τ =
      fun t ω => stoppedProcess (fun s => {ω | (0 : WithTop ℝ≥0) < τ ω}.indicator (M s)) τ t ω-
        stoppedProcess (fun s => {ω | (0 : WithTop ℝ≥0) < τ ω}.indicator (M s)) τ 0 ω := by
  funext t ω
  rw [continuousLocal_stopped_at_zero]
  by_cases hω : (0 : WithTop ℝ≥0) < τ ω
  · unfold stoppedProcess
    simp only [Set.indicator_apply,Set.mem_ofPred_eq,hω,ite_true]
  · have hz : τ ω=0 := le_antisymm (le_of_not_gt hω) bot_le
    unfold stoppedProcess
    simp only [Set.indicator_apply,Set.mem_ofPred_eq,hω,ite_false,sub_self]
    rw [hz,min_eq_right (show (0 : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) from bot_le)]
    change M 0 ω-M 0 ω=0
    ring

/-- Full ordinary actual localization of M, with its actual adaptation and
AE continuous paths, belongs to the source interface used by the bracket
prerequisites. This does not replace the source class by Gaussian integrals. -/
theorem continuousLocal_of_mathlib_locally (hm : StronglyAdapted F M)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
    (hM : Locally (fun X => Martingale X F P) F M P) :
    IsSourceContinuousLocalMartingale F P M := by
  obtain ⟨τ,hτ,hL⟩ := hM
  obtain ⟨L,he⟩ := sourceContinuousLocalizingSequence_of_mathlib hτ
  refine ⟨hm,hc,L,?_⟩
  intro n
  rw [he,continuousLocal_stopped_centering_identity]
  have hY := hL n
  have hConst := martingale_const_fun F P (hY.stronglyMeasurable 0) (hY.integrable 0)
  exact hY.sub hConst

end
end ProSto.Martingales
