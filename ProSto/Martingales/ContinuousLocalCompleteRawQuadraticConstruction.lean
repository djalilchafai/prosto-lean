import ProSto.Martingales.ContinuousLocalGlobalQuadraticPair
import ProSto.Martingales.ContinuousLocalQuadraticCenteredPathTransport
import ProSto.Martingales.ContinuousLocalSourceInitialShift

/-! On an explicitly complete filtration, raw-continuous unrestricted
source-local processes have an intrinsic/actual-QV clock on that same
filtration. Bounded localizations are genuinely derived. This is an
internal auxiliary-domain prerequisite, not an added original assumption. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

 theorem continuousLocal_complete_raw_quadratic_clock_exists {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    (hF : BrownianCompleteFiltration P F) (M : ℝ≥0 → Ω → ℝ)
    (hM : IsSourceContinuousLocalMartingale F P M)
    (hcM : ∀ ω, Continuous (fun t => M t ω)) :
    ∃ A : ℝ≥0 → Ω → ℝ, IsSourceContinuousBracket F P M A ∧
      IsSourceContinuousQuadraticVariation F P M A ∧
      (∀ ω, Continuous (fun t => A t ω)) ∧ (∀ ω, A 0 ω=0) ∧
      (∀ ω, Monotone (fun t => A t ω)) := by
  let X : ℝ≥0 → Ω → ℝ := fun t ω => M t ω-M 0 ω
  have hx : IsSourceContinuousLocalMartingale F P X := by
    simpa only [X,sub_eq_add_neg] using continuousSourceLocal_initial_shift hM
      (fun ω => -M 0 ω) (hM.1 0).neg
  have hxc (ω : Ω) : Continuous (fun t => X t ω) := (hcM ω).sub continuous_const
  have hx0 (ω : Ω) : X 0 ω=0 := sub_self _
  let L := continuousLocal_levelLocalizers hF hx hxc hx0
  have hm (n : ℕ) : Martingale (stoppedProcess X (L.time n)) F P :=
    continuousLocal_level_stopped_martingale hF hx hxc hx0 n
  have hb (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, |stoppedProcess X (L.time n) t ω| ≤ (n : ℝ)+1 :=
    Eventually.of_forall (fun ω t => continuousLocal_level_stopped_bound hxc hx0 n t ω)
  let C := continuousLocal_localizedClockFamily hF X hxc L hm hb
  obtain ⟨A,hiX,hqX,hac,ha0,ham⟩ := continuousLocal_complete_global_quadratic_pair hF hx hxc C
  have hi : IsSourceContinuousBracket F P M A := by
    convert continuousSourceBracket_initial_shift hiX (fun ω => M 0 ω) (hM.1 0) using 1
    funext t ω
    dsimp [X]
    ring
  have hq : IsSourceContinuousQuadraticVariation F P M A :=
    continuousLocal_actualQV_of_centered_paths hqX (Eventually.of_forall (fun ω t => rfl))
  exact ⟨A,hi,hq,hac,ha0,ham⟩

end
end ProSto.Martingales
