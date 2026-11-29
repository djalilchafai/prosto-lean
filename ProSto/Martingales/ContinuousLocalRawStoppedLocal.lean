import ProSto.Martingales.ContinuousLocalRawStoppingMartingale
import ProSto.Martingales.ContinuousLocalSourceDefinitions

/-! Generic stopping stability of the actual continuous-local source class,
for the raw-continuous auxiliary versions already constructed. Initial values
are retained, including zero stopping times, and infinity is not totalized as
zero. No stopped-local-martingale contract is an input. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

lemma continuousLocal_raw_stopped_zero {Ω : Type*} (M : ℝ≥0 → Ω → ℝ)
    (τ : Ω → WithTop ℝ≥0) : stoppedProcess M τ 0=M 0 := by
  funext ω
  exact stoppedProcess_eq_of_le (show ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω from bot_le)

lemma continuousLocal_raw_stopped_continuous {Ω : Type*} (M : ℝ≥0 → Ω → ℝ)
    (hc : ∀ ω, Continuous (fun t => M t ω)) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    Continuous (fun t => stoppedProcess M τ t ω) := by
  cases hτω : τ ω with
  | top =>
    have he : (fun t => stoppedProcess M τ t ω)=(fun t => M t ω) := by
      funext t
      apply stoppedProcess_eq_of_le
      rw [hτω]
      exact le_top
    rw [he]
    exact hc ω
  | coe r =>
    have he : (fun t => stoppedProcess M τ t ω)=(fun t => M (min t r) ω) := by
      funext t
      unfold stoppedProcess
      rw [hτω,← WithTop.coe_min,WithTop.untopA_eq_untop WithTop.coe_ne_top]
      rfl
    rw [he]
    exact (hc ω).comp (continuous_id.min continuous_const)

lemma continuousLocal_raw_stopped_centering {Ω : Type*} (M : ℝ≥0 → Ω → ℝ)
    (τ : Ω → WithTop ℝ≥0) :
    (fun t ω => stoppedProcess M τ t ω-stoppedProcess M τ 0 ω)=
      stoppedProcess (fun t ω => M t ω-M 0 ω) τ := by
  funext t ω
  rw [continuousLocal_raw_stopped_zero M τ]
  rfl

/-- Arbitrary actual stopping times preserve the raw-continuous local class.
True-martingale stopping is derived in the preceding module and is applied
to the actual given localizing martingales. No additional integrability,
boundedness, finite stopping time or usualness assumption is introduced. -/
theorem continuousLocal_raw_stopped_isLocal {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {M : ℝ≥0 → Ω → ℝ} (hM : IsSourceContinuousLocalMartingale F P M)
    (hc : ∀ ω, Continuous (fun t => M t ω)) (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ) :
    IsSourceContinuousLocalMartingale F P (stoppedProcess M τ) := by
  obtain ⟨hm,hcont,L,hL⟩ := hM
  have hn := hm.stoppedProcess hc hτ
  have hnc := continuousLocal_raw_stopped_continuous M hc τ
  refine ⟨hn,Eventually.of_forall hnc,L,?_⟩
  intro n
  rw [continuousLocal_raw_stopped_centering M τ]
  have hcc (ω : Ω) : Continuous (fun t => M t ω-M 0 ω) := (hc ω).sub continuous_const
  have hOldCont := continuousLocal_raw_stopped_continuous (fun t ω => M t ω-M 0 ω) hcc (L.time n)
  have hStop := continuousLocal_raw_stopped_martingale P F
    (stoppedProcess (fun t ω => M t ω-M 0 ω) (L.time n)) (hL n) hOldCont τ hτ
  simpa only [stoppedProcess_stoppedProcess,inf_comm] using hStop

end
end ProSto.Martingales
