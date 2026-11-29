import ProSto.Martingales.ContinuousLocalPastEventMartingale
import ProSto.Brownian.ContinuousBoundedStoppingDyadic

/-! Generic actual stopping of an everywhere-continuous true martingale.
The raw-path assumption is explicit here; the preceding constructed-version
stage supplies it internally for AE-continuous original source inputs.
No optional conditional identity or stopped-martingale contract is assumed. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

private lemma continuousLocal_finite_untop (x : ℝ≥0∞) (hx : x ≠ ∞) :
    x.untopA=x.toNNReal := by
  rw [← ENNReal.coe_toNNReal hx,WithTop.untopA_eq_untop ENNReal.coe_ne_top]
  rfl

lemma continuousLocal_stopped_cap_value {Ω : Type*} (M : ℝ≥0 → Ω → ℝ)
    (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    stoppedProcess M τ t ω=M (ENNReal.toNNReal (min (τ ω) (t : WithTop ℝ≥0))) ω := by
  have hn : min (τ ω) (t : WithTop ℝ≥0) ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
  have he : (min (τ ω) (t : WithTop ℝ≥0)).untopA=
      ENNReal.toNNReal (min (τ ω) (t : WithTop ℝ≥0)) := continuousLocal_finite_untop _ hn
  unfold stoppedProcess
  rw [min_comm (t : WithTop ℝ≥0) (τ ω)]
  exact congrArg (fun u : ℝ≥0 => M u ω) he

private lemma continuousLocal_untop_coe (x : ℝ≥0) : ((x : WithTop ℝ≥0).untopA)=x := by
  rw [WithTop.untopA_eq_untop WithTop.coe_ne_top]
  rfl

lemma continuousLocal_stopped_past_event_identity {Ω : Type*} (M : ℝ≥0 → Ω → ℝ)
    (τ : Ω → WithTop ℝ≥0) (s t : ℝ≥0) (hst : s ≤ t) (E : Set Ω) (ω : Ω) :
    stoppedProcess (fun u => E.indicator (fun ω => M u ω-M (min u s) ω)) τ t ω=
      E.indicator (fun ω => stoppedProcess M τ t ω-stoppedProcess M τ s ω) ω := by
  by_cases hEω : ω ∈ E
  · simp only [stoppedProcess,Set.indicator_of_mem hEω]
    cases hτω : τ ω with
    | top => simp only [min_eq_left (show (t : WithTop ℝ≥0) ≤ ⊤ from le_top),
        min_eq_left (show (s : WithTop ℝ≥0) ≤ ⊤ from le_top),
        continuousLocal_untop_coe,min_eq_right hst]
    | coe r =>
      simp only [hτω,← WithTop.coe_min,continuousLocal_untop_coe]
      by_cases hrs : r ≤ s
      · have hrt : r ≤ t := hrs.trans hst
        simp [min_eq_right hrs,min_eq_right hrt,min_eq_left hrs]
      · have hsr : s ≤ r := le_of_not_ge hrs
        have hsmin : s ≤ min t r := le_min hst hsr
        simp [min_eq_left hsr,min_eq_right hsmin]
  · simp [stoppedProcess,Set.indicator_of_notMem hEω]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (F : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M F P)
  (hc : ∀ ω, Continuous (fun t => M t ω)) (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)

include hM hc hτ

lemma continuousLocal_raw_stopped_integrable (t : ℝ≥0) : Integrable (stoppedProcess M τ t) P := by
  have hT : IsStoppingTime F (fun ω => min (τ ω) (t : WithTop ℝ≥0)) :=
    hτ.min (isStoppingTime_const F t)
  have hi := (continuousBoundedStopping_integral P F M hM (Eventually.of_forall hc)
    (fun ω => min (τ ω) (t : WithTop ℝ≥0)) hT t (fun ω => min_le_right _ _)).1
  convert hi using 1
  funext ω
  exact continuousLocal_stopped_cap_value M τ t ω

/-- Actual conditional martingale identities follow from bounded optional
expectations of derived past-event increment martingales. The stopping time
may be unbounded or infinite; every process value uses the actual finite cap. -/
theorem continuousLocal_raw_stopped_martingale : Martingale (stoppedProcess M τ) F P := by
  have hadapt := hM.stronglyAdapted.stoppedProcess hc hτ
  have hi := continuousLocal_raw_stopped_integrable P F M hM hc τ hτ
  refine ⟨hadapt,?_⟩
  intro s t hst
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hi t)
  · intro E _ _
    exact (hi s).integrableOn
  · intro E hE _
    let Y : ℝ≥0 → Ω → ℝ := fun u => E.indicator (fun ω => M u ω-M (min u s) ω)
    have hY : Martingale Y F P := continuousLocal_past_event_increment_martingale hM s E hE
    have hYcont (ω : Ω) : Continuous (fun u => Y u ω) := by
      by_cases hω : ω ∈ E
      · convert (hc ω).sub ((hc ω).comp (continuous_id.min
          (continuous_const : Continuous (fun _ : ℝ≥0 => s)))) using 1
        funext u
        simp [Y,hω]
      · simpa only [Y,Set.indicator_of_notMem hω] using
          (continuous_const : Continuous (fun _ : ℝ≥0 => (0 : ℝ)))
    have hT : IsStoppingTime F (fun ω => min (τ ω) (t : WithTop ℝ≥0)) :=
      hτ.min (isStoppingTime_const F t)
    have hOptional := (continuousBoundedStopping_integral P F Y hY (Eventually.of_forall hYcont)
      (fun ω => min (τ ω) (t : WithTop ℝ≥0)) hT t (fun ω => min_le_right _ _)).2
    have h0 : Y 0=(fun _ => (0 : ℝ)) := by
      funext ω
      simp [Y]
    rw [h0] at hOptional
    simp only [integral_zero] at hOptional
    have he : (∫ ω in E, (stoppedProcess M τ t ω-stoppedProcess M τ s ω) ∂P)=0 := by
      rw [← integral_indicator (F.le s E hE)]
      convert hOptional using 1
      apply integral_congr_ae
      apply Eventually.of_forall
      intro ω
      rw [← continuousLocal_stopped_past_event_identity M τ s t hst E ω]
      exact continuousLocal_stopped_cap_value Y τ t ω
    rw [integral_sub (hi t).integrableOn (hi s).integrableOn] at he
    linarith
  · exact (hadapt s).aestronglyMeasurable

end
end ProSto.Martingales
