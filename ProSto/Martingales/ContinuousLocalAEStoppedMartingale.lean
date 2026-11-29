import ProSto.Martingales.ContinuousLocalRawStoppingMartingale

/-! Bounded optional expectations yield the stopped true-martingale property
under AE path continuity when actual stopped adaptation has been separately
proved. No completeness or raw-continuity premise is added. The adaptation
input is explicit: AE equality never supplies raw stopped measurability. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
open ProSto.Brownian
noncomputable section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (F : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℝ) (hM : Martingale M F P)
  (hc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω))
  (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)

include hM hc hτ

 theorem continuousLocal_ae_stopped_integrable (t : ℝ≥0) :
    Integrable (stoppedProcess M τ t) P := by
  have hT : IsStoppingTime F (fun ω => min (τ ω) (t : WithTop ℝ≥0)) :=
    hτ.min (isStoppingTime_const F t)
  have hi := (continuousBoundedStopping_integral P F M hM hc
    (fun ω => min (τ ω) (t : WithTop ℝ≥0)) hT t (fun ω => min_le_right _ _)).1
  convert hi using 1
  funext ω
  exact continuousLocal_stopped_cap_value M τ t ω

 theorem continuousLocal_ae_stopped_martingale
    (hadapt : StronglyAdapted F (stoppedProcess M τ)) :
    Martingale (stoppedProcess M τ) F P := by
  have hi := continuousLocal_ae_stopped_integrable P F M hM hc τ hτ
  refine ⟨hadapt,?_⟩
  intro s t hst
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hi t)
  · intro E _ _
    exact (hi s).integrableOn
  · intro E hE _
    let Y : ℝ≥0 → Ω → ℝ := fun u => E.indicator (fun ω => M u ω-M (min u s) ω)
    have hY : Martingale Y F P := continuousLocal_past_event_increment_martingale hM s E hE
    have hYcont : ∀ᵐ ω ∂P, Continuous (fun u => Y u ω) := by
      filter_upwards [hc] with ω hωcont
      by_cases hω : ω ∈ E
      · convert hωcont.sub (hωcont.comp (continuous_id.min
          (continuous_const : Continuous (fun _ : ℝ≥0 => s)))) using 1
        funext u
        simp [Y,hω]
      · simpa only [Y,Set.indicator_of_notMem hω] using
          (continuous_const : Continuous (fun _ : ℝ≥0 => (0 : ℝ)))
    have hT : IsStoppingTime F (fun ω => min (τ ω) (t : WithTop ℝ≥0)) :=
      hτ.min (isStoppingTime_const F t)
    have hOptional := (continuousBoundedStopping_integral P F Y hY hYcont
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
