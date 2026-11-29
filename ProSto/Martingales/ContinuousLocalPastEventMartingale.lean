import ProSto.Martingales.ContinuousLocalSourceDeterministicStop
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

/-! Actual past-event tests of a martingale restarted after a deterministic
time. This generic ingredient turns bounded optional expectation identities
into original-filtration conditional identities. No Gaussian law is used. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {M X : ℝ≥0 → Ω → ℝ}

lemma continuousLocal_martingale_past_indicator (hX : Martingale X F P) (s : ℝ≥0)
    (hz : ∀ t, t ≤ s → X t=(fun _ => (0 : ℝ))) (E : Set Ω) (hE : MeasurableSet[F s] E) :
    Martingale (fun t => E.indicator (X t)) F P := by
  have hadapt : StronglyAdapted F (fun t => E.indicator (X t)) := by
    intro t
    change StronglyMeasurable[F t] (E.indicator (X t))
    by_cases ht : t ≤ s
    · rw [hz t ht]
      convert (stronglyMeasurable_const : StronglyMeasurable[F t] (fun _ : Ω => (0 : ℝ))) using 1
      funext ω
      simp
    · exact (hX.stronglyMeasurable t).indicator (F.mono (le_of_not_ge ht) E hE)
  refine ⟨hadapt,?_⟩
  intro r t hrt
  change P[E.indicator (X t) | F r] =ᵐ[P] E.indicator (X r)
  by_cases hsr : s ≤ r
  · have hEr : MeasurableSet[F r] E := F.mono hsr E hE
    apply (condExp_indicator (hX.integrable t) hEr).trans
    filter_upwards [hX.condExp_ae_eq hrt] with ω hω
    by_cases hωE : ω ∈ E <;> simp [Set.indicator_apply,hωE,hω]
  · have hrs : r ≤ s := le_of_not_ge hsr
    by_cases hts : t ≤ s
    · rw [hz t hts,hz r hrs]
      simp
    · have hst : s ≤ t := le_of_not_ge hts
      have hCE : P[E.indicator (X t) | F s] =ᵐ[P] (fun _ => (0 : ℝ)) := by
        apply (condExp_indicator (hX.integrable t) hE).trans
        filter_upwards [hX.condExp_ae_eq hst] with ω hω
        rw [hz s le_rfl] at hω
        simp [Set.indicator_apply,hω]
      calc
        P[E.indicator (X t) | F r] =ᵐ[P] P[P[E.indicator (X t) | F s] | F r] :=
          (condExp_condExp_of_le (F.mono hrs) (F.le s)).symm
        _ =ᵐ[P] P[(fun _ : Ω => (0 : ℝ)) | F r] := condExp_congr_ae hCE
        _ =ᵐ[P] E.indicator (X r) := by rw [hz r hrs]; simp

/-- The actual increment after deterministic time s is a martingale, even
when multiplied by an event known at s. The earlier values vanish exactly. -/
theorem continuousLocal_past_event_increment_martingale (hM : Martingale M F P)
    (s : ℝ≥0) (E : Set Ω) (hE : MeasurableSet[F s] E) :
    Martingale (fun t => E.indicator (fun ω => M t ω-M (min t s) ω)) F P := by
  have hX : Martingale (fun t ω => M t ω-M (min t s) ω) F P :=
    hM.sub (continuousSourceMartingale_deterministic_stop hM s)
  apply continuousLocal_martingale_past_indicator hX s ?_ E hE
  intro t hts
  funext ω
  simp [min_eq_left hts]

end
end ProSto.Martingales
