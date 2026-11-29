import ProSto.Martingales.ContinuousLocalPastEventMartingale
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Genuine past-measurable bounded multipliers for restarted continuous-time
martingales. This is a generic simple-integral prerequisite for constructing
brackets, without a Gaussian or desired stochastic-integral contract. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
namespace ProSto.Martingales
noncomputable section

theorem continuousLocal_past_bounded_multiplier {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {X : ℝ≥0 → Ω → ℝ} (hX : Martingale X F P) (s : ℝ≥0)
    (hz : ∀ t, t ≤ s → X t=(fun _ => (0 : ℝ))) (C : Ω → ℝ)
    (hC : StronglyMeasurable[F s] C) (K : ℝ) (hb : ∀ᵐ ω ∂P, ‖C ω‖ ≤ K) :
    Martingale (fun t ω => C ω*X t ω) F P := by
  have hi (t : ℝ≥0) : Integrable (fun ω => C ω*X t ω) P :=
    (hX.integrable t).bdd_mul (hC.mono (F.le s)).aestronglyMeasurable hb
  have hadapt : StronglyAdapted F (fun t ω => C ω*X t ω) := by
    intro t
    change StronglyMeasurable[F t] (fun ω => C ω*X t ω)
    by_cases hts : t ≤ s
    · have he : (fun ω => C ω*X t ω)=(fun _ => (0 : ℝ)) := by
        funext ω
        rw [hz t hts]
        simp
      rw [he]
      exact stronglyMeasurable_const
    · exact (hC.mono (F.mono (le_of_not_ge hts))).mul (hX.stronglyMeasurable t)
  refine ⟨hadapt,?_⟩
  intro r t hrt
  change P[(fun ω => C ω*X t ω) | F r] =ᵐ[P] (fun ω => C ω*X r ω)
  by_cases hsr : s ≤ r
  · have hpull := condExp_mul_of_stronglyMeasurable_left (hC.mono (F.mono hsr)) (hi t) (hX.integrable t)
    exact hpull.trans ((hX.condExp_ae_eq hrt).mono (fun ω hω => congrArg (fun x => C ω*x) hω))
  · have hrs : r ≤ s := le_of_not_ge hsr
    by_cases hts : t ≤ s
    · have he : (fun ω => C ω*X t ω)=(fun _ => (0 : ℝ)) := by
        funext ω
        rw [hz t hts]
        simp
      have he' : (fun ω => C ω*X r ω)=(fun _ => (0 : ℝ)) := by
        funext ω
        rw [hz r hrs]
        simp
      rw [he,he']
      simp
    · have hst : s ≤ t := le_of_not_ge hts
      have hCE : P[(fun ω => C ω*X t ω) | F s] =ᵐ[P] (fun _ => (0 : ℝ)) := by
        apply (condExp_mul_of_stronglyMeasurable_left hC (hi t) (hX.integrable t)).trans
        filter_upwards [hX.condExp_ae_eq hst] with ω hω
        rw [hz s le_rfl] at hω
        simp [hω]
      calc
        _ =ᵐ[P] P[P[(fun ω => C ω*X t ω) | F s] | F r] :=
          (condExp_condExp_of_le (F.mono hrs) (F.le s)).symm
        _ =ᵐ[P] P[(fun _ => (0 : ℝ)) | F r] := condExp_congr_ae hCE
        _ =ᵐ[P] (fun ω => C ω*X r ω) := by rw [hz r hrs]; simp

end
end ProSto.Martingales
