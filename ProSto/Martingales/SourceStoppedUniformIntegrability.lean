import ProSto.Martingales.ClosedMartingaleSourceEquivalence
import Mathlib.Probability.Martingale.OptionalSampling

/-! Conditional Jensen for a UI family with a different history at each index,
then application at n ∧ T for the original stopping time. -/
open MeasureTheory
noncomputable section
namespace ProSto.Martingales

theorem source_ui_varying_conditional_expectations {Ω : Type*} {m : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (G : ℕ → MeasurableSpace Ω) (hG : ∀ n, G n ≤ m)
    (M : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (M n)) (hui : UniformIntegrable M 1 μ) :
    UniformIntegrable (fun n => μ[M n | G n]) 1 μ := by
  obtain ⟨ψ,hconvex,hcont,hnonneg,hψint,hmoment,hsuper⟩ :=
    uniformIntegrable_exists_real_valleePoussin_potential μ M hm hui
  have hlower : LowerSemicontinuousOn ψ Set.univ := by
    intro x _
    exact (hcont.lowerSemicontinuous.lowerSemicontinuousAt x).lowerSemicontinuousWithinAt _
  have hSigma (n : ℕ) : SigmaFinite (μ.trim (hG n)) := inferInstance
  have hI (n : ℕ) := (hui.memLp n).integrable le_rfl
  let Y := fun n => μ[M n | G n]
  have hmY (n : ℕ) : Measurable (Y n) := (stronglyMeasurable_condExp.mono (hG n)).measurable
  have hJ := valleePoussin_condExp_ae_le G hG hSigma M ψ hconvex hlower hI hψint
  have hiY (n : ℕ) : Integrable (fun ω => ψ (Y n ω)) μ :=
    integrable_condExp.mono_nonneg (hcont.comp_aestronglyMeasurable (hmY n).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => hnonneg _) (hJ n)
  have hbY (n : ℕ) : ∫ ω, ψ (Y n ω) ∂μ ≤ 1 :=
    (integral_valleePoussin_condExp_le G hG hSigma M ψ hconvex hlower hcont hnonneg hI hψint n).trans (hmoment n)
  exact uniformIntegrable_of_vanishing_real_tails Y hmY (fun _ => integrable_condExp)
    (valleePoussin_moment_bound_has_vanishing_real_tails Y ψ 1 hmY hnonneg hiY hbY (by norm_num) hsuper)

theorem source_stopped_martingale_ui {Ω : Type*} {m : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ m)
    (M : ℕ → Ω → ℝ) (hM : Martingale M F μ) (T : Ω → WithTop ℕ) (hT : IsStoppingTime F T)
    (hui : UniformIntegrable M 1 μ) :
    (∀ n : ℕ, stoppedProcess M T n =ᵐ[μ] μ[M n | ((isStoppingTime_const F n).min hT).measurableSpace]) ∧
    UniformIntegrable (stoppedProcess M T) 1 μ := by
  have he (n : ℕ) : stoppedProcess M T n =ᵐ[μ] μ[M n | ((isStoppingTime_const F n).min hT).measurableSpace] :=
    hM.stoppedValue_ae_eq_condExp_of_le_const ((isStoppingTime_const F n).min hT)
      (fun ω => min_le_left _ _)
  refine ⟨he, ?_⟩
  have hc := source_ui_varying_conditional_expectations μ
    (fun n => ((isStoppingTime_const F n).min hT).measurableSpace)
    (fun n => ((isStoppingTime_const F n).min hT).measurableSpace_le)
    M (fun n => ((hM.stronglyAdapted n).mono (F.le n)).measurable) hui
  exact hc.ae_eq fun n => (he n).symm

end ProSto.Martingales
