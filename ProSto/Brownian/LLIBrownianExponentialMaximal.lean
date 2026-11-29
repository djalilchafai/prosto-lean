import ProSto.Brownian.BrownianMeasureCompletion
import ProSto.Brownian.ContinuousBoundedStoppingDyadic
import ProSto.Brownian.BrownianScalarExponentialMartingale
import ProSto.Brownian.BrownianNullAugmentedFiltration
import ProSto.Brownian.BmreflecSupremumReflection

/-! Source LLIMB: the continuous exponential-martingale maximal bound.
Actual level stopping plus derived bounded optional stopping proves the
bound; completion is constructed and removed, not added as a source premise. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

def lliBrownianDrift {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (α : ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ := B t ω - (α/2)*(t : ℝ)

lemma lli_exponential_maximal_complete {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (t : ℝ≥0) :
    P {ω | β ≤ pathSupremum (B := lliBrownianDrift B α) t ω} ≤
      ENNReal.ofReal (Real.exp (-α*β)) := by
  let F := scalarBrownianNaturalFiltration B hm
  let G := brownianNullAugmentedFiltration P F
  let Y := lliBrownianDrift B α
  let T := brownianLevelHittingTime Y β
  let S : Ω → ℝ≥0∞ := fun ω => min (T ω) (t : ℝ≥0∞)
  let M : ℝ≥0 → Ω → ℝ := fun r ω => Real.exp (α*B r ω - α^2*(r : ℝ)/2)
  have hGc : BrownianCompleteFiltration P G := brownianNullAugmentedFiltration_complete P F
  have hYadapt (r : ℝ≥0) : Measurable[G r] (Y r) :=
    ((bmprop_natural_adapted B hm r).mono
      (brownianNullAugmentedFiltration_base_le P F r) le_rfl).sub measurable_const
  have hYc : ∀ᵐ ω ∂P, Continuous (fun r => Y r ω) := by
    filter_upwards [hB.cont] with ω hω
    dsimp [Y, lliBrownianDrift]
    fun_prop
  have hT : IsStoppingTime G T := brownianLevelHittingTime_isStoppingTime P G hGc Y hYadapt hYc β
  have hS : IsStoppingTime G S := hT.min (isStoppingTime_const G t)
  have hM : Martingale M G P := brownianNullAugmentedFiltration_martingale P F M
    (scalarBrownian_exponential_martingale hB hm α)
  have hMc : ∀ᵐ ω ∂P, Continuous (fun r => M r ω) := by
    filter_upwards [hB.cont] with ω hω
    dsimp [M]
    fun_prop
  have hopt := continuousBoundedStopping_integral P G M hM hMc S hS t (fun ω => min_le_right _ _)
  have hM0 : (∫ ω, M 0 ω ∂P) = 1 := by
    have he : M 0 =ᵐ[P] fun _ => (1 : ℝ) := by
      filter_upwards [hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hz
      simp [M, hz]
    rw [integral_congr_ae he]
    simp
  let A : Set Ω := {ω | T ω ≤ (t : ℝ≥0∞)}
  have hA : MeasurableSet A := G.le t A (hT t)
  have hind : Integrable (A.indicator (fun _ : Ω => Real.exp (α*β))) P :=
    (integrable_const _).indicator hA
  have hle : A.indicator (fun _ : Ω => Real.exp (α*β)) ≤ᵐ[P]
      (fun ω => M (S ω).toNNReal ω) := by
    filter_upwards [hYc] with ω hc
    by_cases hω : ω ∈ A
    · have ht : T ω ≤ (t : ℝ≥0∞) := hω
      have hf : T ω ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top ht
      have hh := brownianLevelHittingTime_hit Y β ω hc hf
      rw [Set.indicator_of_mem hω]
      change Real.exp (α*β) ≤ Real.exp (α*B (min (T ω) t).toNNReal ω - α^2*((min (T ω) t).toNNReal : ℝ)/2)
      rw [min_eq_left ht]
      have he : α*B (T ω).toNNReal ω - α^2*((T ω).toNNReal : ℝ)/2 = α*β := by
        change B (T ω).toNNReal ω - (α/2)*((T ω).toNNReal : ℝ) = β at hh
        nlinarith
      rw [he]
    · rw [Set.indicator_of_notMem hω]
      exact (Real.exp_pos _).le
  have hi := integral_mono_ae hind hopt.1 hle
  rw [integral_indicator_const _ hA, hopt.2, hM0] at hi
  have hreal : (P A).toReal ≤ Real.exp (-α*β) := by
    have hh : (P A).toReal ≤ 1 / Real.exp (α*β) := by
      apply (le_div_iff₀ (Real.exp_pos _)).mpr
      exact hi
    have he : 1 / Real.exp (α*β) = Real.exp (-α*β) := by
      rw [one_div, ← Real.exp_neg]
      congr 1
      ring
    exact hh.trans_eq he
  have hmeasure : P A ≤ ENNReal.ofReal (Real.exp (-α*β)) :=
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
      (by simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using hreal)
  have hevent : {ω | β ≤ pathSupremum (B := Y) t ω} =ᵐ[P] A := by
    filter_upwards [hYc, hB.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hc hz
    have hY0 : Y 0 ω = 0 := by simp [Y, lliBrownianDrift, hz]
    exact propext (brownian_hit_le_iff_sup_of_zero Y β hβ.le ω t hc hY0).symm
  rw [measure_congr hevent]
  exact hmeasure

/-- The actual source maximal bound on an arbitrary probability space;
no completeness or everywhere continuity assumption is added. -/
theorem lli_brownian_exponential_maximal {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))
    (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (t : ℝ≥0) :
    P {ω | β ≤ pathSupremum (B := lliBrownianDrift B α) t ω} ≤
      ENNReal.ofReal (Real.exp (-α*β)) := by
  let : IsProbabilityMeasure P.completion := brownian_completion_isProbability P
  exact lli_exponential_maximal_complete P.completion B (brownian_completion_isBrownian P hB)
    (brownian_completion_eval_measurable P B hm) α β hα hβ t
end ProSto.Brownian
