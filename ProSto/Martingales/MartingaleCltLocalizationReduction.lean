import ProSto.Martingales.MartingaleCltLocalizationProbability
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! Concrete actual-array reduction for active `tlcm-trunc` (a). The
localized conditional variances, Lindeberg expectations, and probability of
modifying the sum are conclusions, derived from the original hypotheses. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Martingales
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]

def martingaleCltArrayVariance (ℱ : ℕ → Filtration ℕ mΩ) (X : ℕ → ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  martingaleCltPrefix (fun k => martingaleCltConditionalVariance P (ℱ n) (X n) k ω) n

def martingaleCltArrayLindeberg (ℱ : ℕ → Filtration ℕ mΩ) (X : ℕ → ℕ → Ω → ℝ)
    (δ : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  martingaleCltPrefix (fun k => martingaleCltConditionalTail P (ℱ n) (X n) δ k ω) n

theorem martingaleCltArrayLindeberg_nonneg_le_variance
    (ℱ : ℕ → Filtration ℕ mΩ) (X : ℕ → ℕ → Ω → ℝ)
    (hXm : ∀ n k, Measurable (X n k)) (hX2 : ∀ n k, MemLp (X n k) 2 P)
    (δ : ℝ) (n : ℕ) :
    ∀ᵐ ω ∂P, 0 ≤ martingaleCltArrayLindeberg P ℱ X δ n ω ∧
      martingaleCltArrayLindeberg P ℱ X δ n ω ≤ martingaleCltArrayVariance P ℱ X n ω := by
  have hn := ae_all_iff.mpr (martingaleCltConditionalTail_nonneg P (ℱ n) (X n) δ)
  have hl := ae_all_iff.mpr (martingaleCltConditionalTail_le_variance P (ℱ n) (X n) (hXm n) (hX2 n) δ)
  filter_upwards [hn,hl] with ω hnω hlω
  change 0 ≤ martingaleCltPrefix (fun k => martingaleCltConditionalTail P (ℱ n) (X n) δ k ω) n ∧
    martingaleCltPrefix (fun k => martingaleCltConditionalTail P (ℱ n) (X n) δ k ω) n ≤
      martingaleCltPrefix (fun k => martingaleCltConditionalVariance P (ℱ n) (X n) k ω) n
  exact ⟨Finset.sum_nonneg fun k _ => hnω k,Finset.sum_le_sum fun k _ => hlω k⟩

theorem martingaleClt_localization_reduction
    (ℱ : ℕ → Filtration ℕ mΩ) (X : ℕ → ℕ → Ω → ℝ)
    (hXm : ∀ n k, Measurable (X n k)) (hX2 : ∀ n k, MemLp (X n k) 2 P)
    (hV : TendstoInMeasure P (martingaleCltArrayVariance P ℱ X) atTop (fun _ => 1))
    (hL : ∀ δ : ℝ, 0 < δ →
      TendstoInMeasure P (martingaleCltArrayLindeberg P ℱ X δ) atTop (0 : Ω → ℝ))
    (C : ℝ) (hC : 1 < C) :
    let Y := fun n => martingaleCltLocalizedIncrement P (ℱ n) (X n) C
    (∀ n k, Measurable (Y n k)) ∧
    (∀ n k, MemLp (Y n k) 2 P) ∧
    (∀ n, ∀ᵐ ω ∂P, 0 ≤ martingaleCltArrayVariance P ℱ Y n ω ∧
      martingaleCltArrayVariance P ℱ Y n ω ≤ C) ∧
    TendstoInMeasure P (martingaleCltArrayVariance P ℱ Y) atTop (fun _ => 1) ∧
    (∀ δ : ℝ, 0 < δ → Tendsto
      (fun n => ∫ ω, martingaleCltArrayLindeberg P ℱ Y δ n ω ∂P) atTop (𝓝 0)) ∧
    Tendsto (fun n => P {ω | martingaleCltPrefix (fun k => Y n k ω) n ≠
      martingaleCltPrefix (fun k => X n k ω) n}) atTop (𝓝 0) := by
  dsimp only
  let Y := fun n => martingaleCltLocalizedIncrement P (ℱ n) (X n) C
  have hYm (n k : ℕ) : Measurable (Y n k) :=
    martingaleCltLocalizedIncrement_measurable P (ℱ n) (X n) C k (hXm n k)
  have hY2 (n k : ℕ) : MemLp (Y n k) 2 P :=
    martingaleCltLocalizedIncrement_memLp P (ℱ n) (X n) C k (hX2 n k)
  have hYV (n : ℕ) : ∀ᵐ ω ∂P, 0 ≤ martingaleCltArrayVariance P ℱ Y n ω ∧
      martingaleCltArrayVariance P ℱ Y n ω ≤ C :=
    martingaleCltLocalizedIncrement_total_variance_bound P (ℱ n) (X n) C (by linarith) (hX2 n) n
  refine ⟨hYm,hY2,hYV,?_,?_,?_⟩
  · exact martingaleClt_localized_variance_tendsto P _ _ hV C hC
      (fun n => martingaleCltLocalizedIncrement_total_variance_agrees P (ℱ n) (X n) C (hX2 n) n)
  · intro δ hδ
    have hYL : TendstoInMeasure P (martingaleCltArrayLindeberg P ℱ Y δ) atTop (0 : Ω → ℝ) := by
      apply martingaleClt_nonnegative_dominated_tendsto P _ _ (hL δ hδ)
      intro n
      filter_upwards [martingaleCltArrayLindeberg_nonneg_le_variance P ℱ Y hYm hY2 δ n,
        martingaleCltLocalizedIncrement_total_tail_le P (ℱ n) (X n) C δ (hXm n) (hX2 n) n]
        with ω hn hle
      exact ⟨hn.1,hle⟩
    apply martingaleClt_integral_tendsto_zero_of_bounded_in_probability P _ _ C _ hYL
    · intro n
      have hi : Integrable (martingaleCltArrayLindeberg P ℱ Y δ n) P :=
        by
          unfold martingaleCltArrayLindeberg martingaleCltPrefix
          exact integrable_finsetSum (Finset.range n) (fun k _ =>
            (integrable_condExp : Integrable (martingaleCltConditionalTail P (ℱ n) (Y n) δ k) P))
      exact hi.aestronglyMeasurable
    · intro n
      filter_upwards [martingaleCltArrayLindeberg_nonneg_le_variance P ℱ Y hYm hY2 δ n,hYV n]
        with ω hl hv
      rw [Real.norm_eq_abs,abs_of_nonneg hl.1]
      exact hl.2.trans hv.2
  · exact martingaleClt_change_probability_tendsto P _ _ _ hV C hC
      (fun n => martingaleCltLocalizedIncrement_sum_agrees P (ℱ n) (X n) C n)

/-- The explicit probabilistic replacement step in `tlcm-trunc` (a). -/
theorem martingaleClt_in_measure_sub_of_change_probability
    (S T : ℕ → Ω → ℝ)
    (hchange : Tendsto (fun n => P {ω | S n ω ≠ T n ω}) atTop (𝓝 0)) :
    TendstoInMeasure P (S-T) atTop (0 : Ω → ℝ) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hchange (fun _ => bot_le)
  intro n
  apply measure_mono
  intro ω hω heq
  simp only [Set.mem_ofPred_eq,Pi.sub_apply,Pi.zero_apply,sub_zero] at hω
  rw [heq,sub_self,norm_zero] at hω
  exact (not_le_of_gt hε) hω

theorem martingaleClt_distribution_transfer_of_localization
    (S T : ℕ → Ω → ℝ) (hSm : ∀ n, AEMeasurable (S n) P)
    (hchange : Tendsto (fun n => P {ω | S n ω ≠ T n ω}) atTop (𝓝 0))
    (hT : TendstoInDistribution T atTop id (fun _ => P) (gaussianReal 0 1)) :
    TendstoInDistribution S atTop id (fun _ => P) (gaussianReal 0 1) :=
  tendstoInDistribution_of_tendstoInMeasure_sub S id hT
    (martingaleClt_in_measure_sub_of_change_probability P S T hchange) hSm

end ProSto.Martingales
