import ProSto.Martingales.MartingaleCltConditionalRemainder
import ProSto.Martingales.MartingaleCltLocalizationReduction

/-! Active `tlcmart`: first n->infinity and then delta->zero, applied to
the proved actual conditional-characteristic remainder bound. -/
open MeasureTheory Filter
open scoped ENNReal Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Martingales

theorem martingaleClt_two_scale_squeeze (a : ℕ → ℝ) (L : ℝ → ℕ → ℝ)
    (D : ℝ) (hD : 0 ≤ D) (B : ℝ → ℝ)
    (hB : ∀ δ, 0 < δ → 0 ≤ B δ)
    (ha : ∀ n, 0 ≤ a n) (hLn : ∀ δ, 0 < δ → ∀ n, 0 ≤ L δ n)
    (hbound : ∀ δ, 0 < δ → δ ≤ 1 → ∀ n, a n ≤ D*δ+B δ*L δ n)
    (hL : ∀ δ, 0 < δ → Tendsto (L δ) atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ := min 1 (ε/(4*(D+1)))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  have hδone : δ ≤ 1 := min_le_left _ _
  have hdprod : δ*(4*(D+1)) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hb := hB δ hδ
  have heps : 0 < ε/(4*(B δ+1)) := div_pos hε (by positivity)
  have hsmall := (hL δ hδ).eventually (gt_mem_nhds heps)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hsmall
  refine ⟨N,fun n hn => ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (ha n)]
  have hlprod : L δ n*(4*(B δ+1)) < ε := (lt_div_iff₀ (by positivity)).mp (hN n hn)
  have hnzero := hLn δ hδ n
  have hab := hbound δ hδ hδone n
  nlinarith

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]

theorem martingaleCltConditionalRemainder_sum_tendsto
    (ℱ : ℕ → Filtration ℕ mΩ) (X : ℕ → ℕ → Ω → ℝ)
    (hXm : ∀ n k, Measurable (X n k)) (hX2 : ∀ n k, MemLp (X n k) 2 P)
    (C : ℝ) (hC : 0 ≤ C)
    (hV : ∀ n, ∀ᵐ ω ∂P, martingaleCltArrayVariance P ℱ X n ω ≤ C)
    (hL : ∀ δ : ℝ, 0 < δ → Tendsto
      (fun n => ∫ ω, martingaleCltArrayLindeberg P ℱ X δ n ω ∂P) atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n => ∑ k ∈ Finset.range n,
      ∫ ω, ‖martingaleCltConditionalRemainder P (ℱ n) (X n) t k ω‖ ∂P) atTop (𝓝 0) := by
  let D := (|t|^3*Real.exp |t|)*C
  let B := fun δ : ℝ => 2/δ^2+|t|/δ+t^2/2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  apply martingaleClt_two_scale_squeeze _ _ D hD B
    (fun δ hδ => by dsimp [B]; positivity)
    (fun n => Finset.sum_nonneg fun k _ => integral_nonneg fun ω => norm_nonneg _)
    (fun δ hδ n => ?_) (fun δ hδ hδone n => ?_) hL
  · apply integral_nonneg_of_ae
    exact (martingaleCltArrayLindeberg_nonneg_le_variance P ℱ X hXm hX2 δ n).mono fun _ h => h.1
  · have hi : Integrable (martingaleCltArrayVariance P ℱ X n) P := by
      unfold martingaleCltArrayVariance martingaleCltPrefix
      exact integrable_finsetSum (Finset.range n) (fun _ _ => integrable_condExp)
    have hmean : (∫ ω, martingaleCltArrayVariance P ℱ X n ω ∂P) ≤ C := by
      simpa using integral_mono_ae hi (integrable_const C) (hV n)
    apply (martingaleCltConditionalRemainder_sum_bound P (ℱ n) (X n) (hXm n) (hX2 n)
      t δ hδ hδone n).trans
    have hmul := mul_le_mul_of_nonneg_left hmean
      (show 0 ≤ (|t|^3*Real.exp |t|)*δ by positivity)
    dsimp only [D,B,martingaleCltArrayVariance,martingaleCltArrayLindeberg] at hmul ⊢
    nlinarith

end ProSto.Martingales
