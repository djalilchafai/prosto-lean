import ProSto.Martingales.MartingaleCltInitialValueReduction
import ProSto.Martingales.MartingaleCltBoundedVarianceSquares

/-! Active `tlcm-trunc`, ch-martingales.tex:2951–3003. Part (a) constructs
the actual localized normalized original increments and transfers any CLT
for their sums back to M_n/sigma_n. Part (b) proves the actual expected sum
of squared conditional variances tends to zero under the stated alternative.
This module does not claim the main `tlcmart` characteristic-function proof. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Martingales
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]

theorem tlcm_trunc_localization_original_source
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ P)
    (hL2 : ∀ k, MemLp (M k) 2 P) (σ : ℕ → ℝ) (hs : ∀ n, 0 < σ n)
    (hσ : Tendsto σ atTop atTop)
    (hV : TendstoInMeasure P (fun n ω => obliqueBracket ℱ P M n ω/(σ n)^2)
      atTop (fun _ => 1))
    (hL : ∀ δ : ℝ, 0 < δ → TendstoInMeasure P
      (martingaleCltOriginalLindeberg P ℱ M σ δ) atTop (0 : Ω → ℝ)) :
    let X := martingaleCltNormalizedIncrement M σ
    let Y := fun n => martingaleCltLocalizedIncrement P ℱ (X n) 2
    (∀ n k, StronglyMeasurable[ℱ (k+1)] (Y n k)) ∧
    (∀ n k, MemLp (Y n k) 2 P) ∧
    (∀ n k, P[Y n k | ℱ k] =ᵐ[P] 0) ∧
    (∀ n, ∀ᵐ ω ∂P, 0 ≤ martingaleCltArrayVariance P (fun _ => ℱ) Y n ω ∧
      martingaleCltArrayVariance P (fun _ => ℱ) Y n ω ≤ 2) ∧
    TendstoInMeasure P (martingaleCltArrayVariance P (fun _ => ℱ) Y) atTop (fun _ => 1) ∧
    (∀ δ : ℝ, 0 < δ → Tendsto
      (fun n => ∫ ω, martingaleCltArrayLindeberg P (fun _ => ℱ) Y δ n ω ∂P) atTop (𝓝 0)) ∧
    (TendstoInDistribution (fun n ω => martingaleCltPrefix (fun k => Y n k ω) n)
      atTop id (fun _ => P) (gaussianReal 0 1) →
      TendstoInDistribution (fun n ω => M n ω/σ n) atTop id (fun _ => P) (gaussianReal 0 1)) := by
  dsimp only
  let X := martingaleCltNormalizedIncrement M σ
  let Y := fun n => martingaleCltLocalizedIncrement P ℱ (X n) 2
  have hXm := martingaleCltNormalized_measurable P ℱ M hM σ
  have hX2 := martingaleCltNormalized_memLp P M hL2 σ
  have hVX : TendstoInMeasure P (martingaleCltArrayVariance P (fun _ => ℱ) X)
      atTop (fun _ => 1) :=
    hV.congr (fun n => (martingaleCltNormalized_total_variance P ℱ M σ n).symm) .rfl
  have hLX (δ : ℝ) (hδ : 0 < δ) : TendstoInMeasure P
      (martingaleCltArrayLindeberg P (fun _ => ℱ) X δ) atTop (0 : Ω → ℝ) :=
    (hL δ hδ).congr (fun n => (martingaleCltNormalized_lindeberg P ℱ M σ n (hs n) δ).symm) .rfl
  have hr := martingaleClt_localization_reduction P (fun _ => ℱ) X hXm hX2 hVX hLX 2 (by norm_num)
  refine ⟨?_,hr.2.1,?_,hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2.1,?_⟩
  · intro n k
    exact martingaleCltLocalizedIncrement_stronglyMeasurable P ℱ (X n) 2 k
      (martingaleCltNormalized_stronglyMeasurable P ℱ M hM σ n k)
  · intro n k
    exact martingaleCltLocalizedIncrement_mean_zero P ℱ (X n) 2 k
      ((hX2 n k).integrable (by norm_num))
      (martingaleCltNormalized_conditional_mean_zero P ℱ M hM σ n k)
  · intro hY
    apply martingaleClt_initial_value_distribution_reduction P ℱ M hM hL2 σ hσ
    apply martingaleClt_distribution_transfer_of_localization P
      (fun n ω => (M n ω-M 0 ω)/σ n)
      (fun n ω => martingaleCltPrefix (fun k => Y n k ω) n)
      (fun n => (((hM.stronglyMeasurable n).mono (ℱ.le n)).measurable.sub
        (((hM.stronglyMeasurable 0).mono (ℱ.le 0)).measurable)).div_const _ |>.aemeasurable)
      _ hY
    have hc := hr.2.2.2.2.2
    convert hc using 1
    funext n
    congr 1
    ext ω
    change ((M n ω-M 0 ω)/σ n ≠ martingaleCltPrefix (fun k => Y n k ω) n) ↔
      (martingaleCltPrefix (fun k => Y n k ω) n ≠ martingaleCltPrefix
        (fun k => martingaleCltNormalizedIncrement M σ n k ω) n)
    rw [martingaleCltNormalized_sum]
    exact ne_comm

theorem tlcm_trunc_variance_squares_original_source
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ P)
    (hL2 : ∀ k, MemLp (M k) 2 P) (σ : ℕ → ℝ) (C : ℝ)
    (hbound : ∀ n, ∀ᵐ ω ∂P,
      martingaleCltArrayVariance P (fun _ => ℱ) (martingaleCltNormalizedIncrement M σ) n ω ≤ C)
    (hL : ∀ δ : ℝ, 0 < δ → Tendsto (fun n => ∫ ω,
      martingaleCltArrayLindeberg P (fun _ => ℱ) (martingaleCltNormalizedIncrement M σ) δ n ω ∂P)
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, ∑ k ∈ Finset.range n,
      (martingaleCltConditionalVariance P ℱ (martingaleCltNormalizedIncrement M σ n) k ω)^2 ∂P)
      atTop (𝓝 0) := by
  have hC : 0 ≤ C := by
    obtain ⟨ω,hω⟩ := (hbound 0).exists
    simpa [martingaleCltArrayVariance,martingaleCltPrefix] using hω
  exact martingaleClt_bounded_variance_squares_tendsto P (fun _ => ℱ)
    (martingaleCltNormalizedIncrement M σ)
    (martingaleCltNormalized_measurable P ℱ M hM σ)
    (martingaleCltNormalized_memLp P M hL2 σ) C hC hbound hL

end ProSto.Martingales
