import ProSto.Martingales.MartingaleCltConditionalTails
import ProSto.Martingales.DoobDecompositionBracket

/-! The active `tlcmart` source normalization: actual normalized increments,
telescoping row sums, conditional mean zero and the exact original oblique
bracket scaling. Source k=1,...,n is represented here by k=0,...,n-1. -/
open MeasureTheory
open scoped ENNReal ProbabilityTheory
set_option autoImplicit false
noncomputable section
namespace ProSto.Martingales
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

def martingaleCltNormalizedIncrement (M : ℕ → Ω → ℝ) (σ : ℕ → ℝ) (n k : ℕ) : Ω → ℝ :=
  fun ω => (M (k+1) ω-M k ω)/σ n

theorem martingaleCltNormalized_sum (M : ℕ → Ω → ℝ) (σ : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    martingaleCltPrefix (fun k => martingaleCltNormalizedIncrement M σ n k ω) n =
      (M n ω-M 0 ω)/σ n := by
  simp only [martingaleCltPrefix,martingaleCltNormalizedIncrement,← Finset.sum_div]
  rw [Finset.sum_range_sub (fun k => M k ω) n]

theorem martingaleCltNormalized_measurable (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ P) (σ : ℕ → ℝ) (n k : ℕ) :
    Measurable (martingaleCltNormalizedIncrement M σ n k) := by
  exact (((hM.stronglyMeasurable (k+1)).mono (ℱ.le (k+1))).measurable.sub
    (((hM.stronglyMeasurable k).mono (ℱ.le k)).measurable)).div_const _

theorem martingaleCltNormalized_memLp (P : Measure Ω) (M : ℕ → Ω → ℝ)
    (hL2 : ∀ k, MemLp (M k) 2 P) (σ : ℕ → ℝ) (n k : ℕ) :
    MemLp (martingaleCltNormalizedIncrement M σ n k) 2 P := by
  have he : martingaleCltNormalizedIncrement M σ n k = (σ n)⁻¹ • (M (k+1)-M k) := by
    funext ω
    simp only [martingaleCltNormalizedIncrement,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,div_eq_mul_inv]
    ring
  rw [he]
  exact ((hL2 (k+1)).sub (hL2 k)).const_smul ((σ n)⁻¹)

theorem martingaleCltNormalized_stronglyMeasurable (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ P) (σ : ℕ → ℝ) (n k : ℕ) :
    StronglyMeasurable[ℱ (k+1)] (martingaleCltNormalizedIncrement M σ n k) := by
  have he : martingaleCltNormalizedIncrement M σ n k = (σ n)⁻¹ • (M (k+1)-M k) := by
    funext ω
    simp only [martingaleCltNormalizedIncrement,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,div_eq_mul_inv]
    ring
  rw [he]
  exact ((hM.stronglyMeasurable (k+1)).sub
    ((hM.stronglyMeasurable k).mono (ℱ.mono (by omega)))).const_smul _

theorem martingaleCltNormalized_conditional_mean_zero (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ P)
    (σ : ℕ → ℝ) (n k : ℕ) :
    P[martingaleCltNormalizedIncrement M σ n k | ℱ k] =ᵐ[P] 0 := by
  have hd := condExp_sub (hM.integrable (k+1)) (hM.integrable k) (ℱ k)
  have hm := hM.condExp_ae_eq (show k ≤ k+1 by omega)
  have hs := condExp_of_stronglyMeasurable (ℱ.le k) (hM.stronglyMeasurable k) (hM.integrable k)
  have hzero : P[M (k+1)-M k | ℱ k] =ᵐ[P] 0 := by
    filter_upwards [hd,hm] with ω hdω hmω
    rw [hdω]
    simp only [Pi.sub_apply,hmω,hs,sub_self,Pi.zero_apply]
  have he : martingaleCltNormalizedIncrement M σ n k = (σ n)⁻¹ • (M (k+1)-M k) := by
    funext ω
    simp only [martingaleCltNormalizedIncrement,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,div_eq_mul_inv]
    ring
  rw [he]
  filter_upwards [condExp_smul ((σ n)⁻¹) (M (k+1)-M k) (ℱ k),hzero] with ω hω hzω
  rw [hω]
  simp [hzω]

/-- The normalized conditional variance is the actual original bracket
increment divided by sigma_n squared, with no limiting interface assumed. -/
theorem martingaleCltNormalized_variance (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (σ : ℕ → ℝ) (n k : ℕ) :
    martingaleCltConditionalVariance P ℱ (martingaleCltNormalizedIncrement M σ n) k =ᵐ[P]
      fun ω => obliqueBracketIncrement ℱ P M k ω/(σ n)^2 := by
  have he : (fun ω => (martingaleCltNormalizedIncrement M σ n k ω)^2) =
      ((σ n)^2)⁻¹ • (fun ω => (M (k+1) ω-M k ω)^2) := by
    funext ω
    simp only [martingaleCltNormalizedIncrement,Pi.smul_apply,smul_eq_mul,div_pow,div_eq_mul_inv]
    ring
  unfold martingaleCltConditionalVariance
  rw [he]
  filter_upwards [condExp_smul (((σ n)^2)⁻¹) (fun ω => (M (k+1) ω-M k ω)^2) (ℱ k)] with ω hω
  simpa [obliqueBracketIncrement,div_eq_mul_inv,mul_comm] using hω

theorem martingaleCltNormalized_total_variance (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (σ : ℕ → ℝ) (n : ℕ) :
    (fun ω => martingaleCltPrefix
      (fun k => martingaleCltConditionalVariance P ℱ (martingaleCltNormalizedIncrement M σ n) k ω) n) =ᵐ[P]
      fun ω => obliqueBracket ℱ P M n ω/(σ n)^2 := by
  have hall := ae_all_iff.mpr (martingaleCltNormalized_variance P ℱ M σ n)
  filter_upwards [hall] with ω hω
  simp only [martingaleCltPrefix,obliqueBracket,Finset.sum_apply,Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => hω k

theorem martingaleCltTailSquare_div (δ x s : ℝ) (hs : 0 < s) :
    martingaleCltTailSquare δ (x/s) = martingaleCltTailSquare (δ*s) x / s^2 := by
  have hiff : δ < |x/s| ↔ δ*s < |x| := by
    rw [abs_div,abs_of_pos hs,lt_div_iff₀ hs]
  unfold martingaleCltTailSquare
  by_cases h : δ*s < |x|
  · rw [ite_eq_left (hiff.mpr h),ite_eq_left h,div_pow]
  · rw [ite_eq_right (fun hδ => h (hiff.mp hδ)),ite_eq_right h,zero_div]

/-- Exact original Lindeberg expression (ii), before normalization. -/
def martingaleCltOriginalLindeberg (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (σ : ℕ → ℝ) (δ : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ k ∈ Finset.range n, P[(fun z => martingaleCltTailSquare (δ*σ n)
    (M (k+1) z-M k z)) | ℱ k] ω)/(σ n)^2

theorem martingaleCltNormalized_conditional_tail (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (σ : ℕ → ℝ) (n k : ℕ) (hs : 0 < σ n) (δ : ℝ) :
    martingaleCltConditionalTail P ℱ (martingaleCltNormalizedIncrement M σ n) δ k =ᵐ[P]
      fun ω => P[(fun z => martingaleCltTailSquare (δ*σ n) (M (k+1) z-M k z)) | ℱ k] ω /
        (σ n)^2 := by
  have he : (fun ω => martingaleCltTailSquare δ (martingaleCltNormalizedIncrement M σ n k ω)) =
      ((σ n)^2)⁻¹ • (fun ω => martingaleCltTailSquare (δ*σ n) (M (k+1) ω-M k ω)) := by
    funext ω
    rw [martingaleCltNormalizedIncrement,martingaleCltTailSquare_div δ _ _ hs]
    simp [div_eq_mul_inv,mul_comm]
  unfold martingaleCltConditionalTail
  rw [he]
  filter_upwards [condExp_smul (((σ n)^2)⁻¹)
    (fun ω => martingaleCltTailSquare (δ*σ n) (M (k+1) ω-M k ω)) (ℱ k)] with ω hω
  simpa [div_eq_mul_inv,mul_comm] using hω

theorem martingaleCltNormalized_lindeberg (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (σ : ℕ → ℝ) (n : ℕ) (hs : 0 < σ n) (δ : ℝ) :
    (fun ω => martingaleCltPrefix (fun k =>
      martingaleCltConditionalTail P ℱ (martingaleCltNormalizedIncrement M σ n) δ k ω) n) =ᵐ[P]
      martingaleCltOriginalLindeberg P ℱ M σ δ n := by
  have hall := ae_all_iff.mpr (fun k => martingaleCltNormalized_conditional_tail P ℱ M σ n k hs δ)
  filter_upwards [hall] with ω hω
  simp only [martingaleCltPrefix,martingaleCltOriginalLindeberg,Finset.sum_div]
  exact Finset.sum_congr rfl fun k _ => hω k

end ProSto.Martingales
