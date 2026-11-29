import ProSto.Martingales.MartingaleCltCompensatedStep
import ProSto.Martingales.MartingaleCltRemainderLimit

/-! Active `tlcmart`: telescope the actual compensated exponential, then
use the derived variance-square and conditional-remainder limits. -/
open MeasureTheory Filter
open scoped ENNReal Topology ProbabilityTheory
set_option autoImplicit false
noncomputable section
namespace ProSto.Martingales
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]

theorem martingaleClt_compensated_terminal_bound
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hXs : ∀ j, StronglyMeasurable[ℱ (j+1)] (X j)) (hX2 : ∀ j, MemLp (X j) 2 P)
    (hmean : ∀ j, P[X j | ℱ j] =ᵐ[P] 0) (n : ℕ) (C t : ℝ)
    (hV : ∀ᵐ ω ∂P, martingaleCltPrefix (fun j => martingaleCltConditionalVariance P ℱ X j ω) n ≤ C) :
    ‖(∫ ω, martingaleCltCompensatedExponential P ℱ X t n ω ∂P) -
      Complex.exp (-((t^2/2 : ℝ) : ℂ))‖ ≤ Real.exp ((t^2/2)*C) *
        (((t^2/2)^2*Real.exp ((t^2/2)*C)) *
          (∫ ω, ∑ k ∈ Finset.range n, (martingaleCltConditionalVariance P ℱ X k ω)^2 ∂P) +
          ∑ k ∈ Finset.range n, ∫ ω, ‖martingaleCltConditionalRemainder P ℱ X t k ω‖ ∂P) := by
  let y := fun k => ∫ ω, martingaleCltCompensatedExponential P ℱ X t k ω ∂P
  have hzero : y 0 = Complex.exp (-((t^2/2 : ℝ) : ℂ)) := by
    have he : martingaleCltCompensatedExponential P ℱ X t 0 =
        fun _ => Complex.exp (-((t^2/2 : ℝ) : ℂ)) := by
      funext ω
      simp [martingaleCltCompensatedExponential,martingaleCltPrefix]
    simp [y,he]
  have htel : y n - Complex.exp (-((t^2/2 : ℝ) : ℂ)) =
      ∑ k ∈ Finset.range n, (y (k+1)-y k) := by
    rw [Finset.sum_range_sub y n,hzero]
  change ‖y n-Complex.exp (-((t^2/2 : ℝ) : ℂ))‖ ≤ _
  rw [htel]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun k hk => martingaleClt_compensated_step_bound
    P ℱ X hXs hX2 hmean n C t hV k (Finset.mem_range.mp hk))).trans_eq
  have hi : (∫ ω, ∑ k ∈ Finset.range n, (martingaleCltConditionalVariance P ℱ X k ω)^2 ∂P) =
      ∑ k ∈ Finset.range n, ∫ ω, (martingaleCltConditionalVariance P ℱ X k ω)^2 ∂P :=
    integral_finsetSum _ (fun k hk => martingaleCltConditionalVariance_square_integrable
      P ℱ X n C hV k (Finset.mem_range.mp hk))
  rw [hi]
  simp only [Finset.mul_sum,mul_add,Finset.sum_add_distrib]

theorem martingaleClt_compensated_terminal_tendsto
    (ℱ : ℕ → Filtration ℕ mΩ) (X : ℕ → ℕ → Ω → ℝ)
    (hXs : ∀ n j, StronglyMeasurable[ℱ n (j+1)] (X n j))
    (hX2 : ∀ n j, MemLp (X n j) 2 P)
    (hmean : ∀ n j, P[X n j | ℱ n j] =ᵐ[P] 0)
    (C : ℝ) (hC : 0 ≤ C)
    (hV : ∀ n, ∀ᵐ ω ∂P, martingaleCltArrayVariance P ℱ X n ω ≤ C)
    (hL : ∀ δ : ℝ, 0 < δ → Tendsto
      (fun n => ∫ ω, martingaleCltArrayLindeberg P ℱ X δ n ω ∂P) atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n => ∫ ω, martingaleCltCompensatedExponential P (ℱ n) (X n) t n ω ∂P)
      atTop (𝓝 (Complex.exp (-((t^2/2 : ℝ) : ℂ)))) := by
  have hXm (n j : ℕ) : Measurable (X n j) := ((hXs n j).mono ((ℱ n).le (j+1))).measurable
  have hs := martingaleClt_bounded_variance_squares_tendsto P ℱ X hXm hX2 C hC hV hL
  have hr := martingaleCltConditionalRemainder_sum_tendsto P ℱ X hXm hX2 C hC hV hL t
  have hb := ((hs.const_mul ((t^2/2)^2*Real.exp ((t^2/2)*C))).add hr).const_mul (Real.exp ((t^2/2)*C))
  simp only [mul_zero,zero_add] at hb
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun _ => norm_nonneg _)
  intro n
  exact martingaleClt_compensated_terminal_bound P (ℱ n) (X n) (hXs n) (hX2 n) (hmean n) n C t (hV n)

end ProSto.Martingales
