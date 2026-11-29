import ProSto.Martingales.MartingaleCltCompensatedExponential
import ProSto.Martingales.MartingaleCltVarianceCorrection
import ProSto.Martingales.MartingaleCltBoundedVarianceSquares
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Active `tlcmart`: the actual conditional expectation step for Y_k.
The predictable factor includes V_(k+1), an equivalent factorization of the
printed Y_k exp(a v_k); all bounds come from the actual terminal variance. -/
open MeasureTheory Filter
open scoped ENNReal Topology ProbabilityTheory
set_option autoImplicit false
noncomputable section
namespace ProSto.Martingales
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]

def martingaleCltCompensatedError (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (t : ℝ) (k : ℕ) (ω : Ω) : ℂ :=
  martingaleCltPredictableExponential P ℱ X t k ω *
    (1 - ((t^2/2 : ℝ) : ℂ)*(martingaleCltConditionalVariance P ℱ X k ω : ℂ) +
      martingaleCltConditionalRemainder P ℱ X t k ω -
      Complex.exp (-((t^2/2*martingaleCltConditionalVariance P ℱ X k ω : ℝ) : ℂ)))

theorem martingaleClt_compensated_step_identity
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hXs : ∀ j, StronglyMeasurable[ℱ (j+1)] (X j)) (hX2 : ∀ j, MemLp (X j) 2 P)
    (hmean : ∀ j, P[X j | ℱ j] =ᵐ[P] 0) (n : ℕ) (C t : ℝ)
    (hV : ∀ᵐ ω ∂P, martingaleCltPrefix (fun j => martingaleCltConditionalVariance P ℱ X j ω) n ≤ C)
    (k : ℕ) (hk : k < n) :
    Integrable (martingaleCltCompensatedError P ℱ X t k) P ∧
    (∫ ω, martingaleCltCompensatedExponential P ℱ X t (k+1) ω ∂P) -
      (∫ ω, martingaleCltCompensatedExponential P ℱ X t k ω ∂P) =
        ∫ ω, martingaleCltCompensatedError P ℱ X t k ω ∂P := by
  have hXm (j : ℕ) : Measurable (X j) := ((hXs j).mono (ℱ.le (j+1))).measurable
  let Z := martingaleCltPredictableExponential P ℱ X t k
  let E := fun ω => Complex.exp ((t*X k ω : ℝ)*Complex.I)
  have hZm := martingaleCltPredictableExponential_measurable P ℱ X hXs t k
  have hZa : AEStronglyMeasurable Z P := ((hZm.mono (ℱ.le k) le_rfl).stronglyMeasurable).aestronglyMeasurable
  have hZb := martingaleCltPredictableExponential_norm_bound P ℱ X n C t hV k hk
  have hEi : Integrable E P := martingaleClt_unit_exponential_integrable P X hXm t k
  have hZE : Integrable (fun ω => Z ω*E ω) P := hEi.bdd_mul hZa hZb
  have hZCE : Integrable (fun ω => Z ω*P[E | ℱ k] ω) P := integrable_condExp.bdd_mul hZa hZb
  have hpull := condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ)
    hZm.stronglyMeasurable hZE hEi
  have hnext : (∫ ω, martingaleCltCompensatedExponential P ℱ X t (k+1) ω ∂P) =
      ∫ ω, Z ω*P[E | ℱ k] ω ∂P := by
    calc
      _ = ∫ ω, Z ω*E ω ∂P := integral_congr_ae (.of_forall
        (martingaleCltCompensatedExponential_succ P ℱ X t k))
      _ = ∫ ω, P[(fun ω => Z ω*E ω) | ℱ k] ω ∂P := (integral_condExp (ℱ.le k)).symm
      _ = _ := integral_congr_ae hpull
  have hprev := martingaleCltCompensatedExponential_integrable P ℱ X hXs n C t hV k hk.le
  have he : martingaleCltCompensatedError P ℱ X t k =ᵐ[P]
      (fun ω => Z ω*P[E | ℱ k] ω)-martingaleCltCompensatedExponential P ℱ X t k := by
    filter_upwards [martingaleClt_conditional_characteristic_expansion P ℱ X hXm hX2 hmean t k]
      with ω hω
    simp only [Pi.sub_apply]
    rw [martingaleCltCompensatedExponential_prev]
    change Z ω*(1 - ((t^2/2 : ℝ) : ℂ)*(martingaleCltConditionalVariance P ℱ X k ω : ℂ) +
      martingaleCltConditionalRemainder P ℱ X t k ω - _) = Z ω*P[E | ℱ k] ω-Z ω*_
    rw [hω]
    ring
  refine ⟨(hZCE.sub hprev).congr he.symm,?_⟩
  rw [hnext,← integral_sub hZCE hprev]
  exact integral_congr_ae he.symm

theorem martingaleClt_compensated_step_bound
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hXs : ∀ j, StronglyMeasurable[ℱ (j+1)] (X j)) (hX2 : ∀ j, MemLp (X j) 2 P)
    (hmean : ∀ j, P[X j | ℱ j] =ᵐ[P] 0) (n : ℕ) (C t : ℝ)
    (hV : ∀ᵐ ω ∂P, martingaleCltPrefix (fun j => martingaleCltConditionalVariance P ℱ X j ω) n ≤ C)
    (k : ℕ) (hk : k < n) :
    ‖(∫ ω, martingaleCltCompensatedExponential P ℱ X t (k+1) ω ∂P) -
      (∫ ω, martingaleCltCompensatedExponential P ℱ X t k ω ∂P)‖ ≤
      Real.exp ((t^2/2)*C) *
        (((t^2/2)^2*Real.exp ((t^2/2)*C)) *
          (∫ ω, (martingaleCltConditionalVariance P ℱ X k ω)^2 ∂P) +
          ∫ ω, ‖martingaleCltConditionalRemainder P ℱ X t k ω‖ ∂P) := by
  have hid := martingaleClt_compensated_step_identity P ℱ X hXs hX2 hmean n C t hV k hk
  rw [hid.2]
  apply (norm_integral_le_integral_norm _).trans
  have hv2 := martingaleCltConditionalVariance_square_integrable P ℱ X n C hV k hk
  have hr : Integrable (fun ω => ‖martingaleCltConditionalRemainder P ℱ X t k ω‖) P :=
    integrable_condExp.norm
  let K := (t^2/2)^2*Real.exp ((t^2/2)*C)
  have hu := ((hv2.const_mul K).add hr).const_mul (Real.exp ((t^2/2)*C))
  have hbound : ∀ᵐ ω ∂P, ‖martingaleCltCompensatedError P ℱ X t k ω‖ ≤
      Real.exp ((t^2/2)*C) * (K*(martingaleCltConditionalVariance P ℱ X k ω)^2 +
        ‖martingaleCltConditionalRemainder P ℱ X t k ω‖) := by
    filter_upwards [martingaleCltConditionalVariance_nonneg P ℱ X k,
      martingaleCltConditionalVariance_le_total P ℱ X n k hk,hV,
      martingaleCltPredictableExponential_norm_bound P ℱ X n C t hV k hk] with ω hv hl ht hz
    unfold martingaleCltCompensatedError
    rw [norm_mul]
    have hb := martingaleCltVarianceCorrection_add_bound (t^2/2)
      (martingaleCltConditionalVariance P ℱ X k ω) C
      (martingaleCltConditionalRemainder P ℱ X t k ω) (by positivity) hv (hl.trans ht)
    simp only [Complex.ofReal_mul] at hb
    change _ ≤ K*(martingaleCltConditionalVariance P ℱ X k ω)^2+
      ‖martingaleCltConditionalRemainder P ℱ X t k ω‖ at hb
    simp only [Complex.ofReal_mul]
    exact mul_le_mul hz hb (norm_nonneg _) (Real.exp_pos _).le
  apply (integral_mono_ae hid.1.norm hu hbound).trans_eq
  rw [integral_const_mul]
  simp only [Pi.add_apply]
  rw [integral_add (hv2.const_mul K) hr,integral_const_mul]

end ProSto.Martingales
