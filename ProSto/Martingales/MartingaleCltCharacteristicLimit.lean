import ProSto.Martingales.MartingaleCltCompensatedLimit
import ProSto.Martingales.MartingaleCltDampingLimit

/-! Active `tlcmart`: the compensated exponential's terminal integral has
the same limit as the original characteristic function, by the actual L1
damping error. No characteristic-function limit is an input. -/
open MeasureTheory Filter
open scoped ENNReal Topology ProbabilityTheory
set_option autoImplicit false
noncomputable section
namespace ProSto.Martingales
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]

theorem martingaleCltCompensatedExponential_factor
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (t : ℝ) (n : ℕ) (ω : Ω) :
    martingaleCltCompensatedExponential P ℱ X t n ω =
      Complex.exp ((t*martingaleCltPrefix (fun k => X k ω) n : ℝ)*Complex.I) *
        (martingaleCltDamping t (martingaleCltPrefix
          (fun k => martingaleCltConditionalVariance P ℱ X k ω) n) : ℂ) := by
  rw [martingaleCltCompensatedExponential,martingaleCltDamping,Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem martingaleCltCompensatedExponential_error_norm
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (t : ℝ) (n : ℕ) (ω : Ω) :
    ‖Complex.exp ((t*martingaleCltPrefix (fun k => X k ω) n : ℝ)*Complex.I) -
      martingaleCltCompensatedExponential P ℱ X t n ω‖ =
      ‖martingaleCltDamping t (martingaleCltPrefix
        (fun k => martingaleCltConditionalVariance P ℱ X k ω) n)-1‖ := by
  rw [martingaleCltCompensatedExponential_factor]
  let z := Complex.exp ((t*martingaleCltPrefix (fun k => X k ω) n : ℝ)*Complex.I)
  let d := martingaleCltDamping t (martingaleCltPrefix
    (fun k => martingaleCltConditionalVariance P ℱ X k ω) n)
  change ‖z-z*(d : ℂ)‖ = ‖d-1‖
  have he : z-z*(d : ℂ) = z*(1-(d : ℂ)) := by ring
  rw [he,norm_mul]
  have hz : ‖z‖ = 1 := by dsimp [z]; rw [Complex.norm_exp]; simp
  rw [hz,one_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real]
  exact norm_sub_rev _ _

theorem martingaleClt_characteristic_integral_limit
    (ℱ : ℕ → Filtration ℕ mΩ) (X : ℕ → ℕ → Ω → ℝ)
    (hXs : ∀ n j, StronglyMeasurable[ℱ n (j+1)] (X n j))
    (hX2 : ∀ n j, MemLp (X n j) 2 P)
    (hmean : ∀ n j, P[X n j | ℱ n j] =ᵐ[P] 0)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ n, ∀ᵐ ω ∂P, martingaleCltArrayVariance P ℱ X n ω ≤ C)
    (hV : TendstoInMeasure P (martingaleCltArrayVariance P ℱ X) atTop (fun _ => 1))
    (hL : ∀ δ : ℝ, 0 < δ → Tendsto
      (fun n => ∫ ω, martingaleCltArrayLindeberg P ℱ X δ n ω ∂P) atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n => ∫ ω, Complex.exp
      ((t*martingaleCltPrefix (fun k => X n k ω) n : ℝ)*Complex.I) ∂P)
      atTop (𝓝 (Complex.exp (-((t^2/2 : ℝ) : ℂ)))) := by
  have hcomp := martingaleClt_compensated_terminal_tendsto P ℱ X hXs hX2 hmean C hC hbound hL t
  have hVm (n : ℕ) : Measurable (martingaleCltArrayVariance P ℱ X n) := by
    unfold martingaleCltArrayVariance martingaleCltPrefix
    apply Finset.measurable_sum
    intro j _
    exact (stronglyMeasurable_condExp.mono ((ℱ n).le j)).measurable
  have hdamp := martingaleCltDamping_L1_tendsto P _ hVm hV C hbound t
  let u := fun n => ∫ ω, Complex.exp
    ((t*martingaleCltPrefix (fun k => X n k ω) n : ℝ)*Complex.I) ∂P
  let v := fun n => ∫ ω, martingaleCltCompensatedExponential P (ℱ n) (X n) t n ω ∂P
  have herror : ∀ n, ‖u n-v n‖ ≤ ∫ ω,
      ‖martingaleCltDamping t (martingaleCltArrayVariance P ℱ X n ω)-1‖ ∂P := by
    intro n
    have hSm := (martingaleClt_prefix_measurable (ℱ n) (X n) (hXs n) n).mono ((ℱ n).le n) le_rfl
    have hUi : Integrable (fun ω => Complex.exp
        ((t*martingaleCltPrefix (fun k => X n k ω) n : ℝ)*Complex.I)) P := by
      have hm : Measurable (fun ω => Complex.exp
          ((t*martingaleCltPrefix (fun k => X n k ω) n : ℝ)*Complex.I)) := by fun_prop
      apply memLp_one_iff_integrable.mp (MemLp.of_bound (p := (1 : ℝ≥0∞)) hm.aestronglyMeasurable 1 _)
      exact .of_forall fun ω => by rw [Complex.norm_exp]; simp
    have hYi := martingaleCltCompensatedExponential_integrable P (ℱ n) (X n) (hXs n) n C t (hbound n) n le_rfl
    change ‖(∫ ω, _ ∂P)-(∫ ω, _ ∂P)‖ ≤ _
    rw [← integral_sub hUi hYi]
    apply (norm_integral_le_integral_norm _).trans_eq
    exact integral_congr_ae (.of_forall (martingaleCltCompensatedExponential_error_norm P (ℱ n) (X n) t n))
  have hnorm : Tendsto (fun n => ‖u n-v n‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdamp (fun _ => norm_nonneg _) herror
  have hdiff : Tendsto (fun n => u n-v n) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [sub_zero] using hnorm
  simpa only [u,v,sub_add_cancel,zero_add] using hdiff.add hcomp

end ProSto.Martingales
