import ProSto.Martingales.MartingaleCltConditionalRemainder

/-! Active `tlcmart`: conditional characteristic expansion for the actual
martingale increment. Centering and variance terms are derived by conditional
linearity and real-to-complex continuous linear maps. -/
open MeasureTheory Filter
open scoped ENNReal Topology ProbabilityTheory
set_option autoImplicit false
noncomputable section
namespace ProSto.Martingales
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]

theorem martingaleClt_conditional_characteristic_expansion
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hXm : ∀ k, Measurable (X k)) (hX2 : ∀ k, MemLp (X k) 2 P)
    (hmean : ∀ k, P[X k | ℱ k] =ᵐ[P] 0) (t : ℝ) (k : ℕ) :
    P[(fun ω => Complex.exp ((t*X k ω : ℝ)*Complex.I)) | ℱ k] =ᵐ[P]
      fun ω => 1 - ((t^2/2 : ℝ) : ℂ) * (martingaleCltConditionalVariance P ℱ X k ω : ℂ) +
        martingaleCltConditionalRemainder P ℱ X t k ω := by
  let U : Ω → ℂ := fun ω => (X k ω : ℂ)
  let W : Ω → ℂ := fun ω => ((X k ω)^2 : ℝ)
  let c : ℂ := (t : ℂ)*Complex.I
  let a : ℂ := ((t^2/2 : ℝ) : ℂ)
  let G : Ω → ℂ := (fun _ => 1) + c • U - a • W
  let E : Ω → ℂ := fun ω => Complex.exp ((t*X k ω : ℝ)*Complex.I)
  have hUi : Integrable U P := Complex.ofRealCLM.integrable_comp ((hX2 k).integrable (by norm_num))
  have hWi : Integrable W P := Complex.ofRealCLM.integrable_comp (hX2 k).integrable_sq
  have hGi : Integrable G P := ((integrable_const (1 : ℂ)).add (hUi.smul c)).sub (hWi.smul a)
  have hR := martingaleCltCharacteristicRemainder_integrable P (X k) (hXm k) (hX2 k) t
  have he : E = G + (fun ω => martingaleCltCharacteristicRemainder t (X k ω)) := by
    funext ω
    simp only [E,G,U,W,c,a,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      martingaleCltCharacteristicRemainder,Complex.ofReal_mul]
    ring
  have hEi : Integrable E P := he ▸ hGi.add hR
  have hU : P[U | ℱ k] =ᵐ[P] 0 := by
    have hh := Complex.ofRealCLM.comp_condExp_comm ((hX2 k).integrable (by norm_num)) (m := ℱ k)
    filter_upwards [hh,hmean k] with ω hω hzω
    change ((P[X k | ℱ k] ω : ℝ) : ℂ) = P[U | ℱ k] ω at hω
    rw [← hω,hzω]
    simp
  have hW : P[W | ℱ k] =ᵐ[P]
      fun ω => (martingaleCltConditionalVariance P ℱ X k ω : ℂ) := by
    exact (Complex.ofRealCLM.comp_condExp_comm (hX2 k).integrable_sq (m := ℱ k)).symm
  have hG : P[G | ℱ k] =ᵐ[P]
      fun ω => 1-a*(martingaleCltConditionalVariance P ℱ X k ω : ℂ) := by
    have hadd := condExp_add (integrable_const (1 : ℂ)) (hUi.smul c) (ℱ k)
    have hsub := condExp_sub ((integrable_const (1 : ℂ)).add (hUi.smul c)) (hWi.smul a) (ℱ k)
    have hc := condExp_const (μ := P) (ℱ.le k) (1 : ℂ)
    filter_upwards [hadd,hsub,condExp_smul c U (ℱ k),condExp_smul a W (ℱ k),hU,hW]
      with ω haddω hsubω hcω haω huω hwω
    change P[(fun _ : Ω => (1 : ℂ)) + c • U - a • W | ℱ k] ω = _
    rw [hsubω]
    simp only [Pi.sub_apply]
    rw [haddω]
    simp only [Pi.add_apply]
    rw [hcω,haω]
    simp only [Pi.smul_apply,smul_eq_mul,huω,Pi.zero_apply,mul_zero,add_zero,hwω,hc]
  have hdiff : (fun ω => martingaleCltCharacteristicRemainder t (X k ω)) = E-G := by
    rw [he]
    abel
  have hr := condExp_sub hEi hGi (ℱ k)
  unfold martingaleCltConditionalRemainder
  rw [hdiff]
  filter_upwards [hr,hG] with ω hrω hgω
  change P[E | ℱ k] ω = _
  rw [hrω]
  simp only [Pi.sub_apply,hgω,a]
  ring

end ProSto.Martingales
