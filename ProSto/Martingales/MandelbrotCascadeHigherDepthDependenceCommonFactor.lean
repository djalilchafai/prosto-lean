import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance

/-! A common-factor obstruction with no second-moment premise. Any square
integrability used below is deduced from the hypothetical output independence. -/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace ProSto.Martingales

theorem mandelbrotCascade_commonFactor_nonindependent
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (C X Y : Ω → ℝ) (hmC : Measurable C) (hmX : Measurable X) (hmY : Measurable Y)
    (hC : Integrable C P) (hX : Integrable X P) (hY : Integrable Y P)
    (hXY : IndepFun X Y P) (hCXY : IndepFun C (fun ω => (X ω,Y ω)) P)
    (hmeanX : (∫ ω,X ω ∂P)=1) (hmeanY : (∫ ω,Y ω ∂P)=1)
    (hNC : ∀ r : ℝ, ¬ (C =ᵐ[P] fun _ => r)) :
    ¬ IndepFun (C*X) (C*Y) P := by
  intro hdep
  have hCX : IndepFun C X P := hCXY.comp measurable_id measurable_fst
  have hCY : IndepFun C Y P := hCXY.comp measurable_id measurable_snd
  have hCXint := hCX.integrable_mul hC hX
  have hCYint := hCY.integrable_mul hC hY
  have hprodint := hdep.integrable_mul hCXint hCYint
  have hsind : IndepFun (fun ω => (C ω)^2) (fun ω => X ω*Y ω) P :=
    hCXY.comp (show Measurable (fun c : ℝ => c^2) by fun_prop)
      (show Measurable (fun p : ℝ × ℝ => p.1*p.2) by fun_prop)
  have hxymean : (∫ ω,X ω*Y ω ∂P)=1 := by
    rw [hXY.integral_fun_mul_eq_mul_integral hmX.aestronglyMeasurable hmY.aestronglyMeasurable,
      hmeanX,hmeanY,mul_one]
  have hxyNZ : ¬ ((fun ω => X ω*Y ω) =ᵐ[P] 0) := by
    intro he
    have hh := integral_congr_ae he
    rw [hxymean] at hh
    norm_num at hh
  have hi : Integrable (fun ω => (C ω)^2*(X ω*Y ω)) P := by
    convert hprodint using 1
    funext ω
    simp only [Pi.mul_apply]
    ring
  have hCsq : Integrable (fun ω => (C ω)^2) P :=
    hsind.integrable_left_of_integrable_op (fun x y : ℝ => x*y) 1 (by norm_num)
      (fun x y => by simp [enorm_mul]) hi (hmC.pow_const 2).aestronglyMeasurable
      (hmX.mul hmY).aestronglyMeasurable hxyNZ
  have hC2 : MemLp C 2 P := (memLp_two_iff_integrable_sq hmC.aestronglyMeasurable).mpr hCsq
  have hmeansX : (∫ ω,C ω*X ω ∂P)=(∫ ω,C ω ∂P) := by
    rw [hCX.integral_fun_mul_eq_mul_integral hmC.aestronglyMeasurable hmX.aestronglyMeasurable,hmeanX,mul_one]
  have hmeansY : (∫ ω,C ω*Y ω ∂P)=(∫ ω,C ω ∂P) := by
    rw [hCY.integral_fun_mul_eq_mul_integral hmC.aestronglyMeasurable hmY.aestronglyMeasurable,hmeanY,mul_one]
  have hsq : (∫ ω,(C ω)^2 ∂P)=(∫ ω,C ω ∂P)^2 := by
    have hleft := hsind.integral_fun_mul_eq_mul_integral (hmC.pow_const 2).aestronglyMeasurable
      (hmX.mul hmY).aestronglyMeasurable
    rw [hxymean,mul_one] at hleft
    have hright := hdep.integral_fun_mul_eq_mul_integral
      (hmC.mul hmX).aestronglyMeasurable (hmC.mul hmY).aestronglyMeasurable
    simp only [Pi.mul_apply] at hright
    rw [hmeansX,hmeansY] at hright
    have he : (fun ω => (C ω)^2*(X ω*Y ω))=(fun ω => (C ω*X ω)*(C ω*Y ω)) := by
      funext ω
      ring
    rw [he,hright] at hleft
    simpa only [pow_two] using hleft.symm
  have hv : Var[C;P]=0 := by
    rw [variance_eq_sub hC2]
    simpa only [Pi.pow_apply,hsq,sub_self]
  exact hNC _ (ae_eq_integral_of_variance_eq_zero hC2 hv)

end ProSto.Martingales
