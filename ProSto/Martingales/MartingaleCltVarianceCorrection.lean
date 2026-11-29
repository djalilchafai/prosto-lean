import ProSto.Martingales.MartingaleCltCharacteristicRemainder

/-! Active `tlcmart`: the quadratic compensation error. This is the printed
second-order cancellation, after factoring at the next predictable variance. -/
set_option autoImplicit false
noncomputable section
namespace ProSto.Martingales

def martingaleCltVarianceCorrection (a v : ℝ) : ℂ :=
  1 - ((a*v : ℝ) : ℂ) - Complex.exp (-((a*v : ℝ) : ℂ))

theorem martingaleCltVarianceCorrection_bound (a v C : ℝ)
    (ha : 0 ≤ a) (hv : 0 ≤ v) (hvc : v ≤ C) :
    ‖martingaleCltVarianceCorrection a v‖ ≤ (a^2*Real.exp (a*C))*v^2 := by
  have ht := Complex.norm_exp_sub_sum_le_norm_mul_exp (-((a*v : ℝ) : ℂ)) 2
  have hp : (∑ j ∈ Finset.range 2, (-((a*v : ℝ) : ℂ))^j/(j.factorial : ℂ)) =
      1-((a*v : ℝ) : ℂ) := by
    norm_num [Finset.sum_range_succ]
    ring
  rw [hp] at ht
  have he : martingaleCltVarianceCorrection a v =
      -(Complex.exp (-((a*v : ℝ) : ℂ))-(1-((a*v : ℝ) : ℂ))) := by
    unfold martingaleCltVarianceCorrection
    ring
  rw [he,norm_neg]
  have hn : ‖-((a*v : ℝ) : ℂ)‖ = a*v := by
    simp only [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ha hv)]
  rw [hn] at ht
  apply ht.trans
  have hex : Real.exp (a*v) ≤ Real.exp (a*C) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hvc ha)
  calc
    (a*v)^2*Real.exp (a*v) ≤ (a*v)^2*Real.exp (a*C) :=
      mul_le_mul_of_nonneg_left hex (sq_nonneg _)
    _ = _ := by ring

theorem martingaleCltVarianceCorrection_add_bound (a v C : ℝ) (r : ℂ)
    (ha : 0 ≤ a) (hv : 0 ≤ v) (hvc : v ≤ C) :
    ‖1 - ((a*v : ℝ) : ℂ) + r - Complex.exp (-((a*v : ℝ) : ℂ))‖ ≤
      (a^2*Real.exp (a*C))*v^2+‖r‖ := by
  have he : 1 - ((a*v : ℝ) : ℂ) + r - Complex.exp (-((a*v : ℝ) : ℂ)) =
      martingaleCltVarianceCorrection a v+r := by
    unfold martingaleCltVarianceCorrection
    ring
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (martingaleCltVarianceCorrection_bound a v C ha hv hvc) le_rfl)

end ProSto.Martingales
