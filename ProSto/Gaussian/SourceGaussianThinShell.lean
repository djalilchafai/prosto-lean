import ProSto.Gaussian.CochranChiSquareMean
import ProSto.Gaussian.GaussianExerciseMomentsScalar

/-! Gaussian thin-shell concentration around radius √n in the footnote at
`ch-gaussiennes.tex`, lines 298–301. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace ProSto.Gaussian

private theorem stdNormalSquare_memLp : MemLp (fun x : ℝ => x ^ 2) 2 (gaussianReal 0 1) := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
  simpa [← pow_mul] using gaussianExerciseMoments_integrable 0 1 4

private theorem stdNormalSquare_variance : Var[fun x : ℝ => x ^ 2; gaussianReal 0 1] = 2 := by
  have h₂ := wick_gaussianReal_even_moment 1 1
  have h₄ := wick_gaussianReal_even_moment 1 2
  norm_num [Nat.doubleFactorial] at h₂ h₄
  rw [variance_eq_sub stdNormalSquare_memLp]
  simp only [Pi.pow_apply, ← pow_mul]
  norm_num [h₂, h₄]

/-- For any positive dimension, the probability outside the radial shell of
half-width r about √n is at most 2/r², uniformly in dimension. -/
theorem stdGaussian_thin_shell (n : ℕ) (hn : 0 < n) {r : ℝ} (hr : 0 < r) :
    stdGaussian (EuclideanSpace ℝ (Fin n)) {x | r ≤ |‖x‖ - Real.sqrt n|} ≤
      ENNReal.ofReal (2 / r ^ 2) := by
  let P := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
  let S := fun z : Fin n → ℝ => ∑ i, z i ^ 2
  have hsum : MemLp S 2 P := memLp_finsetSum _ (fun i _ =>
    stdNormalSquare_memLp.comp_measurePreserving (measurePreserving_eval _ i))
  have hmean : (∫ z, S z ∂P) = n := by
    rw [← integral_id_chiSquareLaw, chiSquareLaw_eq_product_sum_squares,
      integral_map hsum.aemeasurable (by fun_prop)]
  have hvar : Var[S; P] = 2 * n := by
    have h := variance_sum_pi (ι := Fin n) (fun _ => stdNormalSquare_memLp)
    rw [show S = ∑ i : Fin n, (fun z : Fin n → ℝ => z i ^ 2) by
      funext z; simp [S, Finset.sum_apply]]
    simpa [P, stdNormalSquare_variance, mul_comm] using h
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs := Real.sqrt_pos.mpr hn'
  have htail := meas_ge_le_variance_div_sq hsum (mul_pos hr hs)
  rw [hvar, hmean, mul_pow, Real.sq_sqrt hn'.le,
    show 2 * (n : ℝ) / (r ^ 2 * n) = 2 / r ^ 2 by field_simp] at htail
  rw [← map_pi_eq_stdGaussian, Measure.map_apply (by fun_prop) (by measurability)]
  refine (measure_mono (μ := P) ?_).trans htail
  intro z hz
  let x := WithLp.toLp 2 z
  change r ≤ |‖x‖ - Real.sqrt n| at hz
  change r * Real.sqrt n ≤ |S z - n|
  have hnorm : S z = ‖x‖ ^ 2 := by simp [S, x, EuclideanSpace.real_norm_sq_eq]
  rw [hnorm, show ‖x‖ ^ 2 - (n : ℝ) = (‖x‖ - Real.sqrt n) * (‖x‖ + Real.sqrt n) by
    nlinarith [Real.sq_sqrt hn'.le], abs_mul,
    abs_of_nonneg (show 0 ≤ ‖x‖ + Real.sqrt n by positivity)]
  exact mul_le_mul hz (by linarith [norm_nonneg x]) hs.le (abs_nonneg _)

/-- Every fixed relative shell around √n captures asymptotically full mass. -/
theorem stdGaussian_relative_thin_shell {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n : ℕ => stdGaussian (EuclideanSpace ℝ (Fin n))
      {x | ε * Real.sqrt n ≤ |‖x‖ - Real.sqrt n|}) Filter.atTop (nhds 0) := by
  have hlim := ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat (2 / ε ^ 2 : ℝ))
  rw [ENNReal.ofReal_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall (fun _ => bot_le)) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have h := stdGaussian_thin_shell n hn (mul_pos hε (Real.sqrt_pos.mpr hpos))
  simpa only [mul_pow, Real.sq_sqrt hpos.le, div_div] using h

end ProSto.Gaussian
