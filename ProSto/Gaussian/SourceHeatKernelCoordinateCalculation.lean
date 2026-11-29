import ProSto.Gaussian.HeatBorelKernelDerivatives

/-! The coordinate calculation behind “Calcul immédiat” in
`ch-gaussiennes.tex` line 535, for the equation on lines 462–471. -/

open MeasureTheory ProbabilityTheory

namespace ProSto.Gaussian

/-- With all coordinates except `i` held fixed, the kernel's first and second
derivatives at coordinate value `r` are the indicated Gaussian multiples. -/
theorem heat_kernel_single_coordinate_derivatives {n : ℕ} (t : ℝ) (ht : 0 < t)
    (x : Fin n → ℝ) (i : Fin n) (r : ℝ) :
    let g := fun q : ℝ => sourceHeatKernel n t (WithLp.toLp 2 (Function.update x i q))
    HasDerivAt g (-r / t * g r) r ∧
      HasDerivAt (deriv g) ((r ^ 2 / t ^ 2 - 1 / t) * g r) r := by
  intro g
  let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Function.update x i 0)
  let v := (EuclideanSpace.basisFun (Fin n) ℝ) i
  have hline (q : ℝ) : WithLp.toLp 2 (Function.update x i q) = z + q • v := by
    ext j
    by_cases h : j = i
    · subst j
      simp [z, v, EuclideanSpace.basisFun_apply]
    · simp [z, v, EuclideanSpace.basisFun_apply, h]
  have hcoord (q : ℝ) : inner ℝ (z + q • v) v = q := by
    rw [← hline]
    simp [v, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
  have hfirst (q : ℝ) : HasDerivAt g (-q / t * g q) q := by
    simpa only [g, hline, heatBorelSpatialDerivative, hcoord] using
      heatBorelKernel_hasDerivAt_line t ht z v q
  refine ⟨hfirst r, ?_⟩
  rw [show deriv g = fun q => -q / t * g q from funext fun q => (hfirst q).deriv]
  have hlinear : HasDerivAt (fun q : ℝ => -q / t) (-1 / t) r :=
    (hasDerivAt_id r).neg.div_const t
  convert hlinear.mul (hfirst r) using 1
  ring

/-- At every positive time, summing the calculated diagonal second partials
gives twice the explicit time derivative of the Gaussian density. -/
theorem heat_kernel_coordinate_sum_time_derivative {n : ℕ} (t : ℝ) (ht : 0 < t)
    (x : Fin n → ℝ) :
    let p := fun s (y : Fin n → ℝ) => sourceHeatKernel n s (WithLp.toLp 2 y)
    let D := fun i => deriv (deriv (fun r => p t (Function.update x i r))) (x i)
    HasDerivAt (fun s => p s x)
      (((∑ i, x i ^ 2) / (2 * t ^ 2) - (n : ℝ) / (2 * t)) * p t x) t ∧
    deriv (fun s => p s x) t = (1 / 2 : ℝ) * ∑ i, D i := by
  intro p D
  have hnorm : ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i, x i ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
  have htime := sourceHeatKernel_hasDerivAt_time n t ht (WithLp.toLp 2 x)
  rw [hnorm] at htime
  refine ⟨htime, ?_⟩
  have hD (i : Fin n) : D i = (x i ^ 2 / t ^ 2 - 1 / t) * p t x := by
    simpa only [D, p, Function.update_eq_self] using
      (heat_kernel_single_coordinate_derivatives t ht x i (x i)).2.deriv
  change deriv (fun s => sourceHeatKernel n s (WithLp.toLp 2 x)) t = _
  rw [htime.deriv]
  simp only [hD, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_div,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, p]
  ring

end ProSto.Gaussian
