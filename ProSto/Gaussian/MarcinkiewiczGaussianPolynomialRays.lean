import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! The actual highest-degree term along a complex ray, normalized by a
positive real radius. This algebraic limit permits cancellation of lower
polynomial terms in the Marcinkiewicz degree argument.
-/

open Filter Set
open scoped Topology

noncomputable section
namespace ProSto.Gaussian

theorem marcinkiewiczGaussian_monomial_ratio_tendsto (i n : ℕ) (hi : i ≤ n) :
    Tendsto (fun r : ℝ ↦ r^i / r^n) atTop (𝓝 (if i=n then 1 else 0)) := by
  by_cases he : i=n
  · subst i
    simp only [ite_eq_left rfl]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    simp [hr.ne']
  · simp only [ite_eq_right he]
    have hm : n-i ≠ 0 := by omega
    have ht : Tendsto (fun r : ℝ ↦ 1/r^(n-i)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop hm)
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hePow : r^n = r^i*r^(n-i) := by rw [← pow_add]; congr 1; omega
    rw [hePow]
    field_simp

theorem marcinkiewiczGaussian_finite_polynomial_ratio_tendsto
    (n : ℕ) (a : ℕ → ℝ) :
    Tendsto (fun r : ℝ ↦ (∑ i ∈ Finset.range (n+1), a i*r^i) / r^n)
      atTop (𝓝 (a n)) := by
  have hmon (i : ℕ) (hi : i ∈ Finset.range (n+1)) :=
    (marcinkiewiczGaussian_monomial_ratio_tendsto i n (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi)).const_mul (a i)
  have hh := tendsto_finsetSum (Finset.range (n+1)) hmon
  simp only [mul_ite, mul_one, mul_zero] at hh
  have hs : (∑ i ∈ Finset.range (n+1), if i=n then a i else 0) = a n := by simp
  rw [hs] at hh
  apply hh.congr'
  filter_upwards [] with r
  simp only [div_eq_mul_inv]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem marcinkiewiczGaussian_polynomial_ray_realpart (q : Polynomial ℝ) (z : ℂ) (r : ℝ) :
    (q.aeval ((r : ℂ)*z)).re =
      ∑ i ∈ Finset.range (q.natDegree+1), (q.coeff i * (z^i).re)*r^i := by
  rw [Polynomial.aeval_eq_sum_range]
  change Complex.reAddGroupHom (∑ i ∈ Finset.range (q.natDegree+1),
    q.coeff i • ((r : ℂ)*z)^i) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Complex.mul_re, mul_pow]
  simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  ring

theorem marcinkiewiczGaussian_polynomial_ray_limit (q : Polynomial ℝ) (z : ℂ) :
    Tendsto (fun r : ℝ ↦ (q.aeval ((r : ℂ)*z)).re / r^q.natDegree)
      atTop (𝓝 (q.leadingCoeff * (z^q.natDegree).re)) := by
  have hh := marcinkiewiczGaussian_finite_polynomial_ratio_tendsto q.natDegree
    (fun i ↦ q.coeff i * (z^i).re)
  simpa only [← marcinkiewiczGaussian_polynomial_ray_realpart, Polynomial.coeff_natDegree] using hh

end ProSto.Gaussian
