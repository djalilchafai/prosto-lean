import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import ProSto.Gaussian.CramerGaussianGrowthBound

/-! Polynomial rigidity of an entire logarithm with a quadratic real-part bound.
The bound in the probabilistic application has already been derived from the
primitive independent Gaussian-sum hypotheses.
-/

open MeasureTheory ProbabilityTheory Filter Metric Set
open scoped Topology

namespace ProSto.Gaussian

theorem cramerGaussian_logarithm_sphere_bound {g : ℂ → ℂ} {a b : ℝ}
    (hg : Differentiable ℂ g) (hg0 : g 0 = 0) (hb : 0 ≤ b)
    (hbound : ∀ z, (g z).re ≤ a * z.re + b * z.re ^ 2)
    {R : ℝ} (hR : 1 ≤ R) (z : ℂ) (hz : z ∈ sphere 0 R) :
    ‖g z‖ ≤ (4 * |a| + 8 * b + 2) * R ^ 2 := by
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hznorm : ‖z‖ = R := by simpa using hz
  let M := 2 * |a| * R + 4 * b * R ^ 2 + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hmaps : MapsTo g (ball 0 (2 * R)) {w | w.re ≤ M} := by
    intro w hw
    have hn : ‖w‖ < 2 * R := by simpa using hw
    have hr : |w.re| ≤ 2 * R := (Complex.abs_re_le_norm w).trans hn.le
    have hlin : a * w.re ≤ 2 * |a| * R := by
      calc a * w.re ≤ |a * w.re| := le_abs_self _
           _ = |a| * |w.re| := abs_mul _ _
           _ ≤ |a| * (2 * R) := mul_le_mul_of_nonneg_left hr (abs_nonneg _)
           _ = _ := by ring
    have hsq : w.re ^ 2 ≤ (2 * R) ^ 2 := by
      nlinarith [sq_abs w.re, mul_self_le_mul_self (abs_nonneg w.re) hr]
    have hquad := mul_le_mul_of_nonneg_left hsq hb
    have hwg := hbound w
    change (g w).re ≤ M
    dsimp [M]
    nlinarith
  have hbc := Complex.borelCaratheodory_zero hM hg.differentiableOn hmaps
    (by positivity : 0 < 2 * R)
    (show z ∈ ball 0 (2 * R) by simpa [hznorm] using (show R < 2 * R by linarith)) hg0
  rw [hznorm, show 2 * R - R = R by ring, mul_div_cancel_right₀ _ hRpos.ne'] at hbc
  have hR2 : R ≤ R ^ 2 := by nlinarith
  calc ‖g z‖ ≤ 2 * M := hbc
    _ ≤ (4 * |a| + 8 * b + 2) * R ^ 2 := by
      dsimp [M]
      nlinarith [mul_le_mul_of_nonneg_left hR2 (abs_nonneg a),
        (show 1 ≤ R ^ 2 from one_le_pow₀ hR)]

theorem cramerGaussian_logarithm_high_derivatives_zero {g : ℂ → ℂ} {a b : ℝ}
    (hg : Differentiable ℂ g) (hg0 : g 0 = 0) (hb : 0 ≤ b)
    (hbound : ∀ z, (g z).re ≤ a * z.re + b * z.re ^ 2)
    (n : ℕ) (hn : 3 ≤ n) : iteratedDeriv n g 0 = 0 := by
  let C := 4 * |a| + 8 * b + 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  apply norm_le_zero_iff.mp
  apply le_of_forall_gt_imp_ge_of_dense
  intro ε hε
  let R := 1 + (n.factorial * C) / ε
  have hRone : 1 ≤ R := by
    dsimp [R]
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hC) hε.le)
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one hRone
  have hest := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR
    hg.diffContOnCl (fun z hz ↦ cramerGaussian_logarithm_sphere_bound hg hg0 hb hbound hRone z hz)
  have hpower : R ^ 3 ≤ R ^ n := pow_le_pow_right₀ hRone hn
  calc
    ‖iteratedDeriv n g 0‖ ≤ n.factorial * (C * R ^ 2) / R ^ n := hest
    _ ≤ n.factorial * (C * R ^ 2) / R ^ 3 := by gcongr
    _ = (n.factorial * C) / R := by field_simp <;> ring
    _ ≤ ε := by
      apply (div_le_iff₀ hR).mpr
      calc
        n.factorial * C ≤ ε + n.factorial * C := by linarith
        _ = ε * R := by dsimp [R]; field_simp <;> ring

theorem cramerGaussian_logarithm_is_quadratic {g : ℂ → ℂ} {a b : ℝ}
    (hg : Differentiable ℂ g) (hg0 : g 0 = 0) (hb : 0 ≤ b)
    (hbound : ∀ z, (g z).re ≤ a * z.re + b * z.re ^ 2) :
    ∀ z, g z = deriv g 0 * z + (iteratedDeriv 2 g 0 / 2) * z ^ 2 := by
  intro z
  have ht := Complex.hasSum_taylorSeries_of_entire hg 0 z
  have hz (n : ℕ) (hn : n ∉ Finset.range 3) :
      (n.factorial : ℂ)⁻¹ • (z - 0) ^ n • iteratedDeriv n g 0 = 0 := by
    rw [cramerGaussian_logarithm_high_derivatives_zero hg hg0 hb hbound n
      (by simpa only [Finset.mem_range, not_lt] using hn)]
    simp
  have hs := (hasSum_sum_of_ne_finset_zero hz).unique ht
  simpa [Finset.sum_range_succ, hg0, iteratedDeriv_one, smul_eq_mul,
    div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hs.symm

end ProSto.Gaussian
