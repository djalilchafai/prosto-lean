import Mathlib

/-!
# Product of the one-dimensional Gaussian normalizing constants

Source: `ch-gaussiennes.tex`, proof of `gaudens`, lines 243–249. The source
multiplies one factor `(2π)^(-1/2)` for each coordinate and rewrites their
product as `(2π)^(-n/2)`. This module proves only that finite product identity,
by expressing each factor with `exp` and `log`, combining the exponentials,
and summing the constant exponent. It makes no claim about the density or the
change-of-variables step.
-/

namespace ProSto.Gaussian

/-- For a finite coordinate index, the product of the factors
`(2π)^(-1/2)` is `(2π)^(-card/2)`, following the regrouping in `gaudens`. -/
theorem standard_gaussian_normalizer_product
    {ι : Type*} [Fintype ι] :
    (∏ _i : ι, (2 * Real.pi) ^ (-(1 : ℝ) / 2)) =
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) := by
  have hbase : 0 < 2 * Real.pi := by positivity
  calc
    (∏ _i : ι, (2 * Real.pi) ^ (-(1 : ℝ) / 2)) =
        ∏ _i : ι, Real.exp (Real.log (2 * Real.pi) * (-(1 : ℝ) / 2)) := by
          apply Finset.prod_congr rfl
          intro i hi
          rw [Real.rpow_def_of_pos hbase]
    _ = Real.exp (∑ _i : ι,
        Real.log (2 * Real.pi) * (-(1 : ℝ) / 2)) := by
          rw [← Real.exp_sum]
    _ = Real.exp (Real.log (2 * Real.pi) *
        (-(Fintype.card ι : ℝ) / 2)) := by
          congr 1
          rw [Finset.sum_const, Finset.card_univ]
          norm_num [nsmul_eq_mul]
          ring
    _ = (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) := by
          rw [Real.rpow_def_of_pos hbase]

end ProSto.Gaussian
