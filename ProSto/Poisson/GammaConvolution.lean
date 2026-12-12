import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Density
import Mathlib.Analysis.LConvolution
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Gamma laws of sums of independent exponential variables

Source: the preliminary assertion in the proof of `mix-gam-negbin`,
`ch-poisson.tex`, lines 1376–1378. The source uses that each finite sum of
i.i.d. exponential variables has an integer-shape Gamma law. This file first
develops the density convolution step needed for that assertion.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace ProSto.Poisson

/- The elementary polynomial integral appearing in the Gamma convolution. -/
private theorem integral_pow_on_nonneg_interval (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (∫ y in Icc (0 : ℝ) x, y ^ n) = x ^ (n + 1) / (n + 1 : ℝ) := by
  rw [integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le hx]
  simp [integral_pow]

private theorem gammaPDFReal_succ_nat (rate : ℝ) (n : ℕ) (x : ℝ)
    (hx : 0 ≤ x) :
    ProbabilityTheory.gammaPDFReal ((n : ℝ) + 1) rate x =
      rate ^ (n + 1) / (n.factorial : ℝ) * x ^ n * Real.exp (-(rate * x)) := by
  rw [ProbabilityTheory.gammaPDFReal, ite_eq_left hx, Real.Gamma_nat_eq_factorial]
  have hshape : (n : ℝ) + 1 - 1 = (n : ℝ) := by ring
  rw [hshape, Real.rpow_natCast]
  have hrate : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by norm_num
  rw [hrate, Real.rpow_natCast]

/-- Pointwise convolution identity for an integer-shape Gamma density and
one exponential density. This is the density induction step for sums of
independent exponential variables. -/
theorem lconvolution_gammaPDF_expPDF
    (n : ℕ) (rate x : ℝ) (hrate : 0 < rate) :
    MeasureTheory.lconvolution
        (ProbabilityTheory.gammaPDF ((n : ℝ) + 1) rate)
        (ProbabilityTheory.exponentialPDF rate) volume x =
      ProbabilityTheory.gammaPDF ((n : ℝ) + 2) rate x := by
  by_cases hx : 0 ≤ x
  · let c : ℝ := rate ^ (n + 2) / (n.factorial : ℝ)
    let f : ℝ → ℝ := fun y => c * y ^ n * Real.exp (-(rate * x))
    let g : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (Set.indicator (Icc 0 x) f y)
    have hfcont : Continuous f := by
      dsimp [f]
      fun_prop
    have hfIntOn : IntegrableOn f (Icc (0 : ℝ) x) volume :=
      hfcont.continuousOn.integrableOn_compact isCompact_Icc
    have hgInt : Integrable (Set.indicator (Icc (0 : ℝ) x) f) volume :=
      hfIntOn.integrable_indicator measurableSet_Icc
    have hgNonneg : 0 ≤ᵐ[volume] Set.indicator (Icc (0 : ℝ) x) f := by
      filter_upwards with y
      by_cases hy : y ∈ Icc (0 : ℝ) x
      · simp only [Set.indicator_of_mem hy]
        dsimp [f, c]
        exact mul_nonneg
          (mul_nonneg (div_nonneg (pow_nonneg hrate.le _) (Nat.cast_nonneg _))
            (pow_nonneg hy.1 _)) (Real.exp_nonneg _)
      · change ¬ (0 ≤ y ∧ y ≤ x) at hy
        simp [Set.indicator, hy]
    have hkernel (y : ℝ) :
        ProbabilityTheory.gammaPDF ((n : ℝ) + 1) rate y *
          ProbabilityTheory.exponentialPDF rate (-y + x) = g y := by
      by_cases hy : y ∈ Icc (0 : ℝ) x
      · have hy0 : 0 ≤ y := hy.1
        have hyx : 0 ≤ -y + x := by linarith [hy.2]
        rw [ProbabilityTheory.gammaPDF, ProbabilityTheory.exponentialPDF,
          gammaPDFReal_succ_nat rate n y hy0,
          ProbabilityTheory.exponentialPDFReal, ProbabilityTheory.gammaPDFReal]
        simp only [ite_eq_left hyx, one_rpow, Real.Gamma_one, div_one, sub_self,
          Real.rpow_zero, mul_one]
        change ENNReal.ofReal _ * ENNReal.ofReal _ =
          ENNReal.ofReal (Set.indicator (Icc (0 : ℝ) x) f y)
        rw [Set.indicator_of_mem hy]
        dsimp [f, c]
        rw [← ENNReal.ofReal_mul (by positivity :
          0 ≤ rate ^ (n + 1) / (n.factorial : ℝ) * y ^ n *
            Real.exp (-(rate * y)))]
        congr 1
        have hexp : Real.exp (-(rate * y)) * Real.exp (-(rate * (-y + x))) =
            Real.exp (-(rate * x)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [Real.rpow_one]
        calc
          (rate ^ (n + 1) / (n.factorial : ℝ) * y ^ n *
                Real.exp (-(rate * y))) *
              (rate * Real.exp (-(rate * (-y + x)))) =
              (rate ^ (n + 1) / (n.factorial : ℝ) * y ^ n * rate) *
                (Real.exp (-(rate * y)) * Real.exp (-(rate * (-y + x)))) := by ring
          _ = rate ^ (n + 2) / (n.factorial : ℝ) * y ^ n *
                Real.exp (-(rate * x)) := by rw [hexp]; ring
      · have hyneg : y < 0 ∨ x - y < 0 := by
          by_contra h
          push Not at h
          exact hy ⟨h.1, by linarith⟩
        rcases hyneg with hyneg | hyxneg
        · rw [ProbabilityTheory.gammaPDF_of_neg hyneg, zero_mul]
          simp [g, Set.indicator, not_le_of_gt hyneg]
        · have hyxneg' : -y + x < 0 := by linarith [hyxneg]
          rw [ProbabilityTheory.exponentialPDF_of_neg hyxneg', mul_zero]
          have hyxneg' : x < y := by linarith
          simp [g, Set.indicator, not_le_of_gt hyxneg']
    rw [MeasureTheory.lconvolution_def]
    simp_rw [hkernel]
    rw [← ofReal_integral_eq_lintegral_ofReal hgInt hgNonneg]
    · rw [integral_indicator measurableSet_Icc]
      have hf' : f = fun y => (c * Real.exp (-(rate * x))) * y ^ n := by
        funext y
        dsimp [f]
        ring
      rw [hf', integral_const_mul, integral_pow_on_nonneg_interval n x hx]
      rw [ProbabilityTheory.gammaPDF]
      have hshape : (n : ℝ) + 2 = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hshape, gammaPDFReal_succ_nat rate (n + 1) x hx]
      congr 1
      dsimp [c]
      rw [Nat.factorial_succ]
      field_simp
      push_cast
      ring
  · have hx' : x < 0 := lt_of_not_ge hx
    rw [ProbabilityTheory.gammaPDF_of_neg hx', MeasureTheory.lconvolution_def]
    calc
      (∫⁻ y, ProbabilityTheory.gammaPDF ((n : ℝ) + 1) rate y *
          ProbabilityTheory.exponentialPDF rate (-y + x) ∂volume) =
        ∫⁻ y, (0 : ℝ≥0∞) ∂volume := by
          apply lintegral_congr_ae
          filter_upwards with y
          by_cases hy : y < 0
          · simp [ProbabilityTheory.gammaPDF_of_neg hy]
          · have hy0 : 0 ≤ y := le_of_not_gt hy
            have hyx : -y + x < 0 := by linarith
            rw [ProbabilityTheory.exponentialPDF_of_neg hyx]
            simp
      _ = 0 := lintegral_zero

end ProSto.Poisson
