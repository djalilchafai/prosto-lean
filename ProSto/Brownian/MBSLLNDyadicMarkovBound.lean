import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Probability.BorelCantelli

/-!
# The dyadic Markov step in the Brownian strong law

Source: `ch-brownien.tex`, proof of `MBSLLN`, lines 880–887. The source applies
Markov's inequality to the squared supremum on each dyadic time interval.
Here that supremum is an explicit measurable input `S n`; the previous
continuous-time Doob bound must provide its second-moment estimate separately.
This file proves the Markov step and its consequence from that estimate, not the
missing construction/measurability of the continuous supremum.
-/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Brownian

/-- Markov's inequality for a nonnegative measurable dyadic block supremum.
The event is written with a strict threshold as in the source; it is bounded by
the weak-threshold event for the square. -/
theorem dyadicBlockSup_measure_lt_le_lintegral
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (S : ℕ → Ω → ℝ) (n : ℕ) (ε : ℝ) (hε : 0 < ε)
    (hS_meas : Measurable (S n)) (hS_nonneg : ∀ ω, 0 ≤ S n ω) :
    μ {ω | ε < S n ω} ≤
      (∫⁻ ω, ENNReal.ofReal ((S n ω) ^ 2) ∂μ) / ENNReal.ofReal (ε ^ 2) := by
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hSqMeas : AEMeasurable (fun ω => ENNReal.ofReal ((S n ω) ^ 2)) μ := by
    exact (ENNReal.measurable_ofReal.comp (hS_meas.pow_const 2)).aemeasurable
  have hThresholdNeZero : ENNReal.ofReal (ε ^ 2) ≠ 0 := by
    exact ENNReal.ofReal_ne_zero_iff.mpr hε2
  have hThresholdNeTop : ENNReal.ofReal (ε ^ 2) ≠ ∞ := ENNReal.ofReal_ne_top
  have hSubset : {ω | ε < S n ω} ⊆
      {ω | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal ((S n ω) ^ 2)} := by
    intro ω hω
    change ε < S n ω at hω
    have hSω : 0 ≤ S n ω := hS_nonneg ω
    apply ENNReal.ofReal_le_ofReal
    nlinarith [hω, hSω]
  calc
    μ {ω | ε < S n ω} ≤
        μ {ω | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal ((S n ω) ^ 2)} := measure_mono hSubset
    _ ≤ (∫⁻ ω, ENNReal.ofReal ((S n ω) ^ 2) ∂μ) / ENNReal.ofReal (ε ^ 2) :=
      meas_ge_le_lintegral_div hSqMeas hThresholdNeZero hThresholdNeTop

/-- The source's probability estimate for each dyadic block, assuming the
continuous Doob calculation has supplied its second-moment bound. -/
theorem dyadicBlockSup_measure_lt_le_of_secondMoment
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (S : ℕ → Ω → ℝ) (n : ℕ) (ε : ℝ) (hε : 0 < ε)
    (hS_meas : Measurable (S n)) (hS_nonneg : ∀ ω, 0 ≤ S n ω)
    (hMoment : ∫⁻ ω, ENNReal.ofReal ((S n ω) ^ 2) ∂μ ≤
      ENNReal.ofReal (8 / (2 : ℝ) ^ n)) :
    μ {ω | ε < S n ω} ≤
      ENNReal.ofReal (8 / ε ^ 2) * (2 : ℝ≥0∞)⁻¹ ^ n := by
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  calc
    μ {ω | ε < S n ω} ≤
        ENNReal.ofReal (8 / (2 : ℝ) ^ n) / ENNReal.ofReal (ε ^ 2) :=
      (dyadicBlockSup_measure_lt_le_lintegral S n ε hε hS_meas hS_nonneg).trans
        (ENNReal.div_le_div_right hMoment (ENNReal.ofReal (ε ^ 2)))
    _ = ENNReal.ofReal (8 / ε ^ 2) * (2 : ℝ≥0∞)⁻¹ ^ n := by
      rw [← ENNReal.ofReal_div_of_pos hε2]
      have hpow : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 : ℝ) := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
          ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
        norm_num
      rw [hpow, ← ENNReal.ofReal_pow (by positivity : 0 ≤ (1 / 2 : ℝ))]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [one_div_pow]
      field_simp

end ProSto.Brownian
