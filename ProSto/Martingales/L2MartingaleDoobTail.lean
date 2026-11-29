import ProSto.Martingales.L2MartingaleAlmostSureCauchy

/-!
# Algebraic comparison with the Doob tail

Source: `ch-martingales.tex`, theorem `martborL2`, lines 1657–1667.
This module isolates the pathwise comparison used before Doob's maximal
inequality. The probabilistic shifted-process estimate is a separate next step.
-/

namespace ProSto.Martingales

open MeasureTheory
open scoped ENNReal

/-- The squared maximal deviation from time `n`, with the same tail indexing
as `Yₙ` in the course. -/
noncomputable def martingaleTailMaxSq
    {Ω : Type*} (M : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ k, if n ≤ k then ENNReal.ofReal (|M k ω - M n ω| ^ 2) else 0

/-- Each squared deviation occurring in the oscillation is bounded by the
maximal squared deviation from its base point. -/
theorem martingaleTailDeviationSq_le_max
    {Ω : Type*} (M : ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) (hnk : n ≤ k) :
    ENNReal.ofReal (|M k ω - M n ω| ^ 2) ≤ martingaleTailMaxSq M n ω := by
  unfold martingaleTailMaxSq
  exact le_iSup_of_le k (by simp [hnk])

/-- Splitting a tail oscillation at its base point bounds it by the two
deviations from that point, exactly as in the source's `Xₙ ≤ 2Yₙ` step. -/
theorem abs_sub_le_two_tail_deviations
    {Ω : Type*} (M : ℕ → Ω → ℝ) (n i j : ℕ) (ω : Ω) :
    |M i ω - M j ω| ≤ |M i ω - M n ω| + |M n ω - M j ω| := by
  calc
    |M i ω - M j ω| = |(M i ω - M n ω) + (M n ω - M j ω)| := by congr 1 <;> ring
    _ ≤ |M i ω - M n ω| + |M n ω - M j ω| := abs_add_le _ _

/-- Squared form of the preceding comparison; this is the estimate needed to
pass from the source's `Xₙ ≤ 2Yₙ` to squared maximal tails. -/
theorem sq_abs_sub_le_two_sq_tail_deviations
    {Ω : Type*} (M : ℕ → Ω → ℝ) (n i j : ℕ) (ω : Ω) :
    |M i ω - M j ω| ^ 2 ≤
      2 * |M i ω - M n ω| ^ 2 + 2 * |M n ω - M j ω| ^ 2 := by
  have h := abs_sub_le_two_tail_deviations M n i j ω
  have hprod : 0 ≤
      (|M i ω - M n ω| + |M n ω - M j ω| - |M i ω - M j ω|) *
        (|M i ω - M n ω| + |M n ω - M j ω| + |M i ω - M j ω|) :=
    mul_nonneg (sub_nonneg.mpr h) (by positivity)
  nlinarith [hprod,
    sq_nonneg (|M i ω - M n ω| - |M n ω - M j ω|)]

/-- ENNReal form of the source comparison `Xₙ ≤ 2Yₙ`, squared: every term in
the tail oscillation is bounded by twice each of the two maximal deviations. -/
theorem martingaleTailOscillationSq_le_four_tailMaxSq
    {Ω : Type*} (M : ℕ → Ω → ℝ) (n i j : ℕ) (ω : Ω)
    (hi : n ≤ i) (hj : n ≤ j) :
    ENNReal.ofReal (|M i ω - M j ω| ^ 2) ≤ 4 * martingaleTailMaxSq M n ω := by
  have hreal := sq_abs_sub_le_two_sq_tail_deviations M n i j ω
  have hiMax := martingaleTailDeviationSq_le_max M n i ω hi
  have hjMax : ENNReal.ofReal (|M n ω - M j ω| ^ 2) ≤
      martingaleTailMaxSq M n ω := by
    simpa [abs_sub_comm] using martingaleTailDeviationSq_le_max M n j ω hj
  have hnonneg : 0 ≤ 2 * |M i ω - M n ω| ^ 2 +
      2 * |M n ω - M j ω| ^ 2 := by positivity
  calc
    ENNReal.ofReal (|M i ω - M j ω| ^ 2) ≤
        ENNReal.ofReal (2 * |M i ω - M n ω| ^ 2 +
          2 * |M n ω - M j ω| ^ 2) := ENNReal.ofReal_le_ofReal hreal
    _ = 2 * ENNReal.ofReal (|M i ω - M n ω| ^ 2) +
          2 * ENNReal.ofReal (|M n ω - M j ω| ^ 2) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    _ ≤ 2 * martingaleTailMaxSq M n ω + 2 * martingaleTailMaxSq M n ω :=
      add_le_add (by gcongr) (by gcongr)
    _ = 4 * martingaleTailMaxSq M n ω := by ring

/-- The source's squared oscillation integral is controlled by four times the
integral of the squared maximal deviation. This is the measure-level interface
needed before inserting the shifted-process Doob estimate. -/
theorem lintegral_martingaleTailOscillationSq_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (M : ℕ → Ω → ℝ) (hM : ∀ k, Measurable (M k)) (n : ℕ) :
    ∫⁻ ω, martingaleTailOscillationSq M n ω ∂μ ≤
      4 * ∫⁻ ω, martingaleTailMaxSq M n ω ∂μ := by
  calc
    ∫⁻ ω, martingaleTailOscillationSq M n ω ∂μ ≤
        ∫⁻ ω, 4 * martingaleTailMaxSq M n ω ∂μ :=
      lintegral_mono fun ω => by
        unfold martingaleTailOscillationSq
        apply iSup_le
        intro i
        apply iSup_le
        intro j
        by_cases h : n ≤ i ∧ n ≤ j
        · simpa [h] using martingaleTailOscillationSq_le_four_tailMaxSq M n i j ω h.1 h.2
        · simp [h]
    _ = 4 * ∫⁻ ω, martingaleTailMaxSq M n ω ∂μ := by
      have hmax : Measurable (martingaleTailMaxSq M n) := by
        unfold martingaleTailMaxSq
        apply Measurable.iSup
        intro k
        by_cases h : n ≤ k
        · simp only [h, ↓reduceIte]
          exact ENNReal.measurable_ofReal.comp
            ((continuous_abs.measurable.comp ((hM k).sub (hM n))).pow_const 2)
        · simp [h]
      rw [lintegral_const_mul 4 hmax]

end ProSto.Martingales
