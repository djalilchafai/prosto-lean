import ProSto.Martingales.L2MartingaleShiftedSubmartingale
import ProSto.Martingales.L2MartingaleDoobTail

/-!
# Reindexing the Doob running maximum as a tail supremum

Source: `ch-martingales.tex`, theorem `martborL2`, lines 1647–1670. The source
uses `Yₙ = sup_{j≥n} |M_j-M_n|`; the Doob API is expressed through the supremum
of finite running maxima of the shifted process. This module records their
indexing identity explicitly.
-/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Martingales

/-- The raw squared tail supremum in shifted indexing `j = n+k`. -/
noncomputable def shiftedTailRawMaxSq
    {Ω : Type*} (M : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ k, ENNReal.ofReal (|M (n + k) ω - M n ω| ^ 2)

/-- Reindexing `j ≥ n` by `j=n+k` identifies the source tail supremum with
the supremum of the shifted process. -/
theorem martingaleTailMaxSq_eq_shiftedRaw
    {Ω : Type*} (M : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    martingaleTailMaxSq M n ω = shiftedTailRawMaxSq M n ω := by
  apply le_antisymm
  · unfold martingaleTailMaxSq shiftedTailRawMaxSq
    apply iSup_le
    intro j
    by_cases hj : n ≤ j
    · rw [ite_eq_left hj]
      exact le_iSup_of_le (j - n) (by
        have hidx : n + (j - n) = j := Nat.add_sub_of_le hj
        simp [hidx])
    · rw [ite_eq_right hj]
      exact bot_le
  · unfold martingaleTailMaxSq shiftedTailRawMaxSq
    apply iSup_le
    intro k
    have hidx : n ≤ n + k := Nat.le_add_right n k
    exact le_iSup_of_le (n + k) (by simp [hidx])

/-- The supremum of the finite running maxima of a nonnegative sequence equals
the supremum of its individual squared values. This is the bridge from the
Doob API's finite maxima to the source's `sup_{j≥n}`. -/
theorem iSup_shiftedTailFiniteMaximumMoment_eq_rawSup
    {Ω : Type*} (Y : ℕ → Ω → ℝ) (ω : Ω)
    (hYnonneg : ∀ k, 0 ≤ Y k ω) :
    (⨆ k, shiftedTailFiniteMaximumMoment Y k ω) =
      ⨆ k, ENNReal.ofReal (Y k ω ^ 2) := by
  have hRunNonneg (k : ℕ) : 0 ≤ doobFiniteMaximum Y k ω := by
    induction k with
    | zero => simpa [doobFiniteMaximum] using hYnonneg 0
    | succ k ih =>
        simp only [doobFiniteMaximum]
        exact le_max_of_le_left ih
  have hRunGe (k : ℕ) : Y k ω ≤ doobFiniteMaximum Y k ω := by
    induction k with
    | zero => rfl
    | succ k ih =>
        simp only [doobFiniteMaximum]
        exact le_max_right _ _
  apply le_antisymm
  · apply iSup_le
    intro k
    induction k with
    | zero =>
        change ENNReal.ofReal (max 0 (Y 0 ω) ^ (2 : ℝ)) ≤ _
        rw [max_eq_right (hYnonneg 0), Real.rpow_two]
        exact le_iSup_of_le 0 le_rfl
    | succ k ih =>
        change ENNReal.ofReal (max 0 (max (doobFiniteMaximum Y k ω)
          (Y (k + 1) ω)) ^ (2 : ℝ)) ≤ _
        by_cases h : doobFiniteMaximum Y k ω ≤ Y (k + 1) ω
        · rw [max_eq_right h, max_eq_right (hYnonneg (k + 1)), Real.rpow_two]
          exact le_iSup_of_le (k + 1) le_rfl
        · have hle : Y (k + 1) ω ≤ doobFiniteMaximum Y k ω := le_of_not_ge h
          rw [max_eq_left hle, max_eq_right (hRunNonneg k), Real.rpow_two]
          simpa [shiftedTailFiniteMaximumMoment,
            max_eq_right (hRunNonneg k), Real.rpow_two] using ih
  · apply iSup_le
    intro k
    have hYle : Y k ω ≤ max 0 (doobFiniteMaximum Y k ω) :=
      le_trans (hRunGe k) (le_max_right _ _)
    have hsq : Y k ω ^ 2 ≤
        (max 0 (doobFiniteMaximum Y k ω)) ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      exact (sq_le_sq₀ (hYnonneg k) (by positivity)).2 hYle
    calc
      ENNReal.ofReal (Y k ω ^ 2) ≤
          shiftedTailFiniteMaximumMoment Y k ω := by
        unfold shiftedTailFiniteMaximumMoment
        exact ENNReal.ofReal_le_ofReal (by simpa [Real.rpow_two] using hsq)
      _ ≤ ⨆ k, shiftedTailFiniteMaximumMoment Y k ω := le_iSup_of_le k le_rfl

/-- Extended second-moment tail in the original indexing `j ≥ n`. -/
noncomputable def martingaleTailMomentSup
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (M : ℕ → Ω → ℝ) (n : ℕ) : ℝ≥0∞ :=
  ⨆ j, if n ≤ j then ENNReal.ofReal
      (∫ ω, |M j ω - M n ω| ^ (2 : ℝ) ∂μ) else 0

/-- Reindexing the Doob right-hand side from shifted times `k` to the source's
original times `j ≥ n`. -/
theorem iSup_shiftedTailMoments_eq_originalTailMoments
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (M : ℕ → Ω → ℝ) (n : ℕ) :
    (⨆ k, ENNReal.ofReal
      (∫ ω, |M (n + k) ω - M n ω| ^ (2 : ℝ) ∂μ)) =
      martingaleTailMomentSup (μ := μ) M n := by
  apply le_antisymm
  · unfold martingaleTailMomentSup
    apply iSup_le
    intro k
    have hnk : n ≤ n + k := Nat.le_add_right n k
    exact le_iSup_of_le (n + k) (by simp [hnk])
  · unfold martingaleTailMomentSup
    apply iSup_le
    intro j
    by_cases hj : n ≤ j
    · rw [ite_eq_left hj]
      have hidx : n + (j - n) = j := Nat.add_sub_of_le hj
      exact le_iSup_of_le (j - n) (by simp [hidx, hj])
    · rw [ite_eq_right hj]
      exact bot_le

/-- Doob's estimate in exactly the source indexing: the second moment of the
supremum over all `j ≥ n` is bounded by four times the supremum of the
individual tail variances. -/
theorem martingaleTailRawMaxSq_lintegral_le_four_tailMomentSup
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (ℱ : Filtration ℕ mΩ) [IsProbabilityMeasure μ]
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ k, MemLp (M k) 2 μ) (n : ℕ) :
    ∫⁻ ω, shiftedTailRawMaxSq M n ω ∂μ ≤
      4 * martingaleTailMomentSup (μ := μ) M n := by
  let Y : ℕ → Ω → ℝ := fun k ω => |M (n + k) ω - M n ω|
  have hPoint (ω : Ω) :
      (⨆ k, shiftedTailFiniteMaximumMoment Y k ω) = shiftedTailRawMaxSq M n ω := by
    exact iSup_shiftedTailFiniteMaximumMoment_eq_rawSup Y ω
      (fun k => abs_nonneg _)
  have hIntegral := martingaleShiftedTail_doob_p2 ℱ M hM hL2 n
  calc
    ∫⁻ ω, shiftedTailRawMaxSq M n ω ∂μ =
        ∫⁻ ω, ⨆ k, shiftedTailFiniteMaximumMoment Y k ω ∂μ := by
      apply lintegral_congr_ae
      filter_upwards with ω
      exact (hPoint ω).symm
    _ ≤ 4 * ⨆ k, ENNReal.ofReal
        (∫ ω, |M (n + k) ω - M n ω| ^ (2 : ℝ) ∂μ) := hIntegral
    _ = 4 * martingaleTailMomentSup (μ := μ) M n := by
      rw [iSup_shiftedTailMoments_eq_originalTailMoments (μ := μ)]

end ProSto.Martingales
