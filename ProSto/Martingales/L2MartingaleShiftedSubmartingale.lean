import ProSto.Martingales.AbsoluteValueSubmartingale
import ProSto.Martingales.L2MartingaleDoobShifted

/-!
# The shifted absolute-value process used in the Doob step

Source: `ch-martingales.tex`, theorem `martborL2`, lines 1664–1670. For each
fixed `n`, the course applies Doob to `Y k = |M (n+k) - M n|`. This module
constructs the shifted filtration and derives the submartingale and square
integrability facts from the original square-integrable martingale.
-/

open MeasureTheory
open scoped ENNReal ProbabilityTheory

namespace ProSto.Martingales

/-- The original filtration viewed from time `n`. -/
def martingaleShiftedFiltration
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ) (n : ℕ) :
    Filtration ℕ mΩ where
  seq k := ℱ (n + k)
  mono' := by
    intro i j hij
    exact ℱ.mono (Nat.add_le_add_left hij n)
  le' k := ℱ.le (n + k)

/-- The increment process after time `n` is a martingale in the shifted
filtration. -/
theorem shiftedIncrement_is_martingale
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (ℱ : Filtration ℕ mΩ) [IsProbabilityMeasure μ]
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ) (n : ℕ) :
    Martingale (fun k ω => M (n + k) ω - M n ω)
      (martingaleShiftedFiltration ℱ n) μ := by
  let G := martingaleShiftedFiltration ℱ n
  have hShift : Martingale (fun k ω => M (n + k) ω) G μ := by
    refine ⟨?_, ?_⟩
    · intro k
      change StronglyMeasurable[ℱ (n + k)] (fun ω => M (n + k) ω)
      exact hM.stronglyAdapted (n + k)
    · intro i j hij
      change μ[M (n + j) | ℱ (n + i)] =ᵐ[μ] M (n + i)
      exact hM.2 (n + i) (n + j) (Nat.add_le_add_left hij n)
  have hConst : Martingale (fun _ ω => M n ω) G μ :=
    martingale_const_fun G μ
      ((hM.stronglyMeasurable n).mono (by
        change ℱ n ≤ ℱ (n + 0)
        exact ℱ.mono (by omega)))
      (hM.integrable n)
  exact hShift.sub hConst

/-- The absolute value of the shifted increment is the nonnegative
submartingale to which the `p = 2` maximal inequality applies. -/
theorem shiftedIncrement_abs_is_submartingale
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (ℱ : Filtration ℕ mΩ) [IsProbabilityMeasure μ]
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ k, MemLp (M k) 2 μ) (n : ℕ) :
    Submartingale (fun k ω => |M (n + k) ω - M n ω|)
      (martingaleShiftedFiltration ℱ n) μ := by
  let D : ℕ → Ω → ℝ := fun k ω => M (n + k) ω - M n ω
  have hDiff := shiftedIncrement_is_martingale ℱ M hM n
  have hD2 (k : ℕ) : MemLp (D k) 2 μ := by
    dsimp [D]
    exact (hL2 (n + k)).sub (hL2 n)
  have hDint (k : ℕ) : Integrable (D k) μ :=
    memLp_one_iff_integrable.1 ((hD2 k).mono_exponent one_le_two)
  have hAbsInt (k : ℕ) : Integrable (fun ω => |D k ω|) μ :=
    (hDint k).norm
  have hAbs := abs_of_martingale_is_submartingale μ
    (martingaleShiftedFiltration ℱ n) D hDiff hAbsInt
  simpa [D] using hAbs

/-- Each shifted absolute increment has an integrable square, derived from
the original `L²` assumptions. -/
theorem shiftedIncrement_abs_sq_integrable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (M : ℕ → Ω → ℝ) (hL2 : ∀ k, MemLp (M k) 2 μ) (n k : ℕ) :
    Integrable (fun ω => |M (n + k) ω - M n ω| ^ (2 : ℝ)) μ := by
  let D : Ω → ℝ := fun ω => M (n + k) ω - M n ω
  have hD2 : MemLp D 2 μ := by
    dsimp [D]
    exact (hL2 (n + k)).sub (hL2 n)
  have hNorm := hD2.integrable_norm_rpow
    (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  have hEq : (fun ω => |D ω| ^ (2 : ℝ)) = fun ω => ‖D ω‖ ^ (2 : ℝ) := by
    funext ω
    simp [Real.norm_eq_abs]
  rw [hEq]
  simpa using hNorm

/-- Doob's `p = 2` bound applied to the shifted absolute increments of a
square-integrable martingale. This joins the source's shifted-process step to
the already formalized maximal inequality. -/
theorem martingaleShiftedTail_doob_p2
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (ℱ : Filtration ℕ mΩ) [IsProbabilityMeasure μ]
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hL2 : ∀ k, MemLp (M k) 2 μ) (n : ℕ) :
    ∫⁻ ω, ⨆ k, shiftedTailFiniteMaximumMoment
        (fun j ω => |M (n + j) ω - M n ω|) k ω ∂μ ≤
      4 * ⨆ k, ENNReal.ofReal
        (∫ ω, |M (n + k) ω - M n ω| ^ (2 : ℝ) ∂μ) := by
  exact shiftedTail_doob_p2 μ (martingaleShiftedFiltration ℱ n)
    (fun k ω => |M (n + k) ω - M n ω|)
    (shiftedIncrement_abs_is_submartingale ℱ M hM hL2 n)
    (fun k => ae_of_all μ fun ω => abs_nonneg _)
    (fun k => shiftedIncrement_abs_sq_integrable M hL2 n k)

end ProSto.Martingales
