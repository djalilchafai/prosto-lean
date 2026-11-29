import ProSto.Brownian.MBSLLNBrownianGridDoobSource
import ProSto.Brownian.MBSLLNDyadicGridSupSequence

/-!
# Aligning dyadic grid values with Doob's finite maximum

Source: `ch-brownien.tex:868–870`.  At positive grid index `k`, the grid
coordinate at `T_k` is the partial sum through index `k-1`; this module makes
that off-by-one equality explicit and places it below the maximum through
index `N` whenever `k ≤ N`.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ProSto.Brownian

theorem abs_process_value_le_doobFiniteMaximum
    {Ω : Type*} (M : ℕ → Ω → ℝ) (N j : ℕ) (hjn : j ≤ N) (ω : Ω) :
    |M j ω| ≤ ProSto.Martingales.doobFiniteMaximum (fun k ω => |M k ω|) N ω := by
  induction N with
  | zero =>
      have : j = 0 := by omega
      subst j
      simp [ProSto.Martingales.doobFiniteMaximum]
  | succ N ih =>
      by_cases hj : j ≤ N
      · have hrec := ih hj
        simpa only [ProSto.Martingales.doobFiniteMaximum] using
          hrec.trans (le_max_left _ _)
      · have hj' : j = N + 1 := by omega
        subst j
        exact le_max_right _ _

theorem brownian_grid_value_ae_eq_partialSum_prev
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (t : ℕ → ℝ≥0) (hStart : t 0 = 0)
    (k : ℕ) (hk : 0 < k) :
    brownianMeasurableModification hB (t k) =ᵐ[P]
      centeredIncrementPartialSum
        (fun i ω => brownianMeasurableModification hB (t (i + 1)) ω -
          brownianMeasurableModification hB (t i) ω) (k - 1) := by
  let Bm := brownianMeasurableModification hB
  have hM := brownianMeasurableModification_isPreBrownian hB
  have hzero : ∀ᵐ ω ∂P, Bm 0 ω = 0 := hM.eval_zero_ae_eq_zero
  filter_upwards [hzero] with ω hω
  have hkidx : (k - 1) + 1 = k := Nat.sub_add_cancel (by omega)
  have hTel := brownian_grid_partial_sum_eq_terminal_sub_initial
    (B := Bm) t (k - 1)
  have hTime : t ((k - 1) + 1) = t k := congrArg t hkidx
  have hTelω := congrFun hTel ω
  rw [hTime, hStart, hω] at hTelω
  simpa [Bm] using hTelω.symm

theorem abs_brownian_grid_value_le_doobFiniteMaximum_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (t : ℕ → ℝ≥0) (hStart : t 0 = 0)
    (N k : ℕ) (hk0 : 0 < k) (hkn : k ≤ N) :
    (fun ω => |brownianMeasurableModification hB (t k) ω|) ≤ᵐ[P]
      ProSto.Martingales.doobFiniteMaximum
        (fun j ω => |centeredIncrementPartialSum
          (fun i ω => brownianMeasurableModification hB (t (i + 1)) ω -
            brownianMeasurableModification hB (t i) ω) j ω|) N := by
  have hAlign := brownian_grid_value_ae_eq_partialSum_prev hB t hStart k hk0
  filter_upwards [hAlign] with ω hω
  have hIndex : k - 1 ≤ N := Nat.sub_le_of_le_add (by omega)
  have hMax := abs_process_value_le_doobFiniteMaximum
    (fun j ω => centeredIncrementPartialSum
      (fun i ω => brownianMeasurableModification hB (t (i + 1)) ω -
        brownianMeasurableModification hB (t i) ω) j ω) N (k - 1) hIndex ω
  rw [hω]
  exact hMax

end ProSto.Brownian
