import ProSto.Brownian.MBSLLNBrownianGridMoments
import ProSto.Brownian.MBSLLNGridMartingale
import ProSto.Brownian.MBSLLNBrownianGridIdentity
import ProSto.Brownian.MBSLLNGridDoobBound

/-!
# Brownian Doob estimate on a finite time grid

Source: `ch-brownien.tex`, proof of `MBSLLN`, lines 868–870.  This applies the
already formalized finite-grid Doob inequality to a Brownian grid.  Coordinate
measurability is supplied by measurable representatives, while the original
Brownian process supplies the Gaussian laws and the zero initial value a.e.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal
set_option linter.style.haveILetI false

namespace ProSto.Brownian

theorem brownian_grid_doob_l2_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (t : ℕ → ℝ≥0) (ht : Monotone t)
    (hStart : t 0 = 0) (N : ℕ) (b : ℝ≥0)
    (hEnd : t (N + 1) = b) :
    ∫ ω, (ProSto.Martingales.doobFiniteMaximum
      (fun j ω => |centeredIncrementPartialSum
        (fun k ω => brownianMeasurableModification hB (t (k + 1)) ω -
          brownianMeasurableModification hB (t k) ω) j ω|) N ω) ^ 2 ∂P
      ≤ 4 * (b : ℝ) := by
  haveI : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  let Bm := brownianMeasurableModification hB
  let d : ℕ → Ω → ℝ := fun k ω => Bm (t (k + 1)) ω - Bm (t k) ω
  let M : ℕ → Ω → ℝ := centeredIncrementPartialSum d
  have hPathMeas : Measurable (fun ω (s : ℝ≥0) => Bm s ω) :=
    measurable_brownianMeasurableModification_path hB
  have hMart : Martingale M (Filtration.natural d (fun k =>
      ((measurable_pi_iff.mp hPathMeas (t (k + 1))).sub
        (measurable_pi_iff.mp hPathMeas (t k))).stronglyMeasurable)) P := by
    simpa [M, d, Bm] using brownian_grid_increment_sums_martingale
      (B := Bm) (hB := brownianMeasurableModification_isPreBrownian hB)
      t ht hPathMeas
  have hTermMemLp : MemLp (fun ω => Bm (t (N + 1)) ω - Bm (t 0) ω) 2 P :=
    (brownianModification_memLp_two hB (t (N + 1))).sub
      (brownianModification_memLp_two hB (t 0))
  have hMoment : Integrable (fun ω => M N ω ^ 2) P := by
    apply hTermMemLp.integrable_sq.congr
    filter_upwards with ω
    change (Bm (t (N + 1)) ω - Bm (t 0) ω) ^ 2 =
      centeredIncrementPartialSum d N ω ^ 2
    rw [brownian_grid_partial_sum_eq_terminal_sub_initial (B := Bm) t N]
  have hDoob := finite_grid_doob_l2_bound P
    (Filtration.natural d (fun k =>
      ((measurable_pi_iff.mp hPathMeas (t (k + 1))).sub
        (measurable_pi_iff.mp hPathMeas (t k))).stronglyMeasurable))
    M hMart N hMoment
  have hMterminal : M N =ᵐ[P] fun ω => Bm b ω := by
    filter_upwards [(brownianMeasurableModification_isPreBrownian hB).eval_zero_ae_eq_zero] with ω hzero
    change Bm 0 ω = 0 at hzero
    change centeredIncrementPartialSum d N ω = Bm b ω
    rw [brownian_grid_partial_sum_eq_terminal_sub_initial (B := Bm) t N]
    simp [hEnd, hStart, hzero]
  have hIntegral : ∫ ω, M N ω ^ 2 ∂P = (b : ℝ) := by
    calc
      ∫ ω, M N ω ^ 2 ∂P = ∫ ω, (Bm b ω) ^ 2 ∂P := by
        apply integral_congr_ae
        filter_upwards [hMterminal] with ω hω
        rw [hω]
      _ = (b : ℝ) := brownianModification_second_moment hB b
  rw [hIntegral] at hDoob
  simpa [M, d, Bm] using hDoob

end ProSto.Brownian
