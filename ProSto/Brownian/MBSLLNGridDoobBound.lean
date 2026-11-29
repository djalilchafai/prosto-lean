import ProSto.Martingales.AbsoluteValueSubmartingale
import ProSto.Martingales.DoobMaximalFiniteLpFull

/-!
# The finite-grid Doob `L²` estimate used in `MBSLLN`

Source: `ch-brownien.tex`, proof of `MBSLLN`, lines 866–870, invoking the
finite-horizon Doob inequality from `ch-martingales.tex` (`doobmaxineq`). This
module applies that inequality to the absolute value of a martingale. The
passage from a finite grid maximum to the continuous supremum is a separate
step and is not asserted here.
-/

open MeasureTheory

namespace ProSto.Brownian

/-- On any finite grid, Doob's `p=2` inequality bounds the second moment of
the maximum absolute martingale value by four times the terminal second
moment. This is the finite-grid inequality used to derive the continuous-time
bound cited in the Brownian proof. -/
theorem finite_grid_doob_l2_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (M : ℕ → Ω → ℝ) (hM : Martingale M ℱ μ)
    (N : ℕ)
    (hMoment : Integrable (fun ω => M N ω ^ 2) μ) :
    ∫ ω, (ProSto.Martingales.doobFiniteMaximum
      (fun n ω => |M n ω|) N ω) ^ 2 ∂μ
      ≤ 4 * ∫ ω, M N ω ^ 2 ∂μ := by
  have hAbsIntegrable : ∀ n, Integrable (fun ω => |M n ω|) μ := by
    intro n
    exact (hM.integrable n).abs
  have hAbsSub : Submartingale (fun n ω => |M n ω|) ℱ μ :=
    ProSto.Martingales.abs_of_martingale_is_submartingale μ ℱ M hM hAbsIntegrable
  have hAbsNonneg : ∀ n, 0 ≤ᵐ[μ] fun ω => |M n ω| := by
    intro n
    filter_upwards with ω
    exact abs_nonneg _
  have hAbsMoment : Integrable (fun ω => |M N ω| ^ 2) μ := by
    apply hMoment.congr
    filter_upwards with ω
    rw [sq_abs]
  have hAbsMomentR : Integrable (fun ω => |M N ω| ^ (2 : ℝ)) μ := by
    convert hAbsMoment using 1
    funext ω
    exact Real.rpow_natCast _ 2
  have hDoob := ProSto.Martingales.doob_maximal_finite_rpow_bound μ ℱ
    (fun n ω => |M n ω|) hAbsSub hAbsNonneg (2 : ℝ) (by norm_num) N hAbsMomentR
  have hConst : ((2 : ℝ) / (2 - 1)) ^ (2 : ℝ) = 4 := by norm_num
  rw [hConst] at hDoob
  simpa [Real.rpow_natCast, sq_abs] using hDoob

end ProSto.Brownian
