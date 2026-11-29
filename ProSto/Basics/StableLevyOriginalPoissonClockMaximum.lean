import ProSto.Basics.StableLevyOriginalPoissonClockIncrements
import ProSto.Brownian.DonskerDiscreteMaximumMoments
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Finite clock deviation is controlled by the actual centered
exponential martingale maximum. Doob's L2 estimate and the exponential
variance derive the bound; no uniform clock approximation is assumed. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal ENNReal BigOperators
noncomputable section
namespace ProSto.Basics
open ProSto.Poisson ProSto.Brownian ProSto.Martingales

def stableLevyPoissonClockMaximum (r : ℝ) (N : ℕ) : SourcePoissonGoodClock → ℝ :=
  donskerDiscreteMaximum (stableLevyPoissonClockCenteredIncrement r) N

theorem stableLevyPoissonClockMaximum_measurable (r : ℝ) (N : ℕ) : Measurable (stableLevyPoissonClockMaximum r N) :=
  donskerDiscreteMaximum_measurable _ (stableLevyPoissonClockCenteredIncrement_measurable r) N

theorem stableLevyPoissonClockMaximum_memLp (r : ℝ) (hr : 0 < r) (N : ℕ) :
    MemLp (stableLevyPoissonClockMaximum r N) 2 (sourcePoissonGoodClockLaw r) :=
  donskerDiscreteMaximum_memLp _ _ (stableLevyPoissonClockCenteredIncrement_measurable r)
    (stableLevyPoissonClockCenteredIncrement_memLp r hr) N

theorem stableLevyPoissonClockMaximum_second (r : ℝ) (hr : 0 < r) (N : ℕ) :
    (∫ w,(stableLevyPoissonClockMaximum r N w)^2 ∂sourcePoissonGoodClockLaw r) ≤ 4*((N : ℝ)+1)/r^2 := by
  haveI := sourcePoissonGoodClockLaw_probability r hr
  have hh := donskerDiscreteMaximum_second_moment (sourcePoissonGoodClockLaw r)
    (stableLevyPoissonClockCenteredIncrement r) (stableLevyPoissonClockCenteredIncrement_measurable r)
    (stableLevyPoissonClockCenteredIncrement_independent r hr)
    (stableLevyPoissonClockCenteredIncrement_identDistrib r hr)
    (stableLevyPoissonClockCenteredIncrement_memLp r hr 0)
    (stableLevyPoissonClockCenteredIncrement_mean r hr 0) N
  rw [stableLevyPoissonClockCenteredIncrement_variance r hr] at hh
  simpa only [stableLevyPoissonClockMaximum,mul_one_div] using hh

theorem stableLevyPoissonClock_partial_sum (r : ℝ) (j : ℕ) (w : SourcePoissonGoodClock) :
    centeredIncrementPartialSum (stableLevyPoissonClockCenteredIncrement r) j w =
      sourcePoissonArrival w.val (j+1)-((j : ℝ)+1)/r := by
  simp only [centeredIncrementPartialSum,Finset.sum_apply,stableLevyPoissonClockCenteredIncrement,sourcePoissonArrival,
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  ring

theorem stableLevyPoissonClock_arrival_error_le (r : ℝ) (N j : ℕ) (hj : j ≤ N+1) (w : SourcePoissonGoodClock) :
    |sourcePoissonArrival w.val j-(j : ℝ)/r| ≤ stableLevyPoissonClockMaximum r N w := by
  by_cases h0 : j = 0
  · subst j
    simpa only [stableLevyPoissonClockMaximum,sourcePoissonArrival,Finset.sum_range_zero,Nat.cast_zero,zero_div,sub_zero,abs_zero] using
      donskerDiscreteMaximum_nonneg (stableLevyPoissonClockCenteredIncrement r) N w
  · have hsub : j-1+1 = j := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h0)
    have hh := doobSource_coordinate_le_maximum
      (fun l w => |centeredIncrementPartialSum (stableLevyPoissonClockCenteredIncrement r) l w|)
      w (j-1) N (by omega)
    rw [stableLevyPoissonClock_partial_sum] at hh
    have hcast : ((j-1 : ℕ) : ℝ)+1 = (j : ℝ) := by exact_mod_cast hsub
    simpa only [stableLevyPoissonClockMaximum,donskerDiscreteMaximum,hsub,hcast] using hh

end ProSto.Basics
