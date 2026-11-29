import ProSto.Basics.StableLevyOriginalPoissonizationInput
import ProSto.Poisson.InsurancePoissonRuinDriftExponentialVariance
import Mathlib.Probability.IdentDistrib

/-! Actual centered exponential clock increments. Their independence,
common distribution, mean, L2 membership and variance follow from the
constructed original clock laws, not a clock approximation premise. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology NNReal
noncomputable section
namespace ProSto.Basics
open ProSto.Poisson

def stableLevyPoissonClockCenteredIncrement (r : ℝ) (k : ℕ) (w : SourcePoissonGoodClock) : ℝ := w.val k-1/r

theorem stableLevyPoissonClockCenteredIncrement_measurable (r : ℝ) (k : ℕ) :
    Measurable (stableLevyPoissonClockCenteredIncrement r k) :=
  ((measurable_pi_apply k).comp measurable_subtype_coe).sub_const _

theorem stableLevyPoissonClockCenteredIncrement_independent (r : ℝ) (hr : 0 < r) :
    iIndepFun (stableLevyPoissonClockCenteredIncrement r) (sourcePoissonGoodClockLaw r) :=
  (sourcePoissonGoodClockLaw_independent r hr).comp (fun _ x => x-1/r) (fun _ => measurable_id.sub_const _)

theorem stableLevyPoissonClockCenteredIncrement_identDistrib (r : ℝ) (hr : 0 < r) (k : ℕ) :
    IdentDistrib (stableLevyPoissonClockCenteredIncrement r k) (stableLevyPoissonClockCenteredIncrement r 0)
      (sourcePoissonGoodClockLaw r) (sourcePoissonGoodClockLaw r) :=
  ((sourcePoissonGoodClockLaw_coordinate_law r hr k).identDistrib
    (sourcePoissonGoodClockLaw_coordinate_law r hr 0)).comp (measurable_id.sub_const _)

theorem stableLevyPoissonClockCenteredIncrement_memLp (r : ℝ) (hr : 0 < r) (k : ℕ) :
    MemLp (stableLevyPoissonClockCenteredIncrement r k) 2 (sourcePoissonGoodClockLaw r) := by
  haveI := sourcePoissonGoodClockLaw_probability r hr
  exact ((sourcePoissonGoodClockLaw_coordinate_law r hr k).memLp_comp
    (insuranceRuinDrift_exp_memLp_two hr)).sub (memLp_const _)

theorem stableLevyPoissonClockCenteredIncrement_mean (r : ℝ) (hr : 0 < r) (k : ℕ) :
    (∫ w,stableLevyPoissonClockCenteredIncrement r k w ∂sourcePoissonGoodClockLaw r) = 0 := by
  haveI := sourcePoissonGoodClockLaw_probability r hr
  have hL := sourcePoissonGoodClockLaw_coordinate_law r hr k
  have hInt := (hL.memLp_comp (insuranceRuinDrift_exp_memLp_two hr)).integrable (by norm_num)
  change (∫ w : SourcePoissonGoodClock,w.val k-1/r ∂sourcePoissonGoodClockLaw r) = 0
  have hInt' : Integrable (fun w : SourcePoissonGoodClock => w.val k) (sourcePoissonGoodClockLaw r) := hInt
  rw [integral_sub hInt' (integrable_const _),integral_const,
    probReal_univ,one_smul]
  have hh := hL.integral_eq.trans (integral_id_expMeasure hr)
  exact sub_eq_zero.mpr hh

theorem stableLevyPoissonClockCenteredIncrement_variance (r : ℝ) (hr : 0 < r) :
    Var[stableLevyPoissonClockCenteredIncrement r 0;sourcePoissonGoodClockLaw r] = 1/r^2 := by
  haveI := sourcePoissonGoodClockLaw_probability r hr
  change Var[(fun w : SourcePoissonGoodClock => w.val 0-1/r);sourcePoissonGoodClockLaw r] = _
  rw [variance_sub_const
    (((measurable_pi_apply 0).comp measurable_subtype_coe).aestronglyMeasurable)]
  exact (sourcePoissonGoodClockLaw_coordinate_law r hr 0).variance_eq.trans (insuranceRuinDrift_exp_variance hr)

end ProSto.Basics
