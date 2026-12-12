import ProSto.Basics.StableDomainOfAttractionActualTails
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Order.Group.Lattice

/-! The actual canonical truncated centering, defined without assuming a
finite first moment. All truncated integrals are genuinely integrable;
their ratios to a divergent positive cutoff vanish for every probability
law. This includes the asymmetric `α=1` case, where ordinary mean centering
is generally unavailable. -/
open MeasureTheory Filter
open scoped Topology ENNReal
noncomputable section
namespace ProSto.Basics

def stableDomainTruncate (R x : ℝ) : ℝ := if |x| ≤ R then x else 0

theorem stableDomainTruncate_measurable (R : ℝ) : Measurable (stableDomainTruncate R) :=
  measurable_id.piecewise (measurableSet_le measurable_id.abs measurable_const) measurable_const

theorem stableDomainTruncate_bound (R : ℝ) (hR : 0 ≤ R) (x : ℝ) :
    |stableDomainTruncate R x| ≤ R := by
  unfold stableDomainTruncate
  split_ifs with hx
  · exact hx
  · simpa only [abs_zero] using hR

theorem stableDomainTruncate_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (R : ℝ) (hR : 0 ≤ R) : Integrable (stableDomainTruncate R) μ := by
  apply (MemLp.of_bound (stableDomainTruncate_measurable R).aestronglyMeasurable R
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using stableDomainTruncate_bound R hR x) :
      MemLp (stableDomainTruncate R) 1 μ).integrable (by norm_num)

def stableDomainTruncatedMean (μ : Measure ℝ) (R : ℝ) : ℝ := ∫ x, stableDomainTruncate R x ∂μ

def stableDomainCentering (μ : Measure ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  (n : ℝ)*stableDomainTruncatedMean μ (a n)

theorem stableDomain_truncated_mean_ratio_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℕ → ℝ) (ha0 : ∀ n, 0 < a n) (ha : Tendsto a atTop atTop) :
    Tendsto (fun n => stableDomainTruncatedMean μ (a n)/a n) atTop (𝓝 0) := by
  let f : ℕ → ℝ → ℝ := fun n x => stableDomainTruncate (a n) x/a n
  have hm (n : ℕ) : AEStronglyMeasurable (f n) μ :=
    ((stableDomainTruncate_measurable (a n)).div_const _).aestronglyMeasurable
  have hb (n : ℕ) : ∀ᵐ x ∂μ, ‖f n x‖ ≤ (1 : ℝ) := by
    filter_upwards [] with x
    dsimp [f]
    rw [abs_div,abs_of_pos (ha0 n)]
    exact (div_le_one (ha0 n)).mpr (stableDomainTruncate_bound (a n) (ha0 n).le x)
  have hf : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 0) := by
    filter_upwards [] with x
    have hh : Tendsto (fun n => x/a n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ha
    apply hh.congr'
    filter_upwards [ha.eventually_ge_atTop |x|] with n hn
    simp only [f,stableDomainTruncate,ite_eq_left hn]
  have hh := tendsto_integral_of_dominated_convergence (fun _ : ℝ => (1 : ℝ)) hm
    (integrable_const 1) hb hf
  simpa only [f,integral_div,stableDomainTruncatedMean,integral_zero] using hh

end ProSto.Basics
