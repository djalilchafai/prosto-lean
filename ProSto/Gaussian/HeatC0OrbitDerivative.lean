import ProSto.Gaussian.HeatC0RealTime
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The actual semigroup orbit of a generator-domain element has the
corresponding continuous right derivative. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ZeroAtInfty
noncomputable section
namespace ProSto.Gaussian

theorem HeatC0GeneratorHasValue.orbit_right_derivative {n : ℕ} {f g : HeatC0Space n}
    (hg : HeatC0GeneratorHasValue f g) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s : ℝ => heatC0RealOperator n s f)
      (heatC0RealOperator n t g) (Set.Ioi t) t := by
  have hmap : Tendsto (fun s : ℝ => s-t) (𝓝[>] t) (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Continuous (fun s : ℝ => s-t) := by fun_prop
      simpa using (hc.tendsto t).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : t < s := hs
      exact sub_pos.mpr hs' 
  have hh := hg.real_difference_quotient.comp hmap
  have hlim := ((heatC0RealOperator n t).continuous.tendsto g).comp hh
  apply (hasDerivWithinAt_iff_tendsto_slope' (by exact lt_irrefl t)).mpr
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : t < s := hs
  have hsum : Real.toNNReal s = Real.toNNReal t+Real.toNNReal (s-t) := by
    rw [← Real.toNNReal_add ht (sub_nonneg.mpr hs'.le)]
    congr 1
    ring
  rw [slope_def_module]
  simp only [Function.comp_apply,map_smul,map_sub]
  congr 1
  unfold heatC0RealOperator
  rw [hsum,heatC0Operator_semigroup]
  rfl

theorem HeatC0GeneratorHasValue.integral_orbit {n : ℕ} {f g : HeatC0Space n}
    (hg : HeatC0GeneratorHasValue f g) (t : ℝ) (ht : 0 ≤ t) :
    (∫ s in (0:ℝ)..t, heatC0RealOperator n s g) = heatC0RealOperator n t f-f := by
  have hc := heatC0RealOperator_strongContinuous n f
  have hd := heatC0RealOperator_strongContinuous n g
  have he := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
    hc.continuousOn (fun s hs => hg.orbit_right_derivative s hs.1.le)
    (hd.intervalIntegrable 0 t)
  simpa only [heatC0RealOperator,Real.toNNReal_zero,heatC0Operator_zero,
    ContinuousLinearMap.id_apply] using he

end ProSto.Gaussian
