import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! A bounded continuous test integral changes by at most twice its
norm times the probability of a measurable disagreement event. This
will remove finite compound prefixes without moments of their marks. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace ProSto.Basics

theorem stableLevy_bounded_test_comp_integrable {Ω E : Type*}
    [MeasurableSpace Ω] [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → E) (hX : Measurable X) (f : E →ᵇ ℝ) :
    Integrable (fun ω => f (X ω)) P :=
  (integrable_const ‖f‖).mono' (f.continuous.measurable.comp hX).aestronglyMeasurable
    (Eventually.of_forall (fun ω => f.norm_coe_le_norm (X ω)))

theorem stableLevy_bounded_test_integral_disagreement {Ω E : Type*}
    [MeasurableSpace Ω] [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Ω → E) (hX : Measurable X) (hY : Measurable Y)
    (f : E →ᵇ ℝ) (s : Set Ω) (hs : MeasurableSet s) (heq : ∀ ω,ω ∉ s → X ω = Y ω) :
    |(∫ ω,f (X ω) ∂P)-(∫ ω,f (Y ω) ∂P)| ≤ 2*‖f‖*P.real s := by
  rw [← integral_sub (stableLevy_bounded_test_comp_integrable P X hX f)
    (stableLevy_bounded_test_comp_integrable P Y hY f)]
  have hh := norm_integral_le_of_norm_le
    ((integrable_const (2*‖f‖)).indicator hs : Integrable (s.indicator (fun _ => 2*‖f‖)) P)
    (Eventually.of_forall (fun ω => show ‖f (X ω)-f (Y ω)‖ ≤ s.indicator (fun _ => 2*‖f‖) ω from by
      by_cases hω : ω ∈ s
      · rw [Set.indicator_of_mem hω]
        exact (norm_sub_le _ _).trans (by linarith [f.norm_coe_le_norm (X ω),f.norm_coe_le_norm (Y ω)])
      · rw [heq ω hω,sub_self,norm_zero,Set.indicator_of_notMem hω]))
  rw [Real.norm_eq_abs,integral_indicator_const _ hs,smul_eq_mul,mul_comm (P.real s)] at hh
  exact hh

end ProSto.Basics
