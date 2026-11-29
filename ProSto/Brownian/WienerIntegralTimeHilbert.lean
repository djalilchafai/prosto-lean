import ProSto.Brownian.WienerIntegralBrownianLp
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-! H=L²(R_+,dt), represented by real functions modulo Lebesgue AE equality
on [0,infinity). This is the actual integrand space, not a completion supplied
with an assumed integral or an assumed dense step subspace. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace
set_option autoImplicit false
noncomputable section
namespace ProSto.Brownian

def sourceWienerTimeMeasure : Measure ℝ := volume.restrict (Ici 0)
abbrev SourceWienerHilbert := Lp ℝ 2 sourceWienerTimeMeasure
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

theorem sourceWienerTimeMeasure_Ioc (s t : ℝ≥0) :
    sourceWienerTimeMeasure (Ioc (s : ℝ) t) = (volume : Measure ℝ) (Ioc (s : ℝ) t) := by
  unfold sourceWienerTimeMeasure
  rw [Measure.restrict_apply measurableSet_Ioc]
  congr 1
  apply Set.inter_eq_left.mpr
  intro x hx
  exact (NNReal.coe_nonneg s).trans hx.1.le

theorem sourceWienerTimeMeasure_Ioc_finite (s t : ℝ≥0) :
    sourceWienerTimeMeasure (Ioc (s : ℝ) t) ≠ ∞ := by
  rw [sourceWienerTimeMeasure_Ioc,Real.volume_Ioc]
  exact ENNReal.ofReal_ne_top

def sourceWienerInterval (s t : ℝ≥0) : SourceWienerHilbert :=
  indicatorConstLp 2 measurableSet_Ioc (sourceWienerTimeMeasure_Ioc_finite s t) (1 : ℝ)

def sourceWienerTimeVector (t : ℝ≥0) : SourceWienerHilbert := sourceWienerInterval 0 t

theorem sourceWienerTimeVector_inner (s t : ℝ≥0) :
    inner ℝ (sourceWienerTimeVector s) (sourceWienerTimeVector t) = min (s : ℝ) t := by
  rw [sourceWienerTimeVector,sourceWienerTimeVector,sourceWienerInterval,sourceWienerInterval,
    L2.real_inner_indicatorConstLp_one_indicatorConstLp_one measurableSet_Ioc measurableSet_Ioc
      (sourceWienerTimeMeasure_Ioc_finite 0 s) (sourceWienerTimeMeasure_Ioc_finite 0 t),Ioc_inter_Ioc]
  simp only [NNReal.coe_zero,max_self]
  change (sourceWienerTimeMeasure (Ioc (0 : ℝ) (min (s : ℝ) t))).toReal = _
  rw [← NNReal.coe_min]
  have hI := sourceWienerTimeMeasure_Ioc 0 (min s t)
  simp only [NNReal.coe_zero] at hI
  rw [hI,Real.volume_Ioc]
  simp [ENNReal.toReal_min,ENNReal.coe_toReal]

theorem sourceWienerInterval_add {s t u : ℝ≥0} (hst : s ≤ t) (htu : t ≤ u) :
    sourceWienerInterval s t + sourceWienerInterval t u = sourceWienerInterval s u := by
  have he := indicatorConstLp_disjoint_union (p := (2 : ℝ≥0∞)) (μ := sourceWienerTimeMeasure)
    (measurableSet_Ioc : MeasurableSet (Ioc (s : ℝ) t))
    (measurableSet_Ioc : MeasurableSet (Ioc (t : ℝ) u))
    (sourceWienerTimeMeasure_Ioc_finite s t) (sourceWienerTimeMeasure_Ioc_finite t u)
    (Ioc_disjoint_Ioc_of_le le_rfl) (1 : ℝ)
  simpa only [sourceWienerInterval,Ioc_union_Ioc_eq_Ioc (show (s : ℝ) ≤ t from hst) (show (t : ℝ) ≤ u from htu)] using he.symm

theorem sourceWienerInterval_eq_time_sub {s t : ℝ≥0} (hst : s ≤ t) :
    sourceWienerInterval s t = sourceWienerTimeVector t-sourceWienerTimeVector s := by
  have he := sourceWienerInterval_add (show (0 : ℝ≥0) ≤ s from bot_le) hst
  exact eq_sub_of_add_eq' he

end ProSto.Brownian
