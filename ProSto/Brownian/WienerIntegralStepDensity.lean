import ProSto.Brownian.WienerIntegralStepGram
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! The source's step-integrand density is proved in the actual L²(R_+)
space. An L² function orthogonal to every initial interval has zero primitive;
local Lebesgue differentiation then makes it zero AE. No density interface is
assumed in the final integral construction. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Brownian

theorem sourceWienerTimeMeasure_restrict_Ioc (s t : ℝ≥0) :
    sourceWienerTimeMeasure.restrict (Ioc (s : ℝ) t) = (volume : Measure ℝ).restrict (Ioc (s : ℝ) t) := by
  unfold sourceWienerTimeMeasure
  rw [Measure.restrict_restrict measurableSet_Ioc]
  congr 1
  exact Set.inter_eq_left.mpr (fun x hx => (NNReal.coe_nonneg s).trans hx.1.le)

theorem sourceWienerLp_intervalIntegrable (f : SourceWienerHilbert) (t : ℝ≥0) :
    IntervalIntegrable (fun x => f x) volume 0 t := by
  have hf := integrableOn_Lp_of_measure_ne_top f (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (sourceWienerTimeMeasure_Ioc_finite 0 t)
  change Integrable (fun x => f x) (sourceWienerTimeMeasure.restrict (Ioc (0 : ℝ≥0) t)) at hf
  rw [sourceWienerTimeMeasure_restrict_Ioc] at hf
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le t.prop).mpr hf

/-- Orthogonality to all source step indicators forces an actual L²
integrand to vanish; the singleton endpoint at zero is null. -/
theorem sourceWienerLp_eq_zero_of_interval_orthogonal (f : SourceWienerHilbert)
    (h : ∀ t : ℝ≥0,inner ℝ (sourceWienerTimeVector t) f = 0) : f = 0 := by
  have hprimitive (t : ℝ) (ht : 0 ≤ t) : (∫ x in (0 : ℝ)..t,f x) = 0 := by
    let u : ℝ≥0 := ⟨t,ht⟩
    have hu := h u
    rw [sourceWienerTimeVector,sourceWienerInterval,L2.inner_indicatorConstLp_one] at hu
    change (∫ x,f x ∂sourceWienerTimeMeasure.restrict (Ioc (0 : ℝ≥0) u)) = 0 at hu
    rw [sourceWienerTimeMeasure_restrict_Ioc] at hu
    change (∫ x in Ioc (0 : ℝ) t,f x) = 0 at hu
    rw [intervalIntegral.integral_of_le ht]
    exact hu
  have hderiv (N : ℕ) : ∀ᵐ x ∂sourceWienerTimeMeasure,
      x ∈ Icc (0 : ℝ) N → HasDerivAt (fun y => ∫ t in (0 : ℝ)..y,f t) (f x) x := by
    have hd := (sourceWienerLp_intervalIntegrable f (N : ℝ≥0)).ae_hasDerivAt_integral
    have hd' := Filter.Eventually.filter_mono
      (Measure.absolutelyContinuous_restrict (μ := (volume : Measure ℝ)) (s := Ici 0)).ae_le hd
    filter_upwards [hd'] with x hx hxN
    apply hx
    · simpa only [uIcc_of_le (Nat.cast_nonneg N),NNReal.coe_natCast] using hxN
    · simp [uIcc_of_le (Nat.cast_nonneg N)]
  letI : NullSingletonClass sourceWienerTimeMeasure := by
    change NullSingletonClass ((volume : Measure ℝ).restrict (Ici 0))
    infer_instance
  have hpos : ∀ᵐ x ∂sourceWienerTimeMeasure,0 < x := by
    have hmem : ∀ᵐ x ∂sourceWienerTimeMeasure,x ∈ Ici (0 : ℝ) := ae_restrict_mem measurableSet_Ici
    have hne : ∀ᵐ x ∂sourceWienerTimeMeasure,x ≠ 0 := by
      rw [ae_iff]
      simp only [not_not]
      exact measure_singleton (0 : ℝ)
    filter_upwards [hmem,hne] with x hx hne
    exact lt_of_le_of_ne hx (Ne.symm hne)
  have hzero : (f : ℝ → ℝ) =ᵐ[sourceWienerTimeMeasure] 0 := by
    filter_upwards [ae_all_iff.mpr hderiv,hpos] with x hd hx
    obtain ⟨N,hN⟩ := exists_nat_gt x
    have hf := hd N ⟨hx.le,hN.le⟩
    have he : (fun y => ∫ t in (0 : ℝ)..y,f t) =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact hprimitive y hy.le
    have hc := (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq he
    exact hf.unique hc
  apply Lp.ext
  exact hzero.trans (Lp.coeFn_zero ℝ 2 sourceWienerTimeMeasure).symm

theorem sourceWienerStepIntegrand_dense : DenseRange sourceWienerStepIntegrand := by
  let K : Submodule ℝ SourceWienerHilbert :=
    (Submodule.span ℝ (Set.range sourceWienerTimeVector)).topologicalClosure
  letI : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have htop : K = ⊤ := by
    apply (Submodule.orthogonal_eq_bot_iff (K := K)).mp
    apply le_antisymm _ bot_le
    intro f hf
    change f = 0
    apply sourceWienerLp_eq_zero_of_interval_orthogonal
    intro t
    have ht : sourceWienerTimeVector t ∈ K :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨t,rfl⟩)
    have hh := (Submodule.mem_orthogonal' K f).mp hf (sourceWienerTimeVector t) ht
    simpa only [real_inner_comm] using hh
  change Dense (sourceWienerStepIntegrand.range : Set SourceWienerHilbert)
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  change (Finsupp.linearCombination ℝ sourceWienerTimeVector).range.topologicalClosure = ⊤
  rw [Finsupp.range_linearCombination]
  exact htop

end ProSto.Brownian
