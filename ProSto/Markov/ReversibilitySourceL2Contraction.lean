import ProSto.Markov.ReversibilitySourceRowMeasure

/-! The Jensen/Tonelli part of `revfonc`: the actual complex row average
preserves L2 under invariance. This stage retains zero-mass rows and allows
an infinite total invariant measure. -/
open MeasureTheory Set
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]

def sourceComplexKernelAverage (K : E → E → ℝ≥0∞) (f : E → ℂ) (x : E) : ℂ :=
  ∫ y, f y ∂sourceKernelRowMeasure K x

theorem sourceComplexAverage_jensen (ν : Measure E) [IsProbabilityMeasure ν]
    (f : E → ℂ) (hf : MemLp f 2 ν) :
    ‖∫ y, f y ∂ν‖^2 ≤ ∫ y, ‖f y‖^2 ∂ν := by
  have hc : ConvexOn ℝ univ (fun z : ℂ => ‖z‖^2) :=
    (convexOn_norm convex_univ).pow (fun z _ => norm_nonneg z) 2
  exact hc.map_integral_le (by fun_prop) isClosed_univ
    (Filter.Eventually.of_forall (fun _ => mem_univ _))
    (hf.integrable (by norm_num)) (hf.integrable_norm_pow (by norm_num))

theorem sourceComplexKernelAverage_memLp (μ : Measure E) (K : E → E → ℝ≥0∞)
    (hK : ∀ x, ∑' y, K x y = 1)
    (hi : ∀ y, ∑' x, μ {x} * K x y = μ {y})
    (f : E → ℂ) (hf : MemLp f 2 μ) :
    MemLp (sourceComplexKernelAverage K f) 2 μ ∧
      (∫⁻ x, ENNReal.ofReal (‖sourceComplexKernelAverage K f x‖^2) ∂μ) ≤
        ∫⁻ y, ENNReal.ofReal (‖f y‖^2) ∂μ := by
  have hf2 : Integrable (fun y => ‖f y‖^2) μ := hf.integrable_norm_pow (by norm_num)
  have hfFin : (∫⁻ y, ENNReal.ofReal (‖f y‖^2) ∂μ) < ∞ :=
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun y => sq_nonneg ‖f y‖)).mp
      hf2.hasFiniteIntegral
  have htotal : (∫⁻ x, ∫⁻ y, ENNReal.ofReal (‖f y‖^2)
      ∂sourceKernelRowMeasure K x ∂μ) < ∞ := by
    rwa [sourceInvariant_double_lintegral μ K hi]
  have hrows := ae_lt_top (measurable_of_countable _) (ne_of_lt htotal)
  have hbound : ∀ᵐ x ∂μ,
      ENNReal.ofReal (‖sourceComplexKernelAverage K f x‖^2) ≤
        ∫⁻ y, ENNReal.ofReal (‖f y‖^2) ∂sourceKernelRowMeasure K x := by
    filter_upwards [hrows] with x hx
    haveI := sourceKernelRowMeasure_probability K hK x
    have hnorm : Integrable (fun y => ‖f y‖^2) (sourceKernelRowMeasure K x) :=
      ⟨(measurable_of_countable _).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun y => sq_nonneg ‖f y‖)).mpr hx⟩
    have hfx : MemLp f 2 (sourceKernelRowMeasure K x) :=
      (memLp_two_iff_integrable_sq_norm (measurable_of_countable _).aestronglyMeasurable).mpr hnorm
    have hj := ENNReal.ofReal_le_ofReal (sourceComplexAverage_jensen _ f hfx)
    rw [ofReal_integral_eq_lintegral_ofReal hnorm
      (Filter.Eventually.of_forall fun y => sq_nonneg ‖f y‖)] at hj
    exact hj
  have hglobal : (∫⁻ x, ENNReal.ofReal (‖sourceComplexKernelAverage K f x‖^2) ∂μ) ≤
      ∫⁻ y, ENNReal.ofReal (‖f y‖^2) ∂μ := by
    exact (lintegral_mono_ae hbound).trans_eq (sourceInvariant_double_lintegral μ K hi _)
  refine ⟨?_, hglobal⟩
  apply (memLp_two_iff_integrable_sq_norm (measurable_of_countable _).aestronglyMeasurable).mpr
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  exact (hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun x => sq_nonneg ‖sourceComplexKernelAverage K f x‖)).mpr
      (hglobal.trans_lt hfFin)

theorem sourceInvariant_memLp_rows_ae (μ : Measure E) (K : E → E → ℝ≥0∞)
    (hi : ∀ y, ∑' x, μ {x} * K x y = μ {y})
    (f : E → ℂ) (hf : MemLp f 2 μ) :
    ∀ᵐ x ∂μ, MemLp f 2 (sourceKernelRowMeasure K x) := by
  have hf2 : Integrable (fun y => ‖f y‖^2) μ := hf.integrable_norm_pow (by norm_num)
  have ht : (∫⁻ y, ENNReal.ofReal (‖f y‖^2) ∂μ) < ∞ :=
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun y => sq_nonneg ‖f y‖)).mp
      hf2.hasFiniteIntegral
  have he := sourceInvariant_double_lintegral μ K hi (fun y => ENNReal.ofReal (‖f y‖^2))
  have hrows := ae_lt_top (measurable_of_countable _) (ne_of_lt (he ▸ ht))
  filter_upwards [hrows] with x hx
  apply (memLp_two_iff_integrable_sq_norm (measurable_of_countable _).aestronglyMeasurable).mpr
  exact ⟨(measurable_of_countable _).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun y => sq_nonneg ‖f y‖)).mpr hx⟩

end ProSto.Markov
