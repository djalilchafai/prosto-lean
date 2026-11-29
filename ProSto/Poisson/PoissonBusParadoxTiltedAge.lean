import ProSto.Poisson.PoissonBusParadoxClippedLaw

/-! An actual clipped-law integral needed to distinguish the selected
interval from every exponential law at positive observation times. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace ProSto.Poisson

theorem poissonBus_clipped_exponential_moment (rate t : ℝ) (hr : 0 < rate) (ht : 0 ≤ t) :
    (∫⁻ u, ENNReal.ofReal (Real.exp (rate*u)) ∂poissonBusBackwardLaw rate t)=
      ENNReal.ofReal (1+rate*t) := by
  have hF : Measurable (fun u : ℝ => ENNReal.ofReal (Real.exp (rate*u))) := by fun_prop
  have hD : Measurable ((Icc 0 t).indicator
      (fun u : ℝ => ENNReal.ofReal (rate*Real.exp (-rate*u)))) := by
    apply Measurable.indicator _ measurableSet_Icc
    fun_prop
  rw [poissonBus_clipped_density_atom rate t hr ht,lintegral_add_measure,
    lintegral_smul_measure,lintegral_dirac,
    lintegral_withDensity_eq_lintegral_mul volume hD hF]
  have he : (fun u : ℝ => (Icc 0 t).indicator
      (fun u => ENNReal.ofReal (rate*Real.exp (-rate*u))) u*
        ENNReal.ofReal (Real.exp (rate*u))) =
      (Icc 0 t).indicator (fun _ => ENNReal.ofReal rate) := by
    funext u
    by_cases hu : u∈Icc (0:ℝ) t
    · simp only [indicator_of_mem hu]
      rw [← ENNReal.ofReal_mul (mul_nonneg hr.le (Real.exp_nonneg _))]
      congr 1
      rw [mul_assoc,← Real.exp_add]
      simp
    · simp [hu]
  simp only [Pi.mul_apply,smul_eq_mul]
  rw [he,lintegral_indicator measurableSet_Icc,lintegral_const,
    Measure.restrict_apply_univ,Real.volume_Icc,sub_zero]
  rw [← ENNReal.ofReal_mul hr.le,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
  simp only [neg_mul,neg_add_cancel,Real.exp_zero,ENNReal.ofReal_one]
  rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add (mul_nonneg hr.le ht) zero_le_one]
  congr 1
  ring

end ProSto.Poisson
