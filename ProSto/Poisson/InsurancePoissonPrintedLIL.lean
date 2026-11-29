import ProSto.Basics.IidRealLILPrintedNormalization
import ProSto.Poisson.InsurancePoissonRuinDriftIncrements

/-! The literal two-sided ±σ normalization in exam2025:445–453.
The actual iid insurance increments and their variance are derived from
the primitive original model. Neither a LIL nor a variance identity is
an input to this source endpoint. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace ProSto.Poisson

theorem InsurancePoissonRuinDriftModel.critical_lil_printed_normalization
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E X : ℕ → Ω → ℝ} {rate mean second capital premium : ℝ}
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium)
    (hcritical : mean-premium/rate=0) :
    ∀ᵐ ω ∂P,
      liminf (fun n => ((insuranceRuinWalk (fun i => E i ω) (fun i => X i ω) premium n /
        Real.sqrt (2*(n:ℝ)*Real.log (Real.log (n:ℝ))) : ℝ):EReal)) atTop =
          -(Real.sqrt ((second-mean^2)+premium^2/rate^2) : ℝ) ∧
      limsup (fun n => ((insuranceRuinWalk (fun i => E i ω) (fun i => X i ω) premium n /
        Real.sqrt (2*(n:ℝ)*Real.log (Real.log (n:ℝ))) : ℝ):EReal)) atTop =
          (Real.sqrt ((second-mean^2)+premium^2/rate^2) : ℝ) := by
  have hp : premium=mean*rate := (div_eq_iff h.rate_pos.ne').mp (sub_eq_zero.mp hcritical).symm
  have hh := ProSto.Basics.iidRealLIL_original_space_printed_normalization P
    (insuranceRuinDriftIncrement E X premium) h.increment_measurable
    h.increment_independent h.increment_identical (h.increment_memLp_two 0)
    (h.critical_increment_centered hp) h.increment_variance_pos
  simpa only [insuranceRuinDrift_increment_sum_eq_walk,h.increment_variance] using hh

theorem InsurancePoissonRuinDriftModel.critical_printed_variance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E X : ℕ → Ω → ℝ} {rate mean second capital premium : ℝ}
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium)
    (hcritical : mean-premium/rate=0) :
    (second-mean^2)+premium^2/rate^2 = second ∧ 0 < second := by
  have hp : premium=mean*rate := (div_eq_iff h.rate_pos.ne').mp (sub_eq_zero.mp hcritical).symm
  have hv := h.critical_increment_variance hp
  exact ⟨h.increment_variance.symm.trans hv,hv ▸ h.increment_variance_pos⟩

end ProSto.Poisson
