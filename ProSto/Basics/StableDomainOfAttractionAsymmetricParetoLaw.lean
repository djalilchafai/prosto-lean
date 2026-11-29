import ProSto.Basics.StableDomainOfAttractionParetoTails
import ProSto.Basics.StableDomainOfAttractionReflectedTails

/-! Actual asymmetric two-sided Pareto mixtures, with all balances,
including the one-sided endpoints. These are primitive original laws,
not stable distributions supplied as an input. -/
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal
noncomputable section
namespace ProSto.Basics

def stableDomainAsymmetricParetoLaw (α : ℝ) (p q : ℝ≥0) : Measure ℝ :=
  p • paretoMeasure 1 α + q • (paretoMeasure 1 α).map (fun x : ℝ => -x)

theorem stableDomainAsymmetricParetoLaw_probability (α : ℝ) (hα : 0 < α)
    (p q : ℝ≥0) (hpq : p+q=1) : IsProbabilityMeasure (stableDomainAsymmetricParetoLaw α p q) := by
  letI : IsProbabilityMeasure (paretoMeasure 1 α) := isProbabilityMeasure_paretoMeasure (by norm_num) hα
  constructor
  simp only [stableDomainAsymmetricParetoLaw,Measure.add_apply,Measure.smul_apply,
    measure_univ,smul_eq_mul,mul_one]
  change (p : ℝ≥0∞)*1+(q : ℝ≥0∞)*1=1
  simpa only [mul_one,ENNReal.coe_add,ENNReal.coe_one] using congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) hpq

theorem stableDomain_asymmetric_pareto_positive_tail (α : ℝ) (hα : 0 < α)
    (p q : ℝ≥0) (x : ℝ) (hx : 1 ≤ x) :
    stableDomainPositiveTail (stableDomainAsymmetricParetoLaw α p q) x = (p : ℝ)*x^(-α) := by
  letI : IsProbabilityMeasure (paretoMeasure 1 α) := isProbabilityMeasure_paretoMeasure (by norm_num) hα
  unfold stableDomainPositiveTail stableDomainAsymmetricParetoLaw
  rw [measureReal_add_apply,measureReal_nnreal_smul_apply,measureReal_nnreal_smul_apply]
  change (p : ℝ)*stableDomainPositiveTail (paretoMeasure 1 α) x+
    (q : ℝ)*stableDomainPositiveTail ((paretoMeasure 1 α).map (fun x : ℝ => -x)) x = _
  rw [stableDomain_reflected_positive_tail,stableDomain_pareto_positive_tail α hα x hx,
    stableDomain_pareto_negative_tail α x (by linarith),mul_zero,add_zero]

theorem stableDomain_asymmetric_pareto_negative_tail (α : ℝ) (hα : 0 < α)
    (p q : ℝ≥0) (x : ℝ) (hx : 1 ≤ x) :
    stableDomainNegativeTail (stableDomainAsymmetricParetoLaw α p q) x = (q : ℝ)*x^(-α) := by
  letI : IsProbabilityMeasure (paretoMeasure 1 α) := isProbabilityMeasure_paretoMeasure (by norm_num) hα
  unfold stableDomainNegativeTail stableDomainAsymmetricParetoLaw
  rw [measureReal_add_apply,measureReal_nnreal_smul_apply,measureReal_nnreal_smul_apply]
  change (p : ℝ)*stableDomainNegativeTail (paretoMeasure 1 α) x+
    (q : ℝ)*stableDomainNegativeTail ((paretoMeasure 1 α).map (fun x : ℝ => -x)) x = _
  rw [stableDomain_reflected_negative_tail,stableDomain_pareto_positive_tail α hα x hx,
    stableDomain_pareto_negative_tail α x (by linarith),mul_zero,zero_add]

theorem stableDomain_asymmetric_pareto_absolute_tail (α : ℝ) (hα : 0 < α)
    (p q : ℝ≥0) (hpq : p+q=1) (x : ℝ) (hx : 1 ≤ x) :
    stableDomainAbsoluteTail (stableDomainAsymmetricParetoLaw α p q) x = x^(-α) := by
  letI := stableDomainAsymmetricParetoLaw_probability α hα p q hpq
  rw [stableDomain_absolute_tail_split _ x (by linarith),
    stableDomain_asymmetric_pareto_positive_tail α hα p q x hx,
    stableDomain_asymmetric_pareto_negative_tail α hα p q x hx,← add_mul]
  have hsum : (p : ℝ)+(q : ℝ)=1 := by exact_mod_cast hpq
  rw [hsum,one_mul]

end ProSto.Basics
