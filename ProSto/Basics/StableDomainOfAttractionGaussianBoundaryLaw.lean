import ProSto.Basics.StableDomainOfAttractionParetoMean
import ProSto.Basics.StableDomainOfAttractionAsymmetricParetoLaw

/-! A genuine centered infinite-second-moment primitive law at the
Gaussian domain boundary. Its Gaussian attraction is a remaining proof
obligation, so this module alone is not labelled a source counterexample.
Symmetry here serves the boundary counterexample only; the non-Gaussian
stable companion retains all asymmetric tail balances. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace ProSto.Basics

def stableDomainGaussianBoundaryLaw : Measure ℝ :=
  stableDomainAsymmetricParetoLaw 2 (1/2) (1/2)

instance stableDomainGaussianBoundaryLaw_probability : IsProbabilityMeasure stableDomainGaussianBoundaryLaw :=
  stableDomainAsymmetricParetoLaw_probability 2 (by norm_num) (1/2) (1/2) (by norm_num)

theorem stableDomainGaussianBoundaryLaw_integrable_id :
    Integrable (id : ℝ → ℝ) stableDomainGaussianBoundaryLaw := by
  have hi := stableDomain_pareto_integrable_id 2 (by norm_num)
  have hn : Integrable (id : ℝ → ℝ) ((paretoMeasure 1 2).map (fun x : ℝ => -x)) := by
    apply (integrable_map_measure (f := fun x : ℝ => -x) (g := id) (by fun_prop) (by fun_prop)).mpr
    convert hi.neg using 1
    funext x
    rfl
  exact (hi.smul_measure_nnreal).add_measure (hn.smul_measure_nnreal)

theorem stableDomainGaussianBoundaryLaw_mean_zero :
    (∫ x : ℝ, x ∂stableDomainGaussianBoundaryLaw) = 0 := by
  have hi := stableDomain_pareto_integrable_id 2 (by norm_num)
  have hn : Integrable (id : ℝ → ℝ) ((paretoMeasure 1 2).map (fun x : ℝ => -x)) := by
    apply (integrable_map_measure (f := fun x : ℝ => -x) (g := id) (by fun_prop) (by fun_prop)).mpr
    convert hi.neg using 1
    funext x
    rfl
  have hm : (∫ x : ℝ, x ∂paretoMeasure 1 2) = 2 := by
    rw [stableDomain_pareto_integral_id 2 (by norm_num)]; norm_num
  have hnm : (∫ x : ℝ, x ∂(paretoMeasure 1 2).map (fun x : ℝ => -x)) = -2 := by
    rw [integral_map (by fun_prop) (by fun_prop)]
    rw [show (fun x : ℝ => -x) = -(id : ℝ → ℝ) by funext x; rfl,integral_neg']
    exact congrArg Neg.neg hm 
  unfold stableDomainGaussianBoundaryLaw stableDomainAsymmetricParetoLaw
  have hip : Integrable (fun x : ℝ => x) (paretoMeasure 1 2) := hi
  have hnp : Integrable (fun x : ℝ => x) ((paretoMeasure 1 2).map (fun x : ℝ => -x)) := hn
  rw [integral_add_measure hip.smul_measure_nnreal hnp.smul_measure_nnreal,
    integral_smul_nnreal_measure,integral_smul_nnreal_measure]
  simp only [NNReal.smul_def,smul_eq_mul,hm,hnm]
  norm_num

theorem stableDomainGaussianBoundaryLaw_not_memLp_two :
    ¬ MemLp (id : ℝ → ℝ) 2 stableDomainGaussianBoundaryLaw := by
  intro hL2
  have hi := hL2.integrable_sq
  unfold stableDomainGaussianBoundaryLaw stableDomainAsymmetricParetoLaw at hi
  have hl := hi.left_of_add_measure
  change Integrable (fun x : ℝ => x^2) (((↑(1/2 : ℝ≥0)) : ℝ≥0∞) • paretoMeasure 1 2) at hl
  have hp := (integrable_smul_measure (c := ((↑(1/2 : ℝ≥0)) : ℝ≥0∞)) (by norm_num) (by simp)).mp hl
  have hP : MemLp (id : ℝ → ℝ) 2 (paretoMeasure 1 2) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr hp
  exact stableDomain_pareto_not_memLp_two 2 (by norm_num) (by norm_num) hP


theorem stableDomainGaussianBoundaryLaw_second_moment_infinite :
    (∫⁻ x : ℝ, ENNReal.ofReal (x^2) ∂stableDomainGaussianBoundaryLaw) = ⊤ := by
  by_contra hne
  have hnn : 0 ≤ᵐ[stableDomainGaussianBoundaryLaw] (fun x : ℝ => x^2) :=
    Filter.Eventually.of_forall fun x => sq_nonneg x
  have hfin : HasFiniteIntegral (fun x : ℝ => x^2) stableDomainGaussianBoundaryLaw :=
    (hasFiniteIntegral_iff_ofReal hnn).mpr (lt_top_iff_ne_top.mpr hne)
  have hi : Integrable (fun x : ℝ => x^2) stableDomainGaussianBoundaryLaw := ⟨by fun_prop,hfin⟩
  exact stableDomainGaussianBoundaryLaw_not_memLp_two
    ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr hi)

end ProSto.Basics
