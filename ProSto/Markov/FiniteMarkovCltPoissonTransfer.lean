import ProSto.Markov.FiniteMarkovPoissonBoundaryTerm
import ProSto.Markov.FiniteMarkovPoissonVariance

/-! The printed Slutsky step restores the bounded Poisson boundary term.
The variance formula is an actual invariant integral and is unchanged by the
additive constant ambiguity of the Poisson solution. -/
open MeasureTheory ProbabilityTheory Classical Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {E Ω : Type*} [Fintype E] [DecidableEq E]
  [MeasurableSpace E] [MeasurableSingletonClass E] [MeasurableSpace Ω]

theorem finiteMarkov_poisson_variance_integral (K : E → E → ℝ) (μ : Measure E)
    (hμ : IsProbabilityMeasure μ) (g : E → ℝ) :
    finiteMarkovPoissonVariance K μ g=
      ∫ x,finiteMarkovOperator K (fun y => (g y)^2) x-(finiteMarkovOperator K g x)^2 ∂μ :=
  finiteMarkovMean_eq_integral μ hμ (finiteMarkovStepVariance K g)

theorem finiteMarkovStepVariance_add_const (K : E → E → ℝ)
    (hrow : ∀ x,∑' y,K x y=1) (g : E → ℝ) (c : ℝ) (x : E) :
    finiteMarkovStepVariance K (fun y => g y+c) x=finiteMarkovStepVariance K g x := by
  have hc : finiteMarkovOperator K (fun _ => c)=(fun _ => c) := by
    have hh := finiteMarkovGenerator_constant K hrow c
    change finiteMarkovOperator K (fun _ => c)-(fun _ => c)=0 at hh
    exact sub_eq_zero.mp hh
  have hp : finiteMarkovOperator K (fun y => g y+c)=finiteMarkovOperator K g+(fun _ => c) := by
    change finiteMarkovOperator K (g+(fun _ => c))=_
    rw [map_add,hc]
  rw [finiteMarkovStepVariance_eq_centered_square K hrow,finiteMarkovStepVariance_eq_centered_square K hrow]
  apply Finset.sum_congr rfl
  intro y _
  rw [congrFun hp x]
  change K x y*((g y+c)-(finiteMarkovOperator K g x+c))^2=K x y*(g y-finiteMarkovOperator K g x)^2
  ring

theorem finiteMarkovPoissonVariance_add_const (K : E → E → ℝ)
    (hrow : ∀ x,∑' y,K x y=1) (μ : Measure E) (g : E → ℝ) (c : ℝ) :
    finiteMarkovPoissonVariance K μ (fun y => g y+c)=finiteMarkovPoissonVariance K μ g := by
  unfold finiteMarkovPoissonVariance
  congr 1
  ext x
  exact finiteMarkovStepVariance_add_const K hrow g c x

theorem finiteMarkov_clt_of_compensated (S : SourceMarkovProcess Ω E)
    (K : E → E → ℝ) (μ : Measure E) (f g : E → ℝ)
    (hg : finiteMarkovGenerator K g=(fun x => f x-finiteMarkovMean μ f))
    (hclt : letI := S.probability
      TendstoInDistribution (fun n ω => -finiteMarkovCompensated S K g n ω/Real.sqrt (n : ℝ))
        atTop id (fun _ => S.measure) (gaussianReal 0 (Real.toNNReal (finiteMarkovPoissonVariance K μ g)))) :
    letI := S.probability
    TendstoInDistribution (finiteMarkovNormalizedSum S μ f) atTop id (fun _ => S.measure)
      (gaussianReal 0 (Real.toNNReal (finiteMarkovPoissonVariance K μ g))) := by
  letI := S.probability
  have hh := hclt.add_of_tendstoInMeasure_const (finiteMarkovBoundaryTerm_tendsto S g)
    (fun n => (finiteMarkovBoundaryTerm_measurable S g n).aemeasurable)
  apply MeasureTheory.TendstoInDistribution.congr _ (Filter.Eventually.of_forall (fun _ => add_zero _)) hh
  intro n
  filter_upwards [] with ω
  exact (finiteMarkov_poisson_normalized_identity S K μ f g hg n ω).symm

end ProSto.Markov
