import ProSto.Markov.FiniteMarkovZeroVariance
import ProSto.Markov.FiniteMarkovPoissonBoundaryTerm
import ProSto.Markov.SourceDistributionLawTransport

/-! The genuine variance-zero branch of the original finite-chain CLT.
The principal variance-one martingale CLT is not applied in this branch. -/
open MeasureTheory ProbabilityTheory Classical Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {E Ω : Type*} [Fintype E] [DecidableEq E]
  [MeasurableSpace E] [MeasurableSingletonClass E] [MeasurableSpace Ω]

theorem finiteMarkov_zeroVariance_clt (S : SourceMarkovProcess Ω E)
    (K : E → E → ℝ) (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (htransition : S.transition=realKernelENN K) (hirr : RealKernelIrreducible K)
    (μ : Measure E) (hμ : IsProbabilityMeasure μ)
    (hInv : InvariantENNWeight (realKernelENN K) (fun x => μ {x})) (f g : E → ℝ)
    (hg : finiteMarkovGenerator K g=(fun x => f x-finiteMarkovMean μ f))
    (hv : finiteMarkovPoissonVariance K μ g=0) :
    letI := S.probability
    TendstoInDistribution (finiteMarkovNormalizedSum S μ f) atTop id (fun _ => S.measure)
      (gaussianReal 0 (Real.toNNReal (finiteMarkovPoissonVariance K μ g))) := by
  letI := S.probability
  have hM := finiteMarkov_zeroVariance_martingale S K hK hrow htransition hirr μ hμ hInv g hv
  have he (n : ℕ) : finiteMarkovBoundaryTerm S g n=ᵐ[S.measure] finiteMarkovNormalizedSum S μ f n := by
    filter_upwards [hM] with ω hω
    rw [finiteMarkov_poisson_normalized_identity S K μ f g hg n ω,hω n]
    simp
  have hp : TendstoInMeasure S.measure (finiteMarkovNormalizedSum S μ f) atTop (0 : Ω → ℝ) :=
    (finiteMarkovBoundaryTerm_tendsto S g).congr he Filter.EventuallyEq.rfl
  have hd := hp.tendstoInDistribution (fun n => (finiteMarkovNormalizedSum_measurable S μ f n).aemeasurable)
  apply sourceDistribution_retarget_law S.measure S.measure
    (gaussianReal 0 (Real.toNNReal (finiteMarkovPoissonVariance K μ g)))
    (finiteMarkovNormalizedSum S μ f) (0 : Ω → ℝ) id hd measurable_id.aemeasurable
  simp only [hv,Real.toNNReal_zero,gaussianReal_zero_var,Measure.map_id]
  change Measure.map (fun _ : Ω => (0 : ℝ)) S.measure=Measure.dirac 0
  simp

end ProSto.Markov
