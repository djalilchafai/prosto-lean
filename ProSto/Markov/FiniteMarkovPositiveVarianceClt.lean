import ProSto.Markov.FiniteMarkovBracketStrongLaw
import ProSto.Markov.BoundedMartingalePositiveVarianceClt

/-! Positive-variance martingale step of active `tlc-fini`,
ch-markov.tex 3661–3682. The actual compensated source process is L² and has
bounded actual increments; its bracket limit is derived by the finite-chain
strong law. Thus the original conditional Lindeberg condition is derived and
the accepted principal martingale CLT applies. The original initial law is
unrestricted and no aperiodicity assumption is introduced. -/
open MeasureTheory ProbabilityTheory Classical Filter
open scoped ENNReal Topology
set_option autoImplicit false
noncomputable section
namespace ProSto.Markov
variable {E Ω : Type*} [Fintype E] [DecidableEq E]
    [MeasurableSpace E] [MeasurableSingletonClass E] [MeasurableSpace Ω]

/-- The sign useful in the printed Poisson/additive-functional remainder
argument. The Gaussian variance is exactly the actual invariant row variance. -/
theorem finiteMarkov_positiveVariance_compensated_clt
    (S : SourceMarkovProcess Ω E) (K : E → E → ℝ)
    (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (htransition : S.transition=realKernelENN K) (hirr : RealKernelIrreducible K)
    (μ : Measure E) (hμ : IsProbabilityMeasure μ)
    (hInv : InvariantENNWeight (realKernelENN K) (fun x => μ {x})) (g : E → ℝ)
    (hv : 0<finiteMarkovPoissonVariance K μ g) :
    letI : IsProbabilityMeasure S.measure := S.probability
    TendstoInDistribution (fun n ω => -finiteMarkovCompensated S K g n ω/Real.sqrt (n : ℝ))
      atTop id (fun _ => S.measure)
      (gaussianReal 0 (Real.toNNReal (finiteMarkovPoissonVariance K μ g))) := by
  letI := S.probability
  obtain ⟨B,hBnonneg,hB⟩ := finiteMarkovCompensated_increment_bound S K g
  exact boundedMartingale_positiveVariance_clt S.measure (sourceMarkovProcessFiltration S)
    (finiteMarkovCompensated S K g) (finiteMarkovCompensated_martingale S K hK hrow htransition g)
    (finiteMarkovCompensated_memLp S K g) B hB (finiteMarkovPoissonVariance K μ g) hv
    (finiteMarkov_bracket_strongLaw S K hK hrow htransition hirr μ hμ hInv g)

end ProSto.Markov
