import ProSto.Markov.FiniteMarkovPositiveVarianceClt
import ProSto.Markov.FiniteMarkovZeroVarianceClt
import ProSto.Markov.FiniteMarkovCltPoissonTransfer

/-! Full active source `tlc-fini`, ch-markov.tex:3636–3686, with the printed
finite Liouville/rank-nullity Poisson argument at 3585–3629. Only the original
finite irreducible kernel, actual primitive chain and invariant probability
are premises. No aperiodicity, stationary initial law, Poisson solvability,
bracket limit, Lindeberg condition or target Gaussian contract is assumed.
The genuine zero-variance branch is retained. -/
open MeasureTheory ProbabilityTheory Classical Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {E Ω : Type*} [Fintype E] [DecidableEq E]
  [MeasurableSpace E] [MeasurableSingletonClass E] [MeasurableSpace Ω]

/-- Original CLT for every actual Poisson solution, including variance zero. -/
theorem sourceMarkov_tlc_fini_for_poisson (S : SourceMarkovProcess Ω E)
    (K : E → E → ℝ) (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (htransition : S.transition=realKernelENN K) (hirr : RealKernelIrreducible K)
    (μ : Measure E) (hμ : IsProbabilityMeasure μ)
    (hInv : InvariantENNWeight (realKernelENN K) (fun x => μ {x})) (f g : E → ℝ)
    (hg : finiteMarkovGenerator K g=(fun x => f x-finiteMarkovMean μ f)) :
    letI := S.probability
    0≤finiteMarkovPoissonVariance K μ g ∧
      finiteMarkovPoissonVariance K μ g=
        ∫ x,finiteMarkovOperator K (fun y => (g y)^2) x-(finiteMarkovOperator K g x)^2 ∂μ ∧
      TendstoInDistribution (finiteMarkovNormalizedSum S μ f) atTop id (fun _ => S.measure)
        (gaussianReal 0 (Real.toNNReal (finiteMarkovPoissonVariance K μ g))) := by
  letI := S.probability
  have hv := finiteMarkovPoissonVariance_nonneg K hK hrow μ g
  refine ⟨hv,finiteMarkov_poisson_variance_integral K μ hμ g,?_⟩
  by_cases hzero : finiteMarkovPoissonVariance K μ g=0
  · exact finiteMarkov_zeroVariance_clt S K hK hrow htransition hirr μ hμ hInv f g hg hzero
  · exact finiteMarkov_clt_of_compensated S K μ f g hg
      (finiteMarkov_positiveVariance_compensated_clt S K hK hrow htransition hirr μ hμ hInv g (lt_of_le_of_ne hv (Ne.symm hzero)))

/-- Full original finite Markov CLT: Poisson existence and uniqueness are
proved from Liouville and rank-nullity, the mean is the actual invariant
integral, and every solution supplies the literal Gaussian variance formula. -/
theorem tlc_fini_full_source_theorem (S : SourceMarkovProcess Ω E)
    (K : E → E → ℝ) (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (htransition : S.transition=realKernelENN K) (hirr : RealKernelIrreducible K)
    (μ : Measure E) (hμ : IsProbabilityMeasure μ)
    (hInv : InvariantENNWeight (realKernelENN K) (fun x => μ {x})) (f : E → ℝ) :
    letI := S.probability
    finiteMarkovMean μ f=∫ x,f x ∂μ ∧
    (∃ g,finiteMarkovGenerator K g=(fun x => f x-finiteMarkovMean μ f)) ∧
    (∀ g g',finiteMarkovGenerator K g=(fun x => f x-finiteMarkovMean μ f) →
      finiteMarkovGenerator K g'=(fun x => f x-finiteMarkovMean μ f) →
      (∃ c : ℝ,∀ x,g x=g' x+c) ∧ finiteMarkovPoissonVariance K μ g=finiteMarkovPoissonVariance K μ g') ∧
    (∀ g,finiteMarkovGenerator K g=(fun x => f x-finiteMarkovMean μ f) →
      0≤finiteMarkovPoissonVariance K μ g ∧
      finiteMarkovPoissonVariance K μ g=
        ∫ x,finiteMarkovOperator K (fun y => (g y)^2) x-(finiteMarkovOperator K g x)^2 ∂μ ∧
      TendstoInDistribution (finiteMarkovNormalizedSum S μ f) atTop id (fun _ => S.measure)
        (gaussianReal 0 (Real.toNNReal (finiteMarkovPoissonVariance K μ g)))) := by
  letI := S.probability
  have hΩ : Nonempty Ω := nonempty_of_isProbabilityMeasure S.measure
  let z := S.trajectory (Classical.choice hΩ) 0
  refine ⟨finiteMarkovMean_eq_integral μ hμ f,
    finiteMarkov_centered_poisson_exists K hK hrow hirr z μ hμ hInv f,?_,?_⟩
  · intro g g' hg hg'
    obtain ⟨c,hc⟩ := finiteMarkov_poisson_unique_mod_constant K hK hrow hirr z g g' (hg.trans hg'.symm)
    refine ⟨⟨c,hc⟩,?_⟩
    have he : g=(fun x => g' x+c) := funext hc
    rw [he,finiteMarkovPoissonVariance_add_const K hrow μ g' c]
  · intro g hg
    exact sourceMarkov_tlc_fini_for_poisson S K hK hrow htransition hirr μ hμ hInv f g hg

end ProSto.Markov
