import ProSto.Markov.FiniteMarkovConditionalVarianceBracket
import ProSto.Markov.LgnMarkovFullSourceTheorem

/-! The original signed source LGN identifies the actual variance-bracket
limit for every finite irreducible chain and its original initial law. -/
open MeasureTheory ProbabilityTheory Classical Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {E Ω : Type*} [Fintype E] [DecidableEq E]
  [MeasurableSpace E] [MeasurableSingletonClass E] [MeasurableSpace Ω]

theorem finiteMarkov_actual_irreducible (S : SourceMarkovProcess Ω E)
    (K : E → E → ℝ) (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (htransition : S.transition=realKernelENN K) (hirr : RealKernelIrreducible K) :
    ∀ x y,∃ n,0<n ∧ 0<countableKernelPower S.transition n x y := by
  intro x y
  obtain ⟨n,hn,hp⟩ := hirr x y
  rw [htransition]
  exact ⟨n,hn,(realKernelPower_pos_iff_countableKernelPower_pos K hK
    (realKernelPower_bounds_and_convolution_summable K hK hrow).2 _ _ _).mp hp⟩

theorem finiteMarkov_bracket_strongLaw (S : SourceMarkovProcess Ω E)
    (K : E → E → ℝ) (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (htransition : S.transition=realKernelENN K) (hirr : RealKernelIrreducible K)
    (μ : Measure E) (hμ : IsProbabilityMeasure μ)
    (hInv : InvariantENNWeight (realKernelENN K) (fun x => μ {x})) (g : E → ℝ) :
    ∀ᵐ ω ∂S.measure,Tendsto (fun n =>
      ProSto.Martingales.obliqueBracket (sourceMarkovProcessFiltration S) S.measure
        (finiteMarkovCompensated S K g) n ω/(n : ℝ)) atTop (𝓝 (finiteMarkovPoissonVariance K μ g)) := by
  letI := hμ
  have hi := finiteMarkov_actual_irreducible S K hK hrow htransition hirr
  have hInvS : InvariantENNWeight S.transition (fun x => μ {x}) := by rw [htransition]; exact hInv
  have hp := irreducible_invariantProbability_positiveRecurrent S.transition S.transition_row_sum
    (fun x => μ {x}) hInvS (probabilityMeasure_atom_sum μ hμ) hi
  have hl := (sourceMarkov_lgn_markov_full_source_theorem S hi hp.1).2.2 (fun x => (hp.2 x).1)
    μ hμ hInvS (finiteMarkovStepVariance K g) (finiteMarkov_test_integrable μ _)
  have hb := finiteMarkov_bracket_sum S K hK hrow htransition g
  filter_upwards [hl,hb] with ω hl hb
  simpa only [hb,pathRewardSum,finiteMarkovPoissonVariance,finiteMarkovMean_apply,tsum_fintype] using hl

end ProSto.Markov
