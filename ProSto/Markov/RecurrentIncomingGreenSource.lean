import ProSto.Markov.SourceMarkovGHOriginalSpace

/-! The left recurrent-target table cell, ch-markov.tex:846:
rho(y,x)>0 implies G(y,x)=infinity, for a recurrent target x.
The proof uses the genuine first-positive-hit factorization. The original-space
endpoint also identifies G with the actual total occupation expectation.
This module asserts no quotient and does not change the corrected diagonal G*.
-/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

/-- A recurrent target has infinite incoming Green potential whenever its
actual positive-hit probability from the starting state is positive. Both the
positive-time and printed total-time Green potentials are infinite. -/
theorem canonical_recurrent_incomingGreen_source
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' w, K z w = 1) (x y : E)
    (hx : canonicalReturnProbability K hK x x = 1)
    (hy : 0 < canonicalReturnProbability K hK y x) :
    kernelGreenPotentialStar K y x = ∞ ∧ kernelGreenPotential K y x = ∞ := by
  have hstar := ((canonical_markovGH_source_theorem K hK).2.2.2.1 x).mp hx
  have hdiag : kernelGreenPotential K x x = ∞ := by
    rw [kernelGreenPotential_diag_eq_one_add_star, hstar, add_top]
  have hfactor := kernelGreenPotentialStar_eq_kernelGreenPotential_mul_hitProbability K
    (fun z => (canonicalSourceLawFrom K hK z).measure) actualFirstReturn
    (canonicalSourceLawFrom_marginal K hK) actualFirstReturn_isFirstHitFamily
    (canonicalSourceLawFrom_strongMarkovAtActualFirstHit K hK) y x
  change kernelGreenPotentialStar K y x = kernelGreenPotential K x x *
    canonicalReturnProbability K hK y x at hfactor
  have hs : kernelGreenPotentialStar K y x = ∞ := by
    rw [hfactor, hdiag, ENNReal.top_mul (ne_of_gt hy)]
  refine ⟨hs, ?_⟩
  unfold kernelGreenPotential
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  change countableKernelPower K 0 y x + kernelGreenPotentialStar K y x = ∞
  rw [hs, add_top]

/-- The printed implication on any primitive source Markov chain started at y.
Its premise uses the actual original-space positive-hit event. The conclusion
is both the source kernel potential and the total actual occupation mean.
No path-law or strong-Markov hypothesis is supplied by the caller. -/
theorem sourceMarkov_recurrent_incomingGreen_source
    {Ω : Type*} [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E) (x y : E)
    (hstart : S.initialLaw = fun z => if z=y then 1 else 0)
    (hx : canonicalReturnProbability S.transition S.transition_row_sum x x = 1)
    (hy : 0 < S.measure {ω | ∃ n : ℕ, 0<n ∧ S.trajectory ω n=x}) :
    kernelGreenPotential S.transition y x = ∞ ∧
    (∫⁻ ω, pathVisitCount x (S.trajectory ω) ∂S.measure) = ∞ := by
  have hp := sourceMarkov_positiveHit_probability S S.transition S.transition_row_sum y hstart rfl x
  change S.measure {ω | ∃ n : ℕ, 0<n ∧ S.trajectory ω n=x} = _ at hp
  have hc := canonical_recurrent_incomingGreen_source S.transition S.transition_row_sum x y hx
    (by rwa [← hp])
  refine ⟨hc.2, ?_⟩
  have hi := lintegral_map (μ := S.measure) (pathVisitCount_measurable x) S.measurable_trajectory
  rw [sourceMarkov_pointStart_pathLaw S S.transition S.transition_row_sum y hstart rfl] at hi
  rw [← hi]
  exact (pathGreenPotential_eq_kernelGreenPotential S.transition
    (fun z => (canonicalSourceLawFrom S.transition S.transition_row_sum z).measure)
    (canonicalSourceLawFrom_marginal S.transition S.transition_row_sum) y x).trans hc.2

end ProSto.Markov
