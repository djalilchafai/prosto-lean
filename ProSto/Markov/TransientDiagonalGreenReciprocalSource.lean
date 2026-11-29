import ProSto.Markov.SourceMarkovGHOriginalSpace
import ProSto.Markov.GreenOccupationExpectationSource

/-! Exact refined table cell ch-markov.tex:841:
rho(x,x)<1 implies G(x,x)=1/(1-rho(x,x))<infinity.
The reciprocal concerns total visits, including time zero. Every assertion
retains the strict transience guard, including the arbitrary original-space
interpretation. No quotient at rho=1 is asserted. -/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

/-- The exact transient diagonal table cell on the genuine canonical chain.
All actual first-hit and strong Markov interfaces are derived from the rows. -/
theorem canonical_transient_diagonalGreen_reciprocal_source
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y=1) (x : E)
    (hx : canonicalReturnProbability K hK x x < 1) :
    kernelGreenPotential K x x = 1/(1-canonicalReturnProbability K hK x x) ∧
    kernelGreenPotential K x x < ∞ := by
  have heq := kernelGreenPotential_eq_geometric_return_mean K
    (fun z => (canonicalSourceLawFrom K hK z).measure) actualFirstReturn x
    (canonicalSourceLawFrom K hK x).probability actualFirstReturn_isFirstHitFamily
    (canonicalSourceLawFrom_strongMarkovAtActualFirstHit K hK)
    (canonicalSourceLawFrom_marginal K hK) hx
  change kernelGreenPotential K x x = (1-canonicalReturnProbability K hK x x)⁻¹ at heq
  refine ⟨by simpa only [one_div] using heq, ?_⟩
  rw [heq]
  exact ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hx)

/-- The same table cell for a primitive source chain on an arbitrary sample
space under P^x. The guard and reciprocal use its actual positive-return
event probability; the total occupation count is also its actual count. -/
theorem sourceMarkov_transient_diagonalGreen_reciprocal_source
    {Ω : Type*} [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E) (x : E)
    (hstart : S.initialLaw = fun z => if z=x then 1 else 0)
    (hx : sourceMarkovPositiveHitProbability S x < 1) :
    kernelGreenPotential S.transition x x = 1/(1-sourceMarkovPositiveHitProbability S x) ∧
    kernelGreenPotential S.transition x x < ∞ ∧
    (∫⁻ ω, ∑' n : ℕ, if S.trajectory ω n=x then (1 : ℝ≥0∞) else 0 ∂S.measure) =
      1/(1-sourceMarkovPositiveHitProbability S x) := by
  have hp := sourceMarkov_positiveHit_probability S S.transition S.transition_row_sum x hstart rfl x
  have hc := canonical_transient_diagonalGreen_reciprocal_source
    S.transition S.transition_row_sum x (by rwa [← hp])
  have heq : kernelGreenPotential S.transition x x =
      1/(1-sourceMarkovPositiveHitProbability S x) := by
    rw [hc.1, hp]
  refine ⟨heq, hc.2, ?_⟩
  rw [← sourceMarkov_Green_eq_totalVisitMean_source S x x hstart]
  exact heq

end ProSto.Markov
