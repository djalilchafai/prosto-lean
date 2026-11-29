import ProSto.Markov.SourceRecurrentReachability
import ProSto.Markov.SourceMarkovGHOriginalSpace
import ProSto.Markov.GreenOccupationExpectationSource

/-! Exact assertion ch-markov.tex:869–870: for x≠y, x leads to y iff
G(x,y)>0. The relation is directed accessibility, not mutual communication.
The off-diagonal guard removes the time-zero contribution. -/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov

/-- The literal source assertion. Positivity of a nonnegative Green series
is positivity of a term; off the diagonal, that term has positive time.
Stochasticity is unnecessary for this algebraic direction equivalence. -/
theorem offDiagonal_accessibility_iff_green_pos_source
    {E : Type*} [Countable E] [DecidableEq E]
    (K : E → E → ℝ≥0∞) (x y : E) (hne : x≠y) :
    sourceKernelLeads K x y ↔ 0<kernelGreenPotential K x y := by
  constructor
  · rintro ⟨n,hn,hp⟩
    exact hp.trans_le (ENNReal.le_tsum (f := fun n => countableKernelPower K n x y) n)
  · intro hp
    by_contra hnone
    have hz (n : ℕ) : countableKernelPower K n x y=0 := by
      cases n with
      | zero => simp [countableKernelPower,hne]
      | succ n =>
        exact le_antisymm (le_of_not_gt (fun h => hnone ⟨n+1,by omega,h⟩)) bot_le
    have hzero : kernelGreenPotential K x y=0 := by simp [kernelGreenPotential,hz]
    rw [hzero] at hp
    exact lt_irrefl _ hp

variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

/-- The printed Green positivity is exactly positivity of the actual first
strictly-positive hit probability on the genuine canonical chain. -/
theorem canonical_offDiagonal_green_pos_iff_hit_source
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' w, K z w=1) (x y : E) (hne : x≠y) :
    0<kernelGreenPotential K x y ↔ 0<canonicalReturnProbability K hK x y := by
  rw [← offDiagonal_accessibility_iff_green_pos_source K x y hne,
    canonicalReturnProbability_pos_iff_leads]

/-- Original-space interpretation under P^x: the same directed accessibility
criterion is literal Green positivity, actual positive-hit event positivity,
and positivity of the actual total occupation expectation. -/
theorem sourceMarkov_offDiagonal_green_accessibility_source
    {Ω : Type*} [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E) (x y : E)
    (hstart : S.initialLaw = fun z => if z=x then 1 else 0) (hne : x≠y) :
    (sourceKernelLeads S.transition x y ↔ 0<kernelGreenPotential S.transition x y) ∧
    (0<kernelGreenPotential S.transition x y ↔
      0<S.measure {ω | ∃ n : ℕ, 0<n ∧ S.trajectory ω n=y}) ∧
    (0<kernelGreenPotential S.transition x y ↔
      0<(∫⁻ ω, ∑' n : ℕ, if S.trajectory ω n=y then (1 : ℝ≥0∞) else 0 ∂S.measure)) := by
  refine ⟨offDiagonal_accessibility_iff_green_pos_source S.transition x y hne, ?_, ?_⟩
  · have hp := sourceMarkov_positiveHit_probability S S.transition S.transition_row_sum
      x hstart rfl y
    change S.measure {ω | ∃ n : ℕ, 0<n ∧ S.trajectory ω n=y} = _ at hp
    rw [hp]
    exact canonical_offDiagonal_green_pos_iff_hit_source S.transition S.transition_row_sum x y hne
  · rw [← sourceMarkov_Green_eq_totalVisitMean_source S x y hstart]

end ProSto.Markov
