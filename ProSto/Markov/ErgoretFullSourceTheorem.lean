import ProSto.Markov.OccupationFrequencyInitialLaw
import ProSto.Markov.TransientStateOccupationFrequency

/-! Full original `ergoret`, ch-markov.tex:2153–2200. Original
irreducibility, an arbitrary initial state/law, and the actual occupation
count and actual positive return expectation. The transient, recurrent-null
and positive recurrent cases are all retained. -/
open MeasureTheory ProbabilityTheory Classical Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

theorem canonicalMeanReturn_reciprocal_mem_unitInterval
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1) (x : E) :
    ((canonicalMeanReturnTime K hK x)⁻¹).toReal ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have hh := ENNReal.toReal_mono ENNReal.one_ne_top
    (ENNReal.inv_le_one.mpr (one_le_canonicalMeanReturnTime K hK x))
  simpa only [ENNReal.toReal_one] using hh

/-- Full original occupation-frequency lemma for the actual canonical chain,
from every initial state and with the genuine extended positive return mean. -/
theorem canonical_ergoret_full_source_theorem
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' y, K z y = 1)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower K n u v)
    (x y : E) :
    ((canonicalMeanReturnTime K hK x)⁻¹).toReal ∈ Set.Icc (0 : ℝ) 1 ∧
    ∀ᵐ ω ∂(canonicalSourceLawFrom K hK y).measure,
      Tendsto (fun n => (singletonVisitCount x ω n : ℝ)/(n : ℝ)) atTop
        (𝓝 ((canonicalMeanReturnTime K hK x)⁻¹).toReal) := by
  refine ⟨canonicalMeanReturn_reciprocal_mem_unitInterval K hK x, ?_⟩
  by_cases hr : sourceStateRecurrent K hK x
  · apply canonical_recurrent_occupation_frequency_of_hits K hK x y hr
    exact sourceStateRecurrent_reachable_hits_back K hK hr (hirr x y)
  · exact canonical_transient_state_occupation_frequency K hK x y
      ((sourceStateTransient_iff_not_recurrent K hK x).mpr hr)

/-- The exact original lemma on any primitive original sample space and with
its arbitrary original initial law. No stationary law or regeneration
interface is a hypothesis. -/
theorem sourceMarkov_ergoret_full_source_theorem
    {Ω : Type*} [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0 < n ∧ 0 < countableKernelPower S.transition n u v)
    (x : E) :
    ((canonicalMeanReturnTime S.transition S.transition_row_sum x)⁻¹).toReal ∈ Set.Icc (0 : ℝ) 1 ∧
    ∀ᵐ ω ∂S.measure,
      Tendsto (fun n => (singletonVisitCount x (S.trajectory ω) n : ℝ)/(n : ℝ)) atTop
        (𝓝 ((canonicalMeanReturnTime S.transition S.transition_row_sum x)⁻¹).toReal) := by
  refine ⟨canonicalMeanReturn_reciprocal_mem_unitInterval _ _ x, ?_⟩
  refine sourceMarkov_ae_of_canonical_all_starts S x
    (fun η => Tendsto (fun n => (singletonVisitCount x η n : ℝ)/(n : ℝ)) atTop
      (𝓝 ((canonicalMeanReturnTime S.transition S.transition_row_sum x)⁻¹).toReal)) ?_
  intro y
  exact (canonical_ergoret_full_source_theorem S.transition S.transition_row_sum hirr x y).2

end ProSto.Markov
