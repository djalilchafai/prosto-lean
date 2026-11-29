import ProSto.Markov.FiniteSourceRecurrentCapture
import ProSto.Markov.SourceMarkovProcessLawTransfer

/-! Exact source atom ch-markov.tex:921–922: if the state space is finite,
there must be a recurrent state. Original source processes imply a nonempty
state space; bare stochastic kernels on an empty space do not. Recurrence is
actual positive-return probability1, equivalently infinite total Green. -/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E] [Finite E]

/-- Literal finite-state source existence on any original sample space.
No irreducibility, recurrent-state witness, invariant law or nonemptiness
premise is supplied. The process itself yields nonemptiness and recurrence. -/
theorem sourceMarkov_finite_recurrentState_exists_source
    {Ω : Type*} [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E) :
    Nonempty E ∧ ∃ x : E,
      canonicalReturnProbability S.transition S.transition_row_sum x x=1 ∧
      kernelGreenPotential S.transition x x=∞ ∧
      (∀ᵐ ω ∂(canonicalSourceLawFrom S.transition S.transition_row_sum x).measure,
        ∃ n : ℕ,0<n ∧ ω n=x) := by
  obtain ⟨x,hx⟩ := finite_source_recurrent_nonempty S
  exact ⟨⟨x⟩,x,hx,(sourceStateRecurrent_iff_green _ _ x).mp hx,
    (sourceStateRecurrent_iff_actual_return _ _ x).mp hx⟩

/-- Finite nonempty stochastic kernels have an actual recurrent state, with
no irreducibility assumption. Nonempty E is essential in this kernel-only
formulation and follows automatically from any original source process. -/
theorem canonical_finite_recurrentState_exists_source [Nonempty E]
    (K : E → E → ℝ≥0∞) (hK : ∀ z, ∑' w, K z w=1) :
    ∃ x : E, canonicalReturnProbability K hK x x=1 ∧
      kernelGreenPotential K x x=∞ ∧
      (∀ᵐ ω ∂(canonicalSourceLawFrom K hK x).measure,∃ n : ℕ,0<n ∧ ω n=x) := by
  let a : E := Classical.choice inferInstance
  let ν : E → ℝ≥0∞ := fun z => if z=a then 1 else 0
  have hν : ∑' z,ν z=1 := by simp [ν]
  let S := sourceMarkovProcess_from_initial_kernel ν hν K hK
  exact (sourceMarkov_finite_recurrentState_exists_source S).2

end ProSto.Markov
