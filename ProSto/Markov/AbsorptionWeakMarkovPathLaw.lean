import ProSto.Markov.AbsorptionFinitePrefixMarginal

/-!
# One-step conditional law for the constructed Markov path measure

The course's first-step decomposition is represented by the regular
conditional distribution of the next coordinate given the finite past. This
module records that Mathlib's Ionescu–Tulcea law has exactly the homogeneous
transition kernel as that conditional distribution.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProSto.Markov

variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]
  [Nonempty E]

/-- Given the path through time `n`, the conditional law of the next state is
the homogeneous transition row at the current state. -/
theorem condDistrib_homogeneousMarkovPathMeasure
    (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1) (x : E) (n : ℕ) :
    ProbabilityTheory.condDistrib (fun ω : ℕ → E => ω (n + 1))
      (Preorder.frestrictLe n) (homogeneousMarkovPathMeasure K hrow x) =ᵐ[
        (homogeneousMarkovPathMeasure K hrow x).map (Preorder.frestrictLe n)]
      homogeneousStepKernel K n := by
  classical
  let : ∀ k, IsMarkovKernel (homogeneousStepKernel K k) :=
    fun k => homogeneousStepKernel_isMarkov K hrow k
  exact ProbabilityTheory.Kernel.condDistrib_trajMeasure

end ProSto.Markov
