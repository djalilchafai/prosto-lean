import ProSto.Markov.AbsorptionIonescuTulceaPathLaw

/-!
# Finite marginals of the Ionescu–Tulcea Markov path law

This module isolates the prefix projection identity needed to interpret the
finite cylinders used in `ch-markov.tex`, lines 105–127. The proof pushes the
trajectory law through `frestrictLe`, then uses Mathlib's
`traj_map_frestrictLe` theorem.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProSto.Markov

variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

/-- Mapping the Ionescu–Tulcea law to a finite prefix is the same as composing
the initial history law with the finite Ionescu–Tulcea kernel. -/
theorem homogeneousMarkovPathMeasure_prefix
    (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1) (x : E) (n : ℕ) :
    (homogeneousMarkovPathMeasure K hrow x).map (Preorder.frestrictLe n) =
      ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ => E)
        (homogeneousStepKernel K) 0 n ∘ₘ
        (Measure.dirac x).map (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => E)).symm := by
  classical
  let : ∀ k, IsMarkovKernel (homogeneousStepKernel K k) :=
    fun k => homogeneousStepKernel_isMarkov K hrow k
  rw [homogeneousMarkovPathMeasure, ProbabilityTheory.Kernel.trajMeasure,
    Measure.map_comp _ _ (by fun_prop), ProbabilityTheory.Kernel.traj_map_frestrictLe]

end ProSto.Markov
