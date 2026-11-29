import ProSto.Markov.AbsorptionFiniteHittingEvent

/-!
# Homogeneous suffix shift for finite Markov path laws

The first-step recurrence for hitting probabilities needs the law after the
first transition to be the fresh finite-prefix law started at the next state.
This module records the coordinate shift, the invariant transition row, and
the horizon-zero base case. The general induction still requires covariance
of `IicProdIoc` under the shift, including a reindexing of the one-point
`Ioc` factor.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProSto.Markov

variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

/-- Drop time zero and relabel coordinates `1,...,n+1` as `0,...,n`. -/
def shiftFiniteHistory (n : ℕ) :
    (Π _i : Finset.Iic (n + 1), E) → Π _i : Finset.Iic n, E :=
  fun h i => h ⟨i.1 + 1, Finset.mem_Iic.mpr (by
    have hi := Finset.mem_Iic.mp i.2
    omega)⟩

/-- The initial two-coordinate history with current state `x` and next state `y`. -/
def initialTwoHistory (x y : E) : Π _i : Finset.Iic 1, E :=
  fun i => if i.1 = 0 then x else y

omit [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E] in
@[simp]
theorem initialTwoHistory_zero (x y : E) :
    initialTwoHistory x y ⟨0, Finset.mem_Iic.mpr (by omega)⟩ = x := by
  simp [initialTwoHistory]

omit [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E] in
@[simp]
theorem initialTwoHistory_one (x y : E) :
    initialTwoHistory x y ⟨1, Finset.mem_Iic.mpr (by omega)⟩ = y := by
  simp [initialTwoHistory]

/-- The transition row is invariant under the suffix relabelling: its value
depends only on the last state, which is preserved by `shiftFiniteHistory`. -/
theorem homogeneousStepKernel_shift (K : E → E → ℝ≥0∞) (n : ℕ) :
    homogeneousStepKernel K (n + 1) =
      homogeneousStepKernel K n ∘ₖ
        Kernel.deterministic (shiftFiniteHistory n) (by fun_prop) := by
  rw [Kernel.comp_deterministic_eq_comap]
  ext h s hs
  change transitionRowMeasure K (h ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩) s =
    transitionRowMeasure K ((shiftFiniteHistory n h)
      ⟨n, Finset.mem_Iic.mpr le_rfl⟩) s
  congr 1

/-- At horizon zero, dropping time zero from the fixed two-state history
leaves the point mass at the next state. This is the base case for the desired
suffix-shift identity. -/
theorem homogeneousPartialTraj_suffixShift_zero
    (K : E → E → ℝ≥0∞) (x y : E) :
    (ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ => E)
      (homogeneousStepKernel K) 1 1 (initialTwoHistory x y)).map (shiftFiniteHistory 0) =
      ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ => E)
        (homogeneousStepKernel K) 0 0 (fun _ => y) := by
  simp only [ProbabilityTheory.Kernel.partialTraj_self, Kernel.id_apply, Measure.map_dirac]
  congr 1

end ProSto.Markov
