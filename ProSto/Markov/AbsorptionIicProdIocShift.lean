import ProSto.Markov.AbsorptionHomogeneousSuffixShift

/-!
# Coordinate square for shifting a one-step finite history extension

This module explicitly reindexes the one-point `Ioc` block when dropping time
zero from a finite trajectory. The square is the deterministic part of the
suffix-shift compatibility for `partialTraj`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProSto.Markov

variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

/-- Relabel the singleton coordinate at time `n+2` as the singleton coordinate
at time `n+1`, preserving its state value. -/
def shiftSingletonIoc (n : ℕ) :
    (Π _i : Finset.Ioc (n + 1) (n + 2), E) → Π _i : Finset.Ioc n (n + 1), E :=
  (MeasurableEquiv.piSingleton (X := fun _ : ℕ => E) n) ∘
    (MeasurableEquiv.piSingleton (X := fun _ : ℕ => E) (n + 1)).symm

/- Extending the singleton state and immediately relabelling it is the same
as inserting that state at the old singleton coordinate. -/
omit [MeasurableSingletonClass E] [Countable E] in
theorem shiftSingletonIoc_comp_piSingleton (n : ℕ) :
    shiftSingletonIoc (E := E) n ∘
      (MeasurableEquiv.piSingleton (X := fun _ : ℕ => E) (n + 1)) =
        MeasurableEquiv.piSingleton (X := fun _ : ℕ => E) n := by
  funext y
  simp [shiftSingletonIoc]

/-- The transition kernel on the final singleton coordinate also commutes with
the suffix relabelling. This is where homogeneity of the transition matrix is
used. -/
theorem mappedHomogeneousStepKernel_shift (K : E → E → ℝ≥0∞) (n : ℕ) :
    ((homogeneousStepKernel K (n + 1)).map
      (MeasurableEquiv.piSingleton (X := fun _ : ℕ => E) (n + 1))).map
        (shiftSingletonIoc (E := E) n) =
      (homogeneousStepKernel K n).map
        (MeasurableEquiv.piSingleton (X := fun _ : ℕ => E) n) ∘ₖ
        Kernel.deterministic (shiftFiniteHistory (E := E) n) (by fun_prop) := by
  calc
    _ = (homogeneousStepKernel K (n + 1)).map
        (shiftSingletonIoc (E := E) n ∘
          (MeasurableEquiv.piSingleton (X := fun _ : ℕ => E) (n + 1))) :=
        (Kernel.map_comp_right _ (by fun_prop) (by fun_prop)).symm
    _ = (homogeneousStepKernel K (n + 1)).map
        (MeasurableEquiv.piSingleton (X := fun _ : ℕ => E) n) := by
        rw [shiftSingletonIoc_comp_piSingleton]
    _ = _ := by
        rw [homogeneousStepKernel_shift, Kernel.map_comp]

/- Shifting after gluing a prefix and its final coordinate agrees with first
shifting each block and then gluing them. -/
omit [MeasurableSingletonClass E] [Countable E] in
theorem shiftFiniteHistory_comp_IicProdIoc (n : ℕ) :
    shiftFiniteHistory (E := E) (n + 1) ∘
        IicProdIoc (X := fun _ : ℕ => E) (n + 1) (n + 2) =
      IicProdIoc (X := fun _ : ℕ => E) n (n + 1) ∘
        Prod.map (shiftFiniteHistory (E := E) n) (shiftSingletonIoc (E := E) n) := by
  funext p i
  by_cases hi : i.1 ≤ n
  · simp [shiftFiniteHistory, shiftSingletonIoc, IicProdIoc_def, hi,
      MeasurableEquiv.piSingleton]
  · have hiEq : i.1 = n + 1 := by
      have hi' := Finset.mem_Iic.mp i.2
      omega
    simp [shiftFiniteHistory, shiftSingletonIoc, IicProdIoc_def, hiEq,
      MeasurableEquiv.piSingleton]

@[fun_prop]
theorem measurable_shiftFiniteHistory (n : ℕ) :
    Measurable (shiftFiniteHistory (E := E) n) :=
  measurable_of_countable _

@[fun_prop]
theorem measurable_shiftSingletonIoc (n : ℕ) :
    Measurable (shiftSingletonIoc (E := E) n) :=
  measurable_of_countable _

end ProSto.Markov
