import ProSto.Markov.AbsorptionIicProdIocShift

/-!
# One-step and finite-horizon suffix covariance for `partialTraj`

This module combines the coordinate square for `IicProdIoc` with the
homogeneous transition-row shift.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProSto.Markov

variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

/-- A product of a deterministic identity coordinate and a transition kernel
commutes with deterministic precomposition. -/
private theorem id_prod_comp_deterministic
    {α γ δ : Type*} [MeasurableSpace α]
    [MeasurableSpace γ] [MeasurableSpace δ]
    (η : Kernel α γ) [IsSFiniteKernel η] (f : δ → α) (hf : Measurable f) :
    (Kernel.id.map f) ×ₖ (η ∘ₖ Kernel.deterministic f hf) =
      (Kernel.id ×ₖ η) ∘ₖ Kernel.deterministic f hf := by
  rw [Kernel.id_map hf]
  ext x s hs
  rw [Kernel.prod_apply]
  change ((Kernel.deterministic f hf x).prod
      ((η ∘ₖ Kernel.deterministic f hf) x)) s =
    ((Kernel.deterministic f hf x).bind (Kernel.id ×ₖ η)) s
  rw [Kernel.deterministic_apply, Kernel.comp_apply, Kernel.deterministic_apply,
    Measure.dirac_bind (Kernel.measurable η)]
  rw [Measure.dirac_bind (Kernel.measurable (Kernel.id ×ₖ η)), Kernel.prod_apply]
  rfl

/-- The one-step extension kernel itself respects the suffix coordinate map. -/
theorem homogeneousOneStepExtension_shift
    (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1) (n : ℕ) :
    ((Kernel.id ×ₖ ((homogeneousStepKernel K (n + 1)).map
      (MeasurableEquiv.piSingleton (X := fun _ : ℕ => E) (n + 1)))).map
        (Prod.map (shiftFiniteHistory (E := E) n) (shiftSingletonIoc (E := E) n))) =
      (Kernel.id ×ₖ ((homogeneousStepKernel K n).map
        (MeasurableEquiv.piSingleton (X := fun _ : ℕ => E) n))) ∘ₖ
        Kernel.deterministic (shiftFiniteHistory (E := E) n) (by fun_prop) := by
  let : ∀ k, IsMarkovKernel (homogeneousStepKernel K k) :=
    fun k => homogeneousStepKernel_isMarkov K hrow k
  calc
    _ = (Kernel.id.map (shiftFiniteHistory (E := E) n)) ×ₖ
        (((homogeneousStepKernel K (n + 1)).map
          (MeasurableEquiv.piSingleton (X := fun _ : ℕ => E) (n + 1))).map
            (shiftSingletonIoc (E := E) n)) := by
          symm
          exact Kernel.map_prod_map Kernel.id
            ((homogeneousStepKernel K (n + 1)).map
              (MeasurableEquiv.piSingleton (X := fun _ : ℕ => E) (n + 1)))
            (measurable_shiftFiniteHistory n) (measurable_shiftSingletonIoc n)
    _ = (Kernel.id.map (shiftFiniteHistory (E := E) n)) ×ₖ
        ((homogeneousStepKernel K n).map
          (MeasurableEquiv.piSingleton (X := fun _ : ℕ => E) n) ∘ₖ
            Kernel.deterministic (shiftFiniteHistory (E := E) n) (by fun_prop)) := by
          rw [mappedHomogeneousStepKernel_shift]
    _ = _ := id_prod_comp_deterministic
      ((homogeneousStepKernel K n).map
        (MeasurableEquiv.piSingleton (X := fun _ : ℕ => E) n))
      (shiftFiniteHistory (E := E) n) (by fun_prop)

end ProSto.Markov

namespace ProSto.Markov

variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

/-- One-step covariance of the finite Ionescu–Tulcea kernel under suffix shift. -/
theorem homogeneousPartialTraj_step_shift
    (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1) (n : ℕ) :
    (Kernel.partialTraj (X := fun _ : ℕ => E) (homogeneousStepKernel K)
      (n + 1) (n + 2)).map (shiftFiniteHistory (E := E) (n + 1)) =
      Kernel.partialTraj (X := fun _ : ℕ => E) (homogeneousStepKernel K)
        n (n + 1) ∘ₖ Kernel.deterministic (shiftFiniteHistory (E := E) n) (by fun_prop) := by
  let : ∀ k, IsMarkovKernel (homogeneousStepKernel K k) :=
    fun k => homogeneousStepKernel_isMarkov K hrow k
  rw [Kernel.partialTraj_succ_self, Kernel.partialTraj_succ_self]
  rw [← Kernel.map_comp_right _ (by fun_prop) (by fun_prop)]
  rw [shiftFiniteHistory_comp_IicProdIoc]
  rw [Kernel.map_comp_right _ (by fun_prop) (by fun_prop)]
  rw [homogeneousOneStepExtension_shift K hrow n, Kernel.map_comp]

/-- For every finite horizon, the suffix after the prescribed first transition
has the finite path law started from the new state. -/
theorem homogeneousPartialTraj_suffixShift
    (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1)
    (x y : E) (n : ℕ) :
    (Kernel.partialTraj (X := fun _ : ℕ => E) (homogeneousStepKernel K)
      1 (n + 1) (initialTwoHistory x y)).map (shiftFiniteHistory (E := E) n) =
      Kernel.partialTraj (X := fun _ : ℕ => E) (homogeneousStepKernel K)
        0 n (fun _ => y) := by
  let : ∀ k, IsMarkovKernel (homogeneousStepKernel K k) :=
    fun k => homogeneousStepKernel_isMarkov K hrow k
  induction n with
  | zero => exact homogeneousPartialTraj_suffixShift_zero K x y
  | succ n ih =>
      rw [Kernel.partialTraj_succ_eq_comp (show 1 ≤ n + 1 by omega)]
      rw [← Kernel.map_apply _ (by fun_prop), Kernel.map_comp,
        homogeneousPartialTraj_step_shift K hrow n]
      rw [Kernel.comp_assoc, Kernel.deterministic_comp_eq_map (by fun_prop)]
      rw [Kernel.comp_apply, Kernel.map_apply _ (measurable_shiftFiniteHistory n), ih,
        ← Kernel.comp_apply,
        ← Kernel.partialTraj_succ_eq_comp (show 0 ≤ n by omega)]

end ProSto.Markov
