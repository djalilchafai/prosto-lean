import ProSto.Markov.AbsorptionFinitePrefixMarginal

/-!
# Finite hitting events under the constructed path law

This module identifies the course event `{T_F ≤ n}` with its finite-prefix
kernel event, using the prefix marginal of the Ionescu–Tulcea law. The result
is stated as an equality of actual measures; it does not postulate a recursive
hitting probability.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProSto.Markov

variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

/-- Histories whose coordinates include a visit to `F` by the horizon. -/
def finitePrefixHitSet (n : ℕ) (F : Set E) : Set (Π _i : Finset.Iic n, E) :=
  {h | ∃ i : Finset.Iic n, h i ∈ F}

/-- Infinite trajectories that visit `F` at some time at most `n`. -/
def pathHitSet (n : ℕ) (F : Set E) : Set (ℕ → E) :=
  {ω | ∃ k : ℕ, k ≤ n ∧ ω k ∈ F}

omit [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E] in
theorem frestrictLe_preimage_finitePrefixHitSet (n : ℕ) (F : Set E) :
    (Preorder.frestrictLe n) ⁻¹' finitePrefixHitSet n F = pathHitSet n F := by
  ext ω
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i.1, Finset.mem_Iic.mp i.2, ?_⟩
    simpa [Preorder.frestrictLe] using hi
  · rintro ⟨k, hk, hF⟩
    refine ⟨⟨k, Finset.mem_Iic.mpr hk⟩, ?_⟩
    simpa [Preorder.frestrictLe] using hF

omit [MeasurableSingletonClass E] [Countable E] in
theorem measurableSet_finitePrefixHitSet (n : ℕ) {F : Set E}
    (hF : MeasurableSet F) : MeasurableSet (finitePrefixHitSet n F) := by
  rw [show finitePrefixHitSet n F = ⋃ i : Finset.Iic n, {h | h i ∈ F} by
    ext h
    simp [finitePrefixHitSet]]
  apply MeasurableSet.iUnion
  intro i
  exact hF.preimage (measurable_pi_apply i)

/-- Actual path-space probability of `{T_F ≤ n}` equals the mass assigned to
its finite-prefix event by the finite Ionescu–Tulcea kernel. -/
theorem homogeneousMarkovPathMeasure_hitEvent_eq_prefixKernel
    (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1) (x : E)
    (n : ℕ) {F : Set E} (hF : MeasurableSet F) :
    homogeneousMarkovPathMeasure K hrow x (pathHitSet n F) =
      (ProbabilityTheory.Kernel.partialTraj (X := fun _ : ℕ => E)
        (homogeneousStepKernel K) 0 n ∘ₘ
        (Measure.dirac x).map (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => E)).symm)
        (finitePrefixHitSet n F) := by
  rw [← homogeneousMarkovPathMeasure_prefix K hrow x n]
  rw [Measure.map_apply (by fun_prop)
    (measurableSet_finitePrefixHitSet n hF)]
  rw [frestrictLe_preimage_finitePrefixHitSet]

end ProSto.Markov
