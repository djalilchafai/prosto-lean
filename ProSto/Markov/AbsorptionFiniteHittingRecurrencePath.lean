import ProSto.Markov.AbsorptionPartialTrajSuffixShift
import ProSto.Markov.AbsorptionFiniteHittingEvent

/-!
# First-step recurrence for finite hitting events

This module connects the path-space event `{T_F ≤ n}` to the finite
Ionescu–Tulcea kernels and develops its first-step decomposition. It follows
the source order: split at the first transition, shift the remaining history,
then use the homogeneous transition row.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ProSto.Markov

variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

/- For a history whose initial state is outside `F`, hitting `F` by time `n+1`
is exactly hitting it in the suffix after dropping time zero. -/
omit [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E] in
theorem finitePrefixHitSet_iff_shift
    (n : ℕ) (F : Set E) (h : Π _i : Finset.Iic (n + 1), E)
    (h0 : h ⟨0, Finset.mem_Iic.mpr (by omega)⟩ ∉ F) :
    h ∈ finitePrefixHitSet (n + 1) F ↔
      shiftFiniteHistory (E := E) n h ∈ finitePrefixHitSet n F := by
  unfold finitePrefixHitSet
  constructor
  · rintro ⟨i, hi⟩
    have hpos : 0 < i.1 := by
      by_contra hnot
      have hiZero : i.1 = 0 := by omega
      have hiEq : i = ⟨0, Finset.mem_Iic.mpr (by omega)⟩ := Subtype.ext hiZero
      exact h0 (by simpa [hiEq] using hi)
    have hbound : i.1 ≤ n + 1 := Finset.mem_Iic.mp i.2
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i.1 ≠ 0)
    refine ⟨⟨j, Finset.mem_Iic.mpr ?_⟩, ?_⟩
    · have hij := Finset.mem_Iic.mp i.2
      omega
    · have hiEq : i = ⟨j + 1, Finset.mem_Iic.mpr (by omega)⟩ := by
        apply Subtype.ext
        simp [hj]
      rw [hiEq] at hi
      simpa [shiftFiniteHistory] using hi
  · rintro ⟨i, hi⟩
    refine ⟨⟨i.1 + 1, Finset.mem_Iic.mpr ?_⟩, ?_⟩
    · have hii := Finset.mem_Iic.mp i.2
      omega
    · simpa [shiftFiniteHistory] using hi

end ProSto.Markov

namespace ProSto.Markov

variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

/-- Finite-prefix hitting probability computed from the actual homogeneous
Ionescu–Tulcea transition kernels. -/
noncomputable def finitePrefixHittingProbability
    (K : E → E → ℝ≥0∞) (F : Set E) (n : ℕ) (x : E) : ℝ≥0∞ :=
  Kernel.partialTraj (X := fun _ : ℕ => E) (homogeneousStepKernel K)
    0 n (fun _ => x) (finitePrefixHitSet n F)

/-- Under the trajectory law started from the two-state history `(x,y)`,
when `x∉F`, the probability of a hit through time `n+1` is exactly the
finite-prefix hitting probability for horizon `n` started from `y`. -/
theorem suffixHitMass_eq_finitePrefixHittingProbability
    (K : E → E → ℝ≥0∞) (hrow : ∀ x, ∑' y, K x y = 1)
    (F : Set E) (hF : MeasurableSet F) (x y : E) (hx : x ∉ F) (n : ℕ) :
    Kernel.partialTraj (X := fun _ : ℕ => E) (homogeneousStepKernel K)
      1 (n + 1) (initialTwoHistory x y) (finitePrefixHitSet (n + 1) F) =
      finitePrefixHittingProbability K F n y := by
  let : ∀ k, IsMarkovKernel (homogeneousStepKernel K k) :=
    fun k => homogeneousStepKernel_isMarkov K hrow k
  let μ := Kernel.partialTraj (X := fun _ : ℕ => E) (homogeneousStepKernel K)
    1 (n + 1) (initialTwoHistory x y)
  let pref : (Π i : Finset.Iic (n + 1), E) → Π i : Finset.Iic 1, E :=
    Preorder.frestrictLe₂ (π := fun _ : ℕ => E) (show 1 ≤ n + 1 by omega)
  have hmarg : μ.map pref = Measure.dirac (initialTwoHistory x y) := by
    dsimp [μ, pref]
    rw [← Kernel.map_apply _ (by fun_prop), Kernel.partialTraj_map_frestrictLe₂]
    simp [Kernel.partialTraj_self, Kernel.id_apply]
  have hpref : Measurable pref := by
    dsimp [pref]
    fun_prop
  have hset : {ω | ω ∈ finitePrefixHitSet (n + 1) F} =ᵐ[μ]
      {ω | shiftFiniteHistory (E := E) n ω ∈ finitePrefixHitSet n F} := by
    have hprefix : ∀ᵐ ω ∂μ, pref ω = initialTwoHistory x y := by
      rw [ae_iff]
      have hEq : μ {ω | pref ω = initialTwoHistory x y} = 1 := by
        calc
          μ {ω | pref ω = initialTwoHistory x y} =
              μ (pref ⁻¹' ({initialTwoHistory x y} : Set (Π i : Finset.Iic 1, E))) := by
            congr 1
          _ = (μ.map pref) {initialTwoHistory x y} :=
            (Measure.map_apply hpref (measurableSet_singleton _)).symm
          _ = 1 := by rw [hmarg]; simp
      have hNe : μ {ω | pref ω ≠ initialTwoHistory x y} = 0 := by
        have hCompl : {ω | pref ω ≠ initialTwoHistory x y} =
            {ω | pref ω = initialTwoHistory x y}ᶜ := by ext; simp
        rw [hCompl, measure_compl]
        · rw [hEq]
          simp
        · exact (measurableSet_singleton (initialTwoHistory x y)).preimage hpref
        · exact measure_ne_top μ {ω | pref ω = initialTwoHistory x y}
      simpa using hNe
    filter_upwards [hprefix] with ω hω
    have hzero : ω ⟨0, Finset.mem_Iic.mpr (by omega)⟩ = x := by
      have hz := congrFun hω ⟨0, Finset.mem_Iic.mpr (by omega)⟩
      simpa [pref, initialTwoHistory] using hz
    have hzeroNot : ω ⟨0, Finset.mem_Iic.mpr (by omega)⟩ ∉ F := by
      simpa [hzero] using hx
    exact propext (finitePrefixHitSet_iff_shift n F ω hzeroNot)
  change μ {ω | ω ∈ finitePrefixHitSet (n + 1) F} =
    finitePrefixHittingProbability K F n y
  rw [measure_congr hset]
  change μ (shiftFiniteHistory n ⁻¹' finitePrefixHitSet n F) = _
  rw [← Measure.map_apply (measurable_shiftFiniteHistory n)
    (measurableSet_finitePrefixHitSet n hF)]
  rw [homogeneousPartialTraj_suffixShift K hrow x y n]
  rfl

end ProSto.Markov
