import ProSto.Markov.SourceInvariantMeasureCaseProofs

/-! Finite invariant measures and transient targets without irreducibility.
French Markov chapter lines 1897–1902. -/
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

theorem finite_invariant_measure_transient_targets (K : E → E → ℝ≥0∞) (hr : ∀ z, ∑' y, K z y=1)
    (μ : Measure E) [IsFiniteMeasure μ] (hm : InvariantENNWeight K (fun z => μ {z})) :
    (∀ y, sourceStateTransient K hr y →
      (∀ x, kernelGreenPotential K x y ≠ ⊤ ∧ Tendsto (fun n => countableKernelPower K n x y) atTop (𝓝 0)) ∧
      Tendsto (fun n => ∑' x, μ {x} * countableKernelPower K n x y) atTop (𝓝 0) ∧ μ {y}=0) ∧
    μ {y | sourceStateTransient K hr y}=0 := by
  have total : (∑' z : E, μ {z}) ≠ ⊤ := by
    have H := congrArg (fun η : Measure E => η univ) (Measure.sum_smul_dirac μ)
    rw [Measure.sum_apply _ MeasurableSet.univ] at H
    simp only [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one] at H
    exact H.trans_ne (measure_ne_top μ univ)
  refine ⟨fun y hy => ?_,?_⟩
  · have hz := finiteInvariantWeight_zero_at_transient K hr _ hm total y hy
    have green (x : E) := canonicalGreen_incoming_finite_of_returnProbability_lt_one K hr y hy x
    have he (n : ℕ) : (∑' x, μ {x} * countableKernelPower K n x y) = 0 := by
      simpa only [mul_comm,hz] using invariantENNWeight_kernelPower K _ hm n y
    refine ⟨fun x => ⟨green x,countableKernelPower_tendsto_zero_of_green_finite K x y (green x)⟩,?_,hz⟩
    simp only [he]; exact tendsto_const_nhds
  · rw [← Measure.sum_smul_dirac μ]
    exact finiteInvariantMeasure_transientSet_zero K hr _ hm total

end ProSto.Markov
