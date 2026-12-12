import ProSto.Conditioning.GaltonWatsonPrefixFiberTest

/-! The recursive next population agrees with the fixed-z row prefix on the
fiber where the current population is z, giving the source conditional mean
identity on every positive-mass fiber. -/

open MeasureTheory ProbabilityTheory
namespace ProSto.Conditioning

theorem galtonWatson_next_population_fiber_integral
    (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun k : ℕ => (k : ℝ)) μ) (n z : ℕ) :
    (∫ ω in {ω : GaltonWatsonOffspringArray | galtonWatsonPopulation n ω = z},
      (galtonWatsonPopulation (n + 1) ω : ℝ) ∂galtonWatsonOffspringArrayLaw μ) =
      (galtonWatsonOffspringArrayLaw μ).real
        {ω : GaltonWatsonOffspringArray | galtonWatsonPopulation n ω = z} *
        ((z : ℝ) * ∫ k, (k : ℝ) ∂μ) := by
  let A : Set GaltonWatsonOffspringArray :=
    {ω | galtonWatsonPopulation n ω = z}
  have hA : MeasurableSet A := by
    exact (galtonWatsonPopulation_measurable n) (measurableSet_singleton z)
  have hEq : Set.EqOn
      (fun ω : GaltonWatsonOffspringArray =>
        (galtonWatsonPopulation (n + 1) ω : ℝ))
      (fun ω => (galtonWatsonRowPrefixSum z n ω : ℝ)) A := by
    intro ω hω
    simp only [A, Set.mem_ofPred_eq] at hω
    simp [galtonWatsonPopulation, galtonWatsonRowPrefixSum, hω]
  rw [show {ω : GaltonWatsonOffspringArray |
      galtonWatsonPopulation n ω = z} = A by rfl]
  rw [setIntegral_congr_fun hA hEq]
  exact galtonWatson_prefix_sum_fiber_test μ hμ n z

theorem galtonWatson_next_population_conditional_mean_on_positive_fiber
    (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun k : ℕ => (k : ℝ)) μ) (n z : ℕ)
    (hz : (galtonWatsonOffspringArrayLaw μ).real
      {ω : GaltonWatsonOffspringArray | galtonWatsonPopulation n ω = z} > 0) :
    (1 / (galtonWatsonOffspringArrayLaw μ).real
      {ω : GaltonWatsonOffspringArray | galtonWatsonPopulation n ω = z}) *
      (∫ ω in {ω : GaltonWatsonOffspringArray | galtonWatsonPopulation n ω = z},
        (galtonWatsonPopulation (n + 1) ω : ℝ) ∂galtonWatsonOffspringArrayLaw μ) =
      (z : ℝ) * ∫ k, (k : ℝ) ∂μ := by
  rw [galtonWatson_next_population_fiber_integral μ hμ n z]
  field_simp [ne_of_gt hz]

end ProSto.Conditioning
