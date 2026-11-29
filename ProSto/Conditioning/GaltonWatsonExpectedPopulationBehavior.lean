import ProSto.Conditioning.GaltonWatsonGenerationIntegrability

/-! Expected population size and its three mean-regime consequences. -/

open MeasureTheory ProbabilityTheory Filter
namespace ProSto.Conditioning

theorem galtonWatson_expected_population_eq_mean_pow
    (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun k : ℕ => (k : ℝ)) μ) (n : ℕ) :
    (∫ ω, (galtonWatsonPopulation n ω : ℝ)
      ∂galtonWatsonOffspringArrayLaw μ) =
      (∫ k, (k : ℝ) ∂μ) ^ n := by
  letI : IsProbabilityMeasure (galtonWatsonOffspringArrayLaw μ) :=
    galtonWatson_arrayLaw_probability μ
  induction n with
  | zero =>
      calc
        (∫ ω, (galtonWatsonPopulation 0 ω : ℝ)
            ∂galtonWatsonOffspringArrayLaw μ) = 1 := by
          simp [galtonWatsonPopulation, Measure.real]
        _ = (∫ k, (k : ℝ) ∂μ) ^ 0 := by simp
  | succ n ih =>
      rw [galtonWatson_population_mean_recurrence μ hμ n, ih]
      simp [pow_succ, mul_comm]

theorem galtonWatson_critical_expected_population_eq_one
    (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun k : ℕ => (k : ℝ)) μ)
    (hm : (∫ k, (k : ℝ) ∂μ) = 1) (n : ℕ) :
    (∫ ω, (galtonWatsonPopulation n ω : ℝ)
      ∂galtonWatsonOffspringArrayLaw μ) = 1 := by
  rw [galtonWatson_expected_population_eq_mean_pow μ hμ n, hm]
  simp

theorem galtonWatson_subcritical_expected_population_tendsto_zero
    (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun k : ℕ => (k : ℝ)) μ)
    (hm : (∫ k, (k : ℝ) ∂μ) < 1) :
    Tendsto
      (fun n => ∫ ω, (galtonWatsonPopulation n ω : ℝ)
        ∂galtonWatsonOffspringArrayLaw μ)
      atTop (nhds 0) := by
  have hmean_nonneg : 0 ≤ ∫ k, (k : ℝ) ∂μ :=
    integral_nonneg (fun k => Nat.cast_nonneg k)
  have hEq :
      (fun n => ∫ ω, (galtonWatsonPopulation n ω : ℝ)
        ∂galtonWatsonOffspringArrayLaw μ) =
      fun n => (∫ k, (k : ℝ) ∂μ) ^ n := by
    funext n
    exact galtonWatson_expected_population_eq_mean_pow μ hμ n
  rw [hEq]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one hmean_nonneg hm

theorem galtonWatson_supercritical_expected_population_tendsto_atTop
    (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun k : ℕ => (k : ℝ)) μ)
    (hm : 1 < ∫ k, (k : ℝ) ∂μ) :
    Tendsto
      (fun n => ∫ ω, (galtonWatsonPopulation n ω : ℝ)
        ∂galtonWatsonOffspringArrayLaw μ)
      atTop atTop := by
  have hEq :
      (fun n => ∫ ω, (galtonWatsonPopulation n ω : ℝ)
        ∂galtonWatsonOffspringArrayLaw μ) =
      fun n => (∫ k, (k : ℝ) ∂μ) ^ n := by
    funext n
    exact galtonWatson_expected_population_eq_mean_pow μ hμ n
  rw [hEq]
  exact tendsto_pow_atTop_atTop_of_one_lt hm

end ProSto.Conditioning
