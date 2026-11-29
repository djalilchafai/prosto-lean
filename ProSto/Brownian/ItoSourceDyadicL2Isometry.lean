import ProSto.Brownian.ItoSourceElementaryFiniteHorizonNorm

/-! The finite-horizon L2 distance identity for actual dyadic stochastic
sums. The norm formula and compatibility are derived from actual primitive
Brownian isometry and deterministic common refinement. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
namespace ProSto.Brownian
noncomputable section

lemma itoSource_real_L2_norm_square_formula {A : Type*} [MeasurableSpace A]
    {μ : Measure A} (f : A → ℝ) (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ=ENNReal.ofReal ((∫ x, (f x)^2 ∂μ)^((2 : ℝ)⁻¹)) := by
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num : (2 : ℝ≥0∞)≠0)
    (by norm_num : (2 : ℝ≥0∞)≠⊤) hf]
  simp only [ENNReal.toReal_ofNat,Real.norm_eq_abs,Real.rpow_two,sq_abs]

/-- Exact finite time×probability norm equality for nested dyadic levels. -/
theorem itoSourceDyadic_nested_L2_isometry
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownianFromStart d P F B) (j : Fin d)
    (T : ℝ≥0) (m k : ℕ) (U V : ℕ → Ω → ℝ)
    (hU : ∀ i, Measurable[F (itoSourceDyadicGrid T m i)] (U i))
    (hV : ∀ i, Measurable[F (itoSourceDyadicGrid T (m+k) i)] (V i))
    (hU2 : ∀ i, MemLp (U i) 2 P) (hV2 : ∀ i, MemLp (V i) 2 P) :
    eLpNorm (fun ω =>
      itoSourceElementarySum (fun t ω => B t ω j) (itoSourceDyadicGrid T m) U (2^m) ω-
      itoSourceElementarySum (fun t ω => B t ω j) (itoSourceDyadicGrid T (m+k)) V (2^(m+k)) ω) 2 P =
    eLpNorm (fun p : ℝ × Ω =>
      itoSourceElementaryCadlagIntegrand (itoSourceDyadicGrid T m) U (2^m) p.1 p.2-
      itoSourceElementaryCadlagIntegrand (itoSourceDyadicGrid T (m+k)) V (2^(m+k)) p.1 p.2) 2
        (itoSourceTimeProbability P T) := by
  rw [← itoSourceDyadic_difference_finite_horizon_norm P T m (m+k) U V]
  have hX := (itoSourceElementarySum_memLp hB j (itoSourceDyadicGrid T m)
    (itoSourceDyadicGrid_monotone T m) U hU hU2 (2^m)).sub
      (itoSourceElementarySum_memLp hB j (itoSourceDyadicGrid T (m+k))
        (itoSourceDyadicGrid_monotone T (m+k)) V hV hV2 (2^(m+k)))
  have hY := (itoSourceElementaryCadlagIntegrand_product_memLp P (itoSourceDyadicGrid T m)
    (itoSourceDyadicGrid_monotone T m) U (fun i => (hU i).mono (F.le _) le_rfl) hU2 (2^m)).sub
      (itoSourceElementaryCadlagIntegrand_product_memLp P (itoSourceDyadicGrid T (m+k))
        (itoSourceDyadicGrid_monotone T (m+k)) V (fun i => (hV i).mono (F.le _) le_rfl) hV2 (2^(m+k)))
  have hX' : MemLp (fun ω =>
      itoSourceElementarySum (fun t ω => B t ω j) (itoSourceDyadicGrid T m) U (2^m) ω-
      itoSourceElementarySum (fun t ω => B t ω j) (itoSourceDyadicGrid T (m+k)) V (2^(m+k)) ω) 2 P := by
    convert hX using 1
  have hY' : MemLp (fun p : ℝ × Ω =>
      itoSourceElementaryCadlagIntegrand (itoSourceDyadicGrid T m) U (2^m) p.1 p.2-
      itoSourceElementaryCadlagIntegrand (itoSourceDyadicGrid T (m+k)) V (2^(m+k)) p.1 p.2) 2
        ((volume : Measure ℝ).prod P) := by
    convert hY using 1
  rw [itoSource_real_L2_norm_square_formula _ hX',itoSource_real_L2_norm_square_formula _ hY',
    itoSourceDyadic_difference_isometry hB j T m k U V hU hV hU2 hV2]

end
end ProSto.Brownian
