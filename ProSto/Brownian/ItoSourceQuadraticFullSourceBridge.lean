import ProSto.Brownian.ItoSourceQuadraticIntegral

/-! French ch-brownien.tex2126–2173: the finite-energy completed integral
 at the actual Brownian random integrand recovers the already accepted
 quadratic Riemann-sum example, on the same probability space. This is a
 compatibility bridge, not a general stochastic chain rule. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
namespace ProSto.Brownian
noncomputable section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → Fin 1 → ℝ}

/-- Primitive filtered zero-start source assumptions give the genuine input
 class and the completed L2 equality, for every finite horizon including zero. -/
theorem itoSourceQuadratic_full_source_bridge (hB : IsSourceFilteredBrownian 1 P F B) :
    Adapted F (fun t ω => B t ω 0) ∧
    (∀ᵐ ω ∂P, IsCadlag (fun t => B t ω 0)) ∧
    ∀ T : ℝ≥0, itoSourceExpectedEnergy P (fun t ω => B t ω 0) T < ∞ ∧
      MemLp (fun p : ℝ × Ω => B (Real.toNNReal p.1) p.2 0) 2 (itoSourceTimeProbability P T) ∧
      sourceItoIntegralLp (itoSourceQuadraticFromStart hB) 0 (fun t ω => B t ω 0)
        (itoSourceQuadratic_adapted hB) (itoSourceQuadratic_cadlag hB) T
        (itoSourceQuadratic_finite_energy hB T) =
          (itoSourceQuadratic_output_memLp hB T).toLp (sourceQuadraticIto B T) :=
  ⟨itoSourceQuadratic_adapted hB,itoSourceQuadratic_cadlag hB,fun T =>
    ⟨itoSourceQuadratic_finite_energy hB T,itoSourceQuadratic_product_memLp hB T,
      sourceItoIntegralLp_quadratic hB T⟩⟩

/-- Ordinary continuous zero-start Brownian inputs need no filtration premise:
 the actual natural filtration supplies the valid completed integral. -/
theorem itoSourceQuadratic_natural_full_source_bridge (hB : IsEnglishSourceBrownian 1 P B)
    (h0 : ∀ᵐ ω ∂P, B 0 ω=0) (T : ℝ≥0) :
    (sourceItoIntegralLp (itoSourceQuadraticFromStart (hB.natural_filtered_of_zero h0)) 0
      (fun t ω => B t ω 0) (itoSourceQuadratic_adapted (hB.natural_filtered_of_zero h0))
      (itoSourceQuadratic_cadlag (hB.natural_filtered_of_zero h0)) T
      (itoSourceQuadratic_finite_energy (hB.natural_filtered_of_zero h0) T) : Ω → ℝ)
        =ᵐ[P] (fun ω => ((B T ω 0)^2-(T : ℝ))/2) :=
  sourceItoIntegralLp_quadratic_ae (hB.natural_filtered_of_zero h0) T

end
end ProSto.Brownian
