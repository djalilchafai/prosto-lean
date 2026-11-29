import ProSto.Brownian.ItoSourceElementaryProcesses
import ProSto.Brownian.WienerIntegralStepEvaluation
import ProSto.Brownian.EnglishBrownianNaturalZeroStartCompanion
import ProSto.Brownian.VectorTimeInversionSourceCoordinates

/-! Same-original-space deterministic Wiener identification at the actual
elementary stage. Extension to all deterministic L2 integrands belongs to
the subsequent completed integral construction. -/
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology BigOperators
namespace ProSto.Brownian
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma itoSourceElementary_deterministic_Wiener
    (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P)
    (τ : ℕ → ℝ≥0) (hτ : Monotone τ) (c : ℕ → ℝ) (n : ℕ) :
    sourceWienerIntegral P B hB
        (∑ i ∈ Finset.range n, c i • sourceWienerInterval (τ i) (τ (i+1))) =ᵐ[P]
      itoSourceElementaryProcess B τ (fun i _ => c i) n (τ n) := by
  rw [itoSourceElementaryProcess_terminal B τ hτ]
  exact sourceWienerIntegral_actual_step_formula P B hB (Finset.range n)
    c τ (fun i => τ (i+1)) (fun i _ => hτ (Nat.le_succ i))

/-- Identification from the actual primitive filtered Brownian definition,
rather than a separately supplied scalar Gaussian-process contract. -/
theorem itoSourceElementary_source_deterministic_Wiener
    {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {d : ℕ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : IsSourceFilteredBrownian d P F B) (j : Fin d)
    (τ : ℕ → ℝ≥0) (hτ : Monotone τ) (c : ℕ → ℝ) (n : ℕ) :
    let hscalar := hB.isEnglishSourceBrownian.zeroStart_coordinate_isBrownianReal hB.zero_ae j
    sourceWienerIntegral P (fun t ω => B t ω j) hscalar
        (∑ i ∈ Finset.range n, c i • sourceWienerInterval (τ i) (τ (i+1))) =ᵐ[P]
      itoSourceElementaryProcess (fun t ω => B t ω j) τ (fun i _ => c i) n (τ n) :=
  itoSourceElementary_deterministic_Wiener _ _ τ hτ c n

end
end ProSto.Brownian
