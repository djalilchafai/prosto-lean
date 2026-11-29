import ProSto.Brownian.SourceStrongLawReflection
import ProSto.Brownian.EnglishBrownianInitialSourceResolution

/-! The normalized integer-block comparison in the alternate English SLLN
proof uses a positive integer denominator. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace ProSto.Brownian

/-- At n=0, t=1 the totalized normalized inequality has zero on the right,
and the Brownian value at time one is nonzero almost surely. -/
theorem english_slln_block_ratio_zero_index_fails {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianReal X P) :
    ∀ᵐ ω ∂P, ¬ (|X 1 ω| / (1:ℝ) ≤ |X 0 ω| / (0:ℝ) + reflectionUnitOscillation X 0 ω / 0) := by
  have h : ∀ᵐ ω ∂P, X 1 ω ≠ 0 := ae_iff.mpr (by
    simpa using brownian_positive_time_no_atom hX 1 zero_lt_one 0)
  filter_upwards [h] with ω hω
  simpa using abs_pos.mpr hω

/-- On the original English model the raw comparison includes n=0, and its
normalized form holds for every positive n and every t in its closed block. -/
theorem english_slln_block_comparisons {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin 1 → ℝ}
    (hB : IsEnglishSourceBrownian 1 P B) (h0 : ∀ᵐ ω ∂P, B 0 ω = 0) :
    let X := fun t ω => B t ω 0
    ∀ᵐ ω ∂P, ∀ (n : ℕ) (t : ℝ≥0), t ∈ Icc (n : ℝ≥0) (n+1) →
      |X t ω| ≤ |X n ω| + reflectionUnitOscillation X n ω ∧
      (0<n → |X t ω|/(t : ℝ) ≤ |X n ω|/(n:ℝ) + reflectionUnitOscillation X n ω/(n:ℝ)) := by
  exact ((hB.isFrench_of_deterministic_initial 0 h0).strongLaw_by_reflection h0).mono
    (fun _ h => h.2.2.2.1)

end ProSto.Brownian
