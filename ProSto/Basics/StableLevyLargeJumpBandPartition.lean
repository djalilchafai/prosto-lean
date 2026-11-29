import ProSto.Basics.StableLevyLargeJumpExponent

/-! Exact actual Levy-measure and canonical-exponent decomposition between
large jumps and a finite small annulus, including the empty annulus. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace ProSto.Basics

theorem stableLevyTruncatedJumpMeasure_band_add (α p δ R : ℝ) (hδR : δ ≤ R) :
    stableLevyTruncatedJumpMeasure α p R+stableLevyBandJumpMeasure α p δ R = stableLevyTruncatedJumpMeasure α p δ := by
  have hu : {x : ℝ | R < |x|} ∪ stableLevyJumpBand δ R = {x : ℝ | δ < |x|} := by
    ext x
    simp only [stableLevyJumpBand,mem_union,Set.mem_sdiff,Set.mem_setOf_eq]
    constructor
    · rintro (hx | hx)
      · exact lt_of_le_of_lt hδR hx
      · exact hx.1
    · intro hx
      by_cases hr : R < |x|
      · exact Or.inl hr
      · exact Or.inr ⟨hx,hr⟩
  have hd : Disjoint {x : ℝ | R < |x|} (stableLevyJumpBand δ R) :=
    Set.disjoint_left.mpr (fun x hx hy => hy.2 hx)
  rw [stableLevyTruncatedJumpMeasure,stableLevyBandJumpMeasure,
    ← Measure.restrict_union hd (stableLevyJumpBand_measurable δ R),hu]
  rfl

theorem stableLevyLargeJumpExponent_band_add (α p δ R θ : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδR : δ ≤ R) :
    stableLevyLargeJumpExponent α p R θ+stableLevyBandCharacteristicExponent α p δ R θ = stableLevyLargeJumpExponent α p δ θ := by
  have hi := stableLevyContinuousCharacteristicKernel_integrable α p θ hα hα2 hp0 hp1
  have h1 : Integrable (stableLevyContinuousCharacteristicKernel θ) (stableLevyTruncatedJumpMeasure α p R) := hi.mono_measure Measure.restrict_le_self
  have h2 : Integrable (stableLevyContinuousCharacteristicKernel θ) (stableLevyBandJumpMeasure α p δ R) := hi.mono_measure Measure.restrict_le_self
  unfold stableLevyLargeJumpExponent stableLevyBandCharacteristicExponent
  rw [← integral_add_measure h1 h2,stableLevyTruncatedJumpMeasure_band_add α p δ R hδR]

theorem stableLevyLargeJumpExponent_dyadic_decomposition (α p θ : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (N : ℕ) :
    stableLevyLargeJumpExponent α p (1/2) θ+
      (∑ j ∈ Finset.range N,stableLevyBandCharacteristicExponent α p (stableLevyDyadicRadius (j+1)) (stableLevyDyadicRadius j) θ) =
      stableLevyLargeJumpExponent α p (stableLevyDyadicRadius N) θ := by
  rw [stableLevyDyadicBandExponent_sum α p θ hα hα2 hp0 hp1 N]
  exact stableLevyLargeJumpExponent_band_add α p _ _ θ hα hα2 hp0 hp1 (stableLevyDyadicRadius_le_half N)

end ProSto.Basics
