import ProSto.Basics.StableLevyDyadicBands
import ProSto.Basics.StableLevyBandCharacteristicExponent

/-! Exact telescoping partitions of the actual dyadic Levy annuli and
of their compensated exponents. No independent-increment law is supplied. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace ProSto.Basics

theorem stableLevyJumpBand_partition (δ ε R : ℝ) (hδε : δ ≤ ε) (hεR : ε ≤ R) :
    stableLevyJumpBand ε R ∪ stableLevyJumpBand δ ε = stableLevyJumpBand δ R := by
  ext x
  simp only [stableLevyJumpBand,mem_union,Set.mem_sdiff,Set.mem_setOf_eq,not_lt]
  constructor
  · rintro (h | h)
    · exact ⟨lt_of_le_of_lt hδε h.1,h.2⟩
    · exact ⟨h.1,h.2.trans hεR⟩
  · intro h
    by_cases hx : ε < |x|
    · exact Or.inl ⟨hx,h.2⟩
    · exact Or.inr ⟨h.1,not_lt.mp hx⟩

theorem stableLevyJumpBand_disjoint (δ ε R : ℝ) :
    Disjoint (stableLevyJumpBand ε R) (stableLevyJumpBand δ ε) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact hy.2 hx.1

theorem stableLevyBandJumpMeasure_add (α p δ ε R : ℝ) (hδε : δ ≤ ε) (hεR : ε ≤ R) :
    stableLevyBandJumpMeasure α p ε R + stableLevyBandJumpMeasure α p δ ε = stableLevyBandJumpMeasure α p δ R := by
  rw [stableLevyBandJumpMeasure,stableLevyBandJumpMeasure,stableLevyBandJumpMeasure,
    ← Measure.restrict_union (stableLevyJumpBand_disjoint δ ε R) (stableLevyJumpBand_measurable δ ε),
    stableLevyJumpBand_partition δ ε R hδε hεR]

theorem stableLevyDyadicBandMeasure_sum (α p : ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range N,stableLevyBandJumpMeasure α p (stableLevyDyadicRadius (j+1)) (stableLevyDyadicRadius j)) =
      stableLevyBandJumpMeasure α p (stableLevyDyadicRadius N) (1/2) := by
  induction N with
  | zero =>
    simp [stableLevyDyadicRadius,stableLevyBandJumpMeasure,stableLevyJumpBand]
  | succ N ih =>
    rw [Finset.sum_range_succ,ih]
    exact stableLevyBandJumpMeasure_add α p _ _ _ (stableLevyDyadicRadius_lt N).le (stableLevyDyadicRadius_le_half N)

theorem stableLevyBandCharacteristicExponent_add (α p δ ε R θ : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδε : δ ≤ ε) (hεR : ε ≤ R) :
    stableLevyBandCharacteristicExponent α p ε R θ + stableLevyBandCharacteristicExponent α p δ ε θ =
      stableLevyBandCharacteristicExponent α p δ R θ := by
  have hi := stableLevyContinuousCharacteristicKernel_integrable α p θ hα hα2 hp0 hp1
  have h1 : Integrable (stableLevyContinuousCharacteristicKernel θ) (stableLevyBandJumpMeasure α p ε R) := hi.mono_measure Measure.restrict_le_self
  have h2 : Integrable (stableLevyContinuousCharacteristicKernel θ) (stableLevyBandJumpMeasure α p δ ε) := hi.mono_measure Measure.restrict_le_self
  unfold stableLevyBandCharacteristicExponent
  rw [← integral_add_measure h1 h2,
    stableLevyBandJumpMeasure_add α p δ ε R hδε hεR]

theorem stableLevyDyadicBandExponent_sum (α p θ : ℝ)
    (hα : 0 < α) (hα2 : α < 2) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (N : ℕ) :
    (∑ j ∈ Finset.range N,stableLevyBandCharacteristicExponent α p (stableLevyDyadicRadius (j+1)) (stableLevyDyadicRadius j) θ) =
      stableLevyBandCharacteristicExponent α p (stableLevyDyadicRadius N) (1/2) θ := by
  induction N with
  | zero => simp [stableLevyBandCharacteristicExponent,stableLevyBandJumpMeasure,stableLevyJumpBand,stableLevyDyadicRadius]
  | succ N ih =>
    rw [Finset.sum_range_succ,ih]
    exact stableLevyBandCharacteristicExponent_add α p _ _ _ θ hα hα2 hp0 hp1
      (stableLevyDyadicRadius_lt N).le (stableLevyDyadicRadius_le_half N)

end ProSto.Basics
