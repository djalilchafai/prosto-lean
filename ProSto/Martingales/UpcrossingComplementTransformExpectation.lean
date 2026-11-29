import ProSto.Martingales.PredictableTransformSubmartingale
import ProSto.Martingales.SubmartingaleIntegralMonotonicity

/-!
# Nonnegative expected gain of the complementary upcrossing transform

Source: `ch-martingales.tex`, proof of `doobup`, lines 2190–2200. The course
uses `marpon` (item (iv)) to see that `K · Y` is a submartingale, then uses
monotonicity of expectations to obtain `E[(K · Y)_n] ≥ E[(K · Y)_0] = 0`.

This module formalizes exactly that implication for a predictable integrand
`K` in `[0,1]`. It does not construct the source integrand `K = 1-H` from the
recursive upcrossing intervals; that pathwise/predictability bridge remains a
separate step.
-/

open MeasureTheory

namespace ProSto.Martingales

/-- The nonnegative-expectation step for the complementary transform in the
proof of Doob's upcrossing inequality. The predictable-transform theorem
supplies the submartingale property; integrating it gives the claimed bound.
-/
theorem predictable_unit_interval_transform_integral_nonneg
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ)
    (K Y : ℕ → Ω → ℝ)
    (hK : IsStronglyPredictable ℱ K)
    (hK_range : ∀ n ω, 0 ≤ K n ω ∧ K n ω ≤ 1)
    (hY : Submartingale Y ℱ μ)
    (n : ℕ) :
    0 ≤ ∫ ω, discreteTransform K Y n ω ∂μ := by
  have hKbounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ k ω, ‖K k ω‖ ≤ C := by
    refine ⟨1, by norm_num, ?_⟩
    intro k ω
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [(hK_range k ω).1], (hK_range k ω).2⟩
  have hTransform : Submartingale (discreteTransform K Y) ℱ μ :=
    predictable_bounded_positive_transform_is_submartingale μ ℱ K Y
      hK hKbounded (fun k ω => (hK_range k ω).1) hY
  have hIntegral := submartingale_integral_mono ℱ
    (fun k ω => discreteTransform K Y k ω) hTransform (i := 0) (j := n)
    (Nat.zero_le n)
  have hAtZero : ∀ ω, discreteTransform K Y 0 ω = 0 := by
    intro ω
    simp [discreteTransform]
  calc
    0 = ∫ ω, discreteTransform K Y 0 ω ∂μ := by
      rw [integral_congr_ae (Filter.Eventually.of_forall hAtZero)]
      simp
    _ ≤ ∫ ω, discreteTransform K Y n ω ∂μ := hIntegral

end ProSto.Martingales
