import ProSto.Appendices.TotalVariationSetSupremum

set_option maxHeartbeats 500000

/-!
# Integration against a countable probability mass function

Source: `ch-appendices.tex`, Lemma `vtcvl`, where integrals against laws on a
countable discrete space are represented by sums over point masses. This file
constructs that discrete law as a countable sum of weighted Dirac measures and
proves the integral/pairing identity used by the bounded-test argument.
-/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Appendices

noncomputable section

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
  [Countable α]

/-- The discrete probability measure associated with a nonnegative mass
function whose total mass is one. -/
def countableProbabilityMeasure (μ : α → ℝ) : Measure α :=
  Measure.sum (fun x => ENNReal.ofReal (μ x) • Measure.dirac x)

omit [MeasurableSingletonClass α] [Countable α] in
theorem countableProbabilityMeasure_isProbability (μ : α → ℝ)
    (hμ_nonneg : ∀ x, 0 ≤ μ x) (hμ : HasSum μ 1) :
    IsProbabilityMeasure (countableProbabilityMeasure μ) := by
  refine ⟨?_⟩
  change (Measure.sum (fun x => ENNReal.ofReal (μ x) • Measure.dirac x))
    Set.univ = 1
  calc
    _ = ∑' x, (ENNReal.ofReal (μ x) • Measure.dirac x) Set.univ :=
      MeasureTheory.Measure.sum_apply _ MeasurableSet.univ
    _ = ∑' x, ENNReal.ofReal (μ x) := by
      apply tsum_congr
      intro x
      simp [Measure.smul_apply]
    _ = ENNReal.ofReal (∑' x, μ x) :=
      (ENNReal.ofReal_tsum_of_nonneg hμ_nonneg hμ.summable).symm
    _ = 1 := by rw [hμ.tsum_eq]; norm_num

/-- A bounded measurable test integrates against the discrete law as its
countable mass pairing. The bound makes the test integrable under the
probability measure. -/
theorem integral_countableProbabilityMeasure_eq_pairing
    (μ f : α → ℝ) (hμ_nonneg : ∀ x, 0 ≤ μ x) (hμ : HasSum μ 1)
    (C : ℝ) (_hC : 0 ≤ C) (hf : ∀ x, |f x| ≤ C) :
    ∫ x, f x ∂countableProbabilityMeasure μ = countablePairing μ f := by
  have hboundSummable : Summable (fun x => μ x * ‖f x‖) := by
    apply Summable.of_norm_bounded (hμ.summable.abs.mul_left C)
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hμ_nonneg x) (norm_nonneg _))]
    calc
      μ x * ‖f x‖ ≤ μ x * C := by
        exact mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using hf x) (hμ_nonneg x)
      _ = C * |μ x| := by rw [abs_of_nonneg (hμ_nonneg x)]; ring
  have hc (x : α) : ENNReal.ofReal (μ x) ≠ ∞ := by simp
  have hboundENN : Summable (fun x => (ENNReal.ofReal (μ x)).toReal * ‖f x‖) := by
    have heq : (fun x => (ENNReal.ofReal (μ x)).toReal * ‖f x‖) =
        fun x => μ x * ‖f x‖ := by
      funext x
      rw [ENNReal.toReal_ofReal (hμ_nonneg x)]
    rw [heq]
    exact hboundSummable
  rw [countableProbabilityMeasure,
    integral_sum_dirac_eq_tsum hc hboundENN]
  unfold countablePairing
  apply tsum_congr
  intro x
  simp [ENNReal.toReal_ofReal (hμ_nonneg x), smul_eq_mul]

end
end ProSto.Appendices
