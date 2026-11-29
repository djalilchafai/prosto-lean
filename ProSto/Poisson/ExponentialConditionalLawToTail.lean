import Mathlib

/-!
# Conditional residual laws and the survival equation

Source: `ch-poisson.tex`, proof of Lemma `expmem`, lines 176–178. The proof
evaluates the conditional-law identity on a tail event, computes its preimage
under `x ↦ x - t`, and applies the conditional-probability formula. This gives
the quotient identity and, since the conditioning tail is positive, the
multiplicative survival equation.

The measure is on `ℝ`; the support hypothesis records that the waiting time is
nonnegative. The quotient lemma retains support and positive-tail assumptions
as source-domain context; only positive-tail cancellation in the second theorem
uses strict positivity in its proof. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace ProSto.Poisson.ExponentialConditionalLawToTail

/-- Survival function of a real-valued waiting-time law. -/
def survival (μ : Measure ℝ) (t : ℝ) : ℝ≥0∞ := μ (Ioi t)

/-- The conditional-law identity gives the quotient of survival tails, by
testing the shifted conditional law on `(s, ∞)`. -/
theorem conditional_law_implies_tail_quotient
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (_supported_on_nonneg : μ (Iio 0) = 0)
    (_positive_tails : ∀ t, 0 ≤ t → μ (Ioi t) ≠ 0)
    (conditional_law : ∀ t, 0 ≤ t →
      (ProbabilityTheory.cond μ (Ioi t)).map (fun x : ℝ => x - t) = μ)
    (t s : ℝ) (_ht : 0 ≤ t) (_hs : 0 ≤ s) :
    μ (Ioi (t + s)) / μ (Ioi t) = μ (Ioi s) := by
  have shifted_tail_identity :
      (ProbabilityTheory.cond μ (Ioi t)).map (fun x : ℝ => x - t) (Ioi s) =
        μ (Ioi s) := by
    rw [conditional_law t _ht]

  rw [Measure.map_apply (by fun_prop) measurableSet_Ioi] at shifted_tail_identity

  have shifted_tail_preimage :
      Ioi t ∩ (fun x : ℝ => x - t) ⁻¹' Ioi s = Ioi (t + s) := by
    ext x
    simp only [mem_inter_iff, mem_Ioi, mem_preimage]
    constructor
    · rintro ⟨htx, hsx⟩
      linarith
    · intro htsx
      constructor <;> linarith

  have measurable_shifted_tail :
      MeasurableSet ((fun x : ℝ => x - t) ⁻¹' Ioi s) :=
    measurableSet_Ioi.preimage (by fun_prop)

  rw [ProbabilityTheory.cond_apply' measurable_shifted_tail μ] at shifted_tail_identity
  rw [shifted_tail_preimage] at shifted_tail_identity
  simpa [survival, div_eq_mul_inv, mul_comm] using shifted_tail_identity

/-- The survival function of a nonnegative waiting time is multiplicative if
its residual conditional law has the same distribution. This is the exact
functional equation stated in the converse proof of `expmem`. -/
theorem conditional_law_implies_survival_multiplicative
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (supported_on_nonneg : μ (Iio 0) = 0)
    (positive_tails : ∀ t, 0 ≤ t → μ (Ioi t) ≠ 0)
    (conditional_law : ∀ t, 0 ≤ t →
      (ProbabilityTheory.cond μ (Ioi t)).map (fun x : ℝ => x - t) = μ)
    (t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    survival μ (t + s) = survival μ t * survival μ s := by
  have hquot : survival μ (t + s) / survival μ t = survival μ s := by
    simpa [survival] using conditional_law_implies_tail_quotient μ
      supported_on_nonneg positive_tails conditional_law t s ht hs
  calc
    survival μ (t + s) = survival μ t *
        (survival μ (t + s) / survival μ t) := by
          symm
          exact ENNReal.mul_div_cancel (positive_tails t ht)
            (measure_ne_top μ (Ioi t))
    _ = survival μ t * survival μ s := by rw [hquot]

end ProSto.Poisson.ExponentialConditionalLawToTail
