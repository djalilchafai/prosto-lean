import Mathlib

/-!
# Conditional law and the tail identity

Source: `ch-poisson.tex`, Lemma `geomem`, proof line 81.

We represent the law of a positive integer-valued waiting time by a probability
measure `μ` on `ℕ` with no mass at zero. The source's conditional law identity
is represented as equality of the conditional, shifted measure with `μ`.
Every conditioning tail is required to have positive measure, as is necessary
to define those conditional laws for every `n`. Mathlib defines `cond`
algebraically even on null sets, so these hypotheses encode the source domain
and are not used in the tail calculation itself.
-/

open MeasureTheory ProbabilityTheory

namespace ProSto.Poisson.ConditionalLawToTail

/-- Equality of the conditional shifted laws implies the tail quotient identity
used in `ch-poisson.tex:81`. This theorem specializes equality of measures to
the tail set `Ioi m`, then applies the source's conditional-probability formula.
The no-mass-at-zero hypothesis encodes the source domain `ℕ*` inside `ℕ`.
-/
theorem conditional_law_identity_implies_tail_quotient
    (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (_no_mass_at_zero : μ {0} = 0)
    (_positive_tails : ∀ n : ℕ, μ (Set.Ioi n) ≠ 0)
    (conditional_law_identity :
      ∀ n : ℕ,
        (ProbabilityTheory.cond μ (Set.Ioi n)).map (fun x : ℕ => x - n) = μ)
    (n m : ℕ) :
    μ (Set.Ioi (n + m)) / μ (Set.Ioi n) = μ (Set.Ioi m) := by
  have shifted_tail_identity :
      (ProbabilityTheory.cond μ (Set.Ioi n)).map (fun x : ℕ => x - n)
          (Set.Ioi m) = μ (Set.Ioi m) := by
    rw [conditional_law_identity n]

  rw [Measure.map_apply (by fun_prop) measurableSet_Ioi] at shifted_tail_identity

  have shifted_tail_preimage :
      Set.Ioi n ∩ (fun x : ℕ => x - n) ⁻¹' Set.Ioi m = Set.Ioi (n + m) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_preimage]
    omega

  have measurable_shifted_tail :
      MeasurableSet ((fun x : ℕ => x - n) ⁻¹' Set.Ioi m) :=
    measurableSet_Ioi.preimage (by fun_prop)

  rw [ProbabilityTheory.cond_apply' measurable_shifted_tail μ] at shifted_tail_identity
  rw [shifted_tail_preimage] at shifted_tail_identity
  simpa [div_eq_mul_inv, mul_comm] using shifted_tail_identity

end ProSto.Poisson.ConditionalLawToTail
