import Mathlib

/-!
# Monotonicity of moments on a probability space

Source: `ch-rappels.tex`, section “Relations entre convergences”, lines 298–305.

The proof below keeps the displayed Hölder step: apply Hölder to `f` and the
constant function `1`, with `1/r = 1/p - 1/q`. The factor involving `1` is
then exactly one because the measure is a probability measure. The endpoint
`p = q` is proved separately (there is no finite Hölder exponent `r` there).
This is a statement about nonnegative extended-real-valued functions, matching
the nonnegative integrands in the course.
-/

open MeasureTheory

namespace ProSto.Basics

/-- The `p < q` case of the course's moment comparison, with its intermediate
Hölder factor retained. Here `r` is the finite exponent specified by
`1 / p = 1 / q + 1 / r`; the second factor is the `L^r` moment of `1`. -/
theorem probability_lintegral_rpow_le_of_lt
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ENNReal) (hf : AEMeasurable f μ)
    {p q r : ℝ} (hp : 0 < p) (hpq : p < q)
    (h_exponents : 1 / p = 1 / q + 1 / r) :
    (∫⁻ _ω, f _ω ^ p ∂μ) ^ (1 / p) ≤
      (∫⁻ ω, f ω ^ q ∂μ) ^ (1 / q) *
    (∫⁻ _ : Ω, (1 : ENNReal) ^ r ∂μ) ^ (1 / r) := by
  have hq : 0 < q := hp.trans hpq
  have hr_inv : 0 < 1 / r := by
    have : 1 / q < 1 / p := one_div_lt_one_div_of_lt hp hpq
    linarith
  have hr : 0 < r := by simpa using hr_inv
  have hpqr : Real.HolderTriple q r p :=
    ⟨by simpa [one_div] using h_exponents.symm, hq, hr⟩
  have h_holder :=
    ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr hpqr μ
      (f := f) (g := fun _ => (1 : ENNReal)) hf aemeasurable_const
  simpa using h_holder

/-- The probability-space factor in the preceding inequality is one. This
records explicitly the course's `E(1^r) = 1` simplification. -/
theorem probability_constant_r_moment
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (r : ℝ) :
    (∫⁻ _ω : Ω, (1 : ENNReal) ^ r ∂μ) ^ (1 / r) = 1 := by
  simp

/-- Moment comparison for `1 ≤ p ≤ q`, including the endpoint `p = q`.
For `0 < p < q`, the proof is the displayed Hölder argument above; at `p = q`
the two moments are identical and no finite `r` is asserted. -/
theorem probability_lintegral_rpow_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ENNReal) (hf : AEMeasurable f μ)
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    (∫⁻ ω, f ω ^ p ∂μ) ^ (1 / p) ≤
      (∫⁻ ω, f ω ^ q ∂μ) ^ (1 / q) := by
  rcases eq_or_lt_of_le hpq with h | h
  · subst q
    rfl
  · let r : ℝ := 1 / (1 / p - 1 / q)
    have hr_pos : 0 < r := by
      dsimp [r]
      apply one_div_pos.mpr
      have : 1 / q < 1 / p := one_div_lt_one_div_of_lt hp h
      linarith
    have hexp : 1 / p = 1 / q + 1 / r := by
      dsimp [r]
      field_simp
      ring
    calc
      _ ≤ (∫⁻ ω, f ω ^ q ∂μ) ^ (1 / q) *
            (∫⁻ ω : Ω, (1 : ENNReal) ^ r ∂μ) ^ (1 / r) :=
          probability_lintegral_rpow_le_of_lt μ f hf hp h hexp
      _ = (∫⁻ ω, f ω ^ q ∂μ) ^ (1 / q) := by
          rw [probability_constant_r_moment]
          simp

end ProSto.Basics
