import Mathlib

/-!
# The interval-integral calculation for the exponential fractional part

Source: `ch-poisson.tex`, proof of Lemma `geoexp`, item (ii), lines 233–240.
The text evaluates `∫_n^{n+u} λ exp(-λs) ds` as
`exp(-λn) (1 - exp(-λu))`, for `n : ℕ` and `u ∈ [0,1)`. This module proves
that exact calculus identity by the fundamental theorem of calculus. It does
not identify the events involving `⌊Y⌋` with intervals, prove independence,
or identify the marginal distributions.
-/

open MeasureTheory
open scoped intervalIntegral

namespace ProSto.Poisson

/-- Integrating the exponential density over the interval `[n,n+u]` gives the
product of the integer-tail factor and the fractional-part CDF factor. -/
theorem exp_density_interval_integral
    (rate : ℝ) (_hrate : 0 < rate)
    (n : ℕ) (u : ℝ) (_hu_nonneg : 0 ≤ u) (_hu_lt_one : u < 1) :
    ∫ s in (n : ℝ)..((n : ℝ) + u), rate * Real.exp (-rate * s) =
      Real.exp (-rate * n) * (1 - Real.exp (-rate * u)) := by
  let F : ℝ → ℝ := fun s => -Real.exp (-rate * s)
  have hderiv (s : ℝ) :
      HasDerivAt F (rate * Real.exp (-rate * s)) s := by
    have hinner : HasDerivAt (fun x : ℝ => -rate * x) (-rate) s :=
      hasDerivAt_const_mul (x := s) (-rate)
    have hcomp := (Real.hasDerivAt_exp (-rate * s)).neg.comp s hinner
    simpa [F, Function.comp_def, neg_mul, mul_comm, mul_left_comm, mul_assoc] using hcomp
  have hcontinuous : Continuous (fun s : ℝ => rate * Real.exp (-rate * s)) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (n : ℝ)) (b := (n : ℝ) + u)
    (fun s _hs => hderiv s)
    (hcontinuous.intervalIntegrable (μ := volume) (n : ℝ) ((n : ℝ) + u))]
  dsimp [F]
  rw [show -rate * ((n : ℝ) + u) = (-rate * (n : ℝ)) + (-rate * u) by ring,
    Real.exp_add]
  ring

end ProSto.Poisson
