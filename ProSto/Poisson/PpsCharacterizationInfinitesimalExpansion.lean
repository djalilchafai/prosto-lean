import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# First-order Poisson probabilities for `pps-carac`

Source: `ch-poisson.tex`, implication (iii)⇒(iv) in `pps-carac`,
lines 891–894. The Poisson increment law gives the exact zero- and one-jump
probabilities `exp(-λε)` and `λε exp(-λε)`. This module proves their printed
first-order expansions, with remainders `o(ε)` as `ε→0⁺`.

The proof derives the remainders from the derivatives at zero. Uniformity in
the base time `t` follows at the source level because these exact expressions
depend only on the interval length `ε`; the Poisson-process marginal premise
itself is not part of this analytic lemma.
-/

open Filter
open scoped Topology

namespace ProSto.Poisson

/-- The probability of no Poisson point over a short interval has the source
expansion `exp(-λε)=1-λε+o(ε)`. -/
theorem poisson_zero_probability_first_order (rate : ℝ) :
    (fun ε : ℝ => Real.exp (-rate * ε) - (1 - rate * ε)) =o[𝓝[>] (0 : ℝ)]
      fun ε => ε := by
  have hLinear : HasDerivAt (fun ε : ℝ => -rate * ε) (-rate) 0 := by
    simpa using (hasDerivAt_id 0).const_mul (-rate)
  have hExp : HasDerivAt (fun ε : ℝ => Real.exp (-rate * ε)) (-rate) 0 := by
    have h := (Real.hasDerivAt_exp (-rate * 0)).comp 0 hLinear
    simpa [Function.comp_def, neg_mul] using h
  have hRemainder := hExp.isLittleO
  have hFull :
      (fun ε : ℝ => Real.exp (-rate * ε) - (1 - rate * ε)) =o[𝓝 (0 : ℝ)]
        fun ε => ε := by
    simpa [mul_comm, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
      hRemainder
  exact hFull.mono nhdsWithin_le_nhds

/-- The probability of exactly one Poisson point over a short interval has
the source expansion `λε exp(-λε)=λε+o(ε)`. -/
theorem poisson_one_probability_first_order (rate : ℝ) :
    (fun ε : ℝ => rate * ε * Real.exp (-rate * ε) - rate * ε) =o[𝓝[>] (0 : ℝ)]
      fun ε => ε := by
  have hLinear : HasDerivAt (fun ε : ℝ => rate * ε) rate 0 := by
    simpa using (hasDerivAt_id 0).const_mul rate
  have hArgument : HasDerivAt (fun ε : ℝ => -rate * ε) (-rate) 0 := by
    simpa using (hasDerivAt_id 0).const_mul (-rate)
  have hExp : HasDerivAt (fun ε : ℝ => Real.exp (-rate * ε)) (-rate) 0 := by
    have h := (Real.hasDerivAt_exp (-rate * 0)).comp 0 hArgument
    simpa [Function.comp_def, neg_mul] using h
  have hProduct :
      HasDerivAt (fun ε : ℝ => rate * ε * Real.exp (-rate * ε)) rate 0 := by
    have hP := hLinear.mul hExp
    have hEq :
        (fun ε : ℝ => rate * ε * Real.exp (-rate * ε)) =
          (fun ε => rate * ε) * (fun ε => Real.exp (-rate * ε)) := by
      funext ε
      rfl
    rw [hEq]
    simpa using hP
  have hRemainder := hProduct.isLittleO
  have hFull :
      (fun ε : ℝ => rate * ε * Real.exp (-rate * ε) - rate * ε) =o[𝓝 (0 : ℝ)]
        fun ε => ε := by
    convert hRemainder using 1 <;> ext ε <;> ring
  exact hFull.mono nhdsWithin_le_nhds

end ProSto.Poisson
