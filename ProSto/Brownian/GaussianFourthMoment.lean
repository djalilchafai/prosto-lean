import Mathlib
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.HasLaw

/-!
# Fourth moment of a scaled standard Gaussian

Source: `ch-brownien.tex`, proof of `bmvar`, item (i), lines 524–527. The
course uses the standard-normal fact and the scaling `√t Z`; this module
derives the fourth moment from Mathlib's Gaussian MGF and its derivative-as-
moment identity, then carries out the scalar algebra. It does not assume any
Brownian increment or process structure.
-/

namespace ProSto.Brownian

open MeasureTheory ProbabilityTheory

private theorem fourth_derivative_standard_mgf :
    iteratedDeriv 4 (fun z : ℝ => Real.exp (z ^ 2 / 2)) 0 = 3 := by
  let f₀ : ℝ → ℝ := fun z => Real.exp (z ^ 2 / 2)
  let f₁ : ℝ → ℝ := fun z => z * Real.exp (z ^ 2 / 2)
  let f₂ : ℝ → ℝ := fun z => (1 + z ^ 2) * Real.exp (z ^ 2 / 2)
  let f₃ : ℝ → ℝ := fun z => (3 * z + z ^ 3) * Real.exp (z ^ 2 / 2)
  let f₄ : ℝ → ℝ := fun z => (3 + 6 * z ^ 2 + z ^ 4) * Real.exp (z ^ 2 / 2)
  have hinner : ∀ z : ℝ, deriv (fun x : ℝ => x ^ 2 / 2) z = z := by
    intro z
    simp [deriv_div_const, deriv_fun_pow]
  have hpoly₂ : deriv (fun z : ℝ => 1 + z ^ 2) = fun z => 2 * z := by
    funext z
    rw [deriv_fun_add (by fun_prop) (by fun_prop)]
    simp [deriv_fun_pow]
  have hpoly₃ : deriv (fun z : ℝ => 3 * z + z ^ 3) = fun z => 3 + 3 * z ^ 2 := by
    funext z
    rw [deriv_fun_add (by fun_prop) (by fun_prop)]
    simp [deriv_fun_pow]
  have d₀ : deriv f₀ = f₁ := by
    funext z
    dsimp [f₀, f₁]
    rw [_root_.deriv_exp (by fun_prop)]
    rw [hinner z]
    ring
  have d₁ : deriv f₁ = f₂ := by
    funext z
    dsimp [f₁, f₂]
    rw [deriv_fun_mul (by fun_prop) (by fun_prop), _root_.deriv_exp (by fun_prop)]
    rw [hinner]
    simp only [deriv_id'', one_mul]
    ring
  have d₂ : deriv f₂ = f₃ := by
    funext z
    dsimp [f₂, f₃]
    rw [deriv_fun_mul (by fun_prop) (by fun_prop), _root_.deriv_exp (by fun_prop)]
    rw [congrFun hpoly₂ z, hinner z]
    ring
  have d₃ : deriv f₃ = f₄ := by
    funext z
    dsimp [f₃, f₄]
    rw [deriv_fun_mul (by fun_prop) (by fun_prop), _root_.deriv_exp (by fun_prop)]
    rw [congrFun hpoly₃ z, hinner z]
    ring
  change iteratedDeriv 4 f₀ 0 = 3
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
    iteratedDeriv_succ, iteratedDeriv_zero, d₀, d₁, d₂, d₃]
  norm_num [f₄]

/-- The fourth moment of the standard real Gaussian, derived from the MGF
and the derivative-as-moment identity. -/
theorem standard_gaussian_fourth_moment :
    ∫ x : ℝ, x ^ 4 ∂ProbabilityTheory.gaussianReal 0 1 = 3 := by
  let μ := ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)
  have hmgf : (0 : ℝ) ∈ interior (integrableExpSet id μ) := by
    simp [μ]
  have hmoment := iteratedDeriv_mgf_zero hmgf 4
  have hformula : mgf id μ = fun z => Real.exp (z ^ 2 / 2) := by
    ext z
    rw [mgf_id_gaussianReal]
    norm_num [μ]
  rw [hformula] at hmoment
  rw [fourth_derivative_standard_mgf] at hmoment
  simpa [μ] using hmoment.symm

/-- For a variable with the standard Gaussian law, scaling by `√t` gives the
fourth-moment identity used in the first-moment calculation of `bmvar` (i).
The scaling is handled explicitly by pulling the fourth power through the
integral. -/
theorem scaled_standard_gaussian_fourth_moment
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → ℝ)
    (hZ : HasLaw Z (ProbabilityTheory.gaussianReal 0 1) P)
    (t : ℝ) (ht : 0 ≤ t) :
    ∫ ω, (Real.sqrt t * Z ω) ^ 4 ∂P = 3 * t ^ 2 := by
  let c := Real.sqrt t
  calc
    ∫ ω, (c * Z ω) ^ 4 ∂P = ∫ x, (c * x) ^ 4 ∂ProbabilityTheory.gaussianReal 0 1 :=
      hZ.integral_comp (f := fun x : ℝ => (c * x) ^ 4) (by fun_prop)
    _ = ∫ x, c ^ 4 * x ^ 4 ∂ProbabilityTheory.gaussianReal 0 1 := by
      congr 1
      funext x
      ring
    _ = c ^ 4 * ∫ x, x ^ 4 ∂ProbabilityTheory.gaussianReal 0 1 :=
      integral_const_mul _ _
    _ = 3 * t ^ 2 := by
      rw [standard_gaussian_fourth_moment]
      have hc : c ^ 4 = t ^ 2 := by
        dsimp [c]
        calc
          Real.sqrt t ^ 4 = (Real.sqrt t ^ 2) ^ 2 := by ring
          _ = t ^ 2 := by rw [Real.sq_sqrt ht]
      rw [hc]
      ring

end ProSto.Brownian
