import ProSto.Gaussian.GaussianExerciseMomentsScalar
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! The two-coordinate fourth-moment example in `ch-gaussiennes.tex` lines 582–587. -/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace ProSto.Gaussian

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
private theorem centered_fourth {U : Ω → ℝ} (hU : HasGaussianLaw U P)
    (hm : (∫ ω, U ω ∂P) = 0) :
    Integrable (fun ω => U ω ^ 4) P ∧
      (∫ ω, U ω ^ 4 ∂P) = 3 * Var[U; P] ^ 2 := by
  let v := (Var[U; P]).toNNReal
  have h : HasLaw U (gaussianReal 0 v) P :=
    ⟨hU.aemeasurable, by simpa [hm, v] using hU.map_eq_gaussianReal⟩
  refine ⟨h.integrable_comp (gaussianExerciseMoments_integrable 0 v 4), ?_⟩
  have hv := wick_gaussianReal_even_moment v 2
  norm_num [v, Nat.doubleFactorial, Real.coe_toNNReal _ (variance_nonneg _ _)] at hv
  exact (h.integral_comp (f := fun x : ℝ => x ^ 4) (by fun_prop)).trans hv

/-- The three fourth-order pairings for U,U,V,V give the product of the two
marginal variances and twice the square of the covariance. -/
theorem gaussian_mixed_fourth_of_centered {U V : Ω → ℝ}
    (h : HasGaussianLaw (fun ω => (U ω, V ω)) P)
    (hU : (∫ ω, U ω ∂P) = 0) (hV : (∫ ω, V ω ∂P) = 0) :
    (∫ ω, U ω ^ 2 * V ω ^ 2 ∂P) = Var[U; P] * Var[V; P] + 2 * covariance U V P ^ 2 := by
  have hUG : HasGaussianLaw U P := h.fst
  have hVG : HasGaussianLaw V P := h.snd
  have hplus : HasGaussianLaw (fun ω => U ω + V ω) P :=
    h.map_fun (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hminus : HasGaussianLaw (fun ω => U ω - V ω) P :=
    h.map_fun (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)
  obtain ⟨hIu, hu⟩ := centered_fourth hUG hU
  obtain ⟨hIv, hv⟩ := centered_fourth hVG hV
  obtain ⟨hIp, hp⟩ := centered_fourth hplus (by
    rw [integral_add hUG.integrable hVG.integrable, hU, hV, add_zero])
  obtain ⟨hIm, hm⟩ := centered_fourth hminus (by
    rw [integral_sub hUG.integrable hVG.integrable, hU, hV, sub_zero])
  rw [variance_fun_add hUG.memLp_two hVG.memLp_two] at hp
  rw [variance_fun_sub hUG.memLp_two hVG.memLp_two] at hm
  have he (ω : Ω) : U ω ^ 2 * V ω ^ 2 =
      ((U ω + V ω) ^ 4 + (U ω - V ω) ^ 4 - 2 * (U ω ^ 4 + V ω ^ 4)) / 12 := by ring
  simp_rw [he]
  have hi₁ : Integrable (fun ω => (U ω + V ω) ^ 4 + (U ω - V ω) ^ 4) P := hIp.add hIm
  have hi₂ : Integrable (fun ω => 2 * (U ω ^ 4 + V ω ^ 4)) P := (hIu.add hIv).const_mul 2
  rw [integral_div, integral_sub hi₁ hi₂,
    integral_add hIp hIm, integral_const_mul, integral_add hIu hIv, hp, hm, hu, hv]
  ring

/-- The variances 2 and 3 and covariance 1 in the printed example yield 8. -/
theorem gaussian_source_mixed_fourth_eight {U V : Ω → ℝ}
    (h : HasGaussianLaw (fun ω => (U ω, V ω)) P)
    (hU : (∫ ω, U ω ∂P) = 0) (hV : (∫ ω, V ω ∂P) = 0)
    (hVarU : Var[U; P] = 2) (hVarV : Var[V; P] = 3) (hCov : covariance U V P = 1) :
    (∫ ω, U ω ^ 2 * V ω ^ 2 ∂P) = 8 := by
  rw [gaussian_mixed_fourth_of_centered h hU hV, hVarU, hVarV, hCov]
  norm_num

end ProSto.Gaussian
