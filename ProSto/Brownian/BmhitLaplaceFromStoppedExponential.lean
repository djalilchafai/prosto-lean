import Mathlib

/-!
# Extracting the Brownian hitting-time Laplace transform

Source: `ch-brownien.tex`, corollary `bmhit`, proof following the optional
stopping and dominated-convergence argument. The source first obtains
`E[exp(c B_{T_a} - c² T_a / 2)] = 1`, then uses continuity to replace
`B_{T_a}` by `a`, and finally reads off the Laplace transform. This module
formalizes exactly that last algebra-and-integral step. The continuous-time
optional-stopping identity, finiteness of `T_a`, and the pathwise hitting
identity are explicit inputs; the density inversion is not part of this
substep.
-/

open MeasureTheory
open scoped NNReal Topology

namespace ProSto.Brownian

/-- The last step in the source proof of `bmhit`: if the stopped exponential
identity holds for every positive `c`, and the path is at level `a` at the
finite hitting time, then its Laplace transform is the displayed source
formula. The expectation here is over a probability measure and `T` is a
finite nonnegative real-valued random variable. -/
theorem hittingTime_laplace_of_stopped_exponential
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    (T : Ω → ℝ≥0) (hTmeas : Measurable T)
    (hitValue : Ω → ℝ) (a : ℝ)
    (hHit : hitValue =ᵐ[P] fun _ => a)
    (hStopped : ∀ c : ℝ, 0 < c →
      ∫ ω, Real.exp (c * hitValue ω - (c ^ 2 / 2) * (T ω : ℝ)) ∂P = 1)
    (laplaceParam : ℝ) (hlaplaceParam : 0 ≤ laplaceParam) :
    ∫ ω, Real.exp (-laplaceParam * (T ω : ℝ)) ∂P =
      Real.exp (-a * Real.sqrt (2 * laplaceParam)) := by
  by_cases hlaplaceZero : laplaceParam = 0
  · rw [hlaplaceZero]
    have hconst : (fun ω => Real.exp (-(0 : ℝ) * (T ω : ℝ))) =
        fun _ : Ω => (1 : ℝ) := by
      funext ω
      simp
    rw [hconst]
    simp
  · have hlaplacePos : 0 < laplaceParam :=
      lt_of_le_of_ne hlaplaceParam (Ne.symm hlaplaceZero)
    let c : ℝ := Real.sqrt (2 * laplaceParam)
    have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
    have hcSq : c ^ 2 = 2 * laplaceParam := by
      dsimp [c]
      exact Real.sq_sqrt (by positivity)
    let g : Ω → ℝ := fun ω => Real.exp (-laplaceParam * (T ω : ℝ))
    have hgMeas : AEMeasurable g P := by
      apply (Real.continuous_exp.measurable.comp ?_).aemeasurable
      fun_prop
    have hgBound : ∀ᵐ ω ∂P, ‖g ω‖ ≤ 1 := by
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le,
        Real.exp_le_one_iff]
      have hTω : 0 ≤ (T ω : ℝ) := (T ω).property
      nlinarith [mul_nonneg hlaplaceParam hTω]
    have hgInt : Integrable g P := by
      apply Integrable.mono' (integrable_const (1 : ℝ)) hgMeas.aestronglyMeasurable
      filter_upwards [hgBound] with ω hω
      simpa [g] using hω
    have hFactor : (fun ω =>
        Real.exp (c * hitValue ω - (c ^ 2 / 2) * (T ω : ℝ))) =ᵐ[P]
        fun ω => Real.exp (c * a) * g ω := by
      filter_upwards [hHit] with ω hω
      rw [hω]
      have hExponent : c * a - (c ^ 2 / 2) * (T ω : ℝ) =
          c * a + (-laplaceParam * (T ω : ℝ)) := by
        rw [hcSq]
        ring
      rw [hExponent, Real.exp_add]
    have hStoppedC := hStopped c hc
    rw [integral_congr_ae hFactor, integral_const_mul] at hStoppedC
    have hIntegralEq : Real.exp (c * a) * ∫ ω, g ω ∂P = 1 := by
      simpa using hStoppedC
    have hLaplace : ∫ ω, g ω ∂P = Real.exp (-(c * a)) := by
      have hMul : (∫ ω, g ω ∂P) * Real.exp (c * a) = 1 := by
        simpa [mul_comm] using hIntegralEq
      have hInv := eq_inv_of_mul_eq_one_left hMul
      simpa [Real.exp_neg] using hInv
    rw [hLaplace]
    congr 1
    dsimp [c]
    ring

end ProSto.Brownian
