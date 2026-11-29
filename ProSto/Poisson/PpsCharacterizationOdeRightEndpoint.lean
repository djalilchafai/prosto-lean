import ProSto.Poisson.PpsCharacterizationRightContinuityAtZero
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Solving the marginal ODEs with the source right endpoint

Source: `ch-poisson.tex:910–914`. The ODEs are stated for positive times and
their initial values come from the process started at zero. Accordingly, the
constant-factor argument below uses only a right-hand limit at zero, not a
two-sided continuity assumption on a function at negative times.
-/

open Filter
open scoped Topology

namespace ProSto.Poisson

/-- A zero derivative on positive times and a right limit at zero force a
function to equal its initial value on all nonnegative times. -/
theorem pps_eq_at_zero_of_deriv_eq_zero_right
    (f : ℝ → ℝ)
    (hRight : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)))
    (hDeriv : ∀ t : ℝ, 0 < t → HasDerivAt f 0 t) :
    ∀ t : ℝ, 0 ≤ t → f t = f 0 := by
  have hDiff : DifferentiableOn ℝ f (Set.Ioi (0 : ℝ)) := by
    intro t ht
    exact (hDeriv t ht).differentiableAt.differentiableWithinAt
  have hDerivZero : (Set.Ioi (0 : ℝ)).EqOn (deriv f) 0 := by
    intro t ht
    exact (hDeriv t ht).deriv
  have hConstPos : ∀ x ∈ Set.Ioi (0 : ℝ), ∀ y ∈ Set.Ioi (0 : ℝ), f x = f y := by
    intro x hx y hy
    exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi hDiff hDerivZero hx hy
  have hEventuallyConst : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), f x = f 1 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hConstPos x (by simpa using hx) 1 (by norm_num)
  have hConstTendsto : Tendsto (fun _ : ℝ => f 1)
      (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) :=
    Filter.Tendsto.congr' hEventuallyConst hRight
  have hOneEqZero : f 1 = f 0 :=
    tendsto_nhds_unique tendsto_const_nhds hConstTendsto
  intro t ht
  by_cases ht0 : t = 0
  · simp [ht0]
  · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    rw [hConstPos t htpos 1 (by norm_num), hOneEqZero]

/-- Source solution of the zero-count ODE using only right continuity at the
initial time. -/
theorem pps_zero_ode_solution_right
    (rate : ℝ) (p₀ : ℝ → ℝ)
    (hRight : Tendsto p₀ (𝓝[>] (0 : ℝ)) (𝓝 (p₀ 0)) )
    (hInitial : p₀ 0 = 1)
    (hDerivative : ∀ t : ℝ, 0 < t →
      HasDerivAt p₀ (-rate * p₀ t) t) :
    ∀ t : ℝ, 0 ≤ t → p₀ t = Real.exp (-rate * t) := by
  let F : ℝ → ℝ := fun t => Real.exp (rate * t) * p₀ t
  have hFright : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (F 0)) := by
    have hExp : Tendsto (fun t : ℝ => Real.exp (rate * t))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have h := (by fun_prop : ContinuousAt (fun t : ℝ => Real.exp (rate * t)) 0).tendsto
      simpa using h.mono_left nhdsWithin_le_nhds
    have hp := hRight
    convert hExp.mul hp using 1 <;> simp [F]
  have hFderivative : ∀ t : ℝ, 0 < t → HasDerivAt F 0 t := by
    intro t ht
    have hInner : HasDerivAt (fun s : ℝ => rate * s) rate t :=
      hasDerivAt_const_mul (x := t) rate
    have hExpRaw := (Real.hasDerivAt_exp (rate * t)).comp t hInner
    have hExp : HasDerivAt (fun s : ℝ => Real.exp (rate * s))
        (rate * Real.exp (rate * t)) t := by
      simpa [Function.comp_def, mul_comm] using hExpRaw
    have hProd := hExp.mul (hDerivative t ht)
    change HasDerivAt (fun s => Real.exp (rate * s) * p₀ s) 0 t
    convert hProd using 1 <;> ring
  have hConstant := pps_eq_at_zero_of_deriv_eq_zero_right F hFright hFderivative
  intro t ht
  have hValue := hConstant t ht
  have hFzero : F 0 = 1 := by simp [F, hInitial]
  have hEq : Real.exp (rate * t) * p₀ t = 1 := by
    simpa [F, hFzero] using hValue
  have hExpNe : Real.exp (rate * t) ≠ 0 := Real.exp_ne_zero _
  have hp : p₀ t = 1 / Real.exp (rate * t) := by
    rw [← hEq]
    field_simp [hExpNe]
  rw [hp]
  rw [one_div, ← Real.exp_neg]
  congr 1
  ring

/-- Successor marginal ODE solution using right continuity at zero. -/
theorem pps_successor_ode_solution_right
    (rate : ℝ) (m : ℕ) (p : ℝ → ℕ → ℝ)
    (hPrevious : ∀ t : ℝ, 0 ≤ t →
      p t m = Real.exp (-rate * t) * (rate * t) ^ m / (m.factorial : ℝ))
    (hRight : Tendsto (fun t : ℝ => p t (m + 1))
      (𝓝[>] (0 : ℝ)) (𝓝 (p 0 (m + 1))) )
    (hInitial : p 0 (m + 1) = 0)
    (hDerivative : ∀ t : ℝ, 0 < t →
      HasDerivAt (fun s => p s (m + 1))
        (-rate * p t (m + 1) + rate * p t m) t) :
    ∀ t : ℝ, 0 ≤ t →
      p t (m + 1) =
        Real.exp (-rate * t) * (rate * t) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  let F : ℝ → ℝ := fun t => Real.exp (rate * t) * p t (m + 1)
  let G : ℝ → ℝ := fun t => (rate * t) ^ (m + 1) / ((m + 1).factorial : ℝ)
  have hFright : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (F 0)) := by
    have hExp : Tendsto (fun t : ℝ => Real.exp (rate * t))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have h := (by fun_prop : ContinuousAt (fun t : ℝ => Real.exp (rate * t)) 0).tendsto
      simpa using h.mono_left nhdsWithin_le_nhds
    have hp := hRight
    convert hExp.mul hp using 1 <;> simp [F]
  have hGright : Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 (G 0)) := by
    have hGcont : ContinuousAt G 0 := by fun_prop
    exact hGcont.tendsto.mono_left nhdsWithin_le_nhds
  have hDiffRight : Tendsto (F - G) (𝓝[>] (0 : ℝ)) (𝓝 ((F - G) 0)) :=
    hFright.sub hGright
  have hDerivativeFG : ∀ t : ℝ, 0 < t → HasDerivAt (F - G) 0 t := by
    intro t ht
    have hInner : HasDerivAt (fun s : ℝ => rate * s) rate t :=
      hasDerivAt_const_mul (x := t) rate
    have hExpRaw := (Real.hasDerivAt_exp (rate * t)).comp t hInner
    have hExp : HasDerivAt (fun s : ℝ => Real.exp (rate * s))
        (rate * Real.exp (rate * t)) t := by
      simpa [Function.comp_def, mul_comm] using hExpRaw
    have hFraw := hExp.mul (hDerivative t ht)
    have hCancel : Real.exp (rate * t) * p t m =
        (rate * t) ^ m / (m.factorial : ℝ) := by
      calc
        Real.exp (rate * t) * p t m =
            Real.exp (rate * t) *
              (Real.exp (-rate * t) * (rate * t) ^ m / (m.factorial : ℝ)) := by
                rw [hPrevious t ht.le]
        _ = (Real.exp (rate * t) * Real.exp (-rate * t)) *
              ((rate * t) ^ m / (m.factorial : ℝ)) := by ring
        _ = (rate * t) ^ m / (m.factorial : ℝ) := by
              rw [← Real.exp_add]
              simp
    have hFcoeff :
        rate * Real.exp (rate * t) * p t (m + 1) +
            Real.exp (rate * t) *
              (-rate * p t (m + 1) + rate * p t m) =
          rate * ((rate * t) ^ m / (m.factorial : ℝ)) := by
      calc
        _ = rate * (Real.exp (rate * t) * p t m) := by ring
        _ = rate * ((rate * t) ^ m / (m.factorial : ℝ)) := by rw [hCancel]
    have hFraw' : HasDerivAt
        (fun s => Real.exp (rate * s) * p s (m + 1))
        (rate * Real.exp (rate * t) * p t (m + 1) +
          Real.exp (rate * t) *
            (-rate * p t (m + 1) + rate * p t m)) t := hFraw
    have hFderiv : HasDerivAt F
        (rate * ((rate * t) ^ m / (m.factorial : ℝ))) t := by
      simpa [F, Pi.mul_apply] using hFraw'.congr_deriv hFcoeff
    have hPow : HasDerivAt (fun s : ℝ => (rate * s) ^ (m + 1))
        (((m + 1 : ℕ) : ℝ) * (rate * t) ^ m * rate) t := by
      have h := (hasDerivAt_pow (m + 1) (rate * t)).comp t hInner
      have hCoeff :
          (((m + 1 : ℕ) : ℝ) * (rate * t) ^ ((m + 1) - 1)) * rate =
            ((m + 1 : ℕ) : ℝ) * (rate * t) ^ m * rate := by simp
      have h' := h.congr_deriv hCoeff
      simpa [Function.comp_def] using h'
    have hGraw := hPow.div_const ((m + 1).factorial : ℝ)
    have hGderiv : HasDerivAt G
        (rate * ((rate * t) ^ m / (m.factorial : ℝ))) t := by
      have hCoeff :
          (((m + 1 : ℕ) : ℝ) * (rate * t) ^ m * rate) /
              ((m + 1).factorial : ℝ) =
            rate * ((rate * t) ^ m / (m.factorial : ℝ)) := by
        rw [Nat.factorial_succ]
        push_cast
        field_simp [Nat.factorial_ne_zero]
      have hGderiv' := hGraw.congr_deriv hCoeff
      simpa [G] using hGderiv'
    have hDiff := hFderiv.sub hGderiv
    have hDiffZero :
        rate * ((rate * t) ^ m / (m.factorial : ℝ)) -
          rate * ((rate * t) ^ m / (m.factorial : ℝ)) = 0 := by ring
    exact hDiff.congr_deriv hDiffZero
  have hConstant := pps_eq_at_zero_of_deriv_eq_zero_right
    (F - G) hDiffRight hDerivativeFG
  intro t ht
  have hFG := hConstant t ht
  have hAtZero : F 0 - G 0 = 0 := by simp [F, G, hInitial]
  have hEq : Real.exp (rate * t) * p t (m + 1) = G t := by
    have := hFG.trans hAtZero
    dsimp [F, G] at this
    linarith
  have hExpNe : Real.exp (rate * t) ≠ 0 := Real.exp_ne_zero _
  have hp : p t (m + 1) = G t / Real.exp (rate * t) := by
    rw [← hEq]
    field_simp [hExpNe]
  rw [hp]
  dsimp [G]
  calc
    ((rate * t) ^ (m + 1) / ((m + 1).factorial : ℝ)) /
        Real.exp (rate * t) =
      ((rate * t) ^ (m + 1) / ((m + 1).factorial : ℝ)) *
        Real.exp (-rate * t) := by
          rw [div_eq_mul_inv, ← Real.exp_neg]
          congr 1
          ring_nf
    _ = Real.exp (-rate * t) * (rate * t) ^ (m + 1) /
          ((m + 1).factorial : ℝ) := by ring

/-- Assemble the source Poisson marginal formula using only right continuity
at zero for each marginal. -/
theorem pps_all_marginals_ode_solution_right
    (rate : ℝ) (p : ℝ → ℕ → ℝ)
    (hInitial : ∀ m : ℕ, p 0 m = if m = 0 then 1 else 0)
    (hRight : ∀ m : ℕ, Tendsto (fun t : ℝ => p t m)
      (𝓝[>] (0 : ℝ)) (𝓝 (p 0 m)))
    (hDerivativeZero : ∀ t : ℝ, 0 < t →
      HasDerivAt (fun s => p s 0) (-rate * p t 0) t)
    (hDerivativeSucc : ∀ m : ℕ, ∀ t : ℝ, 0 < t →
      HasDerivAt (fun s => p s (m + 1))
        (-rate * p t (m + 1) + rate * p t m) t) :
    ∀ m : ℕ, ∀ t : ℝ, 0 ≤ t →
      p t m = Real.exp (-rate * t) * (rate * t) ^ m / (m.factorial : ℝ) := by
  intro m
  induction m with
  | zero =>
      intro t ht
      have hInitialZero : p 0 0 = 1 := by simpa using hInitial 0
      simpa using pps_zero_ode_solution_right rate (fun t => p t 0)
        (hRight 0) hInitialZero hDerivativeZero t ht
  | succ m ih =>
      intro t ht
      have hInitialSucc : p 0 (m + 1) = 0 := by simpa using hInitial (m + 1)
      exact pps_successor_ode_solution_right rate m p ih
        (hRight (m + 1)) hInitialSucc (hDerivativeSucc m) t ht

end ProSto.Poisson
