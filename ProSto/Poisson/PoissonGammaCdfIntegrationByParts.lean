import ProSto.Poisson.PoissonGammaCdfIntegral

/-! Source `stato` (iv), printed integration-by-parts step for the adjacent
integer-shape Gamma CDFs. The boundary polynomial-exponential term is derived
by differentiation and the fundamental theorem of calculus. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace ProSto.Poisson

def poissonGammaBoundary (rate : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  rate ^ (n+1) / ((n+1).factorial : ℝ) * x ^ (n+1) * Real.exp (-(rate*x))

theorem poissonGammaBoundary_hasDerivAt (rate : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (poissonGammaBoundary rate n)
      (poissonArrivalGammaDensity rate n x - poissonArrivalGammaDensity rate (n+1) x) x := by
  have hp := (hasDerivAt_pow (n+1) x).const_mul (rate^(n+1) / ((n+1).factorial : ℝ))
  have harg : HasDerivAt (fun y : ℝ => -(rate*y)) (-rate) x := by
    simpa only [neg_mul, id_eq, mul_one] using (hasDerivAt_id x).const_mul (-rate)
  have he := (Real.hasDerivAt_exp (-(rate*x))).comp x harg
  have hd := hp.mul he
  convert hd using 1
  · funext y
    simp only [poissonGammaBoundary, Function.comp_def, Pi.mul_apply]
  · dsimp [poissonArrivalGammaDensity]
    rw [Nat.factorial_succ]
    push_cast
    have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hn1 : (n : ℝ)+1 ≠ 0 := by positivity
    field_simp
    ring

/-- The printed source CDF recurrence, derived by integration by parts. -/
theorem poisson_gamma_cdf_successor (rate : ℝ) (hr : 0 < rate) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    cdf (gammaMeasure ((n : ℝ)+2) rate) t =
      cdf (gammaMeasure ((n : ℝ)+1) rate) t -
        Real.exp (-(rate*t)) * (rate*t) ^ (n+1) / ((n+1).factorial : ℝ) := by
  have hcont (k : ℕ) : Continuous (poissonArrivalGammaDensity rate k) := by
    unfold poissonArrivalGammaDensity
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => poissonGammaBoundary_hasDerivAt rate n x)
    (((hcont n).sub (hcont (n+1))).intervalIntegrable 0 t)
  rw [intervalIntegral.integral_sub ((hcont n).intervalIntegrable 0 t) ((hcont (n+1)).intervalIntegrable 0 t)] at h
  have hshape : (n : ℝ)+2 = ((n+1 : ℕ) : ℝ)+1 := by push_cast; ring
  rw [hshape, poisson_gamma_cdf_interval rate hr (n+1) t ht,
    poisson_gamma_cdf_interval rate hr n t ht]
  have h0 : poissonGammaBoundary rate n 0 = 0 := by simp [poissonGammaBoundary]
  rw [h0, sub_zero] at h
  have hb : poissonGammaBoundary rate n t =
      Real.exp (-(rate*t)) * (rate*t) ^ (n+1) / ((n+1).factorial : ℝ) := by
    simp only [poissonGammaBoundary, mul_pow]
    ring
  rw [hb] at h
  linarith

end ProSto.Poisson
