import ProSto.Poisson.CtmcCanonicalHoldingExitLaw

/-! Finite products of the printed geometric/Gamma mixture, used to retain
all successive actual holding durations jointly. -/
open MeasureTheory ProbabilityTheory Set Classical
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace ProSto.Poisson

def sourceCtmcNatTupleSuccEquiv (r : ℕ) : (Fin (r+1) → ℕ) ≃ ℕ × (Fin r → ℕ) where
  toFun f := (f 0,fun j => f j.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp
  right_inv p := by
    cases p
    simp

theorem sourceCtmc_tsum_finite_product (r : ℕ) (f : Fin r → ℕ → ℝ≥0∞) :
    (∑' m : Fin r → ℕ, ∏ j, f j (m j)) = ∏ j, ∑' n, f j n := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← (sourceCtmcNatTupleSuccEquiv r).symm.tsum_eq]
    change (∑' c : ℕ × (Fin r → ℕ), ∏ j, f j ((Fin.cons c.1 c.2 : Fin (r+1) → ℕ) j)) = _
    simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
    rw [ENNReal.tsum_prod (f := fun n (m : Fin r → ℕ) => f 0 n * ∏ j, f j.succ (m j))]
    simp_rw [ENNReal.tsum_mul_left]
    rw [ih]
    exact ENNReal.tsum_mul_right

/-- Measure version of the accepted density-mixture calculation, with no
reference to its internal private definition. -/
theorem sourceCtmc_geometric_gamma_measure_mixture (p : unitInterval) (rate : ℝ) (hr : 0 < rate) :
    Measure.sum (fun n : ℕ => ENNReal.ofReal ((1-(p : ℝ))^n*(p : ℝ)) •
      gammaMeasure ((n : ℝ)+1) rate) = expMeasure ((p : ℝ)*rate) :=
  geometric_gamma_measure_mixture_eq_expMeasure p rate hr

/-- The simultaneous Gamma mixtures factor, rather than only producing
separate scalar holding-time marginals. -/
theorem sourceCtmc_finite_geometric_gamma_mixture (r : ℕ) (p : Fin r → unitInterval)
    (rate : Fin r → ℝ) (hp : ∀ j,p j ≠ 0) (hr : ∀ j,0 < rate j) :
    Measure.sum (fun m : Fin r → ℕ =>
      (∏ j, ENNReal.ofReal ((1-(p j : ℝ))^(m j)*(p j : ℝ))) •
        Measure.pi (fun j => gammaMeasure ((m j : ℝ)+1) (rate j))) =
      Measure.pi (fun j => expMeasure ((p j : ℝ)*rate j)) := by
  letI (j : Fin r) : IsProbabilityMeasure (expMeasure ((p j : ℝ)*rate j)) :=
    isProbabilityMeasure_expMeasure (mul_pos (by exact_mod_cast (pos_iff_ne_zero.mpr (hp j))) (hr j))
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.sum_apply _ (MeasurableSet.univ_pi hs)]
  have hgamma (m : Fin r → ℕ) (j : Fin r) : IsProbabilityMeasure (gammaMeasure ((m j : ℝ)+1) (rate j)) :=
    isProbabilityMeasure_gammaMeasure (by positivity) (hr j)
  calc
    (∑' m : Fin r → ℕ, ((∏ j, ENNReal.ofReal ((1-(p j : ℝ))^(m j)*(p j : ℝ))) •
      Measure.pi (fun j => gammaMeasure ((m j : ℝ)+1) (rate j))) (univ.pi s)) =
        ∑' m : Fin r → ℕ, ∏ j, ENNReal.ofReal ((1-(p j : ℝ))^(m j)*(p j : ℝ)) *
          gammaMeasure ((m j : ℝ)+1) (rate j) (s j) := by
      apply tsum_congr
      intro m
      letI := hgamma m
      rw [Measure.smul_apply,smul_eq_mul,Measure.pi_pi,Finset.prod_mul_distrib]
    _ = ∏ j, ∑' n : ℕ, ENNReal.ofReal ((1-(p j : ℝ))^n*(p j : ℝ)) *
        gammaMeasure ((n : ℝ)+1) (rate j) (s j) := sourceCtmc_tsum_finite_product r (fun j (n : ℕ) =>
          ENNReal.ofReal ((1-(p j : ℝ))^n*(p j : ℝ)) * gammaMeasure ((n : ℝ)+1) (rate j) (s j))
    _ = ∏ j, expMeasure ((p j : ℝ)*rate j) (s j) := by
      apply Finset.prod_congr rfl
      intro j _
      have hm := congrArg (fun μ : Measure ℝ => μ (s j)) (sourceCtmc_geometric_gamma_measure_mixture (p j) (rate j) (hr j))
      rw [Measure.sum_apply _ (hs j)] at hm
      simpa only [Measure.smul_apply,smul_eq_mul] using hm

theorem sourceCtmc_sum_smul {I α : Type*} [MeasurableSpace α]
    (c : ℝ≥0∞) (M : I → Measure α) :
    Measure.sum (fun i => c • M i) = c • Measure.sum M := by
  apply Measure.ext
  intro D hD
  rw [Measure.sum_apply _ hD,Measure.smul_apply,Measure.sum_apply _ hD]
  simp only [Measure.smul_apply,smul_eq_mul]
  exact ENNReal.tsum_mul_left

end ProSto.Poisson
