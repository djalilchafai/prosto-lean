import ProSto.Brownian.LLIGeometricBorelCantelli

/-! Uniform numerical constant in the source lower LIL proof:
h(θ^(n+1)) ≤ 2 sqrt(θ) h(θ^n) eventually. The constant 2 does not depend on θ. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

lemma lli_geometric_scale_next_le (θ : ℝ≥0) (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∀ᶠ n : ℕ in atTop, lliSmallTimeScale (θ^(n+1)) ≤
      2*Real.sqrt (θ : ℝ)*lliSmallTimeScale (θ^n) := by
  let C := Real.log (1/(θ : ℝ))
  have hC : 0 < C := lli_geometric_log_constant_pos θ hθ hθ1
  obtain ⟨N,hN⟩ := exists_nat_gt (2/C)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1] with n hn hn1
  have hxn : 2 < (n : ℝ)*C := (div_lt_iff₀ hC).mp (hN.trans_le (by exact_mod_cast hn))
  have hnc : C ≤ (n : ℝ)*C := by
    have hh := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ n by exact_mod_cast hn1) hC.le
    simpa only [one_mul] using hh
  have hxnext : 1 < ((n+1 : ℕ) : ℝ)*C := by
    push_cast
    nlinarith
  have hstep : ((n+1 : ℕ) : ℝ)*C ≤ ((n : ℝ)*C)^2 := by
    push_cast
    nlinarith
  have hlog := Real.log_le_log (zero_lt_one.trans hxnext) hstep
  rw [Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have hln : 0 < Real.log ((n : ℝ)*C) := Real.log_pos (by linarith)
  have hlnext : 0 < Real.log (((n+1 : ℕ) : ℝ)*C) := Real.log_pos hxnext
  have hH := lli_scale_geometric_sq θ n hln
  have hHnext := lli_scale_geometric_sq θ (n+1) hlnext
  have hsθ : (Real.sqrt (θ : ℝ))^2 = (θ : ℝ) := Real.sq_sqrt θ.property
  have hprod := mul_le_mul_of_nonneg_left hlog
    (show 0 ≤ 2*((θ^n : ℝ≥0) : ℝ)*(θ : ℝ) by positivity)
  have hbase : 0 ≤ ((θ^n : ℝ≥0) : ℝ)*(θ : ℝ)*Real.log ((n : ℝ)*C) := by positivity
  have hsq : (lliSmallTimeScale (θ^(n+1)))^2 ≤
      (2*Real.sqrt (θ : ℝ)*lliSmallTimeScale (θ^n))^2 := by
    rw [hHnext, mul_pow, mul_pow, hsθ, hH]
    simp only [NNReal.coe_pow, NNReal.coe_mul, pow_succ] at hprod hbase ⊢
    dsimp [C] at hprod hbase ⊢
    nlinarith
  have hnn : 0 ≤ 2*Real.sqrt (θ : ℝ)*lliSmallTimeScale (θ^n) := by
    exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hnnext : 0 ≤ lliSmallTimeScale (θ^(n+1)) := Real.sqrt_nonneg _
  nlinarith
end ProSto.Brownian
