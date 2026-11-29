import ProSto.Poisson.InsurancePoissonRuinDriftModel
import ProSto.Poisson.InsurancePoissonRuinDriftExponentialVariance
import Mathlib.Probability.IdentDistribIndep

/-! Derive the actual iid finite-variance insurance increments for the source
critical LIL argument, examen-prosto-2025-2026.tex:136–137. Neither increment
iidness nor its variance/centering is an extra source-model premise. -/
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Poisson

/-- Independent original arrays, each independent within itself, give actual
independent coordinate pairs. Finite product laws are derived, not assumed. -/
theorem insuranceRuinDrift_pairs_independent
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E X : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i)) (hX : ∀ i, Measurable (X i))
    (hiE : iIndepFun E P) (hiX : iIndepFun X P)
    (hXE : IndepFun (fun ω n => X n ω) (fun ω n => E n ω) P) :
    iIndepFun (fun n ω => (X n ω,E n ω)) P := by
  apply iIndepFun_iff_finset.mpr
  intro s
  have hVX : Measurable (fun ω (i : s) => X i ω) := by fun_prop
  have hVE : Measurable (fun ω (i : s) => E i ω) := by fun_prop
  have hVI : IndepFun (fun ω (i : s) => X i ω) (fun ω (i : s) => E i ω) P :=
    hXE.comp (show Measurable (fun x : ℕ → ℝ => fun i : s => x i) by fun_prop)
      (show Measurable (fun x : ℕ → ℝ => fun i : s => x i) by fun_prop)
  have hMX := (hiX.restrict s).map_fun_eq_pi_map (fun i : s => (hX i).aemeasurable)
  have hME := (hiE.restrict s).map_fun_eq_pi_map (fun i : s => (hE i).aemeasurable)
  have hpair (i : s) : P.map (fun ω => (X i ω,E i ω)) = (P.map (X i)).prod (P.map (E i)) :=
    (hXE.comp (measurable_pi_apply (i:ℕ)) (measurable_pi_apply (i:ℕ))).map_prod_eq_prod_map_map
      (hX i).aemeasurable (hE i).aemeasurable
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i : s => ((hX i).prodMk (hE i)).aemeasurable)).mpr
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ s
  apply e.map_measurableEquiv_injective
  rw [Measure.map_map e.measurable (by fun_prop)]
  change P.map (fun ω => ((fun i : s => X i ω),(fun i : s => E i ω))) = _
  rw [hVI.map_prod_eq_prod_map_map hVX.aemeasurable hVE.aemeasurable, hMX, hME]
  symm
  simp_rw [hpair]
  exact (measurePreserving_arrowProdEquivProdArrow ℝ ℝ s
    (fun i : s => P.map (X i)) (fun i : s => P.map (E i))).map_eq

/-- The original actual scalar embedded-walk increments. -/
def insuranceRuinDriftIncrement {Ω : Type*} (E X : ℕ → Ω → ℝ) (p : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  X n ω-p*E n ω

theorem InsurancePoissonRuinDriftModel.increment_independent
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E X : ℕ → Ω → ℝ} {rate mean second capital premium : ℝ}
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium) :
    iIndepFun (insuranceRuinDriftIncrement E X premium) P := by
  have hi := insuranceRuinDrift_pairs_independent P E X h.wait_measurable h.claim_measurable
    h.wait_independent h.claim_independent h.waits_independent_claims
  exact hi.comp (fun (_ : ℕ) (u : ℝ × ℝ) => u.1-premium*u.2) (fun _ => by fun_prop)

theorem InsurancePoissonRuinDriftModel.increment_measurable
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E X : ℕ → Ω → ℝ} {rate mean second capital premium : ℝ}
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium) (n : ℕ) :
    Measurable (insuranceRuinDriftIncrement E X premium n) :=
  (h.claim_measurable n).sub (measurable_const.mul (h.wait_measurable n))

theorem InsurancePoissonRuinDriftModel.increment_identical
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E X : ℕ → Ω → ℝ} {rate mean second capital premium : ℝ}
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium) (n : ℕ) :
    IdentDistrib (insuranceRuinDriftIncrement E X premium n)
      (insuranceRuinDriftIncrement E X premium 0) P P := by
  have hind (k : ℕ) : IndepFun (X k) (E k) P :=
    h.waits_independent_claims.comp (measurable_pi_apply k) (measurable_pi_apply k)
  have hp := (h.claim_identical n).prodMk ((h.wait_law n).identDistrib (h.wait_law 0))
    (hind n) (hind 0)
  exact hp.comp (show Measurable (fun u : ℝ × ℝ => u.1-premium*u.2) by fun_prop)

theorem InsurancePoissonRuinDriftModel.increment_memLp_two
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E X : ℕ → Ω → ℝ} {rate mean second capital premium : ℝ}
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium) (n : ℕ) :
    MemLp (insuranceRuinDriftIncrement E X premium n) 2 P := by
  have hx := (h.claim_identical n).memLp_iff.mpr h.claim_memLp_two
  have he := (h.wait_law n).memLp (insuranceRuinDrift_exp_memLp_two h.rate_pos)
  exact hx.sub (he.const_mul premium)

theorem InsurancePoissonRuinDriftModel.increment_mean
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E X : ℕ → Ω → ℝ} {rate mean second capital premium : ℝ}
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium) :
    (∫ ω, insuranceRuinDriftIncrement E X premium 0 ω ∂P) = mean-premium/rate := by
  have hx := h.claim_memLp_two.integrable (by norm_num)
  have he := (h.wait_law 0).integrable (integrable_id_expMeasure h.rate_pos)
  have hmE := (h.wait_law 0).integral_eq.trans (integral_id_expMeasure h.rate_pos)
  change (∫ ω, X 0 ω-premium*E 0 ω ∂P) = _
  rw [integral_sub hx (he.const_mul premium), integral_const_mul, h.claim_mean, hmE]
  ring

/-- Actual critical-increment variance; no variance contract is supplied. -/
theorem InsurancePoissonRuinDriftModel.increment_variance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E X : ℕ → Ω → ℝ} {rate mean second capital premium : ℝ}
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium) :
    Var[insuranceRuinDriftIncrement E X premium 0;P] =
      (second-mean^2)+premium^2/rate^2 := by
  have hx := h.claim_memLp_two
  have he := (h.wait_law 0).memLp (insuranceRuinDrift_exp_memLp_two h.rate_pos)
  have hi : IndepFun (X 0) (fun ω => premium*E 0 ω) P :=
    (h.waits_independent_claims.comp (measurable_pi_apply (0:ℕ)) (measurable_pi_apply (0:ℕ))).comp
      measurable_id (show Measurable (fun x : ℝ => premium*x) by fun_prop)
  have hvX : Var[X 0;P] = second-mean^2 := by
    rw [variance_eq_sub hx]
    change (∫ ω, (X 0 ω)^2 ∂P)-(∫ ω, X 0 ω ∂P)^2 = _
    rw [h.claim_second,h.claim_mean]
  have hvE : Var[E 0;P] = 1/rate^2 :=
    (h.wait_law 0).variance_eq.trans (insuranceRuinDrift_exp_variance h.rate_pos)
  change Var[fun ω => X 0 ω-premium*E 0 ω;P] = _
  rw [variance_fun_sub hx (he.const_mul premium), hi.covariance_eq_zero hx (he.const_mul premium),
    variance_const_mul, hvX,hvE]
  ring

theorem InsurancePoissonRuinDriftModel.increment_variance_pos
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E X : ℕ → Ω → ℝ} {rate mean second capital premium : ℝ}
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium) :
    0 < Var[insuranceRuinDriftIncrement E X premium 0;P] := by
  rw [h.increment_variance]
  exact add_pos_of_pos_of_nonneg h.claim_variance_pos
    (div_nonneg (sq_nonneg premium) (sq_nonneg rate))

theorem InsurancePoissonRuinDriftModel.critical_increment_centered
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E X : ℕ → Ω → ℝ} {rate mean second capital premium : ℝ}
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium)
    (hp : premium = mean*rate) :
    (∫ ω, insuranceRuinDriftIncrement E X premium 0 ω ∂P) = 0 := by
  rw [h.increment_mean,hp,mul_div_cancel_right₀ _ h.rate_pos.ne',sub_self]

/-- At the critical premium the actual increment variance is exactly the
source claim second moment a, rather than the claim variance alone. -/
theorem InsurancePoissonRuinDriftModel.critical_increment_variance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E X : ℕ → Ω → ℝ} {rate mean second capital premium : ℝ}
    (h : InsurancePoissonRuinDriftModel P E X rate mean second capital premium)
    (hp : premium = mean*rate) :
    Var[insuranceRuinDriftIncrement E X premium 0;P] = second := by
  rw [h.increment_variance,hp,mul_pow,
    mul_div_cancel_right₀ _ (pow_ne_zero 2 h.rate_pos.ne')]
  ring

theorem insuranceRuinDrift_increment_sum_eq_walk
    {Ω : Type*} (E X : ℕ → Ω → ℝ) (p : ℝ) (n : ℕ) (ω : Ω) :
    (∑ i ∈ Finset.range n, insuranceRuinDriftIncrement E X p i ω) =
      insuranceRuinWalk (fun i => E i ω) (fun i => X i ω) p n := rfl

end ProSto.Poisson
