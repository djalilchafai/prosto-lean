import ProSto.Gaussian.SourceBrownianHeatEvolution
import ProSto.Brownian.BmdmSourceIncrementMoments
import ProSto.Markov.SourceGeneratorMartingaleClauses
import ProSto.Markov.SourceLatticeWalkMarkovChain
import ProSto.Markov.SourceLatticeWalkInvariantUniqueness
import ProSto.Martingales.SourceSuperharmonicComparison
import ProSto.Martingales.SourceLaplacianPositive
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Martingale.Basic

/-!
# Doob: sub/superharmonic transforms of Brownian motion and of the simple random walk

Source: `ch-martingales.tex`, lines 130–144 (remark `vocamart`, third item):
“Ce que sous-entend Doob est que si `B` est un mouvement brownien alors `f(B)` est une
sous-martingale si `f` est sous-harmonique, et une surmartingale si `f` est surharmonique, sous
réserve d'intégrabilité, et il en va de même pour la marche aléatoire simple pour le laplacien
discret. [...]”

* Brownian clause (`source_brownian_subharmonic_submartingale`,
  `source_brownian_superharmonic_supermartingale`): `B` is a filtered Brownian motion of `ℝ^d`
  with arbitrary initial value (the course's `bmdm` model `IsSourceFilteredBrownianFromStart`:
  adapted, Gaussian `N(0,(t-s)I)` increments independent of `F s`); the zero-start French model
  is the corollary `source_brownian_zero_start_harmonic_transforms`. `f : ℝ^d → ℝ` is `C²` with
  `Δf ≥ 0` (resp. `Δf ≤ 0`), the course's notion (line 144: surharmonique si `-Δf ≥ 0`).
  “Sous réserve d'intégrabilité” is taken literally: the only extra hypothesis is that every
  `f(B_t)` is integrable. No growth condition on `f` or its derivatives is assumed.
* Proof (no Itô formula): freezing lemma `E[f(B_t) | F_s] = (P_{t-s} f)(B_s)` and the Gaussian
  sub-mean-value property `f(x) ≤ ∫ f(x+y) N(0,τI)(dy)` (`doobHeat_submean`), proved by
  monotonicity of `τ ↦ ∫ f(x+y) p_τ(y) dy`: its derivative is `½∫ f Δp_τ`, which is `≥ 0` by
  integration by parts against compactly supported cutoffs `p_τ χ_R` (only `f` itself has to be
  integrable, all derivatives fall on the kernel); the small-time limit is `f(x)`. The needed
  Gaussian integrability at a slightly later time comes from the integrability of `f(B_{t+1})`.
* Random-walk clause (`source_lattice_walk_harmonic_transforms`): simple random walk on `ℤ^d`
  (`d ≥ 1`), arbitrary initial position independent of the iid uniform steps `±eᵢ`, natural
  filtration; discrete Laplacian `(Δf)(x) = (2d)⁻¹ ∑_{y∼x} f(y) - f(x)` as in `ch-markov.tex`.
* The comparison principle and the integration by parts of the same item are the accepted
  endpoints `source_superharmonic_above_harmonic` and
  `source_integration_by_parts_positive_laplacian`, recalled in the bundled endpoint
  `source_doob_harmonic_item`.
-/

open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace
open scoped Laplacian Topology NNReal ENNReal

noncomputable section
namespace ProSto.Martingales

local notation "hk" => ProSto.Gaussian.sourceHeatKernel

theorem doobHeat_kernel_pos (d : ℕ) {τ : ℝ} (hτ : 0 < τ) (y : EuclideanSpace ℝ (Fin d)) :
    0 < hk d τ y := by
  unfold ProSto.Gaussian.sourceHeatKernel; positivity

/-- Uniform Gaussian domination on a compact time window strictly before `T'`. -/
theorem doobHeat_kernel_dom (d : ℕ) {a b T' : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbT : b < T') :
    ∃ K, 0 ≤ K ∧ ∀ s ∈ Icc a b, ∀ y : EuclideanSpace ℝ (Fin d),
      (1 + ‖y‖ ^ 2) * hk d s y ≤ K * hk d T' y := by
  have hb : 0 < b := ha.trans_le hab
  have hT : 0 < T' := hb.trans hbT
  set c : ℝ := 1 / (2 * b) - 1 / (2 * T') with hc
  have hc0 : 0 < c := by
    rw [hc, sub_pos]; apply one_div_lt_one_div_of_lt (by positivity); linarith
  set A : ℝ := (2 * Real.pi * a) ^ (-(d : ℝ) / 2)
  set A' : ℝ := (2 * Real.pi * T') ^ (-(d : ℝ) / 2)
  have hA' : 0 < A' := by positivity
  refine ⟨A * (1 + 1 / c) / A', by positivity, ?_⟩
  rintro s ⟨has, hsb⟩ y
  have hs : 0 < s := ha.trans_le has
  set r := ‖y‖ ^ 2 with hr
  have hr0 : 0 ≤ r := by positivity
  unfold ProSto.Gaussian.sourceHeatKernel
  rw [← hr]
  have h1 : (2 * Real.pi * s) ^ (-(d : ℝ) / 2) ≤ A :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos])
      (by have : (0:ℝ) ≤ d := Nat.cast_nonneg d; linarith)
  have h2 : Real.exp (-r / (2 * s)) ≤ Real.exp (-r / (2 * b)) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hr0 (by positivity) (by linarith)
  have h3 : (1 + r) ≤ (1 + 1 / c) * Real.exp (c * r) := by
    have := Real.add_one_le_exp (c * r)
    have hcr : 1 + r ≤ (1 + 1 / c) * (1 + c * r) := by
      have : (1 + 1 / c) * (1 + c * r) = 1 + r + 1 / c + c * r := by field_simp; ring
      rw [this]; have : 0 ≤ 1 / c := by positivity
      nlinarith [mul_nonneg hc0.le hr0]
    calc 1 + r ≤ (1 + 1 / c) * (1 + c * r) := hcr
      _ ≤ (1 + 1 / c) * Real.exp (c * r) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h4 : Real.exp (-r / (2 * b)) * Real.exp (c * r) = Real.exp (-r / (2 * T')) := by
    rw [← Real.exp_add]; congr 1; rw [hc]; field_simp; ring
  calc (1 + r) * ((2 * Real.pi * s) ^ (-(d : ℝ) / 2) * Real.exp (-r / (2 * s)))
      ≤ (1 + r) * (A * Real.exp (-r / (2 * b))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = A * ((1 + r) * Real.exp (-r / (2 * b))) := by ring
    _ ≤ A * ((1 + 1 / c) * Real.exp (c * r) * Real.exp (-r / (2 * b))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = A * (1 + 1 / c) / A' * (A' * Real.exp (-r / (2 * T'))) := by
        rw [← h4]; field_simp

theorem doobHeat_kernel_contDiff (d : ℕ) (τ : ℝ) : ContDiff ℝ ⊤ (hk d τ) := by
  unfold ProSto.Gaussian.sourceHeatKernel
  exact contDiff_const.mul (((contDiff_norm_sq ℝ).neg.div_const _).exp)

/-- Pointwise bounds for the first two derivatives of the heat kernel. -/
theorem doobHeat_kernel_iteratedFDeriv_le (d : ℕ) {τ : ℝ} (hτ : 0 < τ) (j : ℕ) (hj : j ≤ 2)
    (y : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ j (hk d τ) y‖ ≤ 2 * (1 / τ + 1) ^ 2 * (1 + ‖y‖) ^ 2 * hk d τ y := by
  set K : ℝ := (2 * Real.pi * τ) ^ (-(d : ℝ) / 2) with hK
  have hK0 : 0 < K := by positivity
  set c : ℝ := -(1 / (2 * τ)) with hc
  set q : EuclideanSpace ℝ (Fin d) → ℝ := fun y => c * ‖y‖ ^ 2 with hq
  have hp : hk d τ = K • (Real.exp ∘ q) := by
    funext z
    simp only [ProSto.Gaussian.sourceHeatKernel, Pi.smul_apply, Function.comp, smul_eq_mul, hq, hc,
      hK]
    congr 2; ring
  set I : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ with hI
  set L := c • (2 • I) with hL
  have hqd : ∀ z, HasFDerivAt q (L z) z := fun z => by
    have h := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt).const_mul c
    convert h using 1
  have hfq : fderiv ℝ q = fun z => L z := funext fun z => (hqd z).fderiv
  have hLn : ‖L‖ ≤ 1 / τ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro z
    have : L z = (2 * c) • I z := by
      rw [hL, smul_apply, smul_apply, two_nsmul, two_mul,
        add_smul, smul_add]
    rw [this, norm_smul, hI, innerSL_apply_norm, Real.norm_eq_abs, hc]
    rw [show 2 * -(1 / (2 * τ)) = -(1 / τ) by field_simp, abs_neg, abs_of_pos (by positivity)]
  have hq1 : ‖iteratedFDeriv ℝ 1 q y‖ ≤ ‖y‖ / τ := by
    rw [norm_iteratedFDeriv_one, hfq]
    calc ‖L y‖ ≤ ‖L‖ * ‖y‖ := L.le_opNorm y
      _ ≤ 1 / τ * ‖y‖ := mul_le_mul_of_nonneg_right hLn (norm_nonneg _)
      _ = ‖y‖ / τ := by ring
  have hq2 : ‖iteratedFDeriv ℝ 2 q y‖ ≤ 1 / τ := by
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, hfq]
    rw [show (fun z => L z) = ⇑L from rfl, L.fderiv]
    exact hLn
  have hqc : ContDiff ℝ 2 q := contDiff_const.mul (contDiff_norm_sq ℝ)
  set D : ℝ := (1 / τ + 1) * (1 + ‖y‖) with hD
  have hD1 : 1 ≤ D := by
    have : 1 ≤ 1 / τ + 1 := by
      have : 0 < 1 / τ := by positivity
      linarith
    have : 1 ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
    nlinarith
  have hcomp := norm_iteratedFDeriv_comp_le (g := Real.exp) (f := q) (n := j) (N := 2)
    (Real.contDiff_exp.of_le le_top) hqc (by exact_mod_cast hj) y (C := Real.exp (q y)) (D := D)
    (fun i _ => by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)])
    (fun i hi1 hi2 => by
      have hi3 : i ≤ 2 := hi2.trans hj
      interval_cases i
      · rw [pow_one]
        refine hq1.trans ?_
        rw [hD, div_eq_mul_one_div, mul_comm]
        have : 0 < 1 / τ := by positivity
        nlinarith [norm_nonneg y]
      · refine hq2.trans ?_
        have : 1 / τ ≤ D := by
          rw [hD]; have : 0 < 1 / τ := by positivity
          nlinarith [norm_nonneg y]
        nlinarith)
  have hsmul : iteratedFDeriv ℝ j (K • (Real.exp ∘ q)) y = K • iteratedFDeriv ℝ j (Real.exp ∘ q) y :=
    iteratedFDeriv_const_smul_apply ((Real.contDiff_exp.comp (contDiff_const.mul
      (contDiff_norm_sq ℝ))).contDiffAt.of_le le_top)
  rw [hp, hsmul, norm_smul, Real.norm_eq_abs, abs_of_pos hK0]
  have hfact : (j.factorial : ℝ) ≤ 2 := by
    interval_cases j <;> simp [Nat.factorial]
  have hDj : D ^ j ≤ D ^ 2 := pow_le_pow_right₀ hD1 hj
  have hval : (K • (Real.exp ∘ q)) y = K * Real.exp (q y) := rfl
  rw [hval]
  calc K * ‖iteratedFDeriv ℝ j (Real.exp ∘ q) y‖ ≤ K * (j.factorial * Real.exp (q y) * D ^ j) :=
        mul_le_mul_of_nonneg_left hcomp hK0.le
    _ ≤ K * (2 * Real.exp (q y) * D ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hK0.le
        apply mul_le_mul (mul_le_mul_of_nonneg_right hfact (Real.exp_pos _).le) hDj
          (by positivity) (by positivity)
    _ = 2 * (1 / τ + 1) ^ 2 * (1 + ‖y‖) ^ 2 * (K * Real.exp (q y)) := by rw [hD]; ring

section IBP
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Directional second derivatives and the Laplacian. -/
private theorem doobHeat_second_dir (f : E → ℝ) (hf : ContDiff ℝ 2 f) (w x : E) :
    HasFDerivAt (fun y => fderiv ℝ f y w) ((fderiv ℝ (fderiv ℝ f) x).flip w) x ∧
      ((fderiv ℝ (fderiv ℝ f) x).flip w) w = iteratedFDeriv ℝ 2 f x ![w, w] := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hfdd : Differentiable ℝ (fderiv ℝ f) := hf1.differentiable one_ne_zero
  refine ⟨by simpa using (hfdd x).hasFDerivAt.clm_apply (hasFDerivAt_const w x), ?_⟩
  rw [iteratedFDeriv_two_apply]; simp

/-- Two integrations by parts against a compactly supported `C²` test. -/
theorem doobHeat_integral_mul_laplacian (μ : Measure E) [μ.IsAddHaarMeasure]
    (F h : E → ℝ) (hF : ContDiff ℝ 2 F) (hh : ContDiff ℝ 2 h) (hc : HasCompactSupport h) :
    Integrable (fun x => F x * (Δ h) x) μ ∧ Integrable (fun x => (Δ F) x * h x) μ ∧
      ∫ x, F x * (Δ h) x ∂μ = ∫ x, (Δ F) x * h x ∂μ := by
  set v := stdOrthonormalBasis ℝ E
  have hF1 : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have hh1 : ContDiff ℝ 1 (fderiv ℝ h) := hh.fderiv_right (by norm_num)
  have hFd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hhd : Differentiable ℝ h := hh.differentiable (by norm_num)
  set a : _ → E → ℝ := fun i x => fderiv ℝ F x (v i) with ha
  set b : _ → E → ℝ := fun i x => fderiv ℝ h x (v i) with hb
  have hac : ∀ i, Continuous (a i) := fun i => hF1.continuous.clm_apply continuous_const
  have hbc : ∀ i, Continuous (b i) := fun i => hh1.continuous.clm_apply continuous_const
  have hbcs : ∀ i, HasCompactSupport (b i) := fun i =>
    (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E →L[ℝ] ℝ => L (v i)) (by simp)
  have had : ∀ i x, HasFDerivAt (a i) ((fderiv ℝ (fderiv ℝ F) x).flip (v i)) x :=
    fun i x => (doobHeat_second_dir F hF (v i) x).1
  have hbd : ∀ i x, HasFDerivAt (b i) ((fderiv ℝ (fderiv ℝ h) x).flip (v i)) x :=
    fun i x => (doobHeat_second_dir h hh (v i) x).1
  have hFF : ∀ i, Continuous fun x => fderiv ℝ (a i) x (v i) := fun i => by
    have : (fun x => fderiv ℝ (a i) x (v i)) = fun x => fderiv ℝ (fderiv ℝ F) x (v i) (v i) := by
      funext x; rw [(had i x).fderiv]; rfl
    rw [this]; exact ((hF1.continuous_fderiv one_ne_zero).clm_apply continuous_const).clm_apply
      continuous_const
  have hHH : ∀ i, Continuous fun x => fderiv ℝ (b i) x (v i) := fun i => by
    have : (fun x => fderiv ℝ (b i) x (v i)) = fun x => fderiv ℝ (fderiv ℝ h) x (v i) (v i) := by
      funext x; rw [(hbd i x).fderiv]; rfl
    rw [this]; exact ((hh1.continuous_fderiv one_ne_zero).clm_apply continuous_const).clm_apply
      continuous_const
  have hHHcs : ∀ i, HasCompactSupport fun x => fderiv ℝ (b i) x (v i) := fun i =>
    ((hbcs i).fderiv (𝕜 := ℝ)).comp_left (g := fun L : E →L[ℝ] ℝ => L (v i)) (by simp)
  have hlapF : ∀ x, (Δ F) x = ∑ i, fderiv ℝ (a i) x (v i) := fun x => by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis F v]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(had i x).fderiv, (doobHeat_second_dir F hF (v i) x).2]
  have hlaph : ∀ x, (Δ h) x = ∑ i, fderiv ℝ (b i) x (v i) := fun x => by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis h v]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hbd i x).fderiv, (doobHeat_second_dir h hh (v i) x).2]
  -- integrability of the pieces
  have i1 : ∀ i, Integrable (fun x => F x * fderiv ℝ (b i) x (v i)) μ := fun i =>
    (hF.continuous.mul (hHH i)).integrable_of_hasCompactSupport (hHHcs i).mul_left
  have i2 : ∀ i, Integrable (fun x => fderiv ℝ (a i) x (v i) * h x) μ := fun i =>
    ((hFF i).mul hh.continuous).integrable_of_hasCompactSupport hc.mul_left
  have step : ∀ i, ∫ x, F x * fderiv ℝ (b i) x (v i) ∂μ =
      ∫ x, fderiv ℝ (a i) x (v i) * h x ∂μ := by
    intro i
    have s1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) (f := F) (g := b i)
      (v := v i)
      (((hac i).mul (hbc i)).integrable_of_hasCompactSupport (hbcs i).mul_left)
      (i1 i)
      ((hF.continuous.mul (hbc i)).integrable_of_hasCompactSupport (hbcs i).mul_left)
      (fun x _ => hFd x) (fun x _ => (hbd i x).differentiableAt)
    have s2 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) (f := h) (g := a i)
      (v := v i)
      (((hbc i).mul (hac i)).integrable_of_hasCompactSupport (hbcs i).mul_right)
      ((hh.continuous.mul (hFF i)).integrable_of_hasCompactSupport hc.mul_right)
      ((hh.continuous.mul (hac i)).integrable_of_hasCompactSupport hc.mul_right)
      (fun x _ => hhd x) (fun x _ => (had i x).differentiableAt)
    rw [s1]
    have e1 : (fun x => fderiv ℝ F x (v i) * b i x) = fun x => fderiv ℝ h x (v i) * a i x := by
      funext x; simp only [ha, hb]; ring
    rw [e1, ← neg_eq_iff_eq_neg.mpr s2, neg_neg]
    congr 1; funext x; ring
  have hL : (fun x => F x * (Δ h) x) = fun x => ∑ i, F x * fderiv ℝ (b i) x (v i) := by
    funext x; rw [hlaph x, Finset.mul_sum]
  have hR : (fun x => (Δ F) x * h x) = fun x => ∑ i, fderiv ℝ (a i) x (v i) * h x := by
    funext x; rw [hlapF x, Finset.sum_mul]
  refine ⟨by rw [hL]; exact integrable_finsetSum _ fun i _ => i1 i,
    by rw [hR]; exact integrable_finsetSum _ fun i _ => i2 i, ?_⟩
  rw [hL, hR, integral_finsetSum _ fun i _ => i1 i, integral_finsetSum _ fun i _ => i2 i]
  exact Finset.sum_congr rfl fun i _ => step i

omit [MeasurableSpace E] [BorelSpace E] in
/-- The Laplacian is controlled by the second derivative. -/
theorem doobHeat_abs_laplacian_le (f : E → ℝ) (x : E) :
    |(Δ f) x| ≤ (Module.finrank ℝ E) * ‖iteratedFDeriv ℝ 2 f x‖ := by
  set v := stdOrthonormalBasis ℝ E
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f v]
  calc |∑ i, iteratedFDeriv ℝ 2 f x ![v i, v i]| ≤ ∑ i, |iteratedFDeriv ℝ 2 f x ![v i, v i]| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ E), ‖iteratedFDeriv ℝ 2 f x‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        have := (iteratedFDeriv ℝ 2 f x).le_opNorm ![v i, v i]
        simpa [Fin.prod_univ_two, v.orthonormal.1 i] using this
    _ = _ := by simp

end IBP

/-- The fixed cutoff: equal to `1` on the unit ball, supported in the ball of radius `2`. -/
def doobHeatCut (d : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
  ⟨1, 2, one_pos, one_lt_two⟩

theorem doobHeatCut_deriv_bound (d : ℕ) :
    ∃ M, 0 ≤ M ∧ ∀ j ≤ 2, ∀ (c : ℝ), |c| ≤ 1 → ∀ y,
      ‖iteratedFDeriv ℝ j (fun z => doobHeatCut d (c • z)) y‖ ≤ M := by
  have hb : ∀ j, ∃ C, ∀ y, ‖iteratedFDeriv ℝ j (doobHeatCut d) y‖ ≤ C := fun j =>
    ((doobHeatCut d).contDiff (n := ⊤)).continuous_iteratedFDeriv (by exact_mod_cast le_top)
      |>.bounded_above_of_compact_support
        ((doobHeatCut d).hasCompactSupport.iteratedFDeriv j)
  choose C hC using hb
  refine ⟨max 0 (max (C 0) (max (C 1) (C 2))), le_max_left _ _, ?_⟩
  intro j hj c hc y
  rw [iteratedFDeriv_comp_const_smul c ((doobHeatCut d).contDiff (n := j))]
  rw [norm_smul, norm_pow, Real.norm_eq_abs]
  have h1 : |c| ^ j ≤ 1 := pow_le_one₀ (abs_nonneg c) hc
  have h2 : ‖iteratedFDeriv ℝ j (doobHeatCut d) (c • y)‖ ≤ max 0 (max (C 0) (max (C 1) (C 2))) := by
    interval_cases j
    · exact (hC 0 _).trans (by simp)
    · exact (hC 1 _).trans (by simp)
    · exact (hC 2 _).trans (by simp)
  calc |c| ^ j * ‖iteratedFDeriv ℝ j (doobHeatCut d) (c • y)‖
      ≤ 1 * max 0 (max (C 0) (max (C 1) (C 2))) :=
        mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- Weak subharmonicity tested against a Gaussian kernel, under Gaussian integrability
at a strictly larger time. No growth condition on derivatives of `F` is used. -/
theorem doobHeat_weak_subharmonic (d : ℕ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (hF : ContDiff ℝ 2 F) (hΔ : ∀ y, 0 ≤ (Δ F) y) {τ T' : ℝ} (hτ : 0 < τ) (hτT : τ < T')
    (hint : Integrable (fun y => F y * hk d T' y)) :
    0 ≤ ∫ y, F y * (Δ (hk d τ)) y := by
  obtain ⟨K, hK0, hK⟩ := doobHeat_kernel_dom d hτ le_rfl hτT
  obtain ⟨M, hM0, hM⟩ := doobHeatCut_deriv_bound d
  set χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun R z => doobHeatCut d (((R : ℝ) + 1)⁻¹ • z)
  set h : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun R z => hk d τ z * χ R z with hh
  have hRpos : ∀ R : ℕ, (0 : ℝ) < (R : ℝ) + 1 := fun R => by positivity
  have hχc : ∀ R, ContDiff ℝ 2 (χ R) := fun R =>
    ((doobHeatCut d).contDiff (n := 2)).comp (contDiff_const_smul _)
  have hhc : ∀ R, ContDiff ℝ 2 (h R) := fun R =>
    ((doobHeat_kernel_contDiff d τ).of_le le_top).mul (hχc R)
  have hhs : ∀ R, HasCompactSupport (h R) := fun R =>
    ((doobHeatCut d).hasCompactSupport.comp_smul (inv_ne_zero (hRpos R).ne')).mul_left
  have hibp := fun R => doobHeat_integral_mul_laplacian volume F (h R) hF (hhc R) (hhs R)
  have hnonneg : ∀ R, 0 ≤ ∫ y, F y * (Δ (h R)) y := fun R => by
    rw [(hibp R).2.2]
    exact integral_nonneg fun y => mul_nonneg (hΔ y)
      (mul_nonneg (doobHeat_kernel_pos d hτ y).le (doobHeatCut d).nonneg)
  -- domination
  set bound : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y => (d * (4 * M * (2 * (1 / τ + 1) ^ 2 * (2 * K)))) * |F y * hk d T' y|
  have hbound_int : Integrable bound := hint.abs.const_mul _
  have hdom : ∀ R y, ‖F y * (Δ (h R)) y‖ ≤ bound y := by
    intro R y
    have hlap := doobHeat_abs_laplacian_le (h R) y
    rw [finrank_euclideanSpace_fin] at hlap
    have hleib := norm_iteratedFDeriv_mul_le (N := 2)
      ((doobHeat_kernel_contDiff d τ).of_le le_top) (hχc R) y (n := 2) le_rfl
    have hRinv : |((R : ℝ) + 1)⁻¹| ≤ 1 := by
      rw [abs_of_pos (inv_pos.mpr (hRpos R))]
      exact inv_le_one_of_one_le₀ (by linarith [(R.cast_nonneg : (0:ℝ) ≤ R)])
    have hcut : ∀ i ∈ Finset.range 3, ‖iteratedFDeriv ℝ (2 - i) (χ R) y‖ ≤ M := fun i _ =>
      hM (2 - i) (by omega) _ hRinv y
    have hker : ∀ i ∈ Finset.range 3, ‖iteratedFDeriv ℝ i (hk d τ) y‖ ≤
        2 * (1 / τ + 1) ^ 2 * (1 + ‖y‖) ^ 2 * hk d τ y := fun i hi =>
      doobHeat_kernel_iteratedFDeriv_le d hτ i (by simp at hi; omega) y
    set G := 2 * (1 / τ + 1) ^ 2 * (1 + ‖y‖) ^ 2 * hk d τ y
    have hsum : ‖iteratedFDeriv ℝ 2 (h R) y‖ ≤ 4 * M * G := by
      refine hleib.trans ?_
      calc ∑ i ∈ Finset.range 3, ((Nat.choose 2 i : ℕ) : ℝ) * ‖iteratedFDeriv ℝ i (hk d τ) y‖ *
            ‖iteratedFDeriv ℝ (2 - i) (χ R) y‖
          ≤ ∑ i ∈ Finset.range 3, ((Nat.choose 2 i : ℕ) : ℝ) * G * M := by
            refine Finset.sum_le_sum fun i hi => ?_
            apply mul_le_mul (mul_le_mul_of_nonneg_left (hker i hi) (by positivity)) (hcut i hi)
              (norm_nonneg _) (by have := doobHeat_kernel_pos d hτ y; positivity)
        _ = 4 * M * G := by
            simp [Finset.sum_range_succ]; ring
    have hy2 : (1 + ‖y‖) ^ 2 ≤ 2 * (1 + ‖y‖ ^ 2) := by nlinarith [sq_nonneg (‖y‖ - 1)]
    have hG : G ≤ 2 * (1 / τ + 1) ^ 2 * (2 * K) * hk d T' y := by
      have hk0 := (doobHeat_kernel_pos d hτ y).le
      have := hK τ ⟨le_rfl, le_rfl⟩ y
      calc G = 2 * (1 / τ + 1) ^ 2 * ((1 + ‖y‖) ^ 2 * hk d τ y) := by ring
        _ ≤ 2 * (1 / τ + 1) ^ 2 * (2 * ((1 + ‖y‖ ^ 2) * hk d τ y)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            nlinarith
        _ ≤ 2 * (1 / τ + 1) ^ 2 * (2 * (K * hk d T' y)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
        _ = _ := by ring
    have hT0 := (doobHeat_kernel_pos d (hτ.trans hτT) y)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have habs : |F y * hk d T' y| = |F y| * hk d T' y := by
      rw [abs_mul, abs_of_pos hT0]
    simp only [bound, habs]
    calc |F y| * |(Δ (h R)) y| ≤ |F y| * (d * (4 * M * G)) :=
          mul_le_mul_of_nonneg_left (hlap.trans (mul_le_mul_of_nonneg_left hsum (by positivity)))
            (abs_nonneg _)
      _ ≤ |F y| * (d * (4 * M * (2 * (1 / τ + 1) ^ 2 * (2 * K) * hk d T' y))) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hG (by positivity)
      _ = _ := by ring
  -- pointwise convergence
  have hlim : ∀ y, Tendsto (fun R : ℕ => F y * (Δ (h R)) y) atTop
      (𝓝 (F y * (Δ (hk d τ)) y)) := by
    intro y
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ⌈‖y‖⌉₊] with R hR
    have hyR : ‖y‖ < (R : ℝ) + 1 := by
      have := Nat.le_ceil ‖y‖
      have : (⌈‖y‖⌉₊ : ℝ) ≤ R := by exact_mod_cast hR
      linarith
    have heq : h R =ᶠ[𝓝 y] hk d τ := by
      have hopen : IsOpen {z : EuclideanSpace ℝ (Fin d) | ‖z‖ < (R : ℝ) + 1} :=
        isOpen_lt continuous_norm continuous_const
      filter_upwards [hopen.mem_nhds hyR] with z hz
      simp only [hh, χ]
      rw [(doobHeatCut d).one_of_mem_closedBall, mul_one]
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (hRpos R))]
      change ((R : ℝ) + 1)⁻¹ * ‖z‖ ≤ 1
      rw [inv_mul_le_iff₀ (hRpos R)]
      exact (show ‖z‖ < (R : ℝ) + 1 from hz).le.trans (by simp)
    rw [(laplacian_congr_nhds heq).eq_of_nhds]
  have hconv := tendsto_integral_of_dominated_convergence bound
    (fun R => (hibp R).1.aestronglyMeasurable) hbound_int
    (fun R => Eventually.of_forall (hdom R)) (Eventually.of_forall hlim)
  exact ge_of_tendsto' hconv hnonneg


theorem doobHeat_kernel_laplacian (d : ℕ) (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    (Δ (hk d t)) y = (‖y‖ ^ 2 / t ^ 2 - (d : ℝ) / t) * hk d t y := by
  rw [ProSto.Gaussian.canonical_heat_kernel_laplacian]
  exact ProSto.Gaussian.sourceHeatLaplacian_formula d t y

theorem doobHeat_kernel_continuous (d : ℕ) (t : ℝ) : Continuous (hk d t) :=
  (doobHeat_kernel_contDiff d t).continuous

/-- Integrability against an earlier kernel. -/
theorem doobHeat_integrable_earlier (d : ℕ) (F : EuclideanSpace ℝ (Fin d) → ℝ) (hFc : Continuous F)
    {s T' : ℝ} (hs : 0 < s) (hsT : s < T') (hint : Integrable (fun y => F y * hk d T' y)) :
    Integrable (fun y => F y * hk d s y) := by
  obtain ⟨K, _, hK⟩ := doobHeat_kernel_dom d hs le_rfl hsT
  refine (hint.abs.const_mul K).mono' (hFc.mul (doobHeat_kernel_continuous d s)).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  have h1 := hK s ⟨le_rfl, le_rfl⟩ y
  have h0 := (doobHeat_kernel_pos d hs y).le
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0, abs_mul,
    abs_of_pos (doobHeat_kernel_pos d (hs.trans hsT) y)]
  have : hk d s y ≤ K * hk d T' y := by nlinarith [sq_nonneg ‖y‖]
  calc |F y| * hk d s y ≤ |F y| * (K * hk d T' y) := mul_le_mul_of_nonneg_left this (abs_nonneg _)
    _ = K * (|F y| * hk d T' y) := by ring

/-- Differentiation in time under the integral sign. -/
theorem doobHeat_hasDerivAt (d : ℕ) (F : EuclideanSpace ℝ (Fin d) → ℝ) (hFc : Continuous F)
    {τ T' : ℝ} (hτ : 0 < τ) (hτT : τ < T') (hint : Integrable (fun y => F y * hk d T' y)) :
    HasDerivAt (fun s => ∫ y, F y * hk d s y) (∫ y, F y * ((1 / 2 : ℝ) * (Δ (hk d τ)) y)) τ := by
  set a := τ / 2
  set b := (τ + T') / 2
  have ha : 0 < a := by positivity
  have hab : a ≤ b := by simp only [a, b]; linarith
  have hbT : b < T' := by simp only [b]; linarith
  obtain ⟨K, hK0, hK⟩ := doobHeat_kernel_dom d ha hab hbT
  set C : ℝ := 1 / (2 * a ^ 2) + (d : ℝ) / (2 * a)
  have hC0 : 0 ≤ C := by positivity
  have hmem : Ioo a b ∈ 𝓝 τ := Ioo_mem_nhds (by simp only [a]; linarith) (by simp only [b]; linarith)
  have hderiv : ∀ s ∈ Ioo a b, ∀ y, HasDerivAt (fun s => F y * hk d s y)
      (F y * ((1 / 2 : ℝ) * (Δ (hk d s)) y)) s := fun s hs y =>
    (ProSto.Gaussian.canonical_heat_kernel_heat_equation d s (ha.trans hs.1) y).const_mul (F y)
  have hbd : ∀ s ∈ Ioo a b, ∀ y, ‖F y * ((1 / 2 : ℝ) * (Δ (hk d s)) y)‖ ≤
      C * K * |F y * hk d T' y| := by
    intro s hs y
    have hs0 : 0 < s := ha.trans hs.1
    have hk0 := (doobHeat_kernel_pos d hs0 y).le
    rw [doobHeat_kernel_laplacian, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul (F y),
      abs_of_pos (doobHeat_kernel_pos d (hs0.trans (hs.2.trans hbT)) y)]
    have h1 : |(1 / 2 : ℝ) * ((‖y‖ ^ 2 / s ^ 2 - (d : ℝ) / s) * hk d s y)| ≤
        C * ((1 + ‖y‖ ^ 2) * hk d s y) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hk0, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
      have e1 : ‖y‖ ^ 2 / s ^ 2 ≤ ‖y‖ ^ 2 / a ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ ha.le hs.1.le 2)
      have e2 : (d : ℝ) / s ≤ (d : ℝ) / a :=
        div_le_div_of_nonneg_left (by positivity) ha hs.1.le
      have e3 : |‖y‖ ^ 2 / s ^ 2 - (d : ℝ) / s| ≤ ‖y‖ ^ 2 / a ^ 2 + (d : ℝ) / a := by
        rw [abs_le]; constructor
        · have : 0 ≤ ‖y‖ ^ 2 / s ^ 2 := by positivity
          linarith
        · have : 0 ≤ (d : ℝ) / s := by positivity
          linarith
      have e4 : ‖y‖ ^ 2 / a ^ 2 + (d : ℝ) / a ≤ 2 * C * (1 + ‖y‖ ^ 2) := by
        simp only [C]
        have : ‖y‖ ^ 2 / a ^ 2 = 2 * (1 / (2 * a ^ 2)) * ‖y‖ ^ 2 := by field_simp
        have h' : (d : ℝ) / a = 2 * ((d : ℝ) / (2 * a)) := by field_simp
        rw [this, h']
        have : 0 ≤ 1 / (2 * a ^ 2) := by positivity
        have : 0 ≤ (d : ℝ) / (2 * a) := by positivity
        nlinarith [sq_nonneg ‖y‖]
      calc 1 / 2 * (|‖y‖ ^ 2 / s ^ 2 - (d : ℝ) / s| * hk d s y)
          ≤ 1 / 2 * ((2 * C * (1 + ‖y‖ ^ 2)) * hk d s y) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact mul_le_mul_of_nonneg_right (e3.trans e4) hk0
        _ = C * ((1 + ‖y‖ ^ 2) * hk d s y) := by ring
    have h2 := hK s ⟨hs.1.le, hs.2.le⟩ y
    calc |F y| * |(1 / 2 : ℝ) * ((‖y‖ ^ 2 / s ^ 2 - (d : ℝ) / s) * hk d s y)|
        ≤ |F y| * (C * (K * hk d T' y)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hC0)) (abs_nonneg _)
      _ = C * K * (|F y| * hk d T' y) := by ring
  have hmeas : ∀ s, AEStronglyMeasurable (fun y => F y * hk d s y) :=
    fun s => (hFc.mul (doobHeat_kernel_continuous d s)).aestronglyMeasurable
  have hFτ := doobHeat_integrable_earlier d F hFc hτ hτT hint
  have hlapc : Continuous fun y => F y * ((1 / 2 : ℝ) * (Δ (hk d τ)) y) := by
    have : (fun y => F y * ((1 / 2 : ℝ) * (Δ (hk d τ)) y)) =
        fun y => F y * ((1 / 2 : ℝ) * ((‖y‖ ^ 2 / τ ^ 2 - (d : ℝ) / τ) * hk d τ y)) := by
      funext y; rw [doobHeat_kernel_laplacian]
    rw [this]
    exact hFc.mul (continuous_const.mul (((continuous_norm.pow 2).div_const _).sub
      continuous_const |>.mul (doobHeat_kernel_continuous d τ)))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (bound := fun y => C * K * |F y * hk d T' y|)
    hmem (Eventually.of_forall hmeas) hFτ hlapc.aestronglyMeasurable
    (Eventually.of_forall fun y s hs => hbd s hs y) (hint.abs.const_mul _)
    (Eventually.of_forall fun y s hs => hderiv s hs y)).2


/-- The small-time factor of the kernel away from the origin. -/
def doobHeatSmall (d : ℕ) (ε : ℝ) : ℝ := (2 * Real.pi * ε) ^ (-(d : ℝ) / 2) * Real.exp (-1 / (4 * ε))

theorem doobHeatSmall_tendsto (d : ℕ) : Tendsto (doobHeatSmall d) (𝓝[>] 0) (𝓝 0) := by
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((d : ℝ) / 2) (1 / 4)
    (by norm_num)).comp tendsto_inv_nhdsGT_zero).const_mul ((2 * Real.pi) ^ (-(d : ℝ) / 2))
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  simp only [Function.comp, doobHeatSmall]
  rw [Real.mul_rpow (by positivity) hε.le, Real.inv_rpow hε.le, ← Real.rpow_neg hε.le]
  have : -1 / (4 * ε) = -(1 / 4) * ε⁻¹ := by field_simp
  rw [this, neg_div]; ring

theorem doobHeat_kernel_small_bound (d : ℕ) {ε T' : ℝ} (hε : 0 < ε) (hεT : ε ≤ T' / 2)
    (y : EuclideanSpace ℝ (Fin d)) (hy : 1 ≤ ‖y‖) :
    hk d ε y ≤ doobHeatSmall d ε * Real.exp (-‖y‖ ^ 2 / (2 * T')) := by
  have hT : 0 < T' := by linarith
  unfold ProSto.Gaussian.sourceHeatKernel doobHeatSmall
  refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans_eq (mul_assoc _ _ _).symm
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  set r := ‖y‖ ^ 2
  have hr : 1 ≤ r := by simp only [r]; nlinarith
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  have key : T' + 2 * ε * r ≤ 2 * r * T' := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left key (by positivity : (0:ℝ) ≤ 4 * ε)]

/-- Small-time limit of the Gaussian average of a continuous function, under Gaussian
integrability at a later time. -/
theorem doobHeat_small_time (d : ℕ) (F : EuclideanSpace ℝ (Fin d) → ℝ) (hFc : Continuous F)
    {T' : ℝ} (hT' : 0 < T') (hint : Integrable (fun y => F y * hk d T' y)) :
    Tendsto (fun ε => ∫ y, F y * hk d ε y) (𝓝[>] 0) (𝓝 (F 0)) := by
  set χ : EuclideanSpace ℝ (Fin d) → ℝ := fun y => doobHeatCut d y with hχ
  have hχc : Continuous χ := (doobHeatCut d).continuous
  have hχ0 : ∀ y, 0 ≤ χ y := fun y => (doobHeatCut d).nonneg
  have hχ1 : ∀ y, χ y ≤ 1 := fun y => (doobHeatCut d).le_one
  have hχin : ∀ y, ‖y‖ ≤ 1 → χ y = 1 := fun y hy =>
    (doobHeatCut d).one_of_mem_closedBall (by simpa [doobHeatCut] using hy)
  -- part 1: bounded continuous test
  obtain ⟨C, hC⟩ := (hFc.mul hχc).bounded_above_of_compact_support
    (doobHeatCut d).hasCompactSupport.mul_left
  set g := BoundedContinuousFunction.ofNormedAddCommGroup (fun y => F y * χ y) (hFc.mul hχc) C hC
  have hweak := (ProSto.Gaussian.canonical_heat_law_small_time d).2
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hweak
  have hg := (hweak g).comp (show Tendsto Real.toNNReal (𝓝[>] 0) (𝓝 0) by
    simpa using (continuous_real_toNNReal.tendsto 0).mono_left nhdsWithin_le_nhds)
  have hg0 : (∫ ω, g ω ∂((Measure.dirac (0 : EuclideanSpace ℝ (Fin d))).toProbabilityMeasure :
      Measure _)) = F 0 := by
    change (∫ ω, g ω ∂(Measure.dirac 0)) = F 0
    rw [integral_dirac]
    simp [g, hχin 0 (by simp)]
  rw [hg0] at hg
  have hpart1 : Tendsto (fun ε => ∫ y, F y * χ y * hk d ε y) (𝓝[>] 0) (𝓝 (F 0)) := by
    apply hg.congr'
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [Function.comp]
    change (∫ ω, g ω ∂(ProbabilityTheory.multivariateGaussian 0 ((ε.toNNReal : ℝ) • 1))) = _
    rw [← ProSto.Gaussian.sourceHeatLaw_eq_multivariateGaussian,
      ProSto.Gaussian.sourceHeatLaw_density d _ (Real.toNNReal_pos.mpr hε),
      integral_withDensity_eq_integral_toReal_smul
        (by unfold ProSto.Gaussian.sourceHeatKernel; fun_prop)
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    congr 1; funext y
    rw [Real.coe_toNNReal _ hε.le, ENNReal.toReal_ofReal (doobHeat_kernel_pos d hε y).le,
      smul_eq_mul]
    simp [g]; ring
  -- part 2: away from the origin
  set A' : ℝ := (2 * Real.pi * T') ^ (-(d : ℝ) / 2)
  have hA' : 0 < A' := by positivity
  have hexp : ∀ y, Real.exp (-‖y‖ ^ 2 / (2 * T')) = A'⁻¹ * hk d T' y := fun y => by
    rw [show hk d T' y = A' * Real.exp (-‖y‖ ^ 2 / (2 * T')) from rfl, ← mul_assoc,
      inv_mul_cancel₀ hA'.ne', one_mul]
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ≤ T' / 2 ∧ doobHeatSmall d ε ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin, Ioc_mem_nhdsGT (by linarith : (0:ℝ) < T' / 2),
      (doobHeatSmall_tendsto d).eventually (ge_mem_nhds zero_lt_one)] with ε h1 h2 h3
    exact ⟨h1, h2.2, h3⟩
  have hpart2 : Tendsto (fun ε => ∫ y, F y * (1 - χ y) * hk d ε y) (𝓝[>] 0) (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (F := fun ε y => F y * (1 - χ y) * hk d ε y) (f := fun _ => (0 : ℝ))
      (fun y => A'⁻¹ * |F y * hk d T' y|)
      (Eventually.of_forall fun ε => ((hFc.mul (continuous_const.sub hχc)).mul
        (doobHeat_kernel_continuous d ε)).aestronglyMeasurable)
      (hev.mono fun ε ⟨h1, h2, h3⟩ => Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hχ1 y)),
          abs_of_pos (doobHeat_kernel_pos d h1 y)]
        by_cases hy : ‖y‖ ≤ 1
        · rw [hχin y hy]; simp; positivity
        · push Not at hy
          have hb := doobHeat_kernel_small_bound d h1 h2 y hy.le
          rw [abs_mul, abs_of_pos (doobHeat_kernel_pos d hT' y)]
          have hk0 := (doobHeat_kernel_pos d h1 y).le
          calc |F y| * (1 - χ y) * hk d ε y ≤ |F y| * 1 * (doobHeatSmall d ε *
                Real.exp (-‖y‖ ^ 2 / (2 * T'))) := by
                apply mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [hχ0 y]) (abs_nonneg _))
                  hb hk0 (by positivity)
            _ ≤ |F y| * 1 * (1 * Real.exp (-‖y‖ ^ 2 / (2 * T'))) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
            _ = A'⁻¹ * (|F y| * hk d T' y) := by rw [hexp]; ring)
      (hint.abs.const_mul _)
      (Eventually.of_forall fun y => by
        by_cases hy : ‖y‖ ≤ 1
        · simp [hχin y hy]
        · push Not at hy
          have hk0 : Tendsto (fun ε => hk d ε y) (𝓝[>] 0) (𝓝 0) := by
            have hup : Tendsto (fun ε => doobHeatSmall d ε * Real.exp (-‖y‖ ^ 2 / (2 * T')))
                (𝓝[>] 0) (𝓝 0) := by
              simpa using (doobHeatSmall_tendsto d).mul_const (Real.exp (-‖y‖ ^ 2 / (2 * T')))
            apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
            · filter_upwards [self_mem_nhdsWithin] with ε (h1 : 0 < ε)
              exact (doobHeat_kernel_pos d h1 y).le
            · filter_upwards [hev] with ε ⟨h1, h2, _⟩
              exact doobHeat_kernel_small_bound d h1 h2 y hy.le
          simpa using hk0.const_mul (F y * (1 - χ y)))
    simpa using this
  have hsum := hpart1.add hpart2
  rw [add_zero] at hsum
  apply hsum.congr'
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hT'] with ε (h1 : 0 < ε) h2
  have hI := doobHeat_integrable_earlier d F hFc h1 h2.2 hint
  have hI1 : Integrable (fun y => F y * χ y * hk d ε y) := by
    have := hI.bdd_mul (c := 1) hχc.aestronglyMeasurable
      (Eventually.of_forall fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hχ0 y)]; exact hχ1 y)
    refine this.congr (Eventually.of_forall fun y => ?_); simp only; ring
  have hI2 : Integrable (fun y => F y * (1 - χ y) * hk d ε y) := by
    refine (hI.sub hI1).congr (Eventually.of_forall fun y => ?_); simp only [Pi.sub_apply]; ring
  rw [← integral_add hI1 hI2]
  congr 1; funext y; ring

/-- **Gaussian sub-mean-value property.** A `C²` subharmonic function on `ℝ^d` lies below its
Gaussian averages: `F 0 ≤ ∫ F p_T`, as soon as `F p_{T'}` is integrable for some `T' > T`. -/
theorem doobHeat_submean_kernel (d : ℕ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (hF : ContDiff ℝ 2 F) (hΔ : ∀ y, 0 ≤ (Δ F) y) {T T' : ℝ} (hT : 0 < T) (hTT : T < T')
    (hint : Integrable (fun y => F y * hk d T' y)) :
    F 0 ≤ ∫ y, F y * hk d T y := by
  have hFc := hF.continuous
  set φ : ℝ → ℝ := fun s => ∫ y, F y * hk d s y
  have hd : ∀ s ∈ Ioo 0 T', HasDerivAt φ (∫ y, F y * ((1 / 2 : ℝ) * (Δ (hk d s)) y)) s :=
    fun s hs => doobHeat_hasDerivAt d F hFc hs.1 hs.2 hint
  have hmono : MonotoneOn φ (Ioo 0 T') := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 T')
    · exact fun s hs => (hd s hs).continuousAt.continuousWithinAt
    · rw [interior_Ioo]; exact fun s hs => (hd s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Ioo]
      intro s hs
      rw [(hd s hs).deriv]
      have : (fun y => F y * ((1 / 2 : ℝ) * (Δ (hk d s)) y)) =
          fun y => (1 / 2 : ℝ) * (F y * (Δ (hk d s)) y) := by funext y; ring
      rw [this, integral_const_mul]
      exact mul_nonneg (by norm_num) (doobHeat_weak_subharmonic d F hF hΔ hs.1 hs.2 hint)
  have hlim := doobHeat_small_time d F hFc (hT.trans hTT) hint
  apply le_of_tendsto hlim
  filter_upwards [Ioc_mem_nhdsGT hT] with ε hε
  exact hmono ⟨hε.1, hε.2.trans_lt hTT⟩ ⟨hT, hTT⟩ hε.2


/-- Freezing lemma: conditioning `g(X,Y)` on `G` with `X` `G`-measurable and `Y` independent of
`G` amounts to integrating out `Y` with `X` frozen. Only integrability of `g(X,Y)` is assumed. -/
theorem doob_condExp_freeze {Ω E H : Type*} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace E] [MeasurableSpace H] {P : Measure Ω} [IsProbabilityMeasure P]
    (hG : G ≤ mΩ) {X : Ω → E} {Y : Ω → H} (hX : Measurable[G] X) (hY : Measurable Y)
    (hind : Indep (MeasurableSpace.comap Y inferInstance) G P) (g : E × H → ℝ)
    (hg : StronglyMeasurable g) (hint : Integrable (fun ω => g (X ω, Y ω)) P) :
    (∀ᵐ x ∂P.map X, Integrable (fun y => g (x, y)) (P.map Y)) ∧
      P[fun ω => g (X ω, Y ω) | G] =ᵐ[P] fun ω => ∫ y, g (X ω, y) ∂(P.map Y) := by
  have hXm : Measurable X := hX.mono hG le_rfl
  set ν := P.map Y
  have hindXY : IndepFun X Y P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left hind.symm hX.comap_le
  have hjoint : P.map (fun ω => (X ω, Y ω)) = (P.map X).prod ν :=
    (indepFun_iff_map_prod_eq_prod_map_map hXm.aemeasurable hY.aemeasurable).mp hindXY
  have hgi : Integrable g ((P.map X).prod ν) := by
    rw [← hjoint]
    exact (integrable_map_measure hg.aestronglyMeasurable
      (hXm.prodMk hY).aemeasurable).mpr hint
  refine ⟨hgi.prod_right_ae, ?_⟩
  set h : E → ℝ := fun x => ∫ y, g (x, y) ∂ν
  have hhm : StronglyMeasurable h := hg.integral_prod_right'
  have hhi : Integrable h (P.map X) := hgi.integral_prod_left
  have hhX : Integrable (fun ω => h (X ω)) P :=
    (integrable_map_measure hhm.aestronglyMeasurable hXm.aemeasurable).mp hhi
  have hhXG : StronglyMeasurable[G] (fun ω => h (X ω)) := hhm.comp_measurable hX
  refine (ae_eq_condExp_of_forall_setIntegral_eq hG hint (fun s _ _ => hhX.integrableOn)
    ?_ hhXG.aestronglyMeasurable).symm
  intro A hA _
  -- the pair (X, 1_A) is G-measurable, hence independent of Y
  set W : Ω → E × ℝ := fun ω => (X ω, A.indicator (fun _ => (1 : ℝ)) ω)
  have hWG : Measurable[G] W := hX.prodMk (measurable_const.indicator hA)
  have hWm : Measurable W := hWG.mono hG le_rfl
  have hindWY : IndepFun W Y P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left hind.symm hWG.comap_le
  have hjW : P.map (fun ω => (W ω, Y ω)) = (P.map W).prod ν :=
    (indepFun_iff_map_prod_eq_prod_map_map hWm.aemeasurable hY.aemeasurable).mp hindWY
  set k : (E × ℝ) × H → ℝ := fun p => p.1.2 * g (p.1.1, p.2)
  have hkm : StronglyMeasurable k :=
    (measurable_snd.comp measurable_fst).stronglyMeasurable.mul
      (hg.comp_measurable ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hkω : (fun ω => k (W ω, Y ω)) = A.indicator (fun ω => g (X ω, Y ω)) := by
    funext ω; by_cases hω : ω ∈ A <;> simp [k, W, hω]
  have hki : Integrable k ((P.map W).prod ν) := by
    rw [← hjW]
    refine (integrable_map_measure hkm.aestronglyMeasurable (hWm.prodMk hY).aemeasurable).mpr ?_
    rw [show (k ∘ fun ω => (W ω, Y ω)) = fun ω => k (W ω, Y ω) from rfl, hkω]
    exact hint.indicator (hG _ hA)
  have hinner : ∀ w : E × ℝ, ∫ y, k (w, y) ∂ν = w.2 * h w.1 := fun w => by
    simp only [k, h]; exact integral_const_mul _ _
  rw [← integral_indicator (hG _ hA), ← integral_indicator (hG _ hA)]
  calc ∫ ω, A.indicator (fun ω => h (X ω)) ω ∂P = ∫ ω, (W ω).2 * h (W ω).1 ∂P := by
        congr 1; funext ω; by_cases hω : ω ∈ A <;> simp [W, hω]
    _ = ∫ w, w.2 * h w.1 ∂(P.map W) := by
        rw [integral_map hWm.aemeasurable]
        exact (measurable_snd.stronglyMeasurable.mul (hhm.comp_measurable measurable_fst)).aestronglyMeasurable
    _ = ∫ w, ∫ y, k (w, y) ∂ν ∂(P.map W) := by simp only [hinner]
    _ = ∫ p, k p ∂((P.map W).prod ν) := (integral_prod k hki).symm
    _ = ∫ ω, k (W ω, Y ω) ∂P := by
        rw [← hjW, integral_map (hWm.prodMk hY).aemeasurable hkm.aestronglyMeasurable]
    _ = ∫ ω, A.indicator (fun ω => g (X ω, Y ω)) ω ∂P := by rw [hkω]


/-- Gaussian sub-mean-value property in measure form, for the course's heat laws `N(0,tI)`. -/
theorem doobHeat_submean (d : ℕ) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (hF : ContDiff ℝ 2 F) (hΔ : ∀ y, 0 ≤ (Δ F) y) {T T' : ℝ≥0} (hT : 0 < T) (hTT : T < T')
    (hint : Integrable F (ProSto.Gaussian.sourceHeatLaw d T')) :
    Integrable F (ProSto.Gaussian.sourceHeatLaw d T) ∧
      F 0 ≤ ∫ y, F y ∂ProSto.Gaussian.sourceHeatLaw d T := by
  have hconv : ∀ t : ℝ≥0, 0 < t →
      (Integrable F (ProSto.Gaussian.sourceHeatLaw d t) ↔
        Integrable (fun y => F y * hk d t y)) ∧
      ∫ y, F y ∂ProSto.Gaussian.sourceHeatLaw d t = ∫ y, F y * hk d t y := by
    intro t ht
    have hm : Measurable fun y => ENNReal.ofReal (hk d t y) :=
      ENNReal.measurable_ofReal.comp (doobHeat_kernel_continuous d t).measurable
    have hfin : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
        ENNReal.ofReal (hk d t y) < ⊤ := Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
    have he : (fun y => (ENNReal.ofReal (hk d t y)).toReal • F y) = fun y => F y * hk d t y := by
      funext y
      rw [ENNReal.toReal_ofReal (doobHeat_kernel_pos d (by exact_mod_cast ht) y).le, smul_eq_mul,
        mul_comm]
    rw [ProSto.Gaussian.sourceHeatLaw_density d t ht, integrable_withDensity_iff_integrable_smul' hm hfin,
      integral_withDensity_eq_integral_toReal_smul hm hfin, he]
    exact ⟨Iff.rfl, rfl⟩
  have hT' : 0 < T' := hT.trans hTT
  have hi' := (hconv T' hT').1.mp hint
  refine ⟨(hconv T hT).1.mpr (doobHeat_integrable_earlier d F hF.continuous
    (by exact_mod_cast hT) (by exact_mod_cast hTT) hi'), ?_⟩
  rw [(hconv T hT).2]
  exact doobHeat_submean_kernel d F hF hΔ (by exact_mod_cast hT) (by exact_mod_cast hTT) hi'

theorem doob_laplacian_comp_add_left {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : (Δ (fun z => f (x + z))) y = (Δ f) (x + y) := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [iteratedFDeriv_comp_add_left]

/-- The law of a Euclidean Brownian increment is the course's heat law. -/
theorem doob_brownian_increment_heatLaw {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : ProSto.Brownian.IsSourceFilteredBrownianFromStart d P F B) (s t : ℝ≥0) (hst : s ≤ t) :
    P.map (fun ω => WithLp.toLp 2 (B t ω - B s ω)) = ProSto.Gaussian.sourceHeatLaw d (t - s) := by
  let e := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have h := hB.increment_law_le s t hst
  have hY : HasLaw (e ∘ fun ω => B t ω - B s ω)
      (ProbabilityTheory.multivariateGaussian 0 (((t - s : ℝ≥0) : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
    rw [ProSto.Gaussian.gaussianIsotropic_canonical_product]
    exact (show HasLaw e (ProSto.Gaussian.maxwellGaussianProductEuclidean d (t - s))
      (ProSto.Brownian.sourceBrownianGaussian d (t - s)) from ⟨e.measurable.aemeasurable, rfl⟩).comp h
  rw [ProSto.Gaussian.sourceHeatLaw_eq_multivariateGaussian]
  exact hY.map_eq

/-- **Doob, Brownian case.** If `B` is a (filtered, arbitrary-start) Brownian motion in `ℝ^d`
and `f ∈ C²(ℝ^d)` is subharmonic (`Δf ≥ 0`), then `f(B)` is a submartingale as soon as every
`f(B_t)` is integrable. -/
theorem source_brownian_subharmonic_submartingale {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : ProSto.Brownian.IsSourceFilteredBrownianFromStart d P F B)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 2 f) (hsub : ∀ x, 0 ≤ (Δ f) x)
    (hint : ∀ t, Integrable (fun ω => f (WithLp.toLp 2 (B t ω))) P) :
    Submartingale (fun t ω => f (WithLp.toLp 2 (B t ω))) F P := by
  have hL : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable
  have hadapt : ∀ t, StronglyMeasurable[F t] (fun ω => f (WithLp.toLp 2 (B t ω))) := fun t =>
    (hf.continuous.measurable.comp (hL.comp (hB.adapted t))).stronglyMeasurable
  refine ⟨hadapt, fun s t hst => ?_, hint⟩
  rcases hst.eq_or_lt with rfl | hlt
  · rw [condExp_of_stronglyMeasurable (F.le s) (hadapt s) (hint s)]
  -- freeze the past at time s
  have hBm : ∀ u, Measurable (B u) := fun u => (hB.adapted u).mono (F.le u) le_rfl
  set X : Ω → EuclideanSpace ℝ (Fin d) := fun ω => WithLp.toLp 2 (B s ω)
  have hX : Measurable[F s] X := hL.comp (hB.adapted s)
  have hfreeze : ∀ u, s ≤ u →
      (∀ᵐ x ∂P.map X, Integrable (fun y => f (x + y))
          (P.map fun ω => WithLp.toLp 2 (B u ω - B s ω))) ∧
        P[fun ω => f (WithLp.toLp 2 (B u ω)) | F s] =ᵐ[P]
          fun ω => ∫ y, f (X ω + y) ∂(P.map fun ω => WithLp.toLp 2 (B u ω - B s ω)) := by
    intro u hsu
    have hind : Indep (MeasurableSpace.comap (fun ω => WithLp.toLp 2 (B u ω - B s ω)) inferInstance)
        (F s) P := by
      refine indep_of_indep_of_le_left (hB.increment_indep_le s u hsu) ?_
      exact (hL.comp (comap_measurable (fun ω => B u ω - B s ω))).comap_le
    have hYm : Measurable fun ω => WithLp.toLp 2 (B u ω - B s ω) := hL.comp ((hBm u).sub (hBm s))
    have heq : (fun ω => f (X ω + WithLp.toLp 2 (B u ω - B s ω))) =
        fun ω => f (WithLp.toLp 2 (B u ω)) := by
      funext ω; congr 1; simp only [X, ← WithLp.toLp_add, add_sub_cancel]
    have h := doob_condExp_freeze (F.le s) hX hYm hind (fun p => f (p.1 + p.2))
      (hf.continuous.comp continuous_add).measurable.stronglyMeasurable (by rw [heq]; exact hint u)
    simp only at h
    rw [heq] at h
    exact h
  obtain ⟨_, hce⟩ := hfreeze t hlt.le
  obtain ⟨hai, _⟩ := hfreeze (t + 1) (hlt.le.trans le_self_add)
  have hτ : 0 < t - s := tsub_pos_of_lt hlt
  have hτ1 : t + 1 - s = (t - s) + 1 := tsub_add_eq_add_tsub hlt.le |>.symm
  rw [doob_brownian_increment_heatLaw hB s (t + 1) (hlt.le.trans le_self_add), hτ1] at hai
  rw [doob_brownian_increment_heatLaw hB s t hlt.le] at hce
  have hai' := ae_of_ae_map (hX.mono (F.le s) le_rfl).aemeasurable hai
  filter_upwards [hai', hce] with ω hω hceω
  rw [hceω]
  have := (doobHeat_submean d (fun y => f (X ω + y)) (hf.comp (contDiff_const.add contDiff_id))
    (fun y => by rw [doob_laplacian_comp_add_left]; exact hsub _) hτ
    (lt_add_one (t - s)) hω).2
  simpa [X] using this

/-- **Doob, Brownian case, superharmonic.** -/
theorem source_brownian_superharmonic_supermartingale {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {B : ℝ≥0 → Ω → Fin d → ℝ}
    (hB : ProSto.Brownian.IsSourceFilteredBrownianFromStart d P F B)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 2 f) (hsup : ∀ x, (Δ f) x ≤ 0)
    (hint : ∀ t, Integrable (fun ω => f (WithLp.toLp 2 (B t ω))) P) :
    Supermartingale (fun t ω => f (WithLp.toLp 2 (B t ω))) F P := by
  have h := source_brownian_subharmonic_submartingale hB (fun x => -f x) hf.neg
    (fun x => by
      have : (Δ (fun x => -f x)) x = -(Δ f) x := by
        rw [show (fun x => -f x) = -f from rfl, laplacian_neg]; rfl
      rw [this]; linarith [hsup x])
    (fun t => (hint t).neg)
  have := h.neg
  convert this using 1
  funext t ω; simp


/-- The discrete Laplacian of the simple random walk on `ℤ^d`:
`(Δf)(x) = (2d)⁻¹ ∑_{y ∼ x} f(y) - f(x)`, the neighbours being `x ± eᵢ`. -/
def sourceLatticeDiscreteLaplacian (d : ℕ) (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) : ℝ :=
  (2 * (d : ℝ))⁻¹ * ∑ s : Fin d × Bool, f (x + ProSto.Markov.signedCoordinateStep s) - f x

theorem doobLattice_uniform_integral (d : ℕ) (hd : 0 < d) (g : (Fin d → ℤ) → ℝ) :
    ∫ v, g v ∂(ProSto.Markov.latticeStepUniformLaw d hd).toMeasure =
      (2 * (d : ℝ))⁻¹ * ∑ s : Fin d × Bool, g (ProSto.Markov.signedCoordinateStep s) := by
  classical
  let U := ProSto.Markov.latticeStepUniformLaw d hd
  have hs : U.support = (ProSto.Markov.latticeStepDirections d : Set (Fin d → ℤ)) := by
    simp [U, ProSto.Markov.latticeStepUniformLaw]
  have hr := U.restrict_toMeasure_support
  rw [hs] at hr
  have hI : Integrable g U.toMeasure := hr ▸ (IntegrableOn.finset :
    IntegrableOn g (ProSto.Markov.latticeStepDirections d) U.toMeasure)
  change (∫ v, g v ∂U.toMeasure) = _
  rw [← hr, setIntegral_finset _ hI.integrableOn]
  have hi : Set.InjOn (@ProSto.Markov.signedCoordinateStep d) (Finset.univ : Finset (Fin d × Bool)) := by
    apply Finset.card_image_iff.mp
    change (ProSto.Markov.latticeStepDirections d).card = _
    simp [ProSto.Markov.latticeStepDirections_card, Nat.mul_comm]
  rw [ProSto.Markov.latticeStepDirections, Finset.sum_image hi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have mem : ProSto.Markov.signedCoordinateStep s ∈ ProSto.Markov.latticeStepDirections d :=
    Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩
  rw [measureReal_def, ProSto.Markov.latticeStepUniformLaw_atom, ite_eq_left mem, smul_eq_mul]
  simp [ENNReal.toReal_inv]

theorem doobLattice_transition_average {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (hd : 0 < d)
    (S : ProSto.Markov.SourceMarkovProcess Ω (Fin d → ℤ))
    (hK : S.transition = fun x y => ProSto.Markov.latticeWalkStepKernel d hd x {y})
    (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    ProSto.Markov.sourceMarkovTransitionAverage S f x =
      (2 * (d : ℝ))⁻¹ * ∑ s : Fin d × Bool, f (x + ProSto.Markov.signedCoordinateStep s) := by
  unfold ProSto.Markov.sourceMarkovTransitionAverage ProSto.Markov.transitionRowMeasure
  rw [hK]
  simp only
  rw [Measure.sum_smul_dirac (ProSto.Markov.latticeWalkStepKernel d hd x)]
  change ∫ y, f y ∂((ProSto.Markov.latticeStepUniformLaw d hd).toMeasure.map (fun v => x + v)) = _
  rw [integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable]
  exact doobLattice_uniform_integral d hd (fun v => f (x + v))


/-- **Doob, random-walk case.** For the simple random walk on `ℤ^d` (arbitrary initial position
independent of the iid uniform steps `±eᵢ`), if `f` is subharmonic for the discrete Laplacian and
every `f(X_n)` is integrable, then `f(X)` is a submartingale for the natural filtration of `X`;
likewise superharmonic gives a supermartingale. -/
theorem source_lattice_walk_harmonic_transforms {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} (hd : 0 < d) (X D : ℕ → Ω → Fin d → ℤ)
    (hX : ∀ n, Measurable (X n)) (hm : ∀ n, Measurable (D n))
    (h0 : IndepFun (X 0) (fun ω k => D k ω) P) (hi : iIndepFun D P)
    (hU : ∀ n, HasLaw (D n) (ProSto.Markov.latticeStepUniformLaw d hd).toMeasure P)
    (step : ∀ n, ∀ᵐ ω ∂P, X (n + 1) ω = X n ω + D n ω)
    (f : (Fin d → ℤ) → ℝ) (hint : ∀ n, Integrable (fun ω => f (X n ω)) P) :
    ((∀ x, 0 ≤ sourceLatticeDiscreteLaplacian d f x) →
      Submartingale (fun n ω => f (X n ω))
        (ProSto.Markov.generalPathNaturalFiltration (fun ω n => X n ω) hX) P) ∧
    ((∀ x, sourceLatticeDiscreteLaplacian d f x ≤ 0) →
      Supermartingale (fun n ω => f (X n ω))
        (ProSto.Markov.generalPathNaturalFiltration (fun ω n => X n ω) hX) P) := by
  obtain ⟨S, hP, hXS, -, hK⟩ := ProSto.Markov.latticeWalk_is_source_chain P hd X D hX hm h0 hi hU step
  have hfil : ProSto.Markov.sourceMarkovProcessFiltration S =
      ProSto.Markov.generalPathNaturalFiltration (fun ω n => X n ω) hX := by
    unfold ProSto.Markov.sourceMarkovProcessFiltration
    congr
  have hint' : ∀ n, Integrable f (ProSto.Markov.sourceMarkovMarginalLaw S n) := by
    rw [ProSto.Markov.generator_marginal_integrability_iff, hXS, hP]
    exact hint
  obtain ⟨-, -, hLsub, hsub, hLsup, hsup⟩ := ProSto.Markov.generator_sign_martingale_types S f hint'
  have hL : ∀ x, ProSto.Markov.sourceMarkovTransitionAverage S f x - f x =
      sourceLatticeDiscreteLaplacian d f x := fun x => by
    rw [doobLattice_transition_average d hd S hK, sourceLatticeDiscreteLaplacian]
  have hF : (fun n ω => f (S.trajectory ω n)) = fun n ω => f (X n ω) := by rw [hXS]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := hsub (fun x => by simp only; rw [hL]; exact h x)
    rwa [hF, hfil, hP] at this
  · have := hsup (fun x => by simp only; rw [hL]; exact h x)
    rwa [hF, hfil, hP] at this


/-- Zero-start corollary for the course's filtered Brownian motion `IsSourceFilteredBrownian`. -/
theorem source_brownian_zero_start_harmonic_transforms {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {B : ℝ≥0 → Ω → Fin d → ℝ} (hB : ProSto.Brownian.IsSourceFilteredBrownian d P F B)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ 2 f)
    (hint : ∀ t, Integrable (fun ω => f (WithLp.toLp 2 (B t ω))) P) :
    ((∀ x, 0 ≤ (Δ f) x) → Submartingale (fun t ω => f (WithLp.toLp 2 (B t ω))) F P) ∧
    ((∀ x, (Δ f) x ≤ 0) → Supermartingale (fun t ω => f (WithLp.toLp 2 (B t ω))) F P) := by
  have hB' : ProSto.Brownian.IsSourceFilteredBrownianFromStart d P F B :=
    ⟨hB.adapted, hB.continuous_ae, hB.increment_law, hB.increment_indep⟩
  exact ⟨fun h => source_brownian_subharmonic_submartingale hB' f hf h hint,
    fun h => source_brownian_superharmonic_supermartingale hB' f hf h hint⟩

/-- Lines 130–144 bundled: (i) Brownian sub/superharmonic transforms, (ii) the simple random
walk with the discrete Laplacian, (iii) superharmonic functions lie above harmonic functions
with the same boundary values on a bounded domain, (iv) `∫(-Δf)f = ∫|∇f|² ≥ 0`. -/
theorem source_doob_harmonic_item :
    (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → Fin d → ℝ},
      ProSto.Brownian.IsSourceFilteredBrownianFromStart d P F B →
      ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 2 f →
      (∀ t, Integrable (fun ω => f (WithLp.toLp 2 (B t ω))) P) →
      ((∀ x, 0 ≤ (Δ f) x) → Submartingale (fun t ω => f (WithLp.toLp 2 (B t ω))) F P) ∧
      ((∀ x, (Δ f) x ≤ 0) → Supermartingale (fun t ω => f (WithLp.toLp 2 (B t ω))) F P)) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ}
      (hd : 0 < d) (X D : ℕ → Ω → Fin d → ℤ) (hX : ∀ n, Measurable (X n)),
      (∀ n, Measurable (D n)) → IndepFun (X 0) (fun ω k => D k ω) P → iIndepFun D P →
      (∀ n, HasLaw (D n) (ProSto.Markov.latticeStepUniformLaw d hd).toMeasure P) →
      (∀ n, ∀ᵐ ω ∂P, X (n + 1) ω = X n ω + D n ω) →
      ∀ f : (Fin d → ℤ) → ℝ, (∀ n, Integrable (fun ω => f (X n ω)) P) →
      ((∀ x, 0 ≤ sourceLatticeDiscreteLaplacian d f x) →
        Submartingale (fun n ω => f (X n ω))
          (ProSto.Markov.generalPathNaturalFiltration (fun ω n => X n ω) hX) P) ∧
      ((∀ x, sourceLatticeDiscreteLaplacian d f x ≤ 0) →
        Supermartingale (fun n ω => f (X n ω))
          (ProSto.Markov.generalPathNaturalFiltration (fun ω n => X n ω) hX) P)) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [Nontrivial E] (D : Set E), IsOpen D → Bornology.IsBounded D → ∀ (f u : E → ℝ),
      ContDiffOn ℝ 2 f D → ContDiffOn ℝ 2 u D → ContinuousOn f (closure D) →
      ContinuousOn u (closure D) → (∀ x ∈ D, 0 ≤ -(Δ f) x) → (∀ x ∈ D, (Δ u) x = 0) →
      (∀ x ∈ frontier D, f x = u x) → ∀ x ∈ closure D, u x ≤ f x) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → ℝ),
      ContDiff ℝ 2 f → HasCompactSupport f →
      Integrable (fun x => -(Δ f) x * f x) μ ∧ Integrable (fun x => ‖fderiv ℝ f x‖ ^ 2) μ ∧
      ∫ x, -(Δ f) x * f x ∂μ = ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ ∧ 0 ≤ ∫ x, -(Δ f) x * f x ∂μ) := by
  refine ⟨fun hB f hf hint => ⟨fun h => source_brownian_subharmonic_submartingale hB f hf h hint,
      fun h => source_brownian_superharmonic_supermartingale hB f hf h hint⟩,
    fun P _ d hd X D hX hm h0 hi hU step f hint =>
      source_lattice_walk_harmonic_transforms P hd X D hX hm h0 hi hU step f hint,
    fun D hDo hDb f u hf hu hfc huc hs hh hb =>
      source_superharmonic_above_harmonic D hDo hDb f u hf hu hfc huc hs hh hb,
    fun μ _ f hf hc => source_integration_by_parts_positive_laplacian μ f hf hc⟩

end ProSto.Martingales
