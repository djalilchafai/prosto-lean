import ProSto.Gaussian.SourceGaussianARConditionalMean
import ProSto.Gaussian.SourceGaussianARLimitComponents
import Mathlib.Probability.Independence.CharacteristicFunction

/-! Exact finite-time laws for the source Gaussian autoregression. -/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace ProSto.Gaussian

theorem sourceGaussianARAffineLaw_charFunDual {d : ℕ}
    (m : SourceGaussianARState d) (v : ℝ) (hv : 0 ≤ v)
    (L : StrongDual ℝ (SourceGaussianARState d)) :
    charFunDual (sourceGaussianARAffineLaw m v) L =
      Complex.exp (L m * Complex.I - v * ‖L‖ ^ 2 / 2) := by
  let E := SourceGaussianARState d
  let c := Real.sqrt v
  have hmap : sourceGaussianARAffineLaw m v =
      ((stdGaussian E).map (fun z : E => c • z)).map (fun z : E => m + z) := by
    rw [sourceGaussianARAffineLaw]
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [hmap, charFunDual_map_const_add]
  have hsmul : (fun z : E => c • z) = (c • ContinuousLinearMap.id ℝ E) := by
    funext z
    simp
  rw [hsmul]
  have hcomp : L.comp (c • ContinuousLinearMap.id ℝ E) = c • L := by
    ext z
    simp [smul_eq_mul, mul_comm]
  change charFunDual ((stdGaussian E).map (c • ContinuousLinearMap.id ℝ E)) L *
      Complex.exp (L m * Complex.I) = _
  rw [charFunDual_map (c • ContinuousLinearMap.id ℝ E) L, hcomp,
    charFunDual_stdGaussian]
  have hc : |c| = c := abs_of_nonneg (Real.sqrt_nonneg v)
  rw [norm_smul, Real.norm_eq_abs, hc]
  rw [← Complex.exp_add]
  congr 1
  have hreal : (c * ‖L‖) ^ 2 = v * ‖L‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hv]
  rw [← Complex.ofReal_pow, hreal]
  push_cast
  ring

/-- The stationary-recursion version of the accumulated variance. -/
def sourceGaussianARVarianceRec (θ : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => θ ^ 2 * sourceGaussianARVarianceRec θ n + 1

private theorem sourceGaussianARVarianceSum_geometric_identity (q : ℝ) (n : ℕ) :
    q * (∑ k ∈ Finset.range n, q ^ k) + 1 =
      (∑ k ∈ Finset.range n, q ^ k) + q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      rw [pow_succ]
      calc
        q * ((∑ k ∈ Finset.range n, q ^ k) + q ^ n) + 1 =
            (∑ k ∈ Finset.range n, q ^ k) + q ^ n + q ^ (n + 1) := by
              calc
                _ = (q * (∑ k ∈ Finset.range n, q ^ k) + 1) + q * q ^ n := by ring
                _ = (∑ k ∈ Finset.range n, q ^ k + q ^ n) + q * q ^ n := by rw [ih]
                _ = _ := by ring
        _ = (∑ k ∈ Finset.range n, q ^ k + q ^ n) + q ^ (n + 1) := by ring

theorem sourceGaussianARVarianceRec_eq_sum (θ : ℝ) (n : ℕ) :
    sourceGaussianARVarianceRec θ n = sourceGaussianARVarianceSum θ n := by
  induction n with
  | zero => simp [sourceGaussianARVarianceRec, sourceGaussianARVarianceSum]
  | succ n ih =>
      rw [sourceGaussianARVarianceRec, ih]
      change θ ^ 2 * sourceGaussianARVarianceSum θ n + 1 =
        sourceGaussianARVarianceSum θ (n + 1)
      unfold sourceGaussianARVarianceSum
      rw [Finset.sum_range_succ]
      convert sourceGaussianARVarianceSum_geometric_identity (θ ^ 2) n using 1 <;>
        simp [pow_mul]

theorem sourceGaussianARVarianceSum_nonneg (θ : ℝ) (n : ℕ) :
    0 ≤ sourceGaussianARVarianceSum θ n := by
  unfold sourceGaussianARVarianceSum
  apply Finset.sum_nonneg
  intro k hk
  rw [show 2 * k = k * 2 by omega, pow_mul]
  exact sq_nonneg _

private theorem sourceGaussianARProcess_law_induction (d : ℕ) (θ : ℝ)
    (y₀ : SourceGaussianARState d) :
    ∀ n, (sourceGaussianARLaw d).map (sourceGaussianARProcess d θ y₀ n) =
      sourceGaussianARAffineLaw ((θ ^ n) • y₀)
        (sourceGaussianARVarianceRec θ n) := by
  let P := sourceGaussianARLaw d
  haveI : IsProbabilityMeasure P := sourceGaussianARLaw_isProbability d
  intro n
  induction n with
  | zero =>
      have hconst : (sourceGaussianARLaw d).map (sourceGaussianARProcess d θ y₀ 0) =
          Measure.dirac y₀ := by
        rw [show sourceGaussianARProcess d θ y₀ 0 = fun _ => y₀ by
          funext ω
          rfl]
        rw [Measure.map_const]
        simp
      rw [hconst]
      simp [sourceGaussianARAffineLaw, sourceGaussianARVarianceRec, Real.sqrt_zero]
  | succ n ih =>
      let Y := sourceGaussianARProcess d θ y₀ n
      let ε := sourceGaussianARInnovation d n
      have hYmeas : Measurable Y := sourceGaussianARProcess_measurable d θ y₀ n
      have hεmeas : Measurable ε := sourceGaussianARInnovation_measurable d n
      have hIndepSigma := sourceGaussianAR_currentInnovation_independent_history d θ y₀ n
      have hYhist : Measurable[sourceGaussianARFiltration d θ y₀ n] Y := by
        apply measurable_iff_comap_le.mpr
        unfold sourceGaussianARFiltration
        exact le_iSup_of_le n <| le_iSup_of_le (Set.mem_Iic.mpr le_rfl) le_rfl
      have hIndep : Y ⟂ᵢ[P] ε := by
        apply (IndepFun_iff_Indep Y ε P).mpr
        exact indep_of_indep_of_le hIndepSigma.symm hYhist.comap_le le_rfl
      have hScaledIndep : (fun ω => θ • Y ω) ⟂ᵢ[P] ε := by
        exact (hIndep.comp (φ := fun x => θ • x) (ψ := id) (by fun_prop) measurable_id).congr
          (Filter.Eventually.of_forall fun _ => rfl)
          (Filter.Eventually.of_forall fun _ => rfl)
      have hsumChar (L : StrongDual ℝ (SourceGaussianARState d)) :
          charFunDual (P.map (fun ω => θ • Y ω + ε ω)) L =
            charFunDual (P.map (fun ω => θ • Y ω)) L *
              charFunDual (P.map ε) L :=
        congrFun (IndepFun.charFunDual_map_fun_add_eq_mul
          (hYmeas.const_smul θ).aemeasurable hεmeas.aemeasurable hScaledIndep) L
      have hscaleMap : P.map (fun ω => θ • Y ω) =
          (P.map Y).map (θ • ContinuousLinearMap.id ℝ (SourceGaussianARState d)) := by
        have hf : (fun ω => θ • Y ω) =
            (θ • ContinuousLinearMap.id ℝ (SourceGaussianARState d)) ∘ Y := by
          funext ω
          simp
        rw [hf, Measure.map_map (by fun_prop) hYmeas]
      have hcomp (L : StrongDual ℝ (SourceGaussianARState d)) :
          L.comp (θ • ContinuousLinearMap.id ℝ (SourceGaussianARState d)) = θ • L := by
        ext x
        simp [smul_eq_mul]
      have hvn : 0 ≤ sourceGaussianARVarianceRec θ n := by
        rw [sourceGaussianARVarianceRec_eq_sum]
        exact sourceGaussianARVarianceSum_nonneg θ n
      have hnextlaw :
          P.map (sourceGaussianARProcess d θ y₀ (n + 1)) =
            sourceGaussianARAffineLaw
              (θ • ((θ ^ n) • y₀))
              (θ ^ 2 * sourceGaussianARVarianceRec θ n + 1) := by
        apply Measure.ext_of_charFunDual
        ext L
        rw [show sourceGaussianARProcess d θ y₀ (n + 1) =
          fun ω => θ • Y ω + ε ω by
            funext ω
            rfl]
        rw [hsumChar L, hscaleMap, charFunDual_map, ih, hcomp,
          sourceGaussianARAffineLaw_charFunDual _ _ hvn (θ • L),
          (sourceGaussianARInnovation_law d n).map_eq, charFunDual_stdGaussian]
        simp only [smul_eq_mul, norm_smul, Real.norm_eq_abs]
        push_cast
        have habs : (↑|θ| : ℂ) ^ 2 = (θ : ℂ) ^ 2 := by
          exact_mod_cast sq_abs θ
        rw [mul_pow, habs]
        rw [← Complex.exp_add]
        rw [sourceGaussianARAffineLaw_charFunDual
          (θ • ((θ ^ n) • y₀))
          (θ ^ 2 * sourceGaussianARVarianceRec θ n + 1)
          (by positivity) L]
        congr 1
        have hlin : ((θ • L) (θ ^ n • y₀)) = θ * θ ^ n * L y₀ := by
          simp [map_smul, smul_eq_mul, mul_assoc]
          ring
        have harg : θ • (θ ^ n • y₀) = (θ * θ ^ n) • y₀ := by
          simp [smul_smul]
        have hlin2 : L ((θ * θ ^ n) • y₀) = θ * θ ^ n * L y₀ := by
          simp [map_smul, smul_eq_mul]
        have hlinC : ((θ • L) (θ ^ n • y₀) : ℂ) = (θ * θ ^ n * L y₀ : ℂ) := by
          exact_mod_cast hlin
        have hlin2C : (L (θ • (θ ^ n • y₀)) : ℂ) = (θ * θ ^ n * L y₀ : ℂ) := by
          rw [harg]
          exact_mod_cast hlin2
        push_cast
        linear_combination hlinC * Complex.I - hlin2C * Complex.I
      calc
        P.map (sourceGaussianARProcess d θ y₀ (n + 1)) =
            sourceGaussianARAffineLaw
              (θ • ((θ ^ n) • y₀))
              (θ ^ 2 * sourceGaussianARVarianceRec θ n + 1) := hnextlaw
        _ = sourceGaussianARAffineLaw
              ((θ ^ (n + 1)) • y₀)
              (sourceGaussianARVarianceRec θ (n + 1)) := by
          congr 1
          · simp [pow_succ, smul_smul, mul_comm]

theorem sourceGaussianAR_process_marginal_law
    (d : ℕ) (θ : ℝ) (y₀ : SourceGaussianARState d) (n : ℕ) :
    (sourceGaussianARLaw d).map (sourceGaussianARProcess d θ y₀ n) =
      sourceGaussianARAffineLaw
        ((θ ^ n) • y₀) (sourceGaussianARVarianceSum θ n) := by
  rw [sourceGaussianARProcess_law_induction d θ y₀ n,
    sourceGaussianARVarianceRec_eq_sum]

end ProSto.Gaussian
