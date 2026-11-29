import ProSto.Brownian.WienerIntegralPropertiesFullSourceTheorem

/-! Geometric extraction and the exact difference estimate on the compact interval. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace ProSto.Brownian

theorem source_wiener_geometric_extraction (f : SourceWienerHilbert)
    (a : ℕ → SourceWienerStepCoefficients)
    (ha : Tendsto (fun n => sourceWienerStepIntegrand (a n)) atTop (𝓝 f)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ n, ‖sourceWienerStepIntegrand (a (k n)) - f‖ ≤ (1/2 : ℝ)^n := by
  have h (n : ℕ) := (Metric.tendsto_atTop.mp ha) ((1/2 : ℝ)^n) (by positivity)
  choose N hN using h
  let k : ℕ → ℕ := Nat.rec (N 0) (fun n prev => max (prev+1) (N (n+1)))
  refine ⟨k, strictMono_nat_of_lt_succ (fun n => Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)), ?_⟩
  intro n
  have hn : N n ≤ k n := by cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  simpa only [dist_eq_norm] using (hN n (k n) hn).le

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hm : ∀ t, Measurable (B t))

theorem source_wiener_continuous_step_paths (a : SourceWienerStepCoefficients) :
    let Z := sourceWienerStepPath P B hB hm a
    (∀ ω, Continuous (Z ω)) ∧ (∀ t, (fun ω => Z ω t) =ᵐ[P] sourceWienerVariable P B hB
      (sourceWienerPast t (sourceWienerStepIntegrand a))) ∧
    ∀ᵐ ω ∂P, ∀ t, Z ω t = ∑ u ∈ a.support, a u * B (min t u) ω := by
  refine ⟨fun ω => (sourceWienerStepPath P B hB hm a ω).continuous, sourceWienerStepPath_ae _ _ _ _ _, ?_⟩
  filter_upwards [sourceWienerBrownianPath_ae P B hB hm] with ω hω
  intro t
  simp only [sourceWienerStepPath,Finsupp.linearCombination_apply,Finsupp.sum,ContinuousMap.sum_apply,
    ContinuousMap.smul_apply,ContinuousMap.comp_apply,ContinuousMap.coe_mk,smul_eq_mul,hω]

theorem source_wiener_compact_step_sub (T : ℝ≥0) (a b : SourceWienerStepCoefficients) (ω : Ω) :
    sourceWienerCompactStep P B hB hm T (a-b) ω =
      sourceWienerCompactStep P B hB hm T a ω - sourceWienerCompactStep P B hB hm T b ω := by
  ext t
  simp [sourceWienerCompactStep, sourceWienerStepPath, map_sub]

theorem source_wiener_step_difference_doob (T : ℝ≥0) (a b : SourceWienerStepCoefficients) :
    let Z := sourceWienerCompactStep P B hB hm T
    let f := sourceWienerStepIntegrand a - sourceWienerStepIntegrand b
    let t : Icc (0 : ℝ≥0) T := ⟨T, bot_le, le_rfl⟩
    (∫ ω, ‖Z a ω - Z b ω‖^2 ∂P) ≤ 4 * ∫ ω, (Z a ω t - Z b ω t)^2 ∂P ∧
    4 * (∫ ω, (Z a ω t - Z b ω t)^2 ∂P) = 4 * ‖sourceWienerPast T f‖^2 ∧
    4 * ‖sourceWienerPast T f‖^2 ≤ 4 * ‖f‖^2 := by
  let := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  let g := sourceWienerStepIntegrand (a-b)
  let M := sourceWienerMartingale P B hB hm g
  let Z := sourceWienerCompactStep P B hB hm T (a-b)
  have he (r : Icc (0 : ℝ≥0) T) : (fun ω => Z ω r) =ᵐ[P] M r :=
    (sourceWienerStepPath_ae P B hB hm (a-b) r).trans (sourceWienerMartingale_ae P B hB hm g r).symm
  have hD := sourceWiener_continuous_doob P (sourceWienerIntegralFiltration B hm) M
    (sourceWienerMartingale_isMartingale P B hB hm g) T Z he
    (fun r => (Lp.memLp (sourceWienerIntegral P B hB g)).condExp (by norm_num))
  have hL := ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm (sourceWienerCompactStep_measurable P B hB hm T (a-b)).aestronglyMeasurable).mp
      (sourceWienerCompactStep_memLp P B hB hm T (a-b))) (ae_of_all _ (fun _ => sq_nonneg _))
  change ENNReal.ofReal (∫ ω, ‖Z ω‖^2 ∂P) = _ at hL
  rw [← hL] at hD
  have hreal := (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ 4 * ∫ ω, (M T ω)^2 ∂P from
    mul_nonneg (by norm_num) (integral_nonneg (fun _ => sq_nonneg _)))).mp hD
  let t : Icc (0:ℝ≥0) T := ⟨T,bot_le,le_rfl⟩
  have ht : (∫ ω, (Z ω t)^2 ∂P) = ∫ ω, (M T ω)^2 ∂P :=
    integral_congr_ae ((he t).fun_comp (fun x => x^2))
  have hterm := sourceWienerMartingale_second_moment P B hB hm g T
  have hb := sourceWienerRestrict_norm_le (Ioc (0 : ℝ) T) measurableSet_Ioc g
  change ‖sourceWienerPast T g‖ ≤ ‖g‖ at hb
  have hlast := mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hb) (by norm_num : (0:ℝ) ≤ 4)
  have hfull : (∫ ω, ‖Z ω‖^2 ∂P) ≤ 4 * ∫ ω, (Z ω t)^2 ∂P ∧
      4 * (∫ ω, (Z ω t)^2 ∂P) = 4 * ‖sourceWienerPast T g‖^2 ∧
      4 * ‖sourceWienerPast T g‖^2 ≤ 4 * ‖g‖^2 :=
    ⟨by rw [ht]; exact hreal, by rw [ht,hterm], hlast⟩
  simpa only [Z,t,g,map_sub,source_wiener_compact_step_sub, ContinuousMap.sub_apply] using hfull

end ProSto.Brownian
