import ProSto.Gaussian.SourceGaussianARExamWeightedComparison
import ProSto.Martingales.ContinuousLocalUniformSquareIntegrability
import ProSto.Martingales.L2MartingaleAlmostSureLimit
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Probability.BorelCantelli
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Almost sure and L² convergence of the weighted AR innovation sums in
the original 2025–2026 midterm probability space. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ProSto.Gaussian

private theorem gaussian_excursion_positive : gaussianReal 0 1 (Ioi (1:ℝ)) ≠ 0 := by
  intro h
  exact (isOpen_Ioi.measure_pos (volume : Measure ℝ) nonempty_Ioi).ne'
    (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : NNReal) ≠ 0) h)

private theorem weighted_step {Ω : Type*} (θ : ℝ) (ε : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    gaussianARExamWeighted θ ε (n+1) ω - gaussianARExamWeighted θ ε n ω =
      θ^(n+1) * ε (n+1) ω := by simp [gaussianARExamWeighted, Finset.sum_range_succ]

private theorem large_step {Ω : Type*} (θ : ℝ) (ε : ℕ → Ω → ℝ) (hθ : 1 ≤ |θ|)
    (n : ℕ) (ω : Ω) (h : 1 < ε (n+1) ω) :
    1 < |gaussianARExamWeighted θ ε (n+1) ω - gaussianARExamWeighted θ ε n ω| := by
  rw [weighted_step, abs_mul, abs_pow, abs_of_pos (show 0 < ε (n+1) ω by linarith)]
  exact h.trans_le (le_mul_of_one_le_left (by linarith) (one_le_pow₀ hθ))

/-- When |θ| ≥ 1, almost every complete path has no finite limit and there
is no limit in probability. Both signs at the unit boundary are included. -/
theorem gaussian_ar_weighted_diverges {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (θ : ℝ) (ε : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (ε n))
    (hi : iIndepFun ε P) (hl : ∀ n, HasLaw (ε n) (gaussianReal 0 1) P) (hθ : 1 ≤ |θ|) :
    (∀ᵐ ω ∂P, ¬ ∃ x : ℝ, Tendsto (fun n => gaussianARExamWeighted θ ε n ω) atTop (𝓝 x)) ∧
    ¬ ∃ Z : Ω → ℝ, TendstoInMeasure P (gaussianARExamWeighted θ ε) atTop Z := by
  let Y := gaussianARExamWeighted θ ε
  let E := fun n : ℕ => ε (n+1) ⁻¹' Ioi (1:ℝ)
  let q := gaussianReal 0 1 (Ioi (1:ℝ))
  have hprob (n : ℕ) : P (E n) = q :=
    (hl (n+1)).measure_eq (p := fun x => x ∈ Ioi (1:ℝ))
      (by rw [ofPred_mem_eq]; exact measurableSet_Ioi)
  have hem (n : ℕ) : MeasurableSet (E n) := measurableSet_Ioi.preimage (hm _)
  have hin : iIndepFun (fun n => ε (n+1)) P := hi.precomp Nat.succ_injective
  have hei : iIndepSet E P := by
    apply (iIndepSet_iff_meas_biInter hem).mpr
    intro s
    exact hin.meas_biInter (fun j _ => MeasurableSpace.measurableSet_comap.mpr
      ⟨Ioi (1:ℝ), measurableSet_Ioi,rfl⟩)
  have hsum : (∑' n, P (E n)) = ∞ := by
    simp only [hprob, q, ENNReal.tsum_const_eq_top_of_ne_zero gaussian_excursion_positive]
  have hlim := measure_limsup_eq_one hem hei hsum
  have hevent := (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hem)).mpr hlim
  constructor
  · filter_upwards [hevent] with ω hw
    rintro ⟨x,hx⟩
    have hdiff : Tendsto (fun n => |Y (n+1) ω - Y n ω|) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Y, sub_self, abs_zero] using ((hx.comp (tendsto_add_atTop_nat 1)).sub hx).abs
    have hev := hdiff.eventually_lt_const (zero_lt_one : (0:ℝ)<1)
    have hfreq := mem_limsup_iff_frequently_mem.mp hw
    obtain ⟨n, hn, hh⟩ := (hfreq.and_eventually hev).exists
    exact (large_step θ ε hθ n ω hn).not_gt hh
  · rintro ⟨Z,hZ⟩
    let A := fun n => {ω | (1/2:ℝ) ≤ ‖Y n ω - Z ω‖}
    have hA : Tendsto (fun n => P (A n)) atTop (𝓝 0) :=
      (tendstoInMeasure_iff_norm.mp hZ) _ (by norm_num)
    have hn (n : ℕ) : q ≤ P (A (n+1)) + P (A n) := by
      rw [← hprob n]
      refine (measure_mono ?_).trans (measure_union_le _ _)
      intro ω hw
      change (1/2:ℝ) ≤ |Y (n+1) ω - Z ω| ∨ (1/2:ℝ) ≤ |Y n ω - Z ω|
      by_contra! hh
      have htri := abs_sub_le (Y (n+1) ω) (Z ω) (Y n ω)
      rw [abs_sub_comm (Z ω) (Y n ω)] at htri
      have hl' := large_step θ ε hθ n ω hw
      change 1 < |Y (n+1) ω - Y n ω| at hl'
      linarith
    have hzero : q ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds
      (by simpa using (hA.comp (tendsto_add_atTop_nat 1)).add hA) hn
    exact gaussian_excursion_positive (nonpos_iff_eq_zero.mp hzero)

/-- In the subcritical case the ordinary original-space series is square
integrable and the given partial sums converge to it both a.s. and in L². -/
theorem gaussian_ar_weighted_summable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (θ : ℝ) (ε : ℕ → Ω → ℝ)
    (hl : ∀ n, HasLaw (ε n) (gaussianReal 0 1) P) (hθ : |θ| < 1) :
    let Z := fun ω => ∑' k : ℕ, θ^k * ε k ω
    MemLp Z 2 P ∧ (∀ᵐ ω ∂P, HasSum (fun k : ℕ => θ^k * ε k ω) (Z ω)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n => gaussianARExamWeighted θ ε n ω) atTop (𝓝 (Z ω))) ∧
    Tendsto (fun n => eLpNorm (gaussianARExamWeighted θ ε n - Z) 2 P) atTop (𝓝 0) ∧
    TendstoInMeasure P (gaussianARExamWeighted θ ε) atTop Z := by
  intro Z
  have he (n : ℕ) : MemLp (ε n) 2 P := (hl n).memLp (memLp_id_gaussianReal 2)
  let U (n : ℕ) : Lp ℝ 2 P := (he n).toLp (ε n)
  let f (n : ℕ) : Lp ℝ 2 P := θ^n • U n
  have hnorm (n : ℕ) : ‖U n‖ = ‖U 0‖ := by
    simp only [U,Lp.norm_toLp]
    rw [((hl n).identDistrib (hl 0)).eLpNorm_eq]
  have hsum : Summable (fun n => ‖f n‖) := by
    have g := (summable_geometric_of_lt_one (abs_nonneg θ) hθ).mul_right ‖U 0‖
    simpa only [f, norm_smul, Real.norm_eq_abs, abs_pow, hnorm] using g
  have hc : (∑' n, ‖f n‖ₑ) ≠ ∞ := by
    change (∑' n, (‖f n‖₊ : ℝ≥0∞)) ≠ ∞
    rw [ENNReal.tsum_coe_ne_top_iff_summable_coe]
    exact hsum
  have hf (n : ℕ) : (fun ω => f n ω) =ᵐ[P] fun ω => θ^n * ε n ω := by
    filter_upwards [Lp.coeFn_smul (θ^n) (U n), (he n).coeFn_toLp] with ω hs hε
    calc
      f n ω = θ^n • U n ω := hs
      _ = θ^n * ε n ω := congrArg ((θ^n) * ·) hε
  have hpoint : ∀ᵐ ω ∂P, HasSum (fun n => θ^n * ε n ω) ((∑' n, f n) ω) := by
    filter_upwards [Lp.hasSum_coeFn_tsum hc, ae_all_iff.mpr hf] with ω hw heq
    exact hw.congr_fun fun n => (heq n).symm
  have hz : (fun ω => (∑' n, f n) ω) =ᵐ[P] Z := hpoint.mono fun ω h => h.tsum_eq.symm
  have hLp : MemLp Z 2 P := (Lp.memLp (∑' n, f n)).ae_eq hz
  have hpart (n : ℕ) : (fun ω => (∑ k ∈ Finset.range n, f k) ω) =ᵐ[P]
      fun ω => ∑ k ∈ Finset.range n, θ^k * ε k ω := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      exact (Lp.coeFn_add _ _).trans (ih.add (hf n))
  have hconvLp := (hsum.of_norm.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hconvLp
  have hL : Tendsto (fun n => eLpNorm (gaussianARExamWeighted θ ε n - Z) 2 P) atTop (𝓝 0) := by
    convert ht using 1
    funext n
    exact eLpNorm_congr_ae ((hpart (n+1)).sub hz).symm
  refine ⟨hLp, ?_, ?_, hL, tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ℝ≥0∞) ≠ 0) hL⟩
  · filter_upwards [hpoint] with ω hw
    change HasSum _ (∑' n : ℕ, θ^n * ε n ω)
    rw [hw.tsum_eq]
    exact hw
  · filter_upwards [hpoint] with ω hw
    simpa [Z, gaussianARExamWeighted, hw.tsum_eq, Function.comp_def] using
      hw.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

private theorem weighted_finite_energy {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (θ : ℝ) (ε : ℕ → Ω → ℝ) (hi : iIndepFun ε P)
    (hl : ∀ n, HasLaw (ε n) (gaussianReal 0 1) P) (s : Finset ℕ) :
    lpNorm (fun ω => ∑ j ∈ s, θ^j * ε j ω) 2 P ^ 2 = ∑ j ∈ s, |θ|^(2*j) := by
  let f (j : ℕ) := fun ω => θ^j * ε j ω
  let S := fun ω => ∑ j ∈ s, f j ω
  have ht (j : ℕ) : MemLp (f j) 2 P :=
    ((hl j).memLp (memLp_id_gaussianReal 2)).const_mul (θ^j)
  have hS : MemLp S 2 P := memLp_finsetSum _ (fun j _ => ht j)
  have hmean : ∫ ω, S ω ∂P = 0 := by
    dsimp only [S]
    rw [integral_finsetSum _ (fun j _ => (ht j).integrable (by norm_num))]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [show f j = (fun ω => θ^j * ε j ω) from rfl, integral_const_mul,
      (hl j).integral_eq, integral_id_gaussianReal, mul_zero]
  have hvar := IndepFun.variance_sum (μ := P) (s := s) (X := f) (fun j _ => ht j)
    (fun _ _ _ _ hne => (hi.indepFun hne).comp (by fun_prop) (by fun_prop))
  rw [show (∑ i ∈ s, f i) = S by funext ω; simp [S, Finset.sum_apply]] at hvar
  rw [variance_eq_integral hS.aemeasurable, hmean] at hvar
  simp only [sub_zero] at hvar
  have h2 : (∫ ω, S ω ^ 2 ∂P) = ∑ j ∈ s, |θ|^(2*j) := hvar.trans (by
    apply Finset.sum_congr rfl
    intro j _
    rw [show f j = (fun ω => θ^j * ε j ω) from rfl, variance_const_mul,
      (hl j).variance_eq, variance_id_gaussianReal]
    simp only [NNReal.coe_one, mul_one, pow_mul, sq_abs]
    ring)
  change lpNorm S 2 P ^ 2 = _
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hS.aestronglyMeasurable]
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [← h2]
  simpa only [one_div, Nat.cast_ofNat] using Real.rpow_inv_natCast_pow
    (integral_nonneg (μ := P) fun ω => sq_nonneg (S ω)) (by decide : 2 ≠ 0)

/-- The second-moment orthogonality and the exact finite-tail L² energy,
including the empty tail at m=0. -/
theorem gaussian_ar_weighted_tail_energy {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (θ : ℝ) (ε : ℕ → Ω → ℝ) (hi : iIndepFun ε P)
    (hl : ∀ n, HasLaw (ε n) (gaussianReal 0 1) P) :
    (∀ i j : ℕ, (∫ ω, ε i ω * ε j ω ∂P) = if i = j then 1 else 0) ∧
    ∀ n m : ℕ, lpNorm (gaussianARExamWeighted θ ε (n+m) - gaussianARExamWeighted θ ε n)
      2 P ^ 2 = ∑ j ∈ Finset.Ico (n+1) (n+m+1), |θ|^(2*j) := by
  have hi2 (j : ℕ) := (hl j).memLp (memLp_id_gaussianReal 2)
  have hm (j : ℕ) : ∫ ω, ε j ω ∂P = 0 := (hl j).integral_eq.trans integral_id_gaussianReal
  constructor
  · intro i j
    by_cases h : i = j
    · subst j
      have hv := (hl i).variance_eq.trans variance_id_gaussianReal
      rw [variance_eq_integral (hl i).aemeasurable, hm i] at hv
      simpa [pow_two] using hv
    · change (∫ ω, (ε i * ε j) ω ∂P) = _
      rw [(hi.indepFun h).integral_mul_eq_mul_integral (hi2 i).aestronglyMeasurable
        (hi2 j).aestronglyMeasurable, hm i]
      simp [h]
  · intro n m
    convert weighted_finite_energy P θ ε hi hl (Finset.Ico (n+1) (n+m+1)) using 2
    congr 1
    funext ω
    simp [gaussianARExamWeighted, Finset.sum_Ico_eq_sub _ (by omega : n+1 ≤ n+m+1)]

/-- The same-space partial sums have an L² limit exactly for subcritical
coefficients. In that case the limit is the actual pointwise innovation series. -/
theorem gaussian_ar_weighted_L2_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (θ : ℝ) (ε : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (ε n))
    (hi : iIndepFun ε P) (hl : ∀ n, HasLaw (ε n) (gaussianReal 0 1) P) :
    (∃ Z : Ω → ℝ, MemLp Z 2 P ∧
      Tendsto (fun n => eLpNorm (gaussianARExamWeighted θ ε n - Z) 2 P) atTop (𝓝 0)) ↔
      |θ| < 1 := by
  constructor
  · rintro ⟨Z, _, hz⟩
    by_contra! hθ
    exact (gaussian_ar_weighted_diverges P θ ε hm hi hl hθ).2
      ⟨Z, tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ℝ≥0∞) ≠ 0) hz⟩
  · intro hθ
    have h := gaussian_ar_weighted_summable P θ ε hl hθ
    exact ⟨_, h.1, h.2.2.2.1⟩

/-- At zero all positive powers vanish and every partial sum is ε₀. -/
theorem gaussian_ar_weighted_zero {Ω : Type*} (ε : ℕ → Ω → ℝ) (n : ℕ) :
    gaussianARExamWeighted 0 ε n = ε 0 := by
  funext ω
  induction n with
  | zero => simp [gaussianARExamWeighted]
  | succ n ih =>
    have h := weighted_step 0 ε n ω
    simpa [ih] using sub_eq_zero.mp (h.trans (by simp))

/-- Each weighted sum is an L² variable in the innovation model. -/
theorem gaussian_ar_weighted_memLp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (θ : ℝ) (ε : ℕ → Ω → ℝ) (hl : ∀ n, HasLaw (ε n) (gaussianReal 0 1) P) (n : ℕ) :
    MemLp (gaussianARExamWeighted θ ε n) 2 P :=
  memLp_finsetSum _ (fun j _ => ((hl j).memLp (memLp_id_gaussianReal 2)).const_mul (θ^j))

/-- The weighted sequence is an original-innovation-filtration martingale
for every coefficient, and is L²-Cauchy and L²-bounded exactly in the
subcritical case. -/
theorem gaussian_ar_weighted_martingale_cauchy_bounded {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (θ : ℝ) (ε : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (ε n)) (hi : iIndepFun ε P)
    (hl : ∀ n, HasLaw (ε n) (gaussianReal 0 1) P) :
    let Y := gaussianARExamWeighted θ ε
    let F := Filtration.natural ε (fun n => (hm n).stronglyMeasurable)
    let U := fun n => (gaussian_ar_weighted_memLp P θ ε hl n).toLp (Y n)
    Martingale Y F P ∧ (CauchySeq U ↔ |θ| < 1) ∧
      (BddAbove (Set.range (fun n => lpNorm (Y n) 2 P)) ↔ |θ| < 1) := by
  intro Y F U
  have h2 := gaussian_ar_weighted_memLp P θ ε hl
  have he (n : ℕ) := ((hl n).memLp (memLp_id_gaussianReal 2)).integrable (by norm_num)
  have hadε : StronglyAdapted F ε := Filtration.stronglyAdapted_natural _
  have had : StronglyAdapted F Y := by
    intro n
    apply Finset.stronglyMeasurable_fun_sum
    intro j hj
    exact ((hadε j).mono (F.mono (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))).const_mul (θ^j)
  have hmart : Martingale Y F P := by
    apply martingale_nat had (fun n => (h2 n).integrable (by norm_num))
    intro n
    have hstep : Y (n+1) = Y n + (fun ω => θ^(n+1) * ε (n+1) ω) := by
      funext ω
      simp [Y, gaussianARExamWeighted, Finset.sum_range_succ]
    rw [hstep]
    have hlast := iIndepFun.condExp_natural_ae_eq_of_lt (fun n => (hm n).stronglyMeasurable) hi (Nat.lt_succ_self n)
    have hmean : ∫ ω, ε (n+1) ω ∂P = 0 := (hl _).integral_eq.trans integral_id_gaussianReal
    have hp := condExp_of_stronglyMeasurable (F.le n) (had n) ((h2 n).integrable (by norm_num))
    filter_upwards [condExp_add ((h2 n).integrable (by norm_num)) ((he (n+1)).const_mul (θ^(n+1))) (F n),
      condExp_smul (μ := P) (m := F n) (θ^(n+1)) (ε (n+1)), hlast] with ω ha hs hez
    change Y n ω = P[Y n + _ | F n] ω
    rw [ha]
    change Y n ω = P[Y n | F n] ω + P[(θ^(n+1)) • ε (n+1) | F n] ω
    rw [hp, hs]
    change _ = _ + θ^(n+1) * P[ε (n+1) | F n] ω
    rw [hez, hmean]; simp
  have hc : CauchySeq U ↔ |θ| < 1 := by
    constructor
    · intro h
      obtain ⟨Z,hZ⟩ := cauchySeq_tendsto_of_complete h
      apply (gaussian_ar_weighted_L2_iff P θ ε hm hi hl).mp
      refine ⟨Z, Lp.memLp Z, ?_⟩
      have h' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' U Z).mp hZ
      convert h' using 1
      funext n
      exact eLpNorm_congr_ae ((h2 n).coeFn_toLp.sub Filter.EventuallyEq.rfl).symm
    · intro hθ
      obtain ⟨Z,hZ,h⟩ := (gaussian_ar_weighted_L2_iff P θ ε hm hi hl).mpr hθ
      have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' Y h2 Z hZ).mpr h
      exact ht.cauchySeq
  refine ⟨hmart, hc, ?_, ?_⟩
  · rintro ⟨C,hC⟩
    by_contra! hθ
    obtain ⟨n,hn⟩ := exists_nat_gt (C^2)
    have hcoeff (i : ℕ) : (1:ℝ) ≤ |θ| ^ (2*i) := one_le_pow₀ hθ
    have hsize : (n+1 : ℕ) ≤ (∑ i ∈ Finset.range (n+1), |θ|^(2*i) : ℝ) := by
      simpa using Finset.sum_le_sum (s := Finset.range (n+1)) (fun i _ => hcoeff i)
    have hE := weighted_finite_energy P θ ε hi hl (Finset.range (n+1))
    change lpNorm (Y n) 2 P ^ 2 = _ at hE
    have hb : lpNorm (Y n) 2 P ≤ C := hC (mem_range_self n)
    have hnon := lpNorm_nonneg (f := Y n) (p := 2) (μ := P)
    push_cast at hsize
    nlinarith [sq_le_sq' (by linarith : -C ≤ lpNorm (Y n) 2 P) hb]
  · intro hθ
    obtain ⟨C,hC⟩ := (hc.mpr hθ).norm_bddAbove
    refine ⟨C, ?_⟩
    rintro x ⟨n, rfl⟩
    simpa only [U, Lp.norm_toLp, toReal_eLpNorm] using hC (mem_range_self n)

/-- The archived uniform-integrability comment holds on the original
space, in the usual probability-theoretic L¹ sense. -/
theorem gaussian_ar_weighted_uniform_integrable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (θ : ℝ) (ε : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (ε n)) (hi : iIndepFun ε P)
    (hl : ∀ n, HasLaw (ε n) (gaussianReal 0 1) P) (hθ : |θ| < 1) :
    UniformIntegrable (gaussianARExamWeighted θ ε) 1 P := by
  let Y := gaussianARExamWeighted θ ε
  have h2 := gaussian_ar_weighted_memLp P θ ε hl
  obtain ⟨C,hC⟩ := (gaussian_ar_weighted_martingale_cauchy_bounded P θ ε hm hi hl).2.2.mpr hθ
  have hb (n : ℕ) : eLpNorm (Y n) 2 P ≤ (C.toNNReal : ℝ≥0∞) := by
    rw [← ofReal_lpNorm (h2 n), ENNReal.ofReal]
    exact ENNReal.coe_le_coe.mpr (Real.toNNReal_le_toNNReal (hC (mem_range_self n)))
  exact ⟨ProSto.Martingales.continuousLocal_unifIntegrable_of_uniform_two P Y
    (fun i => (h2 i).aestronglyMeasurable) _ ENNReal.coe_ne_top hb,
    (iSup_le fun i => (eLpNorm_le_eLpNorm_of_exponent_le
      (f := Y i) (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans (hb i)).trans_lt ENNReal.coe_lt_top⟩

/-- At either unit boundary θ=1 or θ=−1, the squared L² norm grows
exactly as n+1 and each m-step tail has squared norm m. -/
theorem gaussian_ar_weighted_unit_boundary {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (θ : ℝ) (ε : ℕ → Ω → ℝ) (hi : iIndepFun ε P)
    (hl : ∀ n, HasLaw (ε n) (gaussianReal 0 1) P) (hθ : θ = 1 ∨ θ = -1) (n m : ℕ) :
    lpNorm (gaussianARExamWeighted θ ε n) 2 P ^ 2 = (n+1 : ℕ) ∧
    lpNorm (gaussianARExamWeighted θ ε (n+m) - gaussianARExamWeighted θ ε n) 2 P ^ 2 = m := by
  have ha : |θ| = 1 := by rcases hθ with h|h <;> simp [h]
  have hE := weighted_finite_energy P θ ε hi hl (Finset.range (n+1))
  have hT := (gaussian_ar_weighted_tail_energy P θ ε hi hl).2 n m
  constructor
  · change lpNorm (gaussianARExamWeighted θ ε n) 2 P ^ 2 = _ at hE
    simpa only [ha, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using hE
  · simpa [ha] using hT

/-- The alternate proof in the exam applies the course L² martingale
convergence theorem. The finite geometric second moments supply its bound;
the limit given by that theorem equals the actual series almost surely. -/
theorem gaussian_ar_weighted_course_martingale_limit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (θ : ℝ) (ε : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (ε n)) (hi : iIndepFun ε P)
    (hl : ∀ n, HasLaw (ε n) (gaussianReal 0 1) P) (hθ : |θ| < 1) :
    let Y := gaussianARExamWeighted θ ε
    let U := fun n => (gaussian_ar_weighted_memLp P θ ε hl n).toLp (Y n)
    ∃ L : Lp ℝ 2 P, Tendsto U atTop (𝓝 L) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (L ω))) ∧
      (fun ω => L ω) =ᵐ[P] fun ω => ∑' n : ℕ, θ^n * ε n ω := by
  intro Y U
  have h2 := gaussian_ar_weighted_memLp P θ ε hl
  have hmart := (gaussian_ar_weighted_martingale_cauchy_bounded P θ ε hm hi hl).1
  have hs : Summable (fun i : ℕ => |θ|^(2*i)) := by
    simpa [pow_mul] using summable_geometric_of_lt_one (sq_nonneg |θ|)
      (by simpa [sq_abs] using (sq_lt_one_iff_abs_lt_one θ).mpr hθ : |θ|^2 < 1)
  have bound : BddAbove (Set.range (fun n => ∫ ω, Y n ω ^ 2 ∂P)) := by
    refine ⟨∑' i : ℕ, |θ|^(2*i), ?_⟩
    rintro _ ⟨n,rfl⟩
    change (∫ ω, Y n ω ^ 2 ∂P) ≤ _
    rw [← ProSto.Martingales.martingaleL2Class_norm_sq_eq_integral_sq Y h2 n]
    change ‖(h2 n).toLp (Y n)‖ ^ 2 ≤ _
    rw [Lp.norm_toLp, toReal_eLpNorm]
    have hE := weighted_finite_energy P θ ε hi hl (Finset.range (n+1))
    change lpNorm (Y n) 2 P ^ 2 = _ at hE
    rw [hE]
    exact hs.sum_le_tsum _ fun i _ => by positivity
  obtain ⟨L,hL,ha⟩ := ProSto.Martingales.exists_l2_and_ae_limit_of_bddAbove_second_moment
    _ Y hmart h2 bound
  refine ⟨L,hL,ha,?_⟩
  filter_upwards [ha, (gaussian_ar_weighted_summable P θ ε hl hθ).2.2.1] with ω h1 h2
  exact tendsto_nhds_unique h1 h2

/-- The combined exercise. Scalar marginals agree for all θ, path laws
agree exactly at θ=1, and the weighted series has an a.s. limit and an L²
limit exactly when |θ|<1. -/
theorem gaussian_ar_exam_weighted_series_classification {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (θ : ℝ) (ε : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (ε n)) (hi : iIndepFun ε P)
    (hl : ∀ n, HasLaw (ε n) (gaussianReal 0 1) P) :
    let X := gaussianARFromInnovations θ ε
    let Y := gaussianARExamWeighted θ ε
    (∀ n, P.map (X n) = P.map (Y n)) ∧
    (P.map (fun ω n => X n ω) = P.map (fun ω n => Y n ω) ↔ θ = 1) ∧
    ((∀ᵐ ω ∂P, ∃ z : ℝ, Tendsto (fun n => Y n ω) atTop (𝓝 z)) ↔ |θ| < 1) ∧
    ((∃ Z : Ω → ℝ, MemLp Z 2 P ∧ Tendsto (fun n => eLpNorm (Y n - Z) 2 P)
      atTop (𝓝 0)) ↔ |θ| < 1) := by
  intro X Y
  refine ⟨fun n => (gaussian_ar_exam_reversed_marginals P θ ε hi hl n).2.2.2,
    (gaussian_ar_exam_pair_and_path_iff P θ ε hm hi hl).2, ⟨?_,?_⟩,
    gaussian_ar_weighted_L2_iff P θ ε hm hi hl⟩
  · intro h
    by_contra! hθ
    obtain ⟨ω,hw,hn⟩ := (h.and (gaussian_ar_weighted_diverges P θ ε hm hi hl hθ).1).exists
    exact hn hw
  · intro hθ
    exact (gaussian_ar_weighted_summable P θ ε hl hθ).2.2.1.mono fun ω hw => ⟨_,hw⟩

end ProSto.Gaussian
