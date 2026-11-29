import ProSto.Brownian.SourceStrongLawBadBlocks
import ProSto.Brownian.MBSLLNDyadicGridSupSequence
import ProSto.Brownian.MBSLLNDyadicBlockDensity
import ProSto.Martingales.SquareSubmartingale

/-! The optional Kolmogorov maximal-inequality route, French Brownian line
868. The weak estimate below has constant one on an arbitrary finite grid. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace ProSto.Brownian

/-- Kolmogorov's maximal inequality for partial sums of independent centered
square-integrable increments. The terminal second moment is the sum of their variances. -/
theorem kolmogorov_partial_sum_maximal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : ℕ → Ω → ℝ)
    (hm : ∀ i, Measurable (D i)) (hi : iIndepFun D P) (h2 : ∀ i, MemLp (D i) 2 P)
    (hc : ∀ i, ∫ ω, D i ω ∂P = 0) (N : ℕ) (c : ℝ) (hpos : 0 < c) :
    let S := centeredIncrementPartialSum D
    P {ω | ∃ k ≤ N, c ≤ |S k ω|} ≤
      ENNReal.ofReal (∫ ω, (S N ω)^2 ∂P) / ENNReal.ofReal (c^2) ∧
    (∫ ω, (S N ω)^2 ∂P) = ∑ i ∈ Finset.range (N+1), Var[D i; P] := by
  let S := centeredIncrementPartialSum D
  let F := Filtration.natural D (fun i => (hm i).stronglyMeasurable)
  have hM : Martingale S F P := centered_independent_increments_partial_sum_martingale P D
    (fun i => (hm i).stronglyMeasurable) hi (fun i => (h2 i).integrable (by norm_num)) hc
  have hS2 (k : ℕ) : MemLp (S k) 2 P := by
    have hfun : S k = (fun ω => ∑ i ∈ Finset.range (k+1), D i ω) := by
      funext ω
      simp [S, centeredIncrementPartialSum, Finset.sum_apply]
    rw [hfun]
    exact memLp_finsetSum (Finset.range (k+1)) (fun i _ => h2 i)
  have hsub := ProSto.Martingales.square_of_martingale_is_submartingale P F S hM hS2
  let Q := fun k ω => (S k ω)^2
  let E := {ω | c^2 ≤ (Finset.range (N+1)).sup' Finset.nonempty_range_add_one (fun k => Q k ω)}
  have hE : {ω | ∃ k ≤ N, c ≤ |S k ω|} ⊆ E := by
    rintro ω ⟨k,hk,h⟩
    have hsq := (sq_le_sq₀ hpos.le (abs_nonneg _)).mpr h
    rw [sq_abs] at hsq
    exact hsq.trans (Finset.le_sup' (fun k => Q k ω) (Finset.mem_range.mpr (by omega)))
  have hmax := maximal_ineq hsub (fun k ω => sq_nonneg _) (ε := ⟨c^2, sq_nonneg _⟩) N
  have hc2 := sq_pos_of_pos hpos
  have hmean : (∫ ω, S N ω ∂P) = 0 := by
    simpa [S, centeredIncrementPartialSum, Finset.sum_apply, hc] using
      integral_finsetSum (Finset.range (N+1)) (fun i _ => (h2 i).integrable (by norm_num : 1 ≤ (2 : ℝ≥0∞))) (μ := P)
  have hvar : Var[S N; P] = ∑ i ∈ Finset.range (N+1), Var[D i; P] :=
    IndepFun.variance_sum (fun i _ => h2 i) (fun _ _ _ _ hij => hi.indepFun hij)
  rw [variance_eq_sub (hS2 N), hmean] at hvar
  refine ⟨?_, by simpa using hvar⟩
  apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr hc2))
    (Or.inl ENNReal.ofReal_ne_top)).mpr
  rw [mul_comm]
  refine (mul_le_mul_right (measure_mono (μ := P) hE) _).trans ?_
  calc
    ENNReal.ofReal (c^2) * P E ≤ ENNReal.ofReal (∫ ω in E, Q N ω ∂P) := by
      rw [ENNReal.ofReal_eq_coe_nnreal (sq_nonneg c)]
      exact hmax
    _ ≤ _ := ENNReal.ofReal_le_ofReal (setIntegral_le_integral (hS2 N).integrable_sq
      (ae_of_all _ fun ω => sq_nonneg _))

private theorem finite_grid_crossing {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianReal X P) (hm : ∀ t, Measurable (X t))
    (n m : ℕ) (c : ℝ) (hc : 0 < c) :
    P {ω | ∃ k ≤ 2^m, c < |X (dyadicBlockGridTime n m k) ω|} ≤
      ENNReal.ofReal ((2 : ℝ)^(n+1)) / ENNReal.ofReal (c^2) := by
  let T := dyadicBlockGridTime n m
  let D := fun k ω => X (T (k+1)) ω-X (T k) ω
  have hx := hX.toIsPreBrownianReal
  have hL (s : ℝ≥0) := (hx.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  have hsum (k : ℕ) := brownian_grid_partial_sum_eq_terminal_sub_initial (B := X) T k
  have hprob := (kolmogorov_partial_sum_maximal P D (fun k => (hm _).sub (hm _))
    (hx.hasIndepIncrements.nat (monotone_dyadicBlockGridTime n m))
    (fun k => (hL _).sub (hL _)) (fun k => by
      change (∫ ω, X (T (k+1)) ω - X (T k) ω ∂P) = 0
      rw [integral_sub (hx.integrable_eval _) (hx.integrable_eval _),hx.integral_eval,hx.integral_eval,sub_self])
    (2^m) c hc).1
  have hzero := hx.eval_zero_ae_eq_zero
  have htimes {k : ℕ} (ω : Ω) (hω : X 0 ω = 0) :
      centeredIncrementPartialSum D k ω = X (T (k+1)) ω := by
    simp [D, hsum, T, dyadicBlockGridTime_zero, hω]
  have hT : T (2^m+1) = (2 : ℝ≥0)^(n+1) := le_antisymm
    (dyadicBlockGridTime_le_terminal _ _ _) (by
      rw [← dyadicBlockGridTime_terminal n m]
      exact monotone_dyadicBlockGridTime _ _ (Nat.le_succ _))
  have hvar := hx.covariance_eval ((2 : ℝ≥0)^(n+1)) ((2 : ℝ≥0)^(n+1))
  rw [covariance_self (hm _).aemeasurable, variance_eq_sub (hL _), hx.integral_eval] at hvar
  have he : (∫ ω, (centeredIncrementPartialSum D (2^m) ω)^2 ∂P) = (2 : ℝ)^(n+1) := by
    refine (integral_congr_ae ?_).trans (show (∫ ω, (X ((2 : ℝ≥0)^(n+1)) ω)^2 ∂P) = _ by
      simpa using hvar)
    filter_upwards [hzero] with ω hω
    rw [htimes ω hω,hT]
  rw [he] at hprob
  refine (measure_mono_ae ?_).trans hprob
  filter_upwards [hzero] with ω hω
  rintro ⟨k,hk,h⟩
  cases k with
  | zero => simp [dyadicBlockGridTime_zero,hω,hc.not_gt] at h
  | succ k => exact ⟨k, by omega, by simpa only [htimes ω hω, T] using h.le⟩

/-- Passing through nested finite independent-increment grids gives the
Kolmogorov bound for the actual supremum of the time-normalized path. -/
theorem IsFrenchSourceBrownian.strongLaw_kolmogorov_grid_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin 1 → ℝ} (hB : IsFrenchSourceBrownian 1 P B)
    (h0 : ∀ᵐ ω ∂P, B 0 ω = 0) (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    let Y := fun t : ℝ≥0 => fun ω => B t ω 0/(t : ℝ)
    P {ω | ENNReal.ofReal ε < dyadicAbsSup Y n ω} ≤
      ENNReal.ofReal (2/((2 : ℝ)^n * ε^2)) := by
  let X := fun t ω => B t ω 0
  let a := (2 : ℝ)^n
  let c := a*ε
  have hc : 0 < c := by dsimp [c,a]; positivity
  let E := fun m : ℕ => {ω | ∃ k ≤ 2^m, c < |X (dyadicBlockGridTime n m k) ω|}
  have hX := hB.toIsEnglishSourceBrownian.zeroStart_coordinate_isBrownianReal h0 0
  have hm (t : ℝ≥0) : Measurable (X t) := (measurable_pi_apply 0).comp (hB.measurable t)
  have hmono : Monotone E := by
    apply monotone_nat_of_le_succ
    rintro m ω ⟨k,hk,h⟩
    exact ⟨2*k, by rw [pow_succ]; omega, by rwa [← dyadicBlockGridTime_nested]⟩
  have hsub : {ω | ENNReal.ofReal ε < dyadicAbsSup
      (fun t ω => X t ω/(t : ℝ)) n ω} ≤ᵐ[P] ⋃ m, E m := by
    filter_upwards [hX.cont] with ω hcont
    intro hω
    obtain ⟨t,ht⟩ := lt_iSup_iff.mp hω
    have ht' : ε < |X t ω| / (t.1 : ℝ) := by
      simpa only [abs_div, abs_of_nonneg t.1.coe_nonneg] using
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε.le).mp ht
    have hat : a ≤ (t.1 : ℝ) := by dsimp [a]; exact_mod_cast t.prop.1
    have hx : c < |X t ω| := (mul_le_mul_of_nonneg_right hat hε.le).trans_lt
      (by simpa [mul_comm] using (lt_div_iff₀ (lt_of_lt_of_le (by dsimp [a]; positivity) hat)).mp ht')
    let J := Icc ((2 : ℝ)^n) (2^(n+1))
    let x : J := ⟨(t.1 : ℝ), ⟨hat, by exact_mod_cast t.prop.2⟩⟩
    let f := fun u : J => |X u.1.toNNReal ω|
    have hcf : Continuous f := hcont.abs.comp (by dsimp [J]; fun_prop : Continuous (fun z : J => z.1.toNNReal))
    have hd := denseRange_dyadicBlockGridApproxPoint n
    have hx' : c < f x := by simpa [f,x] using hx
    obtain ⟨⟨z,m⟩,hz⟩ := hd.exists_mem_open (isOpen_lt continuous_const hcf) ⟨x, hx'⟩
    let u := (z.1-a)/a
    have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr z.2.1) (by dsimp [a]; positivity)
    have hu1 : u ≤ 1 := by
      apply (div_le_one (by dsimp [a]; positivity)).mpr
      have hupp := z.prop.2
      dsimp [a]
      linarith [show (2 : ℝ)^(n+1) = 2^n*2 from pow_succ _ _]
    have hk := dyadicBlockFloorIndex_le u m hu hu1
    refine mem_iUnion.mpr ⟨m+1, dyadicBlockFloorIndex u m, hk, ?_⟩
    change c < |X (Real.toNNReal ((dyadicBlockGridTime n (m+1) (dyadicBlockFloorIndex u m) : ℝ≥0) : ℝ)) ω| at hz
    simpa using hz
  refine (measure_mono_ae hsub).trans ?_
  rw [hmono.measure_iUnion]
  apply iSup_le
  intro m
  refine (finite_grid_crossing hX hm n m c hc).trans ?_
  rw [← ENNReal.ofReal_div_of_pos (sq_pos_of_pos hc)]
  apply ENNReal.ofReal_le_ofReal
  dsimp [c,a]
  rw [pow_succ]
  field_simp
  ring_nf
  rfl

/-- The finite-grid Kolmogorov estimate alone yields summable bad blocks
and the strong law over every real time, by Borel–Cantelli. -/
theorem IsFrenchSourceBrownian.strongLaw_of_kolmogorov_grids
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → Fin 1 → ℝ} (hB : IsFrenchSourceBrownian 1 P B)
    (h0 : ∀ᵐ ω ∂P, B 0 ω = 0) :
    let Y := fun t : ℝ≥0 => fun ω => B t ω 0/(t : ℝ)
    (∀ ε > 0, (∑' n, P {ω | ENNReal.ofReal ε < dyadicAbsSup Y n ω}) < ∞) ∧
    ∀ᵐ ω ∂P, Tendsto (fun t => Y t ω) atTop (𝓝 0) := by
  let Y := fun t : ℝ≥0 => fun ω => B t ω 0/(t : ℝ)
  have hs (ε : ℝ) (hε : 0 < ε) :
      (∑' n, P {ω | ENNReal.ofReal ε < dyadicAbsSup Y n ω}) < ∞ := by
    have hg (n : ℕ) : ENNReal.ofReal (2/((2 : ℝ)^n * ε^2)) =
        ENNReal.ofReal (2/ε^2) * (2 : ℝ≥0∞)⁻¹ ^ n := by
      rw [show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1/2 : ℝ) by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]; norm_num,
        ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1/2),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2/ε^2)]
      congr 1
      rw [one_div_pow]
      ring
    refine (ENNReal.tsum_le_tsum (fun n =>
      (hB.strongLaw_kolmogorov_grid_bound h0 n ε hε).trans_eq (hg n))).trans_lt ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    finiteness
  refine ⟨hs, ?_⟩
  let e := fun r : ℕ => 1/((r : ℝ)+1)
  have he (r : ℕ) : 0 < e r := by dsimp [e]; positivity
  have hbc := ae_all_iff.mpr (fun r => ae_eventually_notMem (hs (e r) (he r)).ne)
  filter_upwards [hbc] with ω hω
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨r,hr⟩ := exists_nat_one_div_lt hδ
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hω r)
  refine ⟨2^(N+1), fun t ht => ?_⟩
  obtain ⟨n, hlo, hhi⟩ := exists_dyadic_interval_cover t
    ((one_le_pow₀ (by norm_num : (1 : ℝ≥0) ≤ 2)).trans ht)
  have hn : N ≤ n := by
    by_contra! h
    have hupper := hhi.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0) ≤ 2)
      (show n+1 ≤ N by omega))
    have hstrict : (2 : ℝ≥0)^N < 2^(N+1) := by
      rw [pow_succ]
      have : 0 < (2 : ℝ≥0)^N := by positivity
      linarith
    exact hstrict.not_ge (ht.trans hupper)
  have hb : dyadicAbsSup Y n ω ≤ ENNReal.ofReal (e r) := le_of_not_gt (hN n hn)
  have hv := (le_iSup (fun u : Icc ((2 : ℝ≥0)^n) (2^(n+1)) => ENNReal.ofReal |Y u ω|)
    ⟨t, hlo, hhi⟩).trans hb
  simpa only [Real.dist_eq, sub_zero] using ((ENNReal.ofReal_le_ofReal_iff (he r).le).mp hv).trans_lt hr

end ProSto.Brownian
