import ProSto.Poisson.SourceNonExplosionCriterionStatement
import ProSto.Poisson.ExponentialClockProductDivergence
import ProSto.Poisson.ExponentialClockProductConvergenceBound

/-! Source bindings for the proof of `nonexpl`, ch-poisson.tex lines
1515–1553, and the remark `Non explosion et loi du zéro-un`, lines 1559–1568.
All objects are the actual ones: original Markov chain `Z`, original
state/global-step exponential array `A`, real jump times
`T_m = sourcePoissonArrival` of the actual waits, `T_∞ = nonExplosionTotalTime`. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace ProSto.Poisson
open ProSto.Markov

universe v

theorem source_weight_ofReal (θ x : ℝ) (hx : 0 ≤ x) :
    nonExplosionLaplaceWeight θ (ENNReal.ofReal x) = ENNReal.ofReal (Real.exp (-θ * x)) := by
  simp [nonExplosionLaplaceWeight, ENNReal.toReal_ofReal hx]

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  [Countable S] [MeasurableSingletonClass S]

theorem source_arrival_eq_fin_sum (Z : ℕ → Ω → S) (A : S × ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    sourcePoissonArrival (fun k => sourceCtmcWait Z A k ω) (n+1) =
      ∑ i : Fin (n+1), sourceCtmcWaitVector (m := n+1) Z A ω i := by
  unfold sourcePoissonArrival sourceCtmcWaitVector
  exact (Fin.sum_univ_eq_sum_range (fun k => sourceCtmcWait Z A k ω) (n+1)).symm

theorem source_history_set_eq (Z : ℕ → Ω → S) (n : ℕ) (z : Fin (n+1) → S) :
    {ω | ∀ i : Fin (n+1), Z i ω = z i} = {ω | sourceCtmcHistory (m := n+1) Z ω = z} := by
  ext ω
  simp only [Set.mem_ofPred_eq, sourceCtmcHistory, funext_iff]

/-- ch-poisson.tex 1515–1523. For every `n`, every history `z_0,…,z_n` of
positive probability and every `θ>0`: conditionally on `Z_0=z_0,…,Z_n=z_n`, the
vector of the `n+1` actual waits has the product law
`Exp(λ(z_0))⊗⋯⊗Exp(λ(z_n))`, so that
`𝔼(e^{-θT_{n+1}} | Z_0=z_0,…,Z_n=z_n) = 𝔼(e^{-θ(U_0+⋯+U_n)})` for the product
coordinates, and also for every family `U_0,…,U_n` of independent variables
with `U_k ∼ Exp(λ(z_k))` on any probability space. -/
theorem source_nonexpl_proof_history_conditional (C : SourceMarkovProcess Ω S)
    (A : S × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q)) (rate : S → ℝ)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) C.measure)
    (hiA : iIndepFun A C.measure) (hZA : IndepFun C.trajectory (fun ω q => A q ω) C.measure)
    (θ : ℝ) (n : ℕ) (z : Fin (n+1) → S) :
    let Z : ℕ → Ω → S := fun k ω => C.trajectory ω k
    let T : ℕ → Ω → ℝ := fun m ω => sourcePoissonArrival (fun k => sourceCtmcWait Z A k ω) m
    let H : Set Ω := {ω | ∀ i : Fin (n+1), Z i ω = z i}
    C.measure H ≠ 0 →
      (C.measure[|H]).map (fun ω (i : Fin (n+1)) => sourceCtmcWait Z A i ω) =
        Measure.pi (fun i => expMeasure (rate (z i))) ∧
      (∫⁻ ω, ENNReal.ofReal (Real.exp (-θ * T (n+1) ω)) ∂C.measure[|H]) =
        ∫⁻ u, ENNReal.ofReal (Real.exp (-θ * ∑ i, u i))
          ∂(Measure.pi (fun i => expMeasure (rate (z i)))) ∧
      ∀ (Ω' : Type v) [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
        (U : Fin (n+1) → Ω' → ℝ), (∀ i, Measurable (U i)) → iIndepFun U Q →
        (∀ i, HasLaw (U i) (expMeasure (rate (z i))) Q) →
        (∫⁻ ω, ENNReal.ofReal (Real.exp (-θ * T (n+1) ω)) ∂C.measure[|H]) =
          ∫⁻ ω', ENNReal.ofReal (Real.exp (-θ * ∑ i, U i ω')) ∂Q := by
  intro Z T H hH
  letI := C.probability
  have hZ (k : ℕ) : Measurable (Z k) := (measurable_pi_apply k).comp C.measurable_trajectory
  have hHe : H = {ω | sourceCtmcHistory (m := n+1) Z ω = z} := source_history_set_eq Z n z
  have hV : Measurable (sourceCtmcWaitVector (m := n+1) Z A) :=
    measurable_pi_iff.mpr (fun i => sourceCtmcWait_measurable Z hZ A hA i.val)
  have hlawc : (C.measure[|H]).map (sourceCtmcWaitVector (m := n+1) Z A) =
      Measure.pi (fun i => expMeasure (rate (z i))) := by
    unfold ProbabilityTheory.cond
    rw [Measure.map_smul, hHe, sourceCtmc_history_wait_restricted_law C.measure Z hZ A hA rate
      hlaw hiA hZA z, smul_smul, ← hHe, ENNReal.inv_mul_cancel hH (measure_ne_top _ _), one_smul]
    exact hV.aemeasurable
  let g : (Fin (n+1) → ℝ) → ℝ≥0∞ := fun u => ENNReal.ofReal (Real.exp (-θ * ∑ i, u i))
  have hg : Measurable g := by fun_prop
  have hint : (∫⁻ ω, ENNReal.ofReal (Real.exp (-θ * T (n+1) ω)) ∂C.measure[|H]) =
      ∫⁻ u, g u ∂(Measure.pi (fun i => expMeasure (rate (z i)))) := by
    rw [← hlawc, lintegral_map hg hV]
    apply lintegral_congr
    intro ω
    simp only [g, T, source_arrival_eq_fin_sum]
  refine ⟨hlawc, hint, ?_⟩
  intro Ω' _ Q _ U hU hiU hlU
  rw [hint]
  have hl : HasLaw (fun ω' i => U i ω') (Measure.pi (fun i => expMeasure (rate (z i)))) Q :=
    hiU.hasLaw_pi hlU
  rw [← hl.lintegral_comp hg.aemeasurable]

/-- The atom value `𝔼(e^{-θT_{n+1}} | Z_0=z_0,…,Z_n=z_n) = ∏_k (1+θ/λ(z_k))^{-1}`
and its set-integral form over every `σ(Z_0,…,Z_n)`-event `{(Z_0,…,Z_n)∈B}`. -/
theorem source_nonexpl_proof_history_product (C : SourceMarkovProcess Ω S)
    (A : S × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q)) (rate : S → ℝ) (hr : ∀ s, 0 < rate s)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) C.measure)
    (hiA : iIndepFun A C.measure) (hZA : IndepFun C.trajectory (fun ω q => A q ω) C.measure)
    (θ : ℝ) (hθ : 0 < θ) (n : ℕ) :
    let Z : ℕ → Ω → S := fun k ω => C.trajectory ω k
    let T : ℕ → Ω → ℝ := fun m ω => sourcePoissonArrival (fun k => sourceCtmcWait Z A k ω) m
    let Hist : Ω → Fin (n+1) → S := fun ω i => Z i ω
    (∀ z : Fin (n+1) → S, C.measure (Hist ⁻¹' {z}) ≠ 0 →
      (∫⁻ ω, ENNReal.ofReal (Real.exp (-θ * T (n+1) ω)) ∂C.measure[|Hist ⁻¹' {z}]) =
        ∏ i, ENNReal.ofReal ((1 + θ / rate (z i))⁻¹)) ∧
    ∀ B : Set (Fin (n+1) → S),
      (∫⁻ ω in Hist ⁻¹' B, ENNReal.ofReal (Real.exp (-θ * T (n+1) ω)) ∂C.measure) =
        ∫⁻ ω in Hist ⁻¹' B, ENNReal.ofReal (∏ i, (1 + θ / rate (Hist ω i))⁻¹) ∂C.measure := by
  intro Z T Hist
  letI := C.probability
  have hZ (k : ℕ) : Measurable (Z k) := (measurable_pi_apply k).comp C.measurable_trajectory
  have hHist : Measurable Hist := measurable_pi_iff.mpr (fun i => hZ i)
  have hpos := sourceCtmc_waits_positive_ae C.measure Z A rate hr hlaw
  have hfac (s : S) : 0 ≤ (1 + θ / rate s)⁻¹ :=
    inv_nonneg.2 (by have := div_pos hθ (hr s); linarith)
  -- atom identity (unnormalized)
  have hatom (z : Fin (n+1) → S) :
      (∫⁻ ω in Hist ⁻¹' {z}, ENNReal.ofReal (Real.exp (-θ * T (n+1) ω)) ∂C.measure) =
        C.measure (Hist ⁻¹' {z}) * ∏ i, ENNReal.ofReal ((1 + θ / rate (z i))⁻¹) := by
    have h := sourceCtmc_history_laplace_transform C.measure Z hZ A hA rate hr hlaw hiA hZA θ hθ z
    have hset : Hist ⁻¹' {z} = {ω | sourceCtmcHistory (m := n+1) Z ω = z} := by
      ext ω; exact Iff.rfl
    rw [hset, show (∏ i, ENNReal.ofReal ((1 + θ / rate (z i))⁻¹)) =
      sourceCtmcFiniteRateProduct θ rate z from rfl, ← h]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hpos] with ω hω
    simp only [sourceCtmcFiniteWeight, T]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (hω i.val).le), source_arrival_eq_fin_sum,
      source_weight_ofReal]
    exact Finset.sum_nonneg (fun i _ => (hω i.val).le)
  have hatom2 (z : Fin (n+1) → S) :
      (∫⁻ ω in Hist ⁻¹' {z}, ENNReal.ofReal (∏ i, (1 + θ / rate (Hist ω i))⁻¹) ∂C.measure) =
        C.measure (Hist ⁻¹' {z}) * ∏ i, ENNReal.ofReal ((1 + θ / rate (z i))⁻¹) := by
    have hm : MeasurableSet (Hist ⁻¹' {z}) := hHist (measurableSet_singleton z)
    rw [setLIntegral_congr_fun hm (g := fun _ => ENNReal.ofReal (∏ i, (1 + θ / rate (z i))⁻¹))
      (fun ω hω => by
        have : Hist ω = z := hω
        simp only [this]),
      setLIntegral_const, ENNReal.ofReal_prod_of_nonneg (fun i _ => hfac (z i)), mul_comm]
  refine ⟨fun z hz => ?_, fun B => ?_⟩
  · unfold ProbabilityTheory.cond
    rw [lintegral_smul_measure, hatom, smul_eq_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel hz (measure_ne_top _ _), one_mul]
  · let P : (Fin (n+1) → S) → Set Ω := fun z => Hist ⁻¹' {z}
    have hm (z : Fin (n+1) → S) : MeasurableSet (P z) := hHist (measurableSet_singleton z)
    have hd : Pairwise (Function.onFun Disjoint P) := by
      intro z w hzw
      apply Set.disjoint_left.mpr
      intro ω hz hw
      exact hzw ((show Hist ω = z from hz).symm.trans hw)
    have hu : (⋃ z, P z) = Set.univ := by ext ω; simp [P]
    have hs (f : Ω → ℝ≥0∞) : (∫⁻ ω in Hist ⁻¹' B, f ω ∂C.measure) =
        ∑' z, ∫⁻ ω in P z, (Hist ⁻¹' B).indicator f ω ∂C.measure := by
      rw [← lintegral_indicator (hHist (Set.to_countable B).measurableSet)]
      have h := lintegral_iUnion (μ := C.measure) hm hd ((Hist ⁻¹' B).indicator f)
      rwa [hu, Measure.restrict_univ] at h
    rw [hs, hs]
    apply tsum_congr
    intro z
    by_cases hzB : z ∈ B
    · have he (f : Ω → ℝ≥0∞) : (∫⁻ ω in P z, (Hist ⁻¹' B).indicator f ω ∂C.measure) =
          ∫⁻ ω in P z, f ω ∂C.measure := by
        apply setLIntegral_congr_fun (hm z)
        intro ω hω
        have : Hist ω = z := hω
        rw [Set.indicator_of_mem (show ω ∈ Hist ⁻¹' B by simp [this, hzB])]
      rw [he, he]
      exact (hatom z).trans (hatom2 z).symm
    · have he (f : Ω → ℝ≥0∞) : (∫⁻ ω in P z, (Hist ⁻¹' B).indicator f ω ∂C.measure) = 0 := by
        rw [setLIntegral_congr_fun (hm z) (g := fun _ => 0) (fun ω hω => by
          have : Hist ω = z := hω
          rw [Set.indicator_of_notMem (show ω ∉ Hist ⁻¹' B by simp [this, hzB])])]
        simp
      rw [he, he]

theorem source_arrival_measurable (C : SourceMarkovProcess Ω S) (A : S × ℕ → Ω → ℝ)
    (hA : ∀ q, Measurable (A q)) (m : ℕ) :
    Measurable (fun ω => sourcePoissonArrival
      (fun k => sourceCtmcWait (fun k ω => C.trajectory ω k) A k ω) m) := by
  have hZ (k : ℕ) : Measurable (fun ω => C.trajectory ω k) :=
    (measurable_pi_apply k).comp C.measurable_trajectory
  unfold sourcePoissonArrival
  exact Finset.measurable_sum _ (fun k _ => sourceCtmcWait_measurable _ hZ A hA k)

/-- ch-poisson.tex 1524–1527. The genuine (Mathlib) conditional expectation of
`e^{-θT_{n+1}}` given `σ(Z_0,…,Z_n)` is a.s. `∏_{k=0}^n (1+θ/λ(Z_k))^{-1}`. -/
theorem source_nonexpl_proof_condExp (C : SourceMarkovProcess Ω S)
    (A : S × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q)) (rate : S → ℝ) (hr : ∀ s, 0 < rate s)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) C.measure)
    (hiA : iIndepFun A C.measure) (hZA : IndepFun C.trajectory (fun ω q => A q ω) C.measure)
    (θ : ℝ) (hθ : 0 < θ) (n : ℕ) :
    let Z : ℕ → Ω → S := fun k ω => C.trajectory ω k
    let T : ℕ → Ω → ℝ := fun m ω => sourcePoissonArrival (fun k => sourceCtmcWait Z A k ω) m
    let Hist : Ω → Fin (n+1) → S := fun ω i => Z i ω
    C.measure[fun ω => Real.exp (-θ * T (n+1) ω) | MeasurableSpace.comap Hist inferInstance]
      =ᵐ[C.measure] fun ω => ∏ i, (1 + θ / rate (Hist ω i))⁻¹ := by
  intro Z T Hist
  letI := C.probability
  have hZ (k : ℕ) : Measurable (Z k) := (measurable_pi_apply k).comp C.measurable_trajectory
  have hHist : Measurable Hist := measurable_pi_iff.mpr (fun i => hZ i)
  have hle : MeasurableSpace.comap Hist inferInstance ≤ ‹MeasurableSpace Ω› := hHist.comap_le
  have hpos := sourceCtmc_waits_positive_ae C.measure Z A rate hr hlaw
  have hfac (s : S) : 0 ≤ (1 + θ / rate s)⁻¹ :=
    inv_nonneg.2 (by have := div_pos hθ (hr s); linarith)
  have hfac1 (s : S) : (1 + θ / rate s)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by have := div_pos hθ (hr s); linarith)
  let φ : (Fin (n+1) → S) → ℝ := fun u => ∏ i, (1 + θ / rate (u i))⁻¹
  have hφ : Measurable φ := measurable_of_countable φ
  have hTm : Measurable (T (n+1)) := source_arrival_measurable C A hA (n+1)
  have hfm : Measurable (fun ω => Real.exp (-θ * T (n+1) ω)) := by fun_prop
  have hf_int : Integrable (fun ω => Real.exp (-θ * T (n+1) ω)) C.measure := by
    refine Integrable.of_bound hfm.aestronglyMeasurable 1 ?_
    filter_upwards [hpos] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have : 0 ≤ T (n+1) ω := source_arrival_nonneg _ (fun k => (hω k).le) _
    nlinarith
  have hg_meas : Measurable (fun ω => φ (Hist ω)) := hφ.comp hHist
  have hg_int : Integrable (fun ω => φ (Hist ω)) C.measure := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ => hfac _)]
    exact Finset.prod_le_one₀ (fun i _ => hfac _) (fun i _ => hfac1 _)
  have hprod := (source_nonexpl_proof_history_product C A hA rate hr hlaw hiA hZA θ hθ n).2
  refine (ae_eq_condExp_of_forall_setIntegral_eq hle hf_int
    (fun s _ _ => hg_int.integrableOn) ?_ ?_).symm
  · intro s hs _
    obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω =>
        Finset.prod_nonneg fun i _ => hfac _) hg_meas.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => (Real.exp_pos _).le)
        hfm.aestronglyMeasurable, hprod B]
  · exact (hφ.comp (comap_measurable Hist)).stronglyMeasurable.aestronglyMeasurable

/-- ch-poisson.tex 1528–1529. Taking expectations gives the Laplace transform
of `T_{n+1}`, `𝔼(e^{-θT_{n+1}}) = 𝔼(∏_{k=0}^n (1+θ/λ(Z_k))^{-1})`, and by
monotone convergence `𝔼(e^{-θT_{n+1}}) → 𝔼(e^{-θT_∞})` and
`𝔼(∏_{k≤n}) → 𝔼(∏_{k=0}^∞)`, with the limiting identity. -/
theorem source_nonexpl_proof_laplace_limits (C : SourceMarkovProcess Ω S)
    (A : S × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q)) (rate : S → ℝ) (hr : ∀ s, 0 < rate s)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) C.measure)
    (hiA : iIndepFun A C.measure) (hZA : IndepFun C.trajectory (fun ω q => A q ω) C.measure)
    (θ : ℝ) (hθ : 0 < θ) :
    let Z : ℕ → Ω → S := fun k ω => C.trajectory ω k
    let T : ℕ → Ω → ℝ := fun m ω => sourcePoissonArrival (fun k => sourceCtmcWait Z A k ω) m
    let Tinf : Ω → ℝ≥0∞ := nonExplosionTotalTime (sourceCtmcHolding Z A)
    (∀ n, (∫⁻ ω, ENNReal.ofReal (Real.exp (-θ * T (n+1) ω)) ∂C.measure) =
      ∫⁻ ω, ∏ k ∈ Finset.range (n+1), ENNReal.ofReal ((1 + θ / rate (Z k ω))⁻¹) ∂C.measure) ∧
    Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (Real.exp (-θ * T (n+1) ω)) ∂C.measure) atTop
      (𝓝 (∫⁻ ω, nonExplosionLaplaceWeight θ (Tinf ω) ∂C.measure)) ∧
    Tendsto (fun n => ∫⁻ ω, ∏ k ∈ Finset.range (n+1),
        ENNReal.ofReal ((1 + θ / rate (Z k ω))⁻¹) ∂C.measure) atTop
      (𝓝 (∫⁻ ω, nonExplosionRateLaplaceProduct θ (fun k => rate (Z k ω)) ∂C.measure)) ∧
    (∫⁻ ω, nonExplosionLaplaceWeight θ (Tinf ω) ∂C.measure) =
      ∫⁻ ω, nonExplosionRateLaplaceProduct θ (fun k => rate (Z k ω)) ∂C.measure := by
  intro Z T Tinf
  letI := C.probability
  have hZ (k : ℕ) : Measurable (Z k) := (measurable_pi_apply k).comp C.measurable_trajectory
  have hpos := sourceCtmc_waits_positive_ae C.measure Z A rate hr hlaw
  -- weight form of the finite times
  have hw (n : ℕ) : (fun ω => ENNReal.ofReal (Real.exp (-θ * T (n+1) ω))) =ᵐ[C.measure]
      fun ω => nonExplosionLaplaceWeight θ (nonExplosionPartialTime (sourceCtmcHolding Z A) n ω) := by
    filter_upwards [hpos] with ω hω
    rw [source_partialTime_eq_ofReal_arrival Z A ω hω n, source_weight_ofReal]
    exact source_arrival_nonneg _ (fun k => (hω k).le) _
  have hfin (n : ℕ) := sourceCtmc_finite_prefix_transform C.measure Z hZ A hA rate hr hlaw hiA hZA θ hθ n
  have hPm (n : ℕ) : Measurable (nonExplosionPartialTime (sourceCtmcHolding Z A) n) := by
    unfold nonExplosionPartialTime
    exact Finset.measurable_sum _ (fun k _ => sourceCtmcHolding_measurable Z hZ A hA k)
  have hWm (n : ℕ) : Measurable (fun ω =>
      nonExplosionLaplaceWeight θ (nonExplosionPartialTime (sourceCtmcHolding Z A) n ω)) :=
    (sourceCtmc_laplaceWeight_measurable θ).comp (hPm n)
  have hQm (n : ℕ) : Measurable (nonExplosionFiniteLaplaceProduct θ rate Z n) := by
    unfold nonExplosionFiniteLaplaceProduct; fun_prop
  have hfact (s : S) := nonExplosionLaplaceFactor_le_one θ (rate s) hθ (hr s)
  have hWanti : ∀ ω, Antitone (fun n =>
      nonExplosionLaplaceWeight θ (nonExplosionPartialTime (sourceCtmcHolding Z A) n ω)) :=
    fun ω m n hmn => nonExplosionLaplaceWeight_antitone θ hθ.le
      (nonExplosionPartialTime_monotone _ ω hmn)
  have hQanti : ∀ ω, Antitone (fun n => nonExplosionFiniteLaplaceProduct θ rate Z n ω) := by
    intro ω m n hmn
    unfold nonExplosionFiniteLaplaceProduct
    dsimp only
    rw [← Finset.prod_range_mul_prod_Ico _ (by omega : m+1 ≤ n+1)]
    exact mul_le_of_le_one_right' (Finset.prod_le_one fun k _ => (hfact _).2)
  have hlimW : Tendsto (fun n => ∫⁻ ω,
      nonExplosionLaplaceWeight θ (nonExplosionPartialTime (sourceCtmcHolding Z A) n ω) ∂C.measure)
      atTop (𝓝 (∫⁻ ω, nonExplosionLaplaceWeight θ (Tinf ω) ∂C.measure)) := by
    have hi : (∫⁻ ω, nonExplosionLaplaceWeight θ (Tinf ω) ∂C.measure) =
        ⨅ n, ∫⁻ ω, nonExplosionLaplaceWeight θ
          (nonExplosionPartialTime (sourceCtmcHolding Z A) n ω) ∂C.measure := by
      simp_rw [Tinf, ← nonExplosionLaplaceWeight_iInf_partialTime θ hθ]
      exact lintegral_iInf (fun n => hWm n) (fun m n hmn ω => hWanti ω hmn)
        (by rw [← lt_top_iff_ne_top]; exact lt_of_le_of_lt (lintegral_mono fun ω =>
          nonExplosionLaplaceWeight_le_one θ hθ.le _) (by simp))
    rw [hi]
    exact tendsto_atTop_iInf (fun m n hmn => lintegral_mono fun ω => hWanti ω hmn)
  have hlimQ : Tendsto (fun n => ∫⁻ ω, nonExplosionFiniteLaplaceProduct θ rate Z n ω ∂C.measure)
      atTop (𝓝 (∫⁻ ω, nonExplosionRateLaplaceProduct θ (fun k => rate (Z k ω)) ∂C.measure)) := by
    have hi : (∫⁻ ω, nonExplosionRateLaplaceProduct θ (fun k => rate (Z k ω)) ∂C.measure) =
        ⨅ n, ∫⁻ ω, nonExplosionFiniteLaplaceProduct θ rate Z n ω ∂C.measure := by
      simp_rw [← nonExplosion_prefixProduct_iInf_eq_rateLaplaceProduct θ hθ rate Z hr]
      exact lintegral_iInf (fun n => hQm n) (fun m n hmn ω => hQanti ω hmn)
        (by rw [← lt_top_iff_ne_top]; exact lt_of_le_of_lt (lintegral_mono fun ω =>
          Finset.prod_le_one fun k _ => (hfact _).2) (by simp))
    rw [hi]
    exact tendsto_atTop_iInf (fun m n hmn => lintegral_mono fun ω => hQanti ω hmn)
  refine ⟨fun n => ?_, ?_, hlimQ, sourceCtmc_infinite_transform C.measure Z hZ A hA rate hr
    hlaw hiA hZA θ hθ⟩
  · rw [lintegral_congr_ae (hw n), hfin n]; rfl
  · simpa only [lintegral_congr_ae (hw _)] using hlimW

/-- ch-poisson.tex 1530–1533 (displayed infinite transform). -/
theorem source_nonexpl_proof_infinite_transform (C : SourceMarkovProcess Ω S)
    (A : S × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q)) (rate : S → ℝ) (hr : ∀ s, 0 < rate s)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) C.measure)
    (hiA : iIndepFun A C.measure) (hZA : IndepFun C.trajectory (fun ω q => A q ω) C.measure)
    (θ : ℝ) (hθ : 0 < θ) :
    (∫⁻ ω, nonExplosionLaplaceWeight θ
      (nonExplosionTotalTime (sourceCtmcHolding (fun k ω => C.trajectory ω k) A) ω) ∂C.measure) =
      ∫⁻ ω, nonExplosionRateLaplaceProduct θ (fun k => rate (C.trajectory ω k)) ∂C.measure := by
  letI := C.probability
  exact sourceCtmc_infinite_transform C.measure _
    (fun k => (measurable_pi_apply k).comp C.measurable_trajectory) A hA rate hr hlaw hiA hZA θ hθ

/-- ch-poisson.tex 1534–1536. For `a_k ≥ 0` and `θ > 0`, the partial products
`∏_{k<n}(1+θa_k)` converge (to a finite limit) iff `∑ θ a_k` converges, iff
`∑ a_k` converges. -/
theorem source_product_converges_iff_sum (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) (θ : ℝ) (hθ : 0 < θ) :
    ((∃ L : ℝ, Tendsto (fun n => ∏ k ∈ Finset.range n, (1 + θ * a k)) atTop (𝓝 L)) ↔
      Summable (fun k => θ * a k)) ∧
    (Summable (fun k => θ * a k) ↔ Summable a) := by
  classical
  have hb : ∀ k, 0 ≤ θ * a k := fun k => mul_nonneg hθ.le (ha k)
  have hmono : Monotone (fun n => ∏ k ∈ Finset.range n, (1 + θ * a k)) := by
    intro m n hmn
    dsimp only
    rw [← Finset.prod_range_mul_prod_Ico _ hmn]
    have h1 : 1 ≤ ∏ k ∈ Finset.Ico m n, (1 + θ * a k) :=
      Finset.one_le_prod₀ fun k _ => by linarith [hb k]
    have h0 : 0 ≤ ∏ k ∈ Finset.range m, (1 + θ * a k) :=
      Finset.prod_nonneg fun k _ => by linarith [hb k]
    nlinarith
  refine ⟨⟨?_, ?_⟩, summable_mul_left_iff hθ.ne'⟩
  · rintro ⟨L, hL⟩
    refine summable_of_sum_range_le hb (c := L) fun n => ?_
    have h1 := one_add_sum_le_prod_one_add (fun k => θ * a k) hb (Finset.range n)
    have h2 := hmono.ge_of_tendsto hL n
    linarith
  · intro hs
    refine ⟨_, tendsto_atTop_ciSup hmono ⟨Real.exp (∑' k, θ * a k), ?_⟩⟩
    rintro _ ⟨n, rfl⟩
    exact (finite_product_one_add_le_exp_sum (fun k => θ * a k) hb (Finset.range n)).trans
      (Real.exp_le_exp.2 (hs.sum_le_tsum _ fun k _ => hb k))

/-- ch-poisson.tex 1537–1541.
`𝔼(e^{-θT_∞} 1_{T_∞<∞}) = 𝔼(∏_k (1+θ/λ(Z_k))^{-1} 1_{∑_k 1/λ(Z_k) < ∞})`. -/
theorem source_nonexpl_proof_finite_restricted_transform (C : SourceMarkovProcess Ω S)
    (A : S × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q)) (rate : S → ℝ) (hr : ∀ s, 0 < rate s)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) C.measure)
    (hiA : iIndepFun A C.measure) (hZA : IndepFun C.trajectory (fun ω q => A q ω) C.measure)
    (θ : ℝ) (hθ : 0 < θ) :
    let Z : ℕ → Ω → S := fun k ω => C.trajectory ω k
    let Tinf : Ω → ℝ≥0∞ := nonExplosionTotalTime (sourceCtmcHolding Z A)
    (∫⁻ ω, {ω | Tinf ω ≠ ∞}.indicator (fun ω => nonExplosionLaplaceWeight θ (Tinf ω)) ω
        ∂C.measure) =
      ∫⁻ ω, {ω | (∑' k, ENNReal.ofReal (1 / rate (Z k ω))) ≠ ∞}.indicator
        (fun ω => nonExplosionRateLaplaceProduct θ (fun k => rate (Z k ω))) ω ∂C.measure := by
  intro Z Tinf
  have h1 : (fun ω => {ω | Tinf ω ≠ ∞}.indicator (fun ω => nonExplosionLaplaceWeight θ (Tinf ω)) ω)
      = fun ω => nonExplosionLaplaceWeight θ (Tinf ω) := by
    funext ω
    by_cases h : Tinf ω = ∞
    · rw [Set.indicator_of_notMem (by simpa using h)]
      simp [nonExplosionLaplaceWeight, h]
    · rw [Set.indicator_of_mem (by simpa using h)]
  have h2 : (fun ω => {ω | (∑' k, ENNReal.ofReal (1 / rate (Z k ω))) ≠ ∞}.indicator
        (fun ω => nonExplosionRateLaplaceProduct θ (fun k => rate (Z k ω))) ω) =
      fun ω => nonExplosionRateLaplaceProduct θ (fun k => rate (Z k ω)) := by
    funext ω
    by_cases h : (∑' k, ENNReal.ofReal (1 / rate (Z k ω))) = ∞
    · rw [Set.indicator_of_notMem (by simpa using h)]
      have hns : ¬ Summable (fun k => 1 / rate (Z k ω)) := fun hs =>
        ((sourceCtmc_reciprocal_tsum_ne_top_iff rate hr (fun k => Z k ω)).2 hs) h
      exact (nonExplosionRateLaplaceProduct_eq_zero_of_nonsummable _ (fun i => hr _) θ hθ hns).symm
    · rw [Set.indicator_of_mem (by simpa using h)]
  rw [h1, h2]
  exact source_nonexpl_proof_infinite_transform C A hA rate hr hlaw hiA hZA θ hθ

theorem source_totalTime_measurable (C : SourceMarkovProcess Ω S) (A : S × ℕ → Ω → ℝ)
    (hA : ∀ q, Measurable (A q)) :
    Measurable (nonExplosionTotalTime (sourceCtmcHolding (fun k ω => C.trajectory ω k) A)) := by
  have hZ (k : ℕ) : Measurable (fun ω => C.trajectory ω k) :=
    (measurable_pi_apply k).comp C.measurable_trajectory
  unfold nonExplosionTotalTime nonExplosionPartialTime
  exact Measurable.iSup (fun n => Finset.measurable_sum _
    (fun k _ => sourceCtmcHolding_measurable _ hZ A hA k))

/-- A full-measure (not necessarily measurable) event has probability one. -/
theorem source_measure_eq_one_of_ae {P : Measure Ω} [IsProbabilityMeasure P] {s : Set Ω}
    (h : ∀ᵐ ω ∂P, ω ∈ s) : P s = 1 := by
  have hc : P sᶜ = 0 := h
  have := measure_univ_le_add_compl (μ := P) s
  rw [hc, add_zero, measure_univ] at this
  exact le_antisymm prob_le_one this

section CaseAnalysis
local instance : DecidableEq S := Classical.decEq S

/-- ch-poisson.tex 1542–1553. Both `e^{-θT_∞}` and `∏_k (1+θ/λ(Z_k))^{-1}` are
nonincreasing in `θ`; as `θ ↘ 0` their expectations tend to `ℙ(T_∞<∞)` and
`ℙ(∑_n 1/λ(Z_n)<∞)` respectively, which are therefore equal. If `λ` is
bounded, `∑_n 1/λ(Z_n)` diverges (everywhere). It diverges on
`A = {∑_n 1_{Z_n=Z_0} = ∞}`, and if `Loi(Z_0)` charges only recurrent states
then `ℙ(A)=1` and `ℙ(∑_n 1/λ(Z_n)=∞)=1`. -/
theorem source_nonexpl_proof_zero_limit_and_cases (C : SourceMarkovProcess Ω S)
    (A : S × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q)) (rate : S → ℝ) (hr : ∀ s, 0 < rate s)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) C.measure)
    (hiA : iIndepFun A C.measure) (hZA : IndepFun C.trajectory (fun ω q => A q ω) C.measure) :
    let Z : ℕ → Ω → S := fun k ω => C.trajectory ω k
    let Tinf : Ω → ℝ≥0∞ := nonExplosionTotalTime (sourceCtmcHolding Z A)
    let Srec : Ω → ℝ≥0∞ := fun ω => ∑' k, ENNReal.ofReal (1 / rate (Z k ω))
    (∀ θ θ' : ℝ, 0 < θ → θ ≤ θ' →
      (∀ t, nonExplosionLaplaceWeight θ' t ≤ nonExplosionLaplaceWeight θ t) ∧
      (∀ ω, nonExplosionRateLaplaceProduct θ' (fun k => rate (Z k ω)) ≤
        nonExplosionRateLaplaceProduct θ (fun k => rate (Z k ω)))) ∧
    Tendsto (fun θ => ∫⁻ ω, nonExplosionLaplaceWeight θ (Tinf ω) ∂C.measure) (𝓝[>] 0)
      (𝓝 (C.measure {ω | Tinf ω ≠ ∞})) ∧
    Tendsto (fun θ => ∫⁻ ω, nonExplosionRateLaplaceProduct θ (fun k => rate (Z k ω)) ∂C.measure)
      (𝓝[>] 0) (𝓝 (C.measure {ω | Srec ω ≠ ∞})) ∧
    C.measure {ω | Tinf ω ≠ ∞} = C.measure {ω | Srec ω ≠ ∞} ∧
    ((∃ c : ℝ, ∀ s, rate s ≤ c) → ∀ ω, Srec ω = ∞) ∧
    (∀ ω, pathVisitCount (Z 0 ω) (fun n => Z n ω) = ⊤ → Srec ω = ∞) ∧
    ((∀ s, C.initialLaw s ≠ 0 → sourceStateRecurrent C.transition C.transition_row_sum s) →
      C.measure {ω | pathVisitCount (Z 0 ω) (fun n => Z n ω) = ⊤} = 1 ∧
      C.measure {ω | Srec ω = ∞} = 1) := by
  intro Z Tinf Srec
  letI := C.probability
  have hZ (k : ℕ) : Measurable (Z k) := (measurable_pi_apply k).comp C.measurable_trajectory
  have hTm : Measurable Tinf := source_totalTime_measurable C A hA
  have hiff (ω : Ω) : Srec ω ≠ ∞ ↔ Summable (fun k => 1 / rate (Z k ω)) :=
    sourceCtmc_reciprocal_tsum_ne_top_iff rate hr (fun k => Z k ω)
  have hfact (θ : ℝ) (hθ : 0 < θ) (s : S) := nonExplosionLaplaceFactor_le_one θ (rate s) hθ (hr s)
  have hprobeq : C.measure {ω | Tinf ω ≠ ∞} = C.measure {ω | Srec ω ≠ ∞} := by
    have h := sourceCtmc_finite_probability C.measure Z hZ A hA rate hr hlaw hiA hZA
    have hset : {ω | Srec ω ≠ ∞} = {ω | Summable (fun k => 1 / rate (Z k ω))} := by
      ext ω; exact hiff ω
    rw [hset]; exact h
  -- limit of the Laplace weight expectation
  have hlimW : Tendsto (fun θ => ∫⁻ ω, nonExplosionLaplaceWeight θ (Tinf ω) ∂C.measure) (𝓝[>] 0)
      (𝓝 (C.measure {ω | Tinf ω ≠ ∞})) := by
    have hms : MeasurableSet {ω | Tinf ω ≠ ∞} := ((measurableSet_singleton ∞).preimage hTm).compl
    rw [← lintegral_indicator_one hms]
    refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun θ => (sourceCtmc_laplaceWeight_measurable θ).comp hTm)
      (eventually_nhdsWithin_of_forall fun θ (hθ : 0 < θ) => ae_of_all _ fun ω =>
        nonExplosionLaplaceWeight_le_one θ hθ.le _) (by simp) (ae_of_all _ fun ω => ?_)
    by_cases h : Tinf ω = ∞
    · simp only [nonExplosionLaplaceWeight, h, ite_true]
      rw [Set.indicator_of_notMem (by simp [h])]
      exact tendsto_const_nhds
    · simp only [nonExplosionLaplaceWeight, h, ite_false]
      rw [Set.indicator_of_mem (by simpa using h), Pi.one_apply]
      have hc : Continuous (fun θ : ℝ => ENNReal.ofReal (Real.exp (-θ * (Tinf ω).toReal))) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
      simpa using this
  have hmono : ∀ θ θ' : ℝ, 0 < θ → θ ≤ θ' →
      (∀ t, nonExplosionLaplaceWeight θ' t ≤ nonExplosionLaplaceWeight θ t) ∧
      (∀ ω, nonExplosionRateLaplaceProduct θ' (fun k => rate (Z k ω)) ≤
        nonExplosionRateLaplaceProduct θ (fun k => rate (Z k ω))) := by
    intro θ θ' hθ hθθ'
    refine ⟨fun t => ?_, fun ω => ?_⟩
    · by_cases h : t = ∞
      · simp [nonExplosionLaplaceWeight, h]
      · simp only [nonExplosionLaplaceWeight, h, ite_false]
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.2
        have := ENNReal.toReal_nonneg (a := t)
        nlinarith
    · unfold nonExplosionRateLaplaceProduct
      rw [ENNReal.tprod_eq_iInf_prod (fun i => (hfact θ' (hθ.trans_le hθθ') _).2),
        ENNReal.tprod_eq_iInf_prod (fun i => (hfact θ hθ _).2)]
      refine iInf_mono fun s => Finset.prod_le_prod fun i _ => ENNReal.ofReal_le_ofReal ?_
      have h1 : 0 < θ / rate (Z i ω) := div_pos hθ (hr _)
      have h2 : θ / rate (Z i ω) ≤ θ' / rate (Z i ω) := div_le_div_of_nonneg_right hθθ' (hr _).le
      exact inv_anti₀ (by linarith) (by linarith)
  refine ⟨hmono, hlimW, ?_, hprobeq, ?_, ?_, ?_⟩
  · rw [← hprobeq]
    refine hlimW.congr' (eventually_nhdsWithin_of_forall fun θ (hθ : 0 < θ) => ?_)
    exact sourceCtmc_infinite_transform C.measure Z hZ A hA rate hr hlaw hiA hZA θ hθ
  · intro hb ω
    obtain ⟨c, hc, hb'⟩ := source_rate_bound_pos rate hb
    by_contra h
    exact reciprocal_jump_rates_not_summable_of_bounded rate (fun k => Z k ω) c hc hr hb'
      (by simpa only [one_div] using (hiff ω).1 h)
  · intro ω hω
    by_contra h
    exact reciprocal_rates_not_summable_of_infinite_visits rate (fun k => Z k ω) (Z 0 ω) (hr _)
      (infiniteVisitSet_of_pathInfiniteVisits _ _ hω) (by simpa only [one_div] using (hiff ω).1 h)
  · intro hrec
    have hA1 := sourceCtmc_recurrent_initial_infinite_visits C hrec
    refine ⟨source_measure_eq_one_of_ae hA1, source_measure_eq_one_of_ae ?_⟩
    filter_upwards [sourceCtmc_recurrent_initial_reciprocal_divergence C hrec rate hr] with ω hω
    by_contra h
    exact hω ((hiff ω).1 h)

end CaseAnalysis

/-- ch-poisson.tex 1559–1568 (remark). Case `E=ℕ`, `P(z,·)=δ_{z+1}`,
`Loi(Z_0)=δ_0`: almost surely `Z_n=n` for all `n`, so `∑_n 1/λ(Z_n) = ∑_n 1/λ(n)`
is deterministic; `T_∞ = ∑_{n≥1} E_n^{(n-1)}` (Lean index `A (n,n)` is the source
`E_{n+1}^{(n)}`), these clocks are independent with `E_n^{(n-1)} ∼ Exp(λ(n-1))`;
and the non-explosion criterion yields the zero–one law
`ℙ(T_∞=∞) ∈ {0,1}`, equal to `1` iff `∑_n 1/λ(n) = ∞`. -/
theorem source_nonexpl_remark_zero_one (C : SourceMarkovProcess Ω ℕ)
    (hK : C.transition = sourcePoissonShiftKernel) (h0 : C.initialLaw 0 = 1)
    (A : ℕ × ℕ → Ω → ℝ) (hA : ∀ q, Measurable (A q)) (rate : ℕ → ℝ) (hr : ∀ s, 0 < rate s)
    (hlaw : ∀ q, HasLaw (A q) (expMeasure (rate q.1)) C.measure)
    (hiA : iIndepFun A C.measure) (hZA : IndepFun C.trajectory (fun ω q => A q ω) C.measure) :
    let Z : ℕ → Ω → ℕ := fun k ω => C.trajectory ω k
    let Tinf : Ω → ℝ≥0∞ := nonExplosionTotalTime (sourceCtmcHolding Z A)
    (∀ᵐ ω ∂C.measure, ∀ n, Z n ω = n) ∧
    (∀ᵐ ω ∂C.measure, (∑' k, ENNReal.ofReal (1 / rate (Z k ω))) =
      ∑' k, ENNReal.ofReal (1 / rate k)) ∧
    (∀ᵐ ω ∂C.measure, Tinf ω = ∑' n, ENNReal.ofReal (A (n, n) ω)) ∧
    iIndepFun (fun n => A (n, n)) C.measure ∧
    (∀ n, HasLaw (A (n, n)) (expMeasure (rate n)) C.measure) ∧
    C.measure {ω | Tinf ω = ∞} =
      if (∑' k, ENNReal.ofReal (1 / rate k)) = ∞ then 1 else 0 := by
  intro Z Tinf
  letI := C.probability
  have hZ0 : ∀ᵐ ω ∂C.measure, Z 0 ω = 0 := by
    have h1 : C.measure {ω | C.trajectory ω 0 = 0} = 1 := (C.initial_atom 0).trans h0
    have hm : MeasurableSet {ω | C.trajectory ω 0 = 0} :=
      (measurableSet_singleton 0).preimage ((measurable_pi_apply 0).comp C.measurable_trajectory)
    have hc : C.measure {ω | C.trajectory ω 0 = 0}ᶜ = 0 := by
      rw [prob_compl_eq_one_sub (μ := C.measure) hm, h1, tsub_self]
    exact ae_iff.2 hc
  have hZn : ∀ᵐ ω ∂C.measure, ∀ n, Z n ω = n := by
    filter_upwards [hZ0, sourceMarkovProcess_estimP_positive_edges_ae C] with ω h0 he
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      have := he n
      rw [hK] at this
      change 0 < sourcePoissonShiftKernel (Z n ω) (Z (n+1) ω) at this
      unfold sourcePoissonShiftKernel at this
      by_contra hne
      rw [if_neg (by rw [ih]; exact hne)] at this
      exact lt_irrefl _ this
  have hpos := sourceCtmc_waits_positive_ae C.measure Z A rate hr hlaw
  have hT : ∀ᵐ ω ∂C.measure, Tinf ω = ∑' n, ENNReal.ofReal (A (n, n) ω) := by
    filter_upwards [hZn] with ω hω
    rw [ENNReal.tsum_eq_iSup_nat' (tendsto_add_atTop_nat 1)]
    unfold Tinf nonExplosionTotalTime nonExplosionPartialTime sourceCtmcHolding sourceCtmcWait
    simp only [hω]
  have hS : ∀ᵐ ω ∂C.measure, (∑' k, ENNReal.ofReal (1 / rate (Z k ω))) =
      ∑' k, ENNReal.ofReal (1 / rate k) := by
    filter_upwards [hZn] with ω hω
    simp only [hω]
  refine ⟨hZn, hS, hT, hiA.precomp (fun m n h => congrArg Prod.fst h), fun n => hlaw (n, n), ?_⟩
  have hcrit := (source_nonexpl_theorem C A hA rate hr hlaw hiA hZA).2.1
  change C.measure {ω | Tinf ω = ∞} = _ at hcrit
  rw [hcrit, measure_congr (show {ω | (∑' k, ENNReal.ofReal (1 / rate (Z k ω))) = ∞}
      =ᵐ[C.measure] {ω | (∑' k, ENNReal.ofReal (1 / rate k)) = ∞} by
    filter_upwards [hS] with ω hω
    change ((∑' k, ENNReal.ofReal (1 / rate (Z k ω))) = ∞) = _
    rw [hω])]
  split_ifs with h
  · rw [show {ω : Ω | (∑' k, ENNReal.ofReal (1 / rate k)) = ∞} = Set.univ from
      Set.eq_univ_of_forall fun ω => h, measure_univ]
  · rw [show {ω : Ω | (∑' k, ENNReal.ofReal (1 / rate k)) = ∞} = ∅ from
      Set.eq_empty_of_forall_notMem fun ω hω => h hω, measure_empty]

end ProSto.Poisson
