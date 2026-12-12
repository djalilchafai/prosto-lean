import ProSto.Poisson.BernoulliPoissonFullSourceTheorem
import ProSto.Poisson.BernoulliPoissonSourceBinomialLimit
import ProSto.Poisson.GeoExpFullSourceTheorem
import ProSto.Poisson.PpsCharacterizationCountingToIncrements

/-!
# Poisson process as a limit of Bernoulli processes (ch-poisson.tex 1023–1097)

Source indexing `n ≥ 1` is used literally: `n p_n → λ`, observation times
`⌊t n⌋`. (The accepted array theorem `bernoulli_poisson_full_source_theorem`
uses array index `n` for source index `n+1`; here we reindex back.)

* 1023–1029: the `geoexp` contraction of geometric spacings to `Exp(λ)` and
  `Bin(n,p_n) → Poi(λ)` when `n p_n → λ > 0`.
* 1069–1070 (table row) and 1091–1095: `⌊tn⌋/n → t`, `⌊tn⌋ p_n → λt`, and
  `Bin(⌊tn⌋, p_n) → Poi(λt)` for every `t ≥ 0`.
* 1078–1085, theorem `th:ber-poi`, for every simple Poisson process `N`
  (property (i) of `pps-carac`), any probability spaces for the `B^{(n)}`.
* 1089–1090: the literal claim “`Bin(r_n,p_n) → Poi(μ)` if `r_n p_n → μ`” is
  FALSE without `r_n → ∞` (counterexample `r_n = 1`, `p_n = 1/2`); the
  corrected statement adds `r_n → ∞` (with `μ > 0`).
* 1095–1097: independent stationary binomial increments of `B^{(n)}` on the
  floor grid and independent stationary Poisson increments of `N`.
-/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal ProbabilityTheory
noncomputable section
namespace ProSto.Poisson

/-- Lines 1091–1093: `r_n = ⌊tn⌋` satisfies `r_n/n → t`, hence
`r_n p_n → λt` when `n p_n → λ`. -/
theorem source_floor_grid_rates (t : ℝ) (ht : 0 ≤ t) (p : ℕ → unitInterval) (rate : ℝ)
    (hp : Tendsto (fun n : ℕ => (n : ℝ) * (p n : ℝ)) atTop (𝓝 rate)) :
    Tendsto (fun n : ℕ => (⌊t * n⌋₊ : ℝ) / n) atTop (𝓝 t) ∧
    Tendsto (fun n : ℕ => (⌊t * n⌋₊ : ℝ) * (p n : ℝ)) atTop (𝓝 (rate * t)) := by
  have h1 : Tendsto (fun n : ℕ => (⌊t * n⌋₊ : ℝ) / n) atTop (𝓝 t) := by
    have h := sourceBernoulliFloorTime_ratio t ht
    rw [← tendsto_add_atTop_iff_nat 1]
    simpa [sourceBernoulliFloorTime] using h
  refine ⟨h1, ?_⟩
  have h2 := h1.mul hp
  rw [show rate * t = t * rate by ring]
  apply h2.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- Lines 1069–1070 and 1093–1095: `Bin(⌊tn⌋, p_n) → Poi(λt)` for every
`t ≥ 0` when `n p_n → λ > 0`. -/
theorem source_floor_binomial_poisson_limit (t : ℝ) (ht : 0 ≤ t) (p : ℕ → unitInterval)
    (rate : ℝ) (hr : 0 < rate)
    (hp : Tendsto (fun n : ℕ => (n : ℝ) * (p n : ℝ)) atTop (𝓝 rate)) :
    Tendsto (fun n : ℕ => (Bin(⌊t * n⌋₊, p n)).toProbabilityMeasure) atTop
      (𝓝 (poissonMeasure (Real.toNNReal (rate * t))).toProbabilityMeasure) := by
  rcases ht.eq_or_lt with h0 | htpos
  · subst h0
    have hb : ∀ n : ℕ, (Bin(⌊(0 : ℝ) * n⌋₊, p n)).toProbabilityMeasure =
        (poissonMeasure (Real.toNNReal (rate * 0))).toProbabilityMeasure := by
      intro n
      apply Subtype.ext
      have hP0 : poissonMeasure 0 = Measure.dirac 0 := by
        rw [Measure.ext_iff_singleton]
        intro m
        rw [poissonMeasure_singleton]
        cases m <;> simp
      simp [binomial_zero, hP0]
    simp only [hb]
    exact tendsto_const_nhds
  · have hrt := (source_floor_grid_rates t ht p rate hp).2
    have hinf : Tendsto (fun n : ℕ => ⌊t * n⌋₊) atTop atTop := by
      exact tendsto_nat_floor_atTop.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop htpos)
    exact sourceRareEvent_binomial_weak_limit (fun n => ⌊t * n⌋₊) p (rate * t)
      (mul_pos hr htpos) hinf hrt

/-- Lines 1023–1029: the `geoexp` contraction (geometric spacings scaled by
`1/n` converge to `Exp(λ)`, reindexed as in the accepted lemma) and
`Bin(n,p_n) → Poi(λ)` when `n p_n → λ > 0`. -/
theorem source_bernoulli_poisson_heuristics (p : ℕ → unitInterval) (rate : ℝ) (hr : 0 < rate)
    (hp : Tendsto (fun n : ℕ => (n : ℝ) * (p n : ℝ)) atTop (𝓝 rate)) :
    ((∀ n, (0 : ℝ) < p n) → (∀ n, (p n : ℝ) < 1) →
      Tendsto (fun n : ℕ => (sourceScaledPositiveGeometric (p (n+1)) (n+1)).toProbabilityMeasure)
        atTop (𝓝 (sourceExponentialProbabilityLaw rate hr))) ∧
    Tendsto (fun n : ℕ => (Bin(n, p n)).toProbabilityMeasure) atTop
      (𝓝 (poissonMeasure (Real.toNNReal rate)).toProbabilityMeasure) := by
  refine ⟨fun h0 h1 => ?_, ?_⟩
  · apply (geoexp_full_source_theorem.{0}).1 (fun n => p (n+1)) (fun n => h0 _) (fun n => h1 _) rate hr
    have := (tendsto_add_atTop_iff_nat 1).mpr hp
    simpa using this
  · have h := source_floor_binomial_poisson_limit 1 zero_le_one p rate hr hp
    simpa only [one_mul, mul_one, Nat.floor_natCast] using h

/-- Lines 1089–1090, literal reading: FALSE. With `r_n = 1` and `p_n = 1/2`,
`r_n p_n → 1/2` but `Bin(1,1/2)` does not converge to `Poi(1/2)`. -/
theorem source_binomial_poisson_literal_counterexample :
    let p : ℕ → unitInterval := fun _ => ⟨1/2, by norm_num, by norm_num⟩
    Tendsto (fun n : ℕ => ((1 : ℕ) : ℝ) * (p n : ℝ)) atTop (𝓝 (1/2)) ∧
    ¬ Tendsto (fun n : ℕ => (Bin(1, p n)).toProbabilityMeasure) atTop
      (𝓝 (poissonMeasure (Real.toNNReal (1/2))).toProbabilityMeasure) := by
  intro p
  refine ⟨by simp [p], fun h => ?_⟩
  have h' : Tendsto (fun _ : ℕ => (Bin(1, (⟨1/2, by norm_num, by norm_num⟩ : unitInterval))).toProbabilityMeasure)
      atTop (𝓝 (poissonMeasure (Real.toNNReal (1/2))).toProbabilityMeasure) := h
  have heq := tendsto_nhds_unique tendsto_const_nhds h'
  have hm := congrArg (fun μ : ProbabilityMeasure ℕ => (μ : Measure ℕ).real {0}) heq
  simp only [Measure.toProbabilityMeasure, ProbabilityMeasure.coe_mk] at hm
  rw [binomial_real_singleton, poissonMeasure_real_singleton] at hm
  simp at hm
  have hlt : (1 : ℝ) / 2 < Real.exp (-(1/2)) := by
    have := Real.add_one_lt_exp (show (-(1/2) : ℝ) ≠ 0 by norm_num)
    linarith
  norm_num at hm hlt
  linarith

/-- Lines 1089–1090, corrected: `Bin(r_n,p_n) → Poi(μ)` if `r_n → ∞` and
`r_n p_n → μ > 0`. -/
theorem source_binomial_poisson_corrected (r : ℕ → ℕ) (p : ℕ → unitInterval) (μ : ℝ)
    (hμ : 0 < μ) (hr : Tendsto r atTop atTop)
    (hm : Tendsto (fun n => (r n : ℝ) * (p n : ℝ)) atTop (𝓝 μ)) :
    Tendsto (fun n => (Bin(r n, p n)).toProbabilityMeasure) atTop
      (𝓝 (poissonMeasure (Real.toNNReal μ)).toProbabilityMeasure) :=
  sourceRareEvent_binomial_weak_limit r p μ hμ hr hm

/-- Lines 1078–1085, theorem `th:ber-poi`: for `n ≥ 1` let `B^{(n)}` be a
Bernoulli process issued from `0` with parameter `p_n ∈ [0,1]`
(`B^{(n)}_m = Y^{(n)}_1+⋯+Y^{(n)}_m`, `Y^{(n)}` iid `Bin(1,p_n)` on any
probability space), with `n p_n → λ > 0`. For every simple Poisson process `N`
issued from `0` with intensity `λ` and all reals `0 ≤ t_1 ≤ ⋯ ≤ t_k`, the law of
`(B^{(n)}_{⌊t_1 n⌋}, …, B^{(n)}_{⌊t_k n⌋})` converges to that of
`(N_{t_1}, …, N_{t_k})`. -/
theorem source_bernoulli_poisson_theorem
    {Ωn : ℕ → Type*} [∀ n, MeasurableSpace (Ωn n)]
    (Pn : ∀ n, Measure (Ωn n)) [∀ n, IsProbabilityMeasure (Pn n)]
    (Y : ∀ n, ℕ → Ωn n → ℕ) (hY : ∀ n i, Measurable (Y n i))
    (p : ℕ → unitInterval)
    (hYlaw : ∀ n i, HasLaw (Y n i) (Ber(1, 0, p n)) (Pn n))
    (hYi : ∀ n, iIndepFun (Y n) (Pn n))
    (rate : ℝ) (hr : 0 < rate)
    (hp : Tendsto (fun n : ℕ => (n : ℝ) * (p n : ℝ)) atTop (𝓝 rate))
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (N : Ω → ℝ → ℕ) (hN : PpsSourceCounting Q N rate)
    {k : ℕ} (t : Fin k → ℝ) (ht0 : ∀ i, 0 ≤ t i) (ht : Monotone t) :
    Tendsto (fun n => ((Pn n).map (fun ω (i : Fin k) =>
      sourceBernoulliCount (Y n) ⌊t i * n⌋₊ ω)).toProbabilityMeasure)
      atTop (𝓝 (Q.map (fun ω (i : Fin k) => N ω (t i))).toProbabilityMeasure) := by
  obtain ⟨E, hE, hElaw, hEi, hrep⟩ := hN
  have hp' : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (p (n+1) : ℝ)) atTop (𝓝 rate) := by
    have := (tendsto_add_atTop_iff_nat 1).mpr hp
    simpa using this
  have h := bernoulli_poisson_full_source_theorem (fun n => Pn (n+1)) (fun n => Y (n+1))
    (fun n => hY (n+1)) (fun n => p (n+1)) (fun n => hYlaw (n+1)) (fun n => hYi (n+1))
    Q E hE rate hr hElaw hEi hp' t ht0 ht
  have hQ : (Q.map (fun ω (i : Fin k) => N ω (t i))).toProbabilityMeasure =
      (Q.map (fun ω (i : Fin k) => sourcePoissonCount (fun l => E l ω) (t i))).toProbabilityMeasure := by
    apply Subtype.ext
    apply Measure.map_congr
    filter_upwards [hrep] with ω hω
    funext i
    exact hω (t i) (ht0 i)
  rw [hQ, ← tendsto_add_atTop_iff_nat 1]
  simpa [sourceBernoulliFloorTime] using h

/-- Lines 1095–1097: on the floor grid the Bernoulli process has independent
stationary binomial increments (law of the observation vector = image of the
product of `Bin(⌊t_i n⌋ - ⌊t_{i-1} n⌋, p_n)`), while the simple Poisson process
has independent stationary Poisson increments. -/
theorem source_bernoulli_poisson_increment_structure
    {Ω' : Type*} [MeasurableSpace Ω'] (P : Measure Ω') [IsProbabilityMeasure P]
    (Y : ℕ → Ω' → ℕ) (hY : ∀ i, Measurable (Y i)) (q : unitInterval)
    (hYlaw : ∀ i, HasLaw (Y i) (Ber(1, 0, q)) P) (hYi : iIndepFun Y P)
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (N : Ω → ℝ → ℕ) (rate : ℝ) (hr : 0 < rate) (hN : PpsSourceCounting Q N rate)
    {k : ℕ} (a : Fin (k+1) → ℕ) (ha : Monotone a) (ha0 : a 0 = 0) :
    HasLaw (fun ω (i : Fin k) => sourceBernoulliCount Y (a i.succ) ω)
      ((Measure.pi (fun i : Fin k => Bin(a i.succ - a i.castSucc, q))).map sourceNatPrefixSum) P ∧
    PpsSourcePoissonIncrements Q N rate :=
  ⟨sourceIidBernoulli_grid_observation_law P Y hY q hYlaw hYi a ha ha0,
    pps_source_counting_implies_poisson_increments Q N rate hr hN⟩

end ProSto.Poisson
