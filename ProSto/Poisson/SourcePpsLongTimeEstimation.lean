import ProSto.Poisson.PpsLongTimeFullSourceTheorem
import ProSto.Poisson.PpsLongTimePoissonLGN
import ProSto.Poisson.PpsLongTimePoissonCharacteristic
import ProSto.Poisson.PoissonArrivalGammaLaw
import ProSto.Poisson.InsurancePoissonRuinDriftExponentialVariance
import ProSto.Poisson.PoissonBusParadoxCountVariance
import ProSto.Poisson.SourcePoissonNaturalPast
import ProSto.Poisson.ExponentialLawFromSurvival
import ProSto.Poisson.PpsCharacterizationSourceClauses
import ProSto.Basics.SourceIidLawOfLargeNumbersClt

/-!
# Long time: LLN, CLT, estimation of the intensity (ch-poisson.tex 964–1019)

* Bernoulli process (964–969): `B_n/n → p` a.s. and
  `√n (B_n/n - p) → N(0,p(1-p))` in law, for every `p ∈ [0,1]` (degenerate
  Gaussian `N(0,0)=δ₀` when `p ∈ {0,1}`).
* Theorem `pps-lgn-tlc` (971–978) for every process satisfying (i) of
  `pps-carac` (the definition of the simple Poisson process), and the printed
  proof (982–995): characteristic functions with `N_t ∼ Poi(λt)`; integer-part
  bracket, telescoping into iid `Poi(λ)` unit increments and LLN; alternative
  `N_{T_n} = n` with the LLN for the waits.
* Remark “Estimation de l'intensité” (998–1019): `T_n=E_1+⋯+E_n`,
  `E(T_n/n)=1/λ` (unbiased), `T_n/n → 1/λ` a.s.,
  `√n (T_n/n-1/λ) → N(0,1/λ²)`; `T_n ∼ Gamma(n,λ)` and the exact
  nonasymptotic confidence interval from the pivot `λT_n ∼ Gamma(n,1)`;
  `E(N_t/t)=λ` (unbiased), `N_t/t → λ` a.s., `N_t ∼ Poi(λt)` explicit, and a
  nonasymptotic confidence interval derived from its explicit mean/variance.
Convergence in law is weak convergence of the image probability measures.
-/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal ProbabilityTheory
noncomputable section
namespace ProSto.Poisson

/-! ## A CLT with an arbitrary (possibly zero) variance -/

/-- iid square-integrable real variables: `√n (S_n/n - m) → N(0, Var)`,
including the degenerate case `Var = 0` (limit `δ₀ = N(0,0)`). -/
theorem sourceIid_clt_with_variance {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : ℕ → Ω → ℝ)
    (hind : iIndepFun Y P) (hid : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (h2 : MemLp (Y 0) 2 P) :
    Tendsto (fun n : ℕ => (P.map (fun ω => Real.sqrt n *
        ((∑ i ∈ Finset.range n, Y i ω) / n - ∫ x, Y 0 x ∂P))).toProbabilityMeasure)
      atTop (𝓝 (gaussianReal 0 (Real.toNNReal Var[Y 0; P])).toProbabilityMeasure) := by
  set m := ∫ x, Y 0 x ∂P
  rcases (variance_nonneg (Y 0) P).eq_or_lt with h0 | hpos
  · -- degenerate case: every `Y i` is a.s. equal to `m`
    have hconst : ∀ i, Y i =ᵐ[P] fun _ => m := by
      intro i
      have hmi : MemLp (Y i) 2 P := (hid i).memLp_iff.mpr h2
      have hvi : Var[Y i; P] = 0 := ((hid i).variance_eq).trans h0.symm
      have hmean : ∫ x, Y i x ∂P = m := (hid i).integral_eq
      have := ae_eq_integral_of_variance_eq_zero hmi hvi
      rw [hmean] at this
      exact this
    have hall : ∀ᵐ ω ∂P, ∀ i, Y i ω = m := ae_all_iff.mpr hconst
    have hzero : ∀ n : ℕ, (fun ω => Real.sqrt n *
        ((∑ i ∈ Finset.range n, Y i ω) / n - m)) =ᵐ[P] fun _ => 0 := by
      intro n
      filter_upwards [hall] with ω hω
      simp only [hω, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        field_simp
        ring
    have hlim : (gaussianReal 0 (Real.toNNReal Var[Y 0; P])).toProbabilityMeasure =
        (P.map (fun _ : Ω => (0 : ℝ))).toProbabilityMeasure := by
      apply Subtype.ext
      simp [← h0, gaussianReal_zero_var, Measure.map_const]
    rw [hlim]
    apply tendsto_const_nhds.congr
    intro n
    apply Subtype.ext
    exact (Measure.map_congr (hzero n)).symm
  · set σ := Real.sqrt Var[Y 0; P]
    have hσ : 0 < σ := Real.sqrt_pos.mpr hpos
    have law : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) := HasLaw.id
    have clt := (ProSto.Basics.source_iid_central_limit P P (Y 0) Y h2 hind hid hpos
      (gaussianReal 0 1) id law).2.2
    have h := clt.continuous_comp (g := fun x : ℝ => σ * x) (continuous_const.mul continuous_id)
    have hfun : ∀ n : ℕ, (fun x : ℝ => σ * x) ∘
        (fun ω => Real.sqrt n / σ * ((∑ k ∈ Finset.range n, Y k ω) / n - m)) =
        fun ω => Real.sqrt n * ((∑ i ∈ Finset.range n, Y i ω) / n - m) := by
      intro n; funext ω
      simp only [Function.comp_apply]
      field_simp
    have hg : (gaussianReal 0 1).map ((fun x : ℝ => σ * x) ∘ id) =
        gaussianReal 0 (Real.toNNReal Var[Y 0; P]) := by
      rw [Function.comp_id, gaussianReal_map_const_mul]
      congr 1
      · ring
      · ext
        simp [σ, Real.sq_sqrt hpos.le, Real.coe_toNNReal _ hpos.le]
    have ht := h.tendsto
    have e1 : (fun n : ℕ => (P.map (fun ω => Real.sqrt n *
        ((∑ i ∈ Finset.range n, Y i ω) / n - m))).toProbabilityMeasure) =
        fun n : ℕ => (⟨P.map ((fun x : ℝ => σ * x) ∘
          (fun ω => Real.sqrt n / σ * ((∑ k ∈ Finset.range n, Y k ω) / n - m))),
          inferInstance⟩ : ProbabilityMeasure ℝ) := by
      funext n
      apply Subtype.ext
      simp only [hfun n]
      rfl
    have e2 : (gaussianReal 0 (Real.toNNReal Var[Y 0; P])).toProbabilityMeasure =
        (⟨(gaussianReal 0 1).map ((fun x : ℝ => σ * x) ∘ id), inferInstance⟩ :
          ProbabilityMeasure ℝ) := by
      apply Subtype.ext
      simp only [hg]
      rfl
    rw [e1, e2]
    exact ht

/-! ## Bernoulli process, lines 964–969 -/

theorem sourceBernoulli_mean_variance (p : unitInterval) :
    Integrable (id : ℝ → ℝ) (Ber((1 : ℝ), 0, p)) ∧ MemLp (id : ℝ → ℝ) 2 (Ber((1 : ℝ), 0, p)) ∧
    ∫ x, x ∂(Ber((1 : ℝ), 0, p)) = p ∧
    Var[id; Ber((1 : ℝ), 0, p)] = (p : ℝ) * (1 - p) := by
  have hi : Integrable (id : ℝ → ℝ) (Ber((1 : ℝ), 0, p)) := integrable_bernoulliMeasure _ _ _ _
  have h2 : MemLp (id : ℝ → ℝ) 2 (Ber((1 : ℝ), 0, p)) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr
      (integrable_bernoulliMeasure _ _ _ _)
  have hm : ∫ x, x ∂(Ber((1 : ℝ), 0, p)) = p := by
    rw [integral_bernoulliMeasure]; simp
  have hs : ∫ x, x^2 ∂(Ber((1 : ℝ), 0, p)) = p := by
    rw [integral_bernoulliMeasure]; simp
  refine ⟨hi, h2, hm, ?_⟩
  have : IsProbabilityMeasure (Ber((1 : ℝ), 0, p)) := by infer_instance
  rw [variance_eq_sub h2]
  simp only [id, Pi.pow_apply]
  rw [hs, hm]
  ring

/-- Lines 964–969: for the Bernoulli process `B_n = Y_1+⋯+Y_n`
(`Y` iid `Bin(1,p)=pδ₁+(1-p)δ₀`), `B_n/n → p` a.s. and
`√n (B_n/n - p) → N(0,p(1-p))` in law. -/
theorem source_bernoulli_process_lln_clt {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : ℕ → Ω → ℝ) (p : unitInterval)
    (hlaw : ∀ i, HasLaw (Y i) (Ber((1 : ℝ), 0, p)) P) (hind : iIndepFun Y P) :
    (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, Y i ω) / n) atTop (𝓝 p)) ∧
    Tendsto (fun n : ℕ => (P.map (fun ω => Real.sqrt n *
        ((∑ i ∈ Finset.range n, Y i ω) / n - p))).toProbabilityMeasure)
      atTop (𝓝 (gaussianReal 0 (Real.toNNReal ((p : ℝ) * (1 - p)))).toProbabilityMeasure) := by
  obtain ⟨hi, h2, hm, hv⟩ := sourceBernoulli_mean_variance p
  have hid : ∀ i, IdentDistrib (Y i) (Y 0) P P := fun i => (hlaw i).identDistrib (hlaw 0)
  have hmean : ∫ x, Y 0 x ∂P = p := ((hlaw 0).integral_eq).trans hm
  have hvar : Var[Y 0; P] = (p : ℝ) * (1 - p) := ((hlaw 0).variance_eq).trans hv
  refine ⟨?_, ?_⟩
  · have hl : ∀ k, IdentDistrib (Y k) (Y 0) P P := hid
    have h := ProSto.Basics.source_iid_strong_law_ae P P (Y 0) Y ((hlaw 0).integrable hi) hind hl
    simpa [hmean] using h
  · have h := sourceIid_clt_with_variance P Y hind hid ((hlaw 0).memLp h2)
    simpa [hmean, hvar] using h

/-! ## Theorem `pps-lgn-tlc`, lines 971–978 -/

/-- Lines 971–978: if `N` is a simple Poisson process issued from `0` with
intensity `λ` (property (i) of `pps-carac`: counting process of iid `Exp(λ)`
spacings), then `N_t/t → λ` a.s. and `√t (N_t/t - λ) → N(0,λ)` in law, as
`t → ∞` in `ℝ₊`. -/
theorem source_pps_lgn_tlc {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → ℝ → ℕ) (rate : ℝ) (hr : 0 < rate)
    (hI : PpsSourceCounting P N rate) :
    (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => (N ω t : ℝ) / (t : ℝ)) atTop (𝓝 rate)) ∧
    Tendsto (fun t : ℝ≥0 => (P.map (fun ω => Real.sqrt (t : ℝ) *
        ((N ω t : ℝ) / (t : ℝ) - rate))).toProbabilityMeasure)
      atTop (𝓝 (gaussianReal 0 (Real.toNNReal rate)).toProbabilityMeasure) := by
  obtain ⟨E, hE, hlaw, hind, hrep⟩ := hI
  have h := pps_lgn_tlc_full_source P E hE rate hr hlaw hind
  refine ⟨?_, ?_⟩
  · filter_upwards [h.1, hrep] with ω h1 h2
    refine h1.congr (fun t => ?_)
    rw [h2 t t.prop]
  · refine h.2.congr (fun t => ?_)
    apply Subtype.ext
    apply Measure.map_congr
    filter_upwards [hrep] with ω hω
    rw [hω t t.prop]

/-! ## Proof of `pps-lgn-tlc`, lines 982–995 -/

/-- Lines 982–984: the characteristic function route. For `t > 0`, the law of
`√t (N_t/t - λ)` is the centred scaled `Poi(λt)` law, its characteristic
function is `exp(λt(e^{iξ/√t}-1) - iξλt/√t)`, it tends to that of `N(0,λ)`,
and hence the law converges. -/
theorem source_pps_lgn_tlc_proof_charFun {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i)) (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) :
    (∀ t : ℝ, ∀ ht : 0 ≤ t, HasLaw (fun ω => sourcePoissonCount (fun i => E i ω) t)
      (poissonMeasure ⟨rate*t, mul_nonneg hr.le ht⟩) P) ∧
    (∀ t : ℝ≥0, 0 < t → P.map (sourcePoissonFluctuation E rate t) =
      (longTimePoissonFluctuationLaw rate t : Measure ℝ)) ∧
    (∀ t ξ : ℝ, 0 < t →
      charFun (centeredScaledPoissonLaw (rate * t) (Real.sqrt t)) ξ =
        Complex.exp ((rate * t : ℂ) * (Complex.exp ((ξ / Real.sqrt t) * Complex.I) - 1) -
          (((rate * t) / Real.sqrt t) * ξ) * Complex.I)) ∧
    (∀ ξ : ℝ, ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
      Tendsto (fun n => charFun (longTimePoissonFluctuationLaw rate (t n)) ξ) atTop
        (𝓝 (charFun (gaussianReal 0 (Real.toNNReal rate)) ξ))) ∧
    Tendsto (fun t : ℝ≥0 => (P.map (sourcePoissonFluctuation E rate t)).toProbabilityMeasure)
      atTop (𝓝 (gaussianReal 0 (Real.toNNReal rate)).toProbabilityMeasure) :=
  ⟨fun t ht => sourcePoisson_count_has_poisson_law P E hE rate hr hlaw hind t ht,
    fun t ht => sourcePoissonFluctuation_law P E hE rate hr hlaw hind t ht,
    fun t ξ ht => charFun_longTimePoissonFluctuationLaw rate t ξ hr.le ht,
    fun ξ t ht => tendsto_longTimePoisson_charFun_seq rate ξ hr.le t ht,
    sourcePoisson_count_centralLimit P E hE rate hr hlaw hind⟩

/-- Lines 984–992: the a.s. route under the hypotheses of `pps-carac` with
property (ii) (equivalently (i), by `pps-carac`): the bracket
`N_{⌊t⌋} ≤ N_t ≤ N_{⌊t⌋+1}`, the decomposition
`N_n = N_1+(N_2-N_1)+⋯+(N_n-N_{n-1})`, the unit increments are (pairwise)
independent `Poi(λ)`, hence `N_n/n → λ` a.s. by the LLN, and by bracketing
`N_t/t → λ` a.s. -/
theorem source_pps_lgn_tlc_proof_integer_part {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → ℝ → ℕ) (rate : ℝ) (hr : 0 < rate)
    (hzero : ∀ᵐ ω ∂P, N ω 0 = 0)
    (hmono : ∀ᵐ ω ∂P, ∀ s t : ℝ, 0 ≤ s → s ≤ t → N ω s ≤ N ω t)
    (hII : PpsSourcePoissonIncrements P N rate) :
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, N ω (⌊(t : ℝ)⌋₊ : ℝ) ≤ N ω t ∧ N ω t ≤ N ω ((⌊(t : ℝ)⌋₊ : ℝ) + 1)) ∧
    (∀ n : ℕ, ∀ ω, (N ω n : ℝ) =
      N ω 0 + ∑ k ∈ Finset.range n, ((N ω ((k : ℝ) + 1) : ℝ) - N ω k)) ∧
    (∀ k : ℕ, HasLaw (fun ω => (N ω ((k : ℝ) + 1) : ℝ) - N ω k)
      (realPoissonUnitLaw (Real.toNNReal rate)) P) ∧
    Pairwise (fun i j : ℕ => IndepFun (fun ω => (N ω ((i : ℝ) + 1) : ℝ) - N ω i)
      (fun ω => (N ω ((j : ℝ) + 1) : ℝ) - N ω j) P) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (N ω n : ℝ) / (n : ℝ)) atTop (𝓝 rate)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => (N ω t : ℝ) / (t : ℝ)) atTop (𝓝 rate)) := by
  -- real increment is a.s. the cast of the natural increment
  have hcast : ∀ k : ℕ, (fun ω => (N ω ((k : ℝ) + 1) : ℝ) - N ω k) =ᵐ[P]
      fun ω => ((N ω ((k : ℝ) + 1) - N ω k : ℕ) : ℝ) := by
    intro k
    filter_upwards [hmono] with ω hω
    rw [Nat.cast_sub (hω k (k+1) (by positivity) (by linarith))]
  have hlawk : ∀ k : ℕ, HasLaw (fun ω => (N ω ((k : ℝ) + 1) : ℝ) - N ω k)
      (realPoissonUnitLaw (Real.toNNReal rate)) P := by
    intro k
    have h := hII.2 k (k+1) (by positivity) (by linarith)
    have hc : HasLaw (Nat.cast : ℕ → ℝ) (realPoissonUnitLaw (Real.toNNReal rate))
        (poissonMeasure (Real.toNNReal (rate * ((k : ℝ) + 1 - k)))) := by
      refine ⟨by fun_prop, ?_⟩
      simp [realPoissonUnitLaw]
    exact (hc.comp h).congr (hcast k)
  have hpair : Pairwise (fun i j : ℕ => IndepFun (fun ω => (N ω ((i : ℝ) + 1) : ℝ) - N ω i)
      (fun ω => (N ω ((j : ℝ) + 1) : ℝ) - N ω j) P) := by
    intro i j hij
    let M := max i j
    let time : Fin (M + 2) → ℝ := fun l => (l : ℕ)
    have hfam := hII.1 (M + 1) time (fun l => by positivity)
      (fun l => by simp [time])
    have hi : i < M + 1 := by omega
    have hj : j < M + 1 := by omega
    have hne : (⟨i, hi⟩ : Fin (M+1)) ≠ ⟨j, hj⟩ := by
      intro h; exact hij (by simpa using congrArg Fin.val h)
    have hind := hfam.indepFun hne
    have hind' : IndepFun (fun ω => ((N ω ((i : ℝ) + 1) - N ω i : ℕ) : ℝ))
        (fun ω => ((N ω ((j : ℝ) + 1) - N ω j : ℕ) : ℝ)) P := by
      have := hind.comp (φ := (Nat.cast : ℕ → ℝ)) (ψ := (Nat.cast : ℕ → ℝ))
        (by fun_prop) (by fun_prop)
      simpa [time, Function.comp_def] using this
    exact hind'.congr (hcast i).symm (hcast j).symm
  have htele : ∀ n : ℕ, ∀ ω, (N ω n : ℝ) =
      N ω 0 + ∑ k ∈ Finset.range n, ((N ω ((k : ℝ) + 1) : ℝ) - N ω k) := by
    intro n ω
    have := Finset.sum_range_sub (fun k : ℕ => (N ω (k : ℝ) : ℝ)) n
    simp only [Nat.cast_add, Nat.cast_one] at this
    rw [this]; simp
  have hzeroR : (fun ω => (N ω ((0 : ℕ) : ℝ) : ℝ)) =ᵐ[P] fun _ => 0 := by
    filter_upwards [hzero] with ω hω
    simp [hω]
  have hint := ae_tendsto_integer_count_ratio_of_iid_increments (μ := P)
    (fun n ω => (N ω n : ℝ)) (fun k ω => (N ω ((k : ℝ) + 1) : ℝ) - N ω k) rate hzeroR
    (fun n => by funext ω; simpa using htele n ω) hr.le hlawk hpair
  have hcont := ae_tendsto_continuous_count_ratio_of_iid_increments (μ := P)
    (fun t ω => (N ω (t : ℝ) : ℝ)) (fun n ω => (N ω n : ℝ))
    (fun k ω => (N ω ((k : ℝ) + 1) : ℝ) - N ω k) rate
    (fun n => by funext ω; simp)
    (by
      filter_upwards [hmono] with ω hω
      intro s t hst
      show (N ω s : ℝ) ≤ N ω t
      exact_mod_cast hω s t s.prop (by exact_mod_cast hst))
    hzeroR (fun n => by funext ω; simpa using htele n ω) hr.le hlawk hpair
  refine ⟨?_, htele, hlawk, hpair, hint, hcont⟩
  filter_upwards [hmono] with ω hω
  intro t
  have hf : (⌊(t : ℝ)⌋₊ : ℝ) ≤ t := Nat.floor_le t.prop
  have hc : (t : ℝ) ≤ (⌊(t : ℝ)⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one (t : ℝ)).le
  exact ⟨hω _ _ (by positivity) hf, hω _ _ t.prop hc⟩

/-- Lines 992–995: the alternative route. Almost surely `N_{T_n} = n` (so
`N_{T_n}/T_n = n/T_n`), the LLN for the iid spacings gives `T_n/n → 1/λ`, and
inverting the clock gives `N_t/t → λ`. -/
theorem source_pps_lgn_tlc_proof_arrival_route {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i)) (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) :
    (∀ᵐ ω ∂P, ∀ n : ℕ,
      sourcePoissonCount (fun i => E i ω) (sourcePoissonArrival (fun i => E i ω) n) = n) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => sourcePoissonArrival (fun i => E i ω) n / (n : ℝ))
      atTop (𝓝 (1/rate))) ∧
    (∀ᵐ ω ∂P, Tendsto
      (fun t : ℝ≥0 => (sourcePoissonCount (fun i => E i ω) t : ℝ) / (t : ℝ)) atTop (𝓝 rate)) := by
  refine ⟨?_, sourcePoisson_arrival_ratio_ae P E hE rate hr hlaw hind,
    sourcePoisson_count_strongLaw P E hE rate hr hlaw hind⟩
  filter_upwards [sourcePoisson_clock_good_ae P E rate hr hlaw hind] with ω hw
  exact fun n => sourcePoissonCount_at_arrival _ hw.1 hw.2 n

/-! ## Remark: estimation of the intensity, lines 998–1019 -/

/-- Lines 999–1010 (and the refinements `arrival-mean-unbiased`,
`arrival-clock-CLT`): with jump times `T_n = E_1+⋯+E_n`,
`E(T_n/n) = 1/λ` for `n ≥ 1` (unbiased, integrable), `T_n/n → 1/λ` a.s. and
`√n (T_n/n - 1/λ) → N(0, 1/λ²)` in law. -/
theorem source_pps_arrival_estimation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i)) (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) :
    (∀ n ω, sourcePoissonArrival (fun i => E i ω) n = ∑ i ∈ Finset.range n, E i ω) ∧
    (∀ n : ℕ, 1 ≤ n →
      Integrable (fun ω => sourcePoissonArrival (fun i => E i ω) n / n) P ∧
      ∫ ω, sourcePoissonArrival (fun i => E i ω) n / n ∂P = 1/rate) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => sourcePoissonArrival (fun i => E i ω) n / (n : ℝ))
      atTop (𝓝 (1/rate))) ∧
    Tendsto (fun n : ℕ => (P.map (fun ω => Real.sqrt n *
        (sourcePoissonArrival (fun i => E i ω) n / n - 1/rate))).toProbabilityMeasure)
      atTop (𝓝 (gaussianReal 0 (Real.toNNReal (1/rate^2))).toProbabilityMeasure) := by
  have := isProbabilityMeasure_expMeasure hr
  have hint : ∀ i, Integrable (E i) P := fun i =>
    (hlaw i).integrable (integrable_id_expMeasure hr)
  have hmean : ∀ i, ∫ ω, E i ω ∂P = 1/rate := fun i =>
    (hlaw i).integral_eq.trans (integral_id_expMeasure hr)
  refine ⟨fun n ω => rfl, ?_, sourcePoisson_arrival_ratio_ae P E hE rate hr hlaw hind, ?_⟩
  · intro n hn
    have hsum : Integrable (fun ω => ∑ i ∈ Finset.range n, E i ω) P :=
      integrable_finsetSum _ fun i _ => hint i
    refine ⟨hsum.div_const _, ?_⟩
    simp only [sourcePoissonArrival]
    rw [integral_div, integral_finsetSum _ fun i _ => hint i]
    simp only [hmean, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp
  · have hid : ∀ i, IdentDistrib (E i) (E 0) P P := fun i => (hlaw i).identDistrib (hlaw 0)
    have h := sourceIid_clt_with_variance P E hind hid
      ((hlaw 0).memLp (insuranceRuinDrift_exp_memLp_two hr))
    have hv : Var[E 0; P] = 1/rate^2 :=
      ((hlaw 0).variance_eq).trans (insuranceRuinDrift_exp_variance hr)
    simpa [sourcePoissonArrival, hmean, hv] using h

/-- Scaling an `Exp(λ)` variable by `λ` gives `Exp(1)`. -/
theorem sourceExp_scale_to_one (rate : ℝ) (hr : 0 < rate) :
    (expMeasure rate).map (fun x => rate * x) = expMeasure 1 := by
  have := isProbabilityMeasure_expMeasure hr
  have := isProbabilityMeasure_expMeasure one_pos
  have hm : Measurable (fun x : ℝ => rate * x) := by fun_prop
  apply Measure.eq_of_cdf
  ext x
  rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def, Measure.map_apply hm measurableSet_Iic]
  have hpre : (fun x : ℝ => rate * x) ⁻¹' Iic x = Iic (x / rate) := by
    ext y; simp [le_div_iff₀ hr, mul_comm]
  rw [hpre, ← measureReal_def, ← measureReal_def, ← cdf_eq_real, ← cdf_eq_real,
    cdf_expMeasure_eq hr, cdf_expMeasure_eq one_pos]
  by_cases hx : 0 ≤ x
  · have : 0 ≤ x / rate := div_nonneg hx hr.le
    simp only [this, hx, ite_true]
    congr 2
    field_simp
  · have : x / rate < 0 := div_neg_of_neg_of_pos (not_le.mp hx) hr
    simp [not_le.mpr this, hx]

/-- Lines 1011–1013 (and `exact-confidence-intervals`, Gamma part): for
`n ≥ 1`, `T_n ∼ Gamma(n,λ)` (so the law of `T_n/n` is explicit), the pivot
`λT_n` has the law `Gamma(n,1)` free of `λ`, and for all `0 < a ≤ b`,
`P(a/T_n ≤ λ ≤ b/T_n) = Gamma(n,1)([a,b])`: an exact nonasymptotic confidence
interval for `λ`. -/
theorem source_pps_arrival_gamma_confidence {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i)) (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P)
    (n : ℕ) (hn : 1 ≤ n) :
    HasLaw (fun ω => sourcePoissonArrival (fun i => E i ω) n) (gammaMeasure n rate) P ∧
    P.map (fun ω => sourcePoissonArrival (fun i => E i ω) n / n) =
      (gammaMeasure n rate).map (fun x : ℝ => x / n) ∧
    HasLaw (fun ω => rate * sourcePoissonArrival (fun i => E i ω) n) (gammaMeasure n 1) P ∧
    ∀ a b : ℝ, 0 < a →
      P {ω | a / sourcePoissonArrival (fun i => E i ω) n ≤ rate ∧
        rate ≤ b / sourcePoissonArrival (fun i => E i ω) n} = gammaMeasure n 1 (Icc a b) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hg := sourcePoisson_arrival_gamma_law P E rate hr hlaw hind k
  have hT : Measurable (fun ω => sourcePoissonArrival (fun i => E i ω) (k+1)) :=
    (measurable_sourcePoissonArrival (k+1)).comp (measurable_pi_iff.mpr hE)
  -- scaled waits are iid Exp(1)
  have hlaw1 : ∀ i, HasLaw (fun ω => rate * E i ω) (expMeasure 1) P := by
    intro i
    refine ⟨(measurable_const.mul (hE i)).aemeasurable, ?_⟩
    rw [← sourceExp_scale_to_one rate hr, ← (hlaw i).map_eq,
      Measure.map_map (show Measurable (fun x : ℝ => rate * x) by fun_prop) (hE i)]
    rfl
  have hind1 : iIndepFun (fun i ω => rate * E i ω) P :=
    hind.comp (fun _ x => rate * x) (fun _ => by fun_prop)
  have hg1 := sourcePoisson_arrival_gamma_law P (fun i ω => rate * E i ω) 1 one_pos hlaw1 hind1 k
  have hscale : ∀ ω, sourcePoissonArrival (fun i => rate * E i ω) (k+1) =
      rate * sourcePoissonArrival (fun i => E i ω) (k+1) := by
    intro ω; simp [sourcePoissonArrival, Finset.mul_sum]
  have hg1' : HasLaw (fun ω => rate * sourcePoissonArrival (fun i => E i ω) (k+1))
      (gammaMeasure ((k+1 : ℕ) : ℝ) 1) P := by
    have := hg1
    simp only [hscale] at this
    simpa using this
  refine ⟨by simpa using hg, ?_, hg1', ?_⟩
  · have hcomp : (fun ω => sourcePoissonArrival (fun i => E i ω) (k+1) / ((k+1 : ℕ) : ℝ)) =
        (fun x : ℝ => x / ((k+1 : ℕ) : ℝ)) ∘ (fun ω => sourcePoissonArrival (fun i => E i ω) (k+1)) :=
      rfl
    rw [hcomp, ← Measure.map_map (show Measurable (fun x : ℝ => x / ((k+1 : ℕ) : ℝ)) by fun_prop) hT,
      hg.map_eq]
    push_cast
    rfl
  · intro a b ha
    have hpos : ∀ᵐ ω ∂P, 0 < sourcePoissonArrival (fun i => E i ω) (k+1) := by
      filter_upwards [sourcePoisson_clock_good_ae P E rate hr hlaw hind] with ω hw
      simp only [sourcePoissonArrival]
      exact Finset.sum_pos (fun i _ => hw.1 i) ⟨0, by simp⟩
    have hset : {ω | a / sourcePoissonArrival (fun i => E i ω) (k+1) ≤ rate ∧
        rate ≤ b / sourcePoissonArrival (fun i => E i ω) (k+1)} =ᵐ[P]
        (fun ω => rate * sourcePoissonArrival (fun i => E i ω) (k+1)) ⁻¹' Icc a b := by
      filter_upwards [hpos] with ω hω
      apply propext
      simp only [mem_preimage, mem_Icc]
      rw [div_le_iff₀ hω, le_div_iff₀ hω, mul_comm]
    rw [measure_congr hset, ← Measure.map_apply (by fun_prop) measurableSet_Icc, hg1'.map_eq]

/-- Lines 1015–1019 (and `count-rate-unbiased`, `exact-confidence-intervals`,
Poisson part): for `t > 0`, `N_t ∼ Poi(λt)` (explicit law of `N_t/t`),
`E(N_t/t) = λ` (unbiased, integrable), `N_t/t → λ` a.s., and, for every
`α ∈ (0,1]`, the observable set `{μ ≥ 0 : |N_t - μt| < √(μt/α)}` is a
nonasymptotic confidence region of level `1-α` for `λ`. -/
theorem source_pps_count_estimation {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i)) (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) :
    (∀ t : ℝ, 0 < t →
      HasLaw (fun ω => sourcePoissonCount (fun i => E i ω) t)
        (poissonMeasure (Real.toNNReal (rate*t))) P ∧
      Integrable (fun ω => (sourcePoissonCount (fun i => E i ω) t : ℝ) / t) P ∧
      ∫ ω, (sourcePoissonCount (fun i => E i ω) t : ℝ) / t ∂P = rate) ∧
    (∀ᵐ ω ∂P, Tendsto
      (fun t : ℝ≥0 => (sourcePoissonCount (fun i => E i ω) t : ℝ) / (t : ℝ)) atTop (𝓝 rate)) ∧
    (∀ t α : ℝ, 0 < t → 0 < α → α ≤ 1 →
      1 - ENNReal.ofReal α ≤ P {ω | |(sourcePoissonCount (fun i => E i ω) t : ℝ) - rate * t| <
        Real.sqrt (rate * t / α)}) := by
  have hlawR : ∀ t : ℝ, ∀ ht : 0 ≤ t,
      HasLaw (fun ω => (sourcePoissonCount (fun i => E i ω) t : ℝ))
      (realPoissonUnitLaw ⟨rate*t, mul_nonneg hr.le ht⟩) P := by
    intro t ht
    have hc := sourcePoisson_count_has_poisson_law P E hE rate hr hlaw hind t ht
    have hcast : HasLaw (Nat.cast : ℕ → ℝ) (realPoissonUnitLaw ⟨rate*t, mul_nonneg hr.le ht⟩)
        (poissonMeasure ⟨rate*t, mul_nonneg hr.le ht⟩) := ⟨by fun_prop, rfl⟩
    exact hcast.comp hc
  have hmeanR : ∀ t : ℝ, 0 ≤ t →
      Integrable (fun ω => (sourcePoissonCount (fun i => E i ω) t : ℝ)) P ∧
      ∫ ω, (sourcePoissonCount (fun i => E i ω) t : ℝ) ∂P = rate * t := by
    intro t ht
    exact ⟨(hlawR t ht).integrable (integrable_id_realPoissonUnitLaw _),
      ((hlawR t ht).integral_eq).trans (integral_id_realPoissonUnitLaw _)⟩
  refine ⟨fun t ht => ⟨?_, ?_, ?_⟩, sourcePoisson_count_strongLaw P E hE rate hr hlaw hind, ?_⟩
  · have hc := sourcePoisson_count_has_poisson_law P E hE rate hr hlaw hind t ht.le
    rwa [show (⟨rate*t, mul_nonneg hr.le ht.le⟩ : ℝ≥0) = Real.toNNReal (rate*t) from
      (Real.toNNReal_of_nonneg _).symm] at hc
  · exact (hmeanR t ht.le).1.div_const _
  · rw [integral_div, (hmeanR t ht.le).2]
    field_simp
  · intro t α ht hα hα1
    set X := fun ω => (sourcePoissonCount (fun i => E i ω) t : ℝ)
    have h2 : MemLp X 2 P := by
      apply (hlawR t ht.le).memLp
      exact (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr
        (poissonBus_real_poisson_second _).1
    have hvar : Var[X; P] = rate * t := poissonBus_count_variance P E hE rate hr hlaw hind t ht.le
    have hm : P[X] = rate * t := (hmeanR t ht.le).2
    have hc : 0 < Real.sqrt (rate * t / α) := Real.sqrt_pos.mpr (by positivity)
    have hcheb := meas_ge_le_variance_div_sq h2 hc
    rw [hvar, hm, Real.sq_sqrt (by positivity)] at hcheb
    have hfrac : rate * t / (rate * t / α) = α := by
      have : rate * t ≠ 0 := by positivity
      field_simp
    rw [hfrac] at hcheb
    have hX : Measurable X := by
      have : Measurable (fun ω => sourcePoissonCount (fun i => E i ω) t) :=
        (measurable_sourcePoissonCount t).comp (measurable_pi_iff.mpr hE)
      exact (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp this
    have hmeas : MeasurableSet {ω | Real.sqrt (rate * t / α) ≤ |X ω - rate * t|} :=
      measurableSet_le measurable_const ((hX.sub measurable_const).abs)
    have hcompl : {ω | |X ω - rate * t| < Real.sqrt (rate * t / α)} =
        {ω | Real.sqrt (rate * t / α) ≤ |X ω - rate * t|}ᶜ := by
      ext ω; simp
    rw [hcompl, prob_compl_eq_one_sub hmeas]
    exact tsub_le_tsub_left hcheb 1

end ProSto.Poisson
