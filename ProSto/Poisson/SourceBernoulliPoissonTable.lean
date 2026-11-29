import ProSto.Poisson.SourcePoissonBernoulliThinning
import ProSto.Poisson.SourceBernoulliJumpClock
import ProSto.Poisson.SourceUniformOrderStatistics
import ProSto.Poisson.SourceStatoLemma
import ProSto.Poisson.SourceArrivalCountDisplays
import ProSto.Poisson.SourceNegativeBinomialContraction
import ProSto.Poisson.PoissonStereographicArcMean

/-!
# Table `tab:bern-poi`: Bernoulli process versus simple Poisson process

Source: `ch-poisson.tex` 1035–1064 (the comparison table; its commented rows 1047–1050 and
1065–1068 are not part of the course and are not formalized).

* Bernoulli column: the source model `SourceBernoulliModel P p` (iid `Bin(1,p)` steps
  `Y_1, Y_2, …`, `B_n = Y_1+⋯+Y_n`) with `p ∈ (0,1]`; its jump times `T_m` and gaps `E_m` are
  those of `SourceBernoulliJumpClock.lean` (values in `ℕ ∪ {∞}`, a.s. finite).
* Poisson column: iid `Exp(λ)` waits `E` (Lean `E i` = source `E_{i+1}`), `λ > 0`,
  `T_m = sourcePoissonArrival E m`, `N_t = sourcePoissonCount E t` (a `PPS(0,λ)`).
* Rows 1035–1046: initial value `0`, `T_0 = 0`, `T_m = E_1+⋯+E_m`, iid geometric / exponential
  gaps, `B_n = ∑_{m≥1} 1_{T_m ≤ n}`, `N_t = ∑_{n≥1} 1_{T_n ≤ t}`.
* Rows 1051–1064: `Loi(T_m) = Geo_{ℕ*}(p)^{*m}` / `Exp(λ)^{*m} = Gamma(m,λ)`,
  `Loi(B_n) = Bin(n,p)` / `Loi(N_t) = Poi(λt)`, means `np` / `λt` (with integrability),
  telescoping over `0 = n_0 ≤ ⋯ ≤ n_k = n` (resp. `0 = t_0 ≤ ⋯ ≤ t_k = t`), independence of the
  increments and their binomial / Poisson laws.
-/
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory
noncomputable section
namespace ProSto.Poisson

variable {Ω : Type*} [MeasurableSpace Ω]

theorem sourceBernoulliLaw_eq_ber (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    sourceBernoulliLaw p = Ber(1, 0, (⟨p, Set.mem_Icc.mpr ⟨hp0, hp1⟩⟩ : unitInterval)) := by
  rw [sourceBernoulliLaw, bernoulliMeasure_def, ENNReal.ofReal_eq_coe_nnreal hp0,
    ENNReal.ofReal_eq_coe_nnreal (show 0 ≤ 1 - p by linarith)]
  rfl


/-- Telescoping over a nondecreasing grid: `g_k - g_0 = ∑_i (g_{i+1} - g_i)`. -/
theorem sourceTelescope {k : ℕ} (g : Fin (k + 1) → ℕ) (hg : Monotone g) :
    g (Fin.last k) - g 0 = ∑ j : Fin k, (g j.succ - g j.castSucc) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have h1 := ih (fun j => g (Fin.castSucc j)) (fun a b hab => hg (Fin.castSucc_le_castSucc_iff.mpr hab))
    have e : ∑ j : Fin k, (g (Fin.castSucc j).succ - g (Fin.castSucc j).castSucc) =
        g (Fin.castSucc (Fin.last k)) - g 0 := by
      rw [Fin.castSucc_zero] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fin.succ_castSucc]
    rw [e, Fin.succ_last]
    change g (Fin.last (k + 1)) - g 0 = g (Fin.castSucc (Fin.last k)) - g 0 +
      (g (Fin.last (k + 1)) - g (Fin.castSucc (Fin.last k)))
    have h2 : g 0 ≤ g (Fin.castSucc (Fin.last k)) := hg (Fin.zero_le _)
    have h3 : g (Fin.castSucc (Fin.last k)) ≤ g (Fin.last (k + 1)) := hg (Fin.le_last _)
    omega

namespace SourceBernoulliModel
variable {P : Measure Ω} {p : ℝ} (M : SourceBernoulliModel P p)

theorem B_eq_range (n : ℕ) (ω : Ω) : M.B n ω = ∑ i ∈ Finset.range n, M.Y (i + 1) ω := by
  induction n with
  | zero => simp [SourceBernoulliModel.B, sourceBernoulliPath_zero]
  | succ n ih =>
    rw [SourceBernoulliModel.B, sourceBernoulliPath_succ, ← SourceBernoulliModel.B, ih,
      Finset.sum_range_succ]

theorem hasLaw_Y_succ (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : ℕ) :
    HasLaw (M.Y (i + 1)) (Ber(1, 0, (⟨p, Set.mem_Icc.mpr ⟨hp0, hp1⟩⟩ : unitInterval))) P :=
  ⟨(M.measurable_Y _ (by omega)).aemeasurable, by
    rw [M.law_Y _ (by omega), sourceBernoulliLaw_eq_ber p hp0 hp1]⟩

/-- `Loi(B_n) = Bin(n,p)`. -/
theorem hasLaw_B [IsProbabilityMeasure P] (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    HasLaw (M.B n) (Bin(n, (⟨p, Set.mem_Icc.mpr ⟨hp0, hp1⟩⟩ : unitInterval))) P := by
  have h := sourceThinPath_hasLaw P (fun i => M.Y (i + 1)) (fun i => M.measurable_Y _ (by omega))
    _ (M.hasLaw_Y_succ hp0 hp1) M.iIndep_Y n
  have he : sourceThinPath (fun i => M.Y (i + 1)) n = M.B n := by
    funext ω; rw [B_eq_range]; rfl
  rwa [he] at h

/-- `𝔼(B_n) = np` (with integrability). -/
theorem integral_B [IsProbabilityMeasure P] (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    Integrable (fun ω => (M.B n ω : ℝ)) P ∧ ∫ ω, (M.B n ω : ℝ) ∂P = n * p := by
  have hcast : HasLaw (Nat.cast : ℕ → ℝ)
      (Bin(ℝ, n, (⟨p, Set.mem_Icc.mpr ⟨hp0, hp1⟩⟩ : unitInterval)))
      (Bin(n, (⟨p, Set.mem_Icc.mpr ⟨hp0, hp1⟩⟩ : unitInterval))) := ⟨by fun_prop, rfl⟩
  have hh := hcast.comp (M.hasLaw_B hp0 hp1 n)
  refine ⟨hh.integrable (integrable_map_cast_binomial _), ?_⟩
  have := integral_of_hasLaw_binomial hh
  simp only [Function.comp_def] at this
  rw [this]; ring

/-- Increments over `0 = n_0 ≤ ⋯ ≤ n_k`: independent, `Bin(n_{i+1}-n_i, p)`. -/
theorem increments_B [IsProbabilityMeasure P] (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {k : ℕ} (n : Fin (k + 1) → ℕ) (hn : Monotone n) :
    iIndepFun (fun j : Fin k => fun ω => M.B (n j.succ) ω - M.B (n j.castSucc) ω) P ∧
    ∀ j : Fin k, HasLaw (fun ω => M.B (n j.succ) ω - M.B (n j.castSucc) ω)
      (Bin(n j.succ - n j.castSucc, (⟨p, Set.mem_Icc.mpr ⟨hp0, hp1⟩⟩ : unitInterval))) P := by
  have h := source_bernoulli_process_increments P (fun i => M.Y (i + 1))
    (fun i => M.measurable_Y _ (by omega)) _ (M.hasLaw_Y_succ hp0 hp1) M.iIndep_Y n hn
  have he : ∀ m ω, M.B m ω = ∑ i ∈ Finset.range m, M.Y (i + 1) ω := M.B_eq_range
  simp only [← he] at h
  exact ⟨h.2.1, h.2.2.1⟩

/-- `Loi(T_m) = Geo_{ℕ*}(p)^{*m}` (negative binomial), `m ≥ 1`; `T_m` takes values in `ℕ ∪ {∞}`
and the law is carried by `ℕ`. -/
theorem law_T [IsProbabilityMeasure P] (hp : 0 < p) (hp1 : p ≤ 1) (m : ℕ) :
    P.map (M.T (m + 1)) = (sourceNatConvPow (sourceGeometricLaw p) m).map (fun g : ℕ => (g : ℕ∞)) := by
  have := sourceGeometricLaw_isProbability p hp hp1
  set G : ℕ → Ω → ℕ := fun i ω => ENat.toNat (M.E (i + 1) ω) with hG
  have hGm : ∀ i, Measurable (G i) := fun i => measurable_from_top.comp (M.measurable_E _)
  have hiid := M.gaps_iid hp hp1
  have hGind : iIndepFun G P :=
    hiid.1.comp (fun _ (x : ℕ∞) => ENat.toNat x) (fun _ => measurable_from_top)
  have hGlaw : ∀ i, HasLaw (G i) (sourceGeometricLaw p) P := by
    intro i
    refine ⟨(hGm i).aemeasurable, ?_⟩
    change Measure.map ((fun x : ℕ∞ => ENat.toNat x) ∘ M.E (i + 1)) P = _
    rw [← Measure.map_map measurable_from_top (M.measurable_E _), hiid.2 _ (by omega),
      sourceGeometricLawENat, Measure.map_map measurable_from_top (by fun_prop)]
    have : (fun x : ℕ∞ => ENat.toNat x) ∘ (fun g : ℕ => (g : ℕ∞)) = id := by
      funext g; simp
    rw [this, Measure.map_id]
  -- law of partial sums
  have hS : ∀ k, HasLaw (fun ω => ∑ i ∈ Finset.range (k + 1), G i ω)
      (sourceNatConvPow (sourceGeometricLaw p) k) P := by
    intro k
    induction k with
    | zero => simpa [sourceNatConvPow] using hGlaw 0
    | succ k ih =>
      have := sourceNatConvPow_isProbability (sourceGeometricLaw p) k
      have hind1 : IndepFun (∑ j ∈ Finset.range (k + 1), G j) (G (k + 1)) P :=
        hGind.indepFun_finsetSum_of_notMem hGm (by simp)
      have hadd := hind1.hasLaw_fun_add (by
        have : (∑ j ∈ Finset.range (k + 1), G j) = fun ω => ∑ i ∈ Finset.range (k + 1), G i ω := by
          funext ω; simp
        rw [this]; exact ih) (hGlaw (k + 1))
      have : (fun ω => (∑ j ∈ Finset.range (k + 1), G j) ω + G (k + 1) ω) =
          fun ω => ∑ i ∈ Finset.range (k + 1 + 1), G i ω := by
        funext ω; simp [Finset.sum_range_succ]
      rw [this] at hadd
      simpa [sourceNatConvPow] using hadd
  have hTae : M.T (m + 1) =ᵐ[P] fun ω => ((∑ i ∈ Finset.range (m + 1), G i ω : ℕ) : ℕ∞) := by
    filter_upwards [M.ae_E_pos_nat hp] with ω hω
    rw [(source_bernoulli_clock_and_count M).1, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨g, -, hg⟩ := hω (i + 1) (by omega)
    simp [hG, hg]
  rw [Measure.map_congr hTae, ← (hS m).map_eq,
    Measure.map_map (by fun_prop) (Finset.measurable_sum _ fun i _ => hGm i)]
  rfl

end SourceBernoulliModel

/-- Table `tab:bern-poi`, `ch-poisson.tex` 1035–1046, Bernoulli column: state space `ℕ`,
`B_0 = 0` (initial law `δ_0`), parameter `p ∈ (0,1]`, `T_0 = 0`, `T_m = E_1+⋯+E_m`, the
`(E_m)_{m ≥ 1}` iid `Geo_{ℕ*}(p)` and (a.s.) `B_n = ∑_{m ≥ 1} 1_{T_m ≤ n}`. -/
theorem source_table_bernoulli_definition_rows {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ}
    (M : SourceBernoulliModel P p) (hp : 0 < p) (hp1 : p ≤ 1) :
    (∀ ω, M.B 0 ω = 0) ∧ (∀ ω, M.T 0 ω = 0) ∧
    (∀ m ω, M.T m ω = ∑ i ∈ Finset.range m, M.E (i + 1) ω) ∧
    iIndepFun (fun i => M.E (i + 1)) P ∧
    (∀ n, 1 ≤ n → P.map (M.E n) = (sourceGeometricLaw p).map (fun g : ℕ => (g : ℕ∞))) ∧
    (∀ᵐ ω ∂P, ∀ n, ((M.B n ω : ℕ) : ℝ≥0∞) =
      ∑' m : ℕ, (if M.T (m + 1) ω ≤ n then (1 : ℝ≥0∞) else 0)) :=
  ⟨(source_bernoulli_process_model M hp hp1).1, (source_bernoulli_jump_times M hp).1,
    (source_bernoulli_clock_and_count M).1, (M.gaps_iid hp hp1).1, (M.gaps_iid hp hp1).2,
    (source_bernoulli_clock_and_count M).2.1⟩

/-- Table `tab:bern-poi`, `ch-poisson.tex` 1035–1046, Poisson column: for iid `Exp(λ)` waits
`(E_m)` (Lean `E i` = source `E_{i+1}`), `λ > 0`, with `T_0 = 0`, `T_m = E_1+⋯+E_m` and
`N_t = ∑_{n ≥ 1} 1_{T_n ≤ t}`: `N_0 = 0` a.s., `N` is a `PPS(0,λ)`, and almost surely, for all
`t ≥ 0`, `N_t` equals the series of indicators. -/
theorem source_table_poisson_definition_rows (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i)) (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) :
    (∀ ω, sourcePoissonArrival (fun i => E i ω) 0 = 0) ∧
    (∀ m ω, sourcePoissonArrival (fun i => E i ω) m = ∑ i ∈ Finset.range m, E i ω) ∧
    (∀ᵐ ω ∂P, sourcePoissonCount (fun i => E i ω) 0 = 0) ∧
    PpsSourceCounting P (fun ω t => sourcePoissonCount (fun i => E i ω) t) rate ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → (sourcePoissonCount (fun i => E i ω) t : ℝ) =
      ∑' n : ℕ, (if sourcePoissonArrival (fun i => E i ω) (n + 1) ≤ t then (1 : ℝ) else 0)) := by
  refine ⟨fun ω => by simp [sourcePoissonArrival], fun m ω => rfl, ?_,
    ⟨E, hE, hlaw, hind, Filter.Eventually.of_forall fun ω t _ => rfl⟩, ?_⟩
  · filter_upwards [source_poisson_iid_count_displays P E rate hr hlaw hind] with ω h
    exact h.2.2.2.2.1
  · filter_upwards [source_poisson_iid_count_displays P E rate hr hlaw hind] with ω h t ht
    have := (h.2.2.2.2.2.2 t ht).2.2.2.2.2.1
    rw [this]
    congr 1

/-- Table `tab:bern-poi`, `ch-poisson.tex` 1051–1064, Bernoulli column:
`Loi(T_m) = Geo_{ℕ*}(p)^{*m}` (negative binomial, `m ≥ 1`), `Loi(B_n) = Bin(n,p)`,
`𝔼(B_n) = np`, the telescoping `B_n = ∑ (B_{n_i} - B_{n_{i-1}})` over `0 = n_0 ≤ ⋯ ≤ n_k = n`,
independence of these increments and `Loi(B_{n_i} - B_{n_{i-1}}) = Bin(n_i - n_{i-1}, p)`. -/
theorem source_table_bernoulli_law_rows {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ}
    (M : SourceBernoulliModel P p) (hp : 0 < p) (hp1 : p ≤ 1) :
    (∀ m : ℕ, P.map (M.T (m + 1)) =
      (sourceNatConvPow (sourceGeometricLaw p) m).map (fun g : ℕ => (g : ℕ∞))) ∧
    (∀ n, HasLaw (M.B n) (Bin(n, (⟨p, Set.mem_Icc.mpr ⟨hp.le, hp1⟩⟩ : unitInterval))) P) ∧
    (∀ n, Integrable (fun ω => (M.B n ω : ℝ)) P ∧ ∫ ω, (M.B n ω : ℝ) ∂P = n * p) ∧
    (∀ {k : ℕ} (n : Fin (k + 1) → ℕ), Monotone n → n 0 = 0 → ∀ ω,
      M.B (n (Fin.last k)) ω = ∑ j : Fin k, (M.B (n j.succ) ω - M.B (n j.castSucc) ω)) ∧
    (∀ {k : ℕ} (n : Fin (k + 1) → ℕ), Monotone n →
      iIndepFun (fun j : Fin k => fun ω => M.B (n j.succ) ω - M.B (n j.castSucc) ω) P ∧
      ∀ j : Fin k, HasLaw (fun ω => M.B (n j.succ) ω - M.B (n j.castSucc) ω)
        (Bin(n j.succ - n j.castSucc, (⟨p, Set.mem_Icc.mpr ⟨hp.le, hp1⟩⟩ : unitInterval))) P) := by
  refine ⟨M.law_T hp hp1, M.hasLaw_B hp.le hp1, M.integral_B hp.le hp1, ?_,
    fun n hn => M.increments_B hp.le hp1 n hn⟩
  intro k n hn h0 ω
  have hBm : Monotone (fun m => M.B m ω) := by
    intro a b hab
    simp only [M.B_eq_range]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)
  have := sourceTelescope (fun j => M.B (n j) ω) (hBm.comp hn)
  simp only [h0, (source_bernoulli_process_model M hp hp1).1, Nat.sub_zero] at this
  exact this

/-- Table `tab:bern-poi`, `ch-poisson.tex` 1051–1064, Poisson column:
`Loi(T_m) = Exp(λ)^{*m} = Gamma(m,λ)` (`m ≥ 1`), `Loi(N_t) = Poi(λt)`, `𝔼(N_t) = λt`, the
telescoping `N_t = ∑ (N_{t_i} - N_{t_{i-1}})` over `0 = t_0 ≤ ⋯ ≤ t_k = t` (a.s.),
independence of these increments and `Loi(N_{t_i} - N_{t_{i-1}}) = Poi(λ(t_i - t_{i-1}))`. -/
theorem source_table_poisson_law_rows (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Ω → ℝ) (hE : ∀ i, Measurable (E i)) (rate : ℝ) (hr : 0 < rate)
    (hlaw : ∀ i, HasLaw (E i) (expMeasure rate) P) (hind : iIndepFun E P) :
    (∀ m : ℕ, HasLaw (fun ω => sourcePoissonArrival (fun i => E i ω) (m + 1))
        (positiveConvolutionPower (sourceExponentialProbabilityLaw rate hr) m : Measure ℝ) P ∧
      (positiveConvolutionPower (sourceExponentialProbabilityLaw rate hr) m : Measure ℝ) =
        gammaMeasure ((m : ℝ) + 1) rate) ∧
    (∀ t : ℝ, (ht : 0 ≤ t) → HasLaw (fun ω => sourcePoissonCount (fun i => E i ω) t)
      (poissonMeasure ⟨rate * t, mul_nonneg hr.le ht⟩) P) ∧
    (∀ t : ℝ, 0 ≤ t → Integrable (fun ω => (sourcePoissonCount (fun i => E i ω) t : ℝ)) P ∧
      ∫ ω, (sourcePoissonCount (fun i => E i ω) t : ℝ) ∂P = rate * t) ∧
    (∀ᵐ ω ∂P, ∀ {k : ℕ} (time : Fin (k + 1) → ℝ), Monotone time → time 0 = 0 →
      sourcePoissonCount (fun i => E i ω) (time (Fin.last k)) =
        ∑ j : Fin k, (sourcePoissonCount (fun i => E i ω) (time j.succ) -
          sourcePoissonCount (fun i => E i ω) (time j.castSucc))) ∧
    PpsSourcePoissonIncrements P (fun ω t => sourcePoissonCount (fun i => E i ω) t) rate := by
  refine ⟨fun m => ?_, fun t ht => (source_stato_count_poisson P E hE rate hr hlaw hind t ht).1,
    fun t ht => poissonStereographic_count_mean P E hE rate hr hlaw hind t ht, ?_,
    pps_source_counting_implies_poisson_increments P _ rate hr
      ⟨E, hE, hlaw, hind, Filter.Eventually.of_forall fun ω t _ => rfl⟩⟩
  · rw [geoexp_gamma_convolution_power rate hr m]
    exact ⟨(source_stato_gamma_law P E rate hr hlaw hind m).1, rfl⟩

  · filter_upwards [sourcePoisson_clock_good_ae P E rate hr hlaw hind] with ω hg k time hmono h0
    have hnn : ∀ j, 0 ≤ time j := fun j => h0 ▸ hmono (Fin.zero_le j)
    have hm : Monotone (fun j => sourcePoissonCount (fun i => E i ω) (time j)) := by
      intro a b hab
      exact sourcePoissonCount_mono _ _ _ (hnn a) (hmono hab) hg.1 hg.2
    have := sourceTelescope _ hm
    simp only [h0, sourcePoissonCount_zero _ hg.1 hg.2, Nat.sub_zero] at this
    exact this

end ProSto.Poisson
