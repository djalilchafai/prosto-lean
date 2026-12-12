import ProSto.Markov.SourceGaltonWatsonGeneratingFunction
import ProSto.Markov.OneWayAccessibilityTransientSource
import ProSto.Markov.TransientTargetsFiniteVisitsSource

/-! Galton–Watson process of `ch-markov.tex` ("Quelques exemples classiques",
Galton–Watson): trichotomy of `E(Z_n) = m^n`, generating function of `Z_n`
(`g_n = g^{∘n}`), extinction/explosion dichotomy, extinction probability as the
smallest fixed point of `g`, and the refined trichotomy.

The model is the source one, on an arbitrary probability space: rows `V (n+1)`
of offspring numbers `X_{n+1,k}`, iid of law `P` (here `μ`), independent, with
`Z_0 = 1`, `Z_{n+1} = ∑_{k ≤ Z_n} X_{n+1,k}`. The statements below hold for
every such model (`IsGaltonWatsonModel`), and such models exist
(`isGaltonWatsonModel_exists`). -/

open MeasureTheory ProbabilityTheory Filter Topology Set ProSto.Conditioning
open scoped ENNReal

noncomputable section
namespace ProSto.Markov

local notation "Row" => ℕ → ℕ

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Source Galton–Watson model with reproduction law `μ`: independent rows,
row `j+1` being the iid offspring numbers `(X_{j+1,k})_k` of law `μ`, and initial
population `Z_0 = V 0 · 0 = 1` (almost surely). -/
structure IsGaltonWatsonModel (P : Measure Ω) (μ : Measure ℕ) (V : ℕ → Ω → Row) : Prop where
  measurable : ∀ j, Measurable (V j)
  indep : iIndepFun V P
  offspring_law : ∀ j : ℕ, HasLaw (V (j + 1)) (galtonWatsonOffspringRowLaw μ) P
  start : ∀ᵐ ω ∂P, V 0 ω 0 = 1

/-- Generation sizes `Z_n`. -/
def gwGeneration (V : ℕ → Ω → Row) (n : ℕ) (ω : Ω) : ℕ :=
  branchingPopulation (fun j => V j ω) n

/-- Extinction time `T = inf {n ≥ 0 : Z_n = 0} ∈ ℕ ∪ {∞}`. -/
def gwExtinctionTime (V : ℕ → Ω → Row) (ω : Ω) : ℕ∞ :=
  ⨅ n : ℕ, if gwGeneration V n ω = 0 then (n : ℕ∞) else ⊤

theorem gwGeneration_succ (V : ℕ → Ω → Row) (n : ℕ) (ω : Ω) :
    gwGeneration V (n + 1) ω = ∑ k ∈ Finset.range (gwGeneration V n ω), V (n + 1) ω k := rfl

theorem gwGeneration_measurable {V : ℕ → Ω → Row} (hm : ∀ j, Measurable (V j)) (n : ℕ) :
    Measurable (gwGeneration V n) := by
  induction n with
  | zero =>
    change Measurable fun ω => V 0 ω 0
    exact (measurable_pi_apply 0).comp (hm 0)
  | succ k ih =>
    change Measurable fun ω => galtonWatsonNextPopulation (gwGeneration V k ω) (V (k + 1) ω)
    exact galtonWatsonNextPopulation_measurable.comp (ih.prodMk (hm (k + 1)))

/-- `0` is absorbing: if `Z_n = 0` then `Z_{n+1} = 0` (empty sum). -/
theorem gwGeneration_absorbed (V : ℕ → Ω → Row) {ω : Ω} {n : ℕ}
    (h : gwGeneration V n ω = 0) : ∀ m, n ≤ m → gwGeneration V m ω = 0 := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ m _ ih => rw [gwGeneration_succ, ih]; rfl

theorem gwExtinctionTime_lt_top_iff (V : ℕ → Ω → Row) (ω : Ω) :
    gwExtinctionTime V ω < ⊤ ↔ ∃ n, gwGeneration V n ω = 0 := by
  rw [gwExtinctionTime, iInf_lt_iff]
  refine exists_congr fun n => ?_
  split_ifs with h <;> simp [h]

/-- `Z_n = 0` for every `n ≥ T`. -/
theorem gwGeneration_eq_zero_of_extinctionTime_le (V : ℕ → Ω → Row) {ω : Ω} {n : ℕ}
    (hn : gwExtinctionTime V ω ≤ n) : gwGeneration V n ω = 0 := by
  by_contra hne
  have hall : ∀ k ≤ n, gwGeneration V k ω ≠ 0 := fun k hk hk0 =>
    hne (gwGeneration_absorbed V hk0 n hk)
  have : ((n + 1 : ℕ) : ℕ∞) ≤ gwExtinctionTime V ω := by
    refine le_iInf fun k => ?_
    split_ifs with h
    · have : n < k := by by_contra hk; exact hall k (by omega) h
      exact_mod_cast this
    · exact le_top
  have := this.trans hn
  norm_cast at this
  omega

theorem gwExtinctionTime_le_of_eq_zero (V : ℕ → Ω → Row) {ω : Ω} {n : ℕ}
    (h : gwGeneration V n ω = 0) : gwExtinctionTime V ω ≤ n :=
  (iInf_le _ n).trans (by simp [h])

/-- `{T < ∞} = {Z_n → 0} = ⋃_n {Z_n = 0}`, the union being increasing. -/
theorem gw_extinction_events (V : ℕ → Ω → Row) :
    {ω | gwExtinctionTime V ω < ⊤} =
        {ω | Tendsto (fun n => gwGeneration V n ω) atTop (𝓝 0)} ∧
      {ω | gwExtinctionTime V ω < ⊤} = ⋃ n, {ω | gwGeneration V n ω = 0} ∧
      Monotone fun n => {ω | gwGeneration V n ω = 0} := by
  refine ⟨?_, ?_, ?_⟩
  · ext ω
    simp only [mem_ofPred_eq, gwExtinctionTime_lt_top_iff]
    constructor
    · rintro ⟨n, hn⟩
      exact tendsto_const_nhds.congr' (eventually_atTop.2
        ⟨n, fun m hm => (gwGeneration_absorbed V hn m hm).symm⟩)
    · intro h
      have := (nhds_discrete ℕ ▸ h) (show ({0} : Set ℕ) ∈ pure 0 from rfl)
      obtain ⟨n, hn⟩ := eventually_atTop.1 this
      exact ⟨n, hn n le_rfl⟩
  · ext ω; simp [gwExtinctionTime_lt_top_iff]
  · intro n m hnm ω hω
    exact gwGeneration_absorbed V hω m hnm

/-- Existence of a source Galton–Watson model for every reproduction law. -/
theorem isGaltonWatsonModel_exists (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    ∃ (P : Measure (ℕ → Row)), IsProbabilityMeasure P ∧
      IsGaltonWatsonModel P μ (fun j v => v j) := by
  obtain ⟨S, hinit, htraj, -, hind, hlaw⟩ :=
    galtonWatson_iid_chain_realization (Measure.dirac 1) μ
  refine ⟨S.measure, S.probability, ⟨fun j => measurable_pi_apply j, hind, hlaw, ?_⟩⟩
  let := S.probability
  have h := S.initial_atom 1
  rw [hinit, htraj] at h
  simp only [Measure.dirac_apply_of_mem (mem_singleton 1)] at h
  rw [ae_iff_measure_eq]
  · simpa [branchingPopulation] using h
  · exact (((measurable_pi_apply 0).comp (measurable_pi_apply 0)) (measurableSet_singleton 1)).nullMeasurableSet

variable {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℕ} [IsProbabilityMeasure μ]
  {V : ℕ → Ω → Row}

/-- The Markov chain structure of the model (from `galtonWatson_original_markov_chain`). -/
theorem IsGaltonWatsonModel.markov (hM : IsGaltonWatsonModel P μ V) :
    ∃ S : SourceMarkovProcess Ω ℕ, S.measure = P ∧
      (∀ n ω, S.trajectory ω n = gwGeneration V n ω) ∧
      S.transition = (fun z y => galtonWatsonTransitionMeasure μ z {y}) := by
  obtain ⟨S, hSP, hST, -, -, hSK⟩ :=
    galtonWatson_original_markov_chain P μ V hM.measurable hM.indep hM.offspring_law
  exact ⟨S, hSP, fun n ω => by rw [hST]; rfl, hSK⟩

private lemma rowEq (S : SourceMarkovProcess Ω ℕ)
    (hSK : S.transition = (fun z y => galtonWatsonTransitionMeasure μ z {y})) (z : ℕ) :
    transitionRowMeasure S.transition z = galtonWatsonTransitionMeasure μ z := by
  apply Measure.ext_of_singleton
  intro y
  rw [source_transitionRowMeasure_singleton, hSK]

/-! ### Generating function of `Z_n` -/

/-- The source identity `g(s) = E(s^{X_{1,1}})`. -/
theorem IsGaltonWatsonModel.pgf_offspring (hM : IsGaltonWatsonModel P μ V) (s : ℝ) :
    ∫ ω, s ^ (V 1 ω 0) ∂P = gwPGF μ s := by
  have hev : HasLaw (fun r : Row => r 0) μ (galtonWatsonOffspringRowLaw μ) :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) 0).hasLaw
  have h := hev.comp (hM.offspring_law 0)
  exact h.integral_comp (f := fun y : ℕ => s ^ y) (measurable_of_countable _).aestronglyMeasurable

/-- `g_{n+1}(s) = E(E(s^{Z_{n+1}} | Z_0..Z_n)) = E(g(s)^{Z_n})`. -/
theorem IsGaltonWatsonModel.pgf_step (hM : IsGaltonWatsonModel P μ V) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    ∫ ω, s ^ (gwGeneration V (n + 1) ω) ∂P = ∫ ω, (gwPGF μ s) ^ (gwGeneration V n ω) ∂P := by
  obtain ⟨S, hSP, hST, hSK⟩ := hM.markov
  subst hSP
  let := S.probability
  let f : ℕ → ℝ := fun y => s ^ y
  have hint : Integrable (fun ω => f (S.trajectory ω (n + 1))) S.measure :=
    (integrable_const (1 : ℝ)).mono'
      ((measurable_of_countable f).comp (sourceMarkovProcess_coordinate_measurable S (n + 1))).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        simp only [f, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hs.1 _)]
        exact pow_le_one₀ hs.1 hs.2)
  have hce := sourceMarkovProcess_condExp_integrable_next S n f hint
  have hav : ∀ z, sourceMarkovTransitionAverage S f z = (gwPGF μ s) ^ z := by
    intro z
    unfold sourceMarkovTransitionAverage
    rw [rowEq S hSK]
    exact galtonWatson_pgf_row μ ⟨s, hs⟩ z
  calc ∫ ω, s ^ (gwGeneration V (n + 1) ω) ∂S.measure
      = ∫ ω, f (S.trajectory ω (n + 1)) ∂S.measure := by simp only [f, hST]
    _ = ∫ ω, (S.measure[fun ω => f (S.trajectory ω (n + 1)) |
          sourceMarkovProcessFiltration S n]) ω ∂S.measure :=
        (integral_condExp ((sourceMarkovProcessFiltration S).le n)).symm
    _ = ∫ ω, sourceMarkovTransitionAverage S f (S.trajectory ω n) ∂S.measure :=
        integral_congr_ae hce
    _ = ∫ ω, (gwPGF μ s) ^ (gwGeneration V n ω) ∂S.measure := by simp only [hav, hST]

/-- Source claim `g_n = g^{∘n}`: `E(s^{Z_n}) = g^{∘n}(s)` for all `n` and `s ∈ [0,1]`
(in particular `g_1 = g` since `Z_0 = 1`). -/
theorem IsGaltonWatsonModel.pgf_generation (hM : IsGaltonWatsonModel P μ V) (n : ℕ) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∫ ω, s ^ (gwGeneration V n ω) ∂P = (gwPGF μ)^[n] s := by
  induction n with
  | zero =>
    intro s _
    have h : (fun ω => s ^ (gwGeneration V 0 ω)) =ᵐ[P] fun _ => s := by
      filter_upwards [hM.start] with ω hω
      simp [gwGeneration, branchingPopulation, hω]
    rw [integral_congr_ae h]; simp
  | succ n ih =>
    intro s hs
    rw [hM.pgf_step hs n, ih _ (gwPGF_mem μ hs), Function.iterate_succ_apply]

/-- `P(Z_n = 0) = g_n(0) = g^{∘n}(0)`. -/
theorem IsGaltonWatsonModel.prob_generation_zero (hM : IsGaltonWatsonModel P μ V) (n : ℕ) :
    P.real {ω | gwGeneration V n ω = 0} = (gwPGF μ)^[n] 0 := by
  have h : (fun ω => (0 : ℝ) ^ (gwGeneration V n ω)) =
      {ω | gwGeneration V n ω = 0}.indicator 1 := by
    ext ω; by_cases h0 : gwGeneration V n ω = 0 <;> simp [h0]
  have hmeas : MeasurableSet {ω | gwGeneration V n ω = 0} :=
    (gwGeneration_measurable hM.measurable n) (measurableSet_singleton 0)
  rw [← hM.pgf_generation n 0 ⟨le_rfl, zero_le_one⟩, h, integral_indicator_one hmeas]

/-! ### Extinction probability -/

/-- `P(T < ∞) = lim P(Z_n = 0) = lim g^{∘n}(0)`; this limit `ρ` is a fixed point of
`g`, and the smallest one in `[0,1]`. -/
theorem IsGaltonWatsonModel.extinction_probability (hM : IsGaltonWatsonModel P μ V) :
    Tendsto (fun n => P.real {ω | gwGeneration V n ω = 0}) atTop
        (𝓝 (P.real {ω | gwExtinctionTime V ω < ⊤})) ∧
      Tendsto (fun n => (gwPGF μ)^[n] 0) atTop (𝓝 (P.real {ω | gwExtinctionTime V ω < ⊤})) ∧
      gwPGF μ (P.real {ω | gwExtinctionTime V ω < ⊤}) = P.real {ω | gwExtinctionTime V ω < ⊤} ∧
      ∀ q ∈ Icc (0 : ℝ) 1, gwPGF μ q = q → P.real {ω | gwExtinctionTime V ω < ⊤} ≤ q := by
  obtain ⟨-, hU, hmono⟩ := gw_extinction_events V
  have h1 : Tendsto (fun n => P.real {ω | gwGeneration V n ω = 0}) atTop
      (𝓝 (P.real {ω | gwExtinctionTime V ω < ⊤})) := by
    rw [hU]
    have := tendsto_measure_iUnion_atTop (μ := P) hmono
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp this
  have h2 : Tendsto (fun n => (gwPGF μ)^[n] 0) atTop
      (𝓝 (P.real {ω | gwExtinctionTime V ω < ⊤})) :=
    h1.congr fun n => hM.prob_generation_zero n
  obtain ⟨-, hfix⟩ := gwPGF_iterate_limit_fixed ⟨le_rfl, zero_le_one⟩ h2
  refine ⟨h1, h2, hfix, fun q hq hfq => ?_⟩
  exact le_of_tendsto' h2 fun n => gwPGF_iterate_le_of_le ⟨le_rfl, zero_le_one⟩ hq hfq hq.1 n

private lemma ae_of_real_eq_one {s : Set Ω} (hs : MeasurableSet s) (h : P.real s = 1) :
    ∀ᵐ ω ∂P, ω ∈ s := by
  rw [ae_mem_iff_measure_eq hs.nullMeasurableSet, measure_univ]
  rw [measureReal_def, ENNReal.toReal_eq_one_iff] at h
  exact h

theorem gw_extinction_set_measurable (hm : ∀ j, Measurable (V j)) :
    MeasurableSet {ω | gwExtinctionTime V ω < ⊤} := by
  rw [(gw_extinction_events V).2.1]
  exact MeasurableSet.iUnion fun n =>
    (gwGeneration_measurable hm n) (measurableSet_singleton 0)

/-- Cases `m ≤ 1` (sub-critical and critical): `g` has the unique fixed point `1`
in `[0,1]` and `P(T < ∞) = 1`: the population dies out almost surely. -/
theorem IsGaltonWatsonModel.extinction_of_mean_le_one (hM : IsGaltonWatsonModel P μ V)
    (hμ : Integrable (fun y : ℕ => (y : ℝ)) μ) (hp01 : μ.real {0} + μ.real {1} < 1)
    (hm : galtonWatsonOffspringMean μ ≤ 1) :
    (∀ s ∈ Icc (0 : ℝ) 1, gwPGF μ s = s ↔ s = 1) ∧
      P.real {ω | gwExtinctionTime V ω < ⊤} = 1 ∧
      ∀ᵐ ω ∂P, gwExtinctionTime V ω < ⊤ := by
  obtain ⟨-, hT, hfix, -⟩ := hM.extinction_probability
  have hmem : P.real {ω | gwExtinctionTime V ω < ⊤} ∈ Icc (0 : ℝ) 1 :=
    ⟨measureReal_nonneg, measureReal_le_one⟩
  have h1 := gwPGF_fixed_eq_one_of_mean_le_one hμ hp01 hm hmem hfix
  refine ⟨fun s hs => ⟨fun h => gwPGF_fixed_eq_one_of_mean_le_one hμ hp01 hm hs h,
    fun h => by rw [h, gwPGF_one]⟩, h1, ?_⟩
  exact ae_of_real_eq_one (gw_extinction_set_measurable hM.measurable) h1

/-- Case `m > 1` (super-critical): `g` has exactly two fixed points in `[0,1]`,
`1` and `s_* ∈ (0,1)`, and `P(T < ∞) = s_*`. -/
theorem IsGaltonWatsonModel.extinction_of_mean_gt_one (hM : IsGaltonWatsonModel P μ V)
    (hμ : Integrable (fun y : ℕ => (y : ℝ)) μ) (hp0 : 0 < μ.real {0})
    (hp01 : μ.real {0} + μ.real {1} < 1) (hm : 1 < galtonWatsonOffspringMean μ) :
    ∃ s₀ ∈ Ioo (0 : ℝ) 1, (∀ s ∈ Icc (0 : ℝ) 1, gwPGF μ s = s ↔ s = s₀ ∨ s = 1) ∧
      P.real {ω | gwExtinctionTime V ω < ⊤} = s₀ := by
  obtain ⟨s₀, hs₀, hfix₀, huniq, -, -⟩ := gwPGF_supercritical_fixed_point hμ hp0 hp01 hm
  obtain ⟨-, -, hfix, hmin⟩ := hM.extinction_probability
  refine ⟨s₀, hs₀, fun s hs => ⟨fun h => ?_, ?_⟩, ?_⟩
  · rcases eq_or_lt_of_le hs.2 with h1 | h1
    · exact Or.inr h1
    · exact Or.inl (huniq s ⟨hs.1, h1⟩ h)
  · rintro (h | h) <;> subst h
    · exact hfix₀
    · exact gwPGF_one μ
  · have hle := hmin s₀ ⟨hs₀.1.le, hs₀.2.le⟩ hfix₀
    exact huniq _ ⟨measureReal_nonneg, lt_of_le_of_lt hle hs₀.2⟩ hfix

/-- Reusable form (e.g. for the critical Galton–Watson martingale of the
Martingales chapter): if `p₀ > 0` and the mean is `1`, extinction is almost
sure. -/
theorem IsGaltonWatsonModel.extinction_ae_of_critical (hM : IsGaltonWatsonModel P μ V)
    (hμ : Integrable (fun y : ℕ => (y : ℝ)) μ) (hp0 : 0 < μ.real {0})
    (hm : galtonWatsonOffspringMean μ = 1) :
    ∀ᵐ ω ∂P, ∃ n, gwGeneration V n ω = 0 := by
  have hp01 : μ.real {0} + μ.real {1} < 1 := by
    by_contra hcon
    have htail := gw_tail_two_real μ
    have hnn : 0 ≤ μ.real {y : ℕ | 2 ≤ y} := measureReal_nonneg
    have heq : μ.real {0} + μ.real {1} = 1 := by linarith
    have h2 : μ {y : ℕ | 2 ≤ y} = 0 := by
      rw [heq, sub_self] at htail
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 htail
    have hae : ∀ᵐ y : ℕ ∂μ, (y : ℝ) = ({1} : Set ℕ).indicator (1 : ℕ → ℝ) y := by
      rw [ae_iff]
      refine measure_mono_null (fun y hy => ?_) h2
      simp only [mem_ofPred_eq] at hy ⊢
      by_contra h; push Not at h
      interval_cases y <;> simp at hy
    have hmean : galtonWatsonOffspringMean μ = μ.real {1} := by
      rw [galtonWatsonOffspringMean, integral_congr_ae hae,
        integral_indicator_one (measurableSet_singleton 1)]
    linarith
  filter_upwards [(hM.extinction_of_mean_le_one hμ hp01 hm.le).2.2] with ω hω
  exact (gwExtinctionTime_lt_top_iff V ω).1 hω

/-! ### Extinction or explosion -/

/-- One-step probability of extinction from `z`: `𝐏(z,0) = p₀^z`. -/
theorem gw_transition_to_zero (z : ℕ) :
    (galtonWatsonTransitionMeasure μ z).real {0} = (μ.real {0}) ^ z := by
  let := galtonWatsonTransitionMeasure_probability μ z
  have h := galtonWatson_pgf_row μ (0 : unitInterval) z
  have hz : (fun y : ℕ => ((0 : unitInterval) : ℝ) ^ y) = ({0} : Set ℕ).indicator 1 := by
    ext y; rcases y with _ | y <;> simp
  rw [hz, integral_indicator_one (measurableSet_singleton 0),
    integral_indicator_one (measurableSet_singleton 0)] at h
  exact h

private lemma transition_zero_row (y : ℕ) :
    galtonWatsonTransitionMeasure μ 0 {y} = if y = 0 then 1 else 0 := by
  let := galtonWatson_rowLaw_probability μ
  have : galtonWatsonTransitionMeasure μ 0 = Measure.dirac 0 := by
    unfold galtonWatsonTransitionMeasure
    have : (fun row : ℕ → ℕ => galtonWatsonNextPopulation 0 row) = fun _ => 0 := by
      funext row; simp [galtonWatsonNextPopulation]
    rw [this, Measure.map_const, measure_univ, one_smul]
  rw [this, Measure.dirac_apply' _ (measurableSet_singleton y)]
  by_cases hy : y = 0 <;> simp [hy, eq_comm]

/-- Since `p₀ > 0`, `𝐏(z,0) = p₀^z > 0` for `z ≥ 1` and `0` is absorbing, so every
`z ∈ ℕ*` is transient. -/
theorem gw_positive_states_transient (hp0 : 0 < μ.real {0})
    (S : SourceMarkovProcess Ω ℕ)
    (hSK : S.transition = (fun z y => galtonWatsonTransitionMeasure μ z {y})) (z : ℕ)
    (hz : z ≠ 0) :
    0 < (S.transition z 0).toReal ∧ (S.transition z 0).toReal = (μ.real {0}) ^ z ∧
      (∀ n y, countableKernelPower S.transition n 0 y = if y = 0 then 1 else 0) ∧
      sourceStateTransient S.transition S.transition_row_sum z := by
  have hval : (S.transition z 0).toReal = (μ.real {0}) ^ z := by
    rw [hSK]; exact gw_transition_to_zero z
  have hpos : 0 < (S.transition z 0).toReal := by rw [hval]; positivity
  have habs : ∀ n y, countableKernelPower S.transition n 0 y = if y = 0 then 1 else 0 := by
    intro n
    induction n with
    | zero => intro y; simp [countableKernelPower, eq_comm]
    | succ n ih =>
      intro y
      rw [countableKernelPower, countableKernelComp]
      simp_rw [ih]
      simp only [ite_mul, one_mul, zero_mul, tsum_ite_eq]
      rw [hSK]; exact transition_zero_row y
  refine ⟨hpos, hval, habs, ?_⟩
  unfold sourceStateTransient
  refine canonical_oneWayAccessibility_transient_source S.transition S.transition_row_sum z 0
    ⟨1, one_pos, ?_⟩ ?_
  · have : countableKernelPower S.transition 1 z 0 = S.transition z 0 := by
      simp [countableKernelPower, countableKernelComp]
    rw [this]
    exact ENNReal.toReal_pos_iff.1 hpos |>.1
  · rintro ⟨n, -, hn⟩
    rw [habs, ite_eq_right hz] at hn
    exact lt_irrefl 0 hn

/-- Pathwise consequence of finitely many visits to each state of `ℕ*` together
with absorption at `0`. -/
theorem gw_path_dichotomy (z : ℕ → ℕ) (habs : ∀ n, z n = 0 → z (n + 1) = 0)
    (hfin : ∀ y, y ≠ 0 → {n | z n = y}.Finite) :
    (∀ N : ℕ, ∀ᶠ n in atTop, z n ∉ Icc 1 N) ∧
      ((∃ n, z n = 0) → Tendsto z atTop (𝓝 0)) ∧
      ((¬ ∃ n, z n = 0) → Tendsto z atTop atTop) := by
  have hexit : ∀ N : ℕ, ∀ᶠ n in atTop, z n ∉ Icc 1 N := by
    intro N
    have hf : {n | z n ∈ Icc 1 N}.Finite := by
      have : {n | z n ∈ Icc 1 N} = ⋃ y ∈ Icc 1 N, {n | z n = y} := by ext n; simp
      rw [this]
      exact (finite_Icc 1 N).biUnion fun y hy => hfin y (by have := hy.1; omega)
    rw [← Nat.cofinite_eq_atTop]
    exact hf.eventually_cofinite_notMem
  refine ⟨hexit, ?_, ?_⟩
  · rintro ⟨n, hn⟩
    have hall : ∀ m, n ≤ m → z m = 0 := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => exact hn
      | succ m _ ih => exact habs m ih
    exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨n, fun m hm => (hall m hm).symm⟩)
  · intro hne
    push Not at hne
    refine tendsto_atTop.2 fun N => ?_
    filter_upwards [hexit N] with n hn
    simp only [mem_Icc, not_and, not_le] at hn
    exact (hn (Nat.one_le_iff_ne_zero.2 (hne n))).le

/-- Almost surely, either the process dies out or it tends to infinity:
`lim Z_n = ∞` on `{T = ∞}` and `lim Z_n = 0` on `{T < ∞}`; moreover each state
`z ∈ ℕ*` is visited finitely often and the process eventually leaves every
finite interval of `ℕ*`. -/
theorem IsGaltonWatsonModel.extinction_or_explosion (hM : IsGaltonWatsonModel P μ V)
    (hp0 : 0 < μ.real {0}) :
    ∀ᵐ ω ∂P, (∀ y, y ≠ 0 → {n | gwGeneration V n ω = y}.Finite) ∧
      (∀ N : ℕ, ∀ᶠ n in atTop, gwGeneration V n ω ∉ Icc 1 N) ∧
      ((∃ n, gwGeneration V n ω = 0) ∨ Tendsto (fun n => gwGeneration V n ω) atTop atTop) ∧
      (gwExtinctionTime V ω < ⊤ → Tendsto (fun n => gwGeneration V n ω) atTop (𝓝 0)) ∧
      (gwExtinctionTime V ω = ⊤ → Tendsto (fun n => gwGeneration V n ω) atTop atTop) := by
  obtain ⟨S, hSP, hST, hSK⟩ := hM.markov
  subst hSP
  filter_upwards [sourceMarkov_transientTargets_finiteVisits_source S] with ω hω
  have hfin : ∀ y, y ≠ 0 → {n | gwGeneration V n ω = y}.Finite := by
    intro y hy
    have := (hω y (gw_positive_states_transient hp0 S hSK y hy).2.2.2).1
    simpa [hST] using this
  obtain ⟨hexit, hzero, hinf⟩ := gw_path_dichotomy (fun n => gwGeneration V n ω)
    (fun n h => gwGeneration_absorbed V h (n + 1) (by omega)) hfin
  refine ⟨hfin, hexit, ?_, fun h => hzero ((gwExtinctionTime_lt_top_iff V ω).1 h), fun h => ?_⟩
  · by_cases h : ∃ n, gwGeneration V n ω = 0
    · exact Or.inl h
    · exact Or.inr (hinf h)
  · refine hinf fun hex => ?_
    have := (gwExtinctionTime_lt_top_iff V ω).2 hex
    rw [h] at this
    exact lt_irrefl _ this

/-! ### Trichotomy of the mean -/

theorem gw_mean_pos (hp01 : μ.real {0} + μ.real {1} < 1)
    (hμ : Integrable (fun y : ℕ => (y : ℝ)) μ) : 0 < galtonWatsonOffspringMean μ := by
  unfold galtonWatsonOffspringMean
  rw [integral_pos_iff_support_of_nonneg (fun y => Nat.cast_nonneg y) hμ]
  refine lt_of_lt_of_le (pos_iff_ne_zero.2 (gw_tail_two_pos μ hp01)) (measure_mono fun y hy => ?_)
  simp only [Function.mem_support, ne_eq, Nat.cast_eq_zero]
  simp only [mem_ofPred_eq] at hy
  omega

/-- `E(Z_n) = m^n` for every `n` (with `Z_n` integrable). -/
theorem IsGaltonWatsonModel.mean_generation (hM : IsGaltonWatsonModel P μ V)
    (hμ : Integrable (fun y : ℕ => (y : ℝ)) μ) (hp01 : μ.real {0} + μ.real {1} < 1) (n : ℕ) :
    Integrable (fun ω => (gwGeneration V n ω : ℝ)) P ∧
      ∫ ω, (gwGeneration V n ω : ℝ) ∂P = (galtonWatsonOffspringMean μ) ^ n := by
  obtain ⟨S, hSP, hST, hSK⟩ := hM.markov
  subst hSP
  let := S.probability
  have hm := gw_mean_pos hp01 hμ
  have h0ae : (fun ω => (S.trajectory ω 0 : ℝ)) =ᵐ[S.measure] fun _ => (1 : ℝ) := by
    filter_upwards [hM.start] with ω hω
    simp [hST, gwGeneration, branchingPopulation, hω]
  have h0 : Integrable (fun ω => (S.trajectory ω 0 : ℝ)) S.measure :=
    (integrable_const (1 : ℝ)).congr h0ae.symm
  have hmart := galtonWatson_normalized_chain_martingale S μ hμ (fun z y => by rw [hSK]) h0 hm
  have hint : Integrable (fun ω => (S.trajectory ω n : ℝ)) S.measure := by
    have := (hmart.integrable n).mul_const (galtonWatsonOffspringMean μ ^ n)
    refine this.congr (ae_of_all _ fun ω => ?_)
    simp only
    field_simp
  have heq := hmart.setIntegral_eq (Nat.zero_le n) MeasurableSet.univ
  simp only [setIntegral_univ, pow_zero, div_one] at heq
  rw [integral_congr_ae h0ae, integral_div] at heq
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at heq
  have hpow : galtonWatsonOffspringMean μ ^ n ≠ 0 := pow_ne_zero _ hm.ne'
  simp only [hST] at hint heq
  refine ⟨hint, ?_⟩
  field_simp at heq
  linarith

/-- The trichotomy: `E(Z_n) ↘ 0` if `m < 1`, `E(Z_n) = 1` if `m = 1`,
`E(Z_n) ↗ ∞` if `m > 1`. -/
theorem IsGaltonWatsonModel.mean_trichotomy (hM : IsGaltonWatsonModel P μ V)
    (hμ : Integrable (fun y : ℕ => (y : ℝ)) μ) (hp01 : μ.real {0} + μ.real {1} < 1) :
    (galtonWatsonOffspringMean μ < 1 →
        StrictAnti (fun n => ∫ ω, (gwGeneration V n ω : ℝ) ∂P) ∧
        Tendsto (fun n => ∫ ω, (gwGeneration V n ω : ℝ) ∂P) atTop (𝓝 0)) ∧
      (galtonWatsonOffspringMean μ = 1 → ∀ n, ∫ ω, (gwGeneration V n ω : ℝ) ∂P = 1) ∧
      (1 < galtonWatsonOffspringMean μ →
        StrictMono (fun n => ∫ ω, (gwGeneration V n ω : ℝ) ∂P) ∧
        Tendsto (fun n => ∫ ω, (gwGeneration V n ω : ℝ) ∂P) atTop atTop) := by
  have hE : (fun n => ∫ ω, (gwGeneration V n ω : ℝ) ∂P) =
      fun n => (galtonWatsonOffspringMean μ) ^ n :=
    funext fun n => (hM.mean_generation hμ hp01 n).2
  have hm := gw_mean_pos hp01 hμ
  rw [hE]
  refine ⟨fun h => ⟨pow_right_strictAnti₀ hm h, tendsto_pow_atTop_nhds_zero_of_lt_one hm.le h⟩,
    fun h n => by rw [(hM.mean_generation hμ hp01 n).2, h, one_pow], fun h => ⟨pow_right_strictMono₀ h, tendsto_pow_atTop_atTop_of_one_lt h⟩⟩

end ProSto.Markov
