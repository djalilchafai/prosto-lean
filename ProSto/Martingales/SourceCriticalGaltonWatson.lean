import ProSto.Markov.SourceGaltonWatsonLimitMartingale
import ProSto.Martingales.LpBoundedSourceTheoremWithSubcritical
import ProSto.Martingales.SourceSubmartingaleL1Bounded

/-!
# Non-u.i. counterexample: the critical Galton–Watson process

Source: `ch-martingales.tex`, example lines 2027–2053
("Contrexemple de martingale non u.i. : Galton–Watson critique").

Model (accepted structure `ProSto.Markov.IsGaltonWatsonModel`, on an arbitrary
probability space): rows `V (j+1)` of offspring numbers `X_{j+1,k} = V (j+1) ω k`
(indexed from `k = 0`), `M_0 = V 0 ω 0 = 1` a.s., and
`M_{n+1} = ∑_{k < M_n} X_{n+1,k}` (`gwGeneration`). The extinction time is
`T = inf {n ≥ 0 : M_n = 0} ∈ ℕ ∪ {∞}` (`gwExtinctionTime`).
Source hypotheses on `μ`: law on `ℕ`, `μ(0) > 0`, mean `1` (finite mean).
-/

open MeasureTheory ProbabilityTheory Filter Set ProSto.Markov ProSto.Conditioning
open scoped ENNReal Topology NNReal

noncomputable section
namespace ProSto.Martingales

local notation "Row" => ℕ → ℕ

/-- The population `M_n` as a real-valued process. -/
def gwRealPopulation {Ω : Type*} (V : ℕ → Ω → Row) (n : ℕ) (ω : Ω) : ℝ :=
  (gwGeneration V n ω : ℝ)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure ℕ} [IsProbabilityMeasure μ] {V : ℕ → Ω → Row}

/-- In the critical case with `μ(0) > 0`, the offspring law is not concentrated on
`{0,1}` (otherwise the mean would be `μ(1) = 1 - μ(0) < 1`). -/
theorem critical_gw_nondegenerate
    (hp0 : 0 < μ.real {0}) (hm : galtonWatsonOffspringMean μ = 1) :
    μ.real {0} + μ.real {1} < 1 := by
  by_contra hcon
  have htail := gw_tail_two_real μ
  have hnn : 0 ≤ μ.real {y : ℕ | 2 ≤ y} := measureReal_nonneg
  have heq : μ.real {0} + μ.real {1} = 1 := by
    have : μ.real {0} + μ.real {1} ≤ 1 := by linarith
    linarith [not_lt.1 hcon]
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

/-! ### The model (display of lines 2029–2031 and the i.i.d. family of line 2033) -/

/-- Lines 2029–2033: `M_{n+1} = X_{n+1,1} + ⋯ + X_{n+1,M_n}`, `M_0 = 1`, where the
`X_{j,k}` (`j ≥ 1`) are i.i.d. of law `μ`: each `X_{j+1,k}` has law `μ` and the whole
doubly indexed family is independent. Such a model exists for every law `μ`. -/
theorem source_critical_gw_recursion (hM : IsGaltonWatsonModel P μ V) :
    (∀ n ω, gwGeneration V (n + 1) ω =
        ∑ k ∈ Finset.range (gwGeneration V n ω), V (n + 1) ω k) ∧
      (∀ᵐ ω ∂P, gwGeneration V 0 ω = 1) ∧
      (∀ p : ℕ × ℕ, HasLaw (fun ω => V (p.1 + 1) ω p.2) μ P) ∧
      iIndepFun (fun (p : ℕ × ℕ) ω => V (p.1 + 1) ω p.2) P := by
  have hlaw : ∀ p : ℕ × ℕ, HasLaw (fun ω => V (p.1 + 1) ω p.2) μ P := by
    intro p
    have hev : HasLaw (fun r : Row => r p.2) μ (galtonWatsonOffspringRowLaw μ) :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) p.2).hasLaw
    exact hev.comp (hM.offspring_law p.1)
  refine ⟨fun n ω => gwGeneration_succ V n ω, ?_, hlaw, ?_⟩
  · filter_upwards [hM.start] with ω hω
    simpa [gwGeneration, branchingPopulation] using hω
  · refine iIndepFun_uncurry' (X := fun i j ω => V (i + 1) ω j)
      (fun i j => (measurable_pi_apply j).comp (hM.measurable (i + 1))) ?_ ?_
    · exact hM.indep.precomp (g := fun i => i + 1) (fun a b h => by simpa using h)
    · intro i
      refine (iIndepFun_iff_map_fun_eq_infinitePi_map (X := fun j ω => V (i + 1) ω j)
        (fun j => (measurable_pi_apply j).comp (hM.measurable (i + 1)))).2 ?_
      have h1 : P.map (fun ω j => V (i + 1) ω j) = galtonWatsonOffspringRowLaw μ :=
        (hM.offspring_law i).map_eq
      rw [h1, galtonWatsonOffspringRowLaw]
      congr 1
      funext j
      exact ((hlaw (i, j)).map_eq).symm

/-- The source hypotheses are satisfiable: `μ = (δ₀ + δ₂)/2` has `μ(0) > 0` and mean
`1`, and a Galton–Watson model with this law exists. -/
theorem source_critical_gw_hypotheses_satisfiable :
    ∃ μ : Measure ℕ, IsProbabilityMeasure μ ∧ Integrable (fun y : ℕ => (y : ℝ)) μ ∧
      0 < μ.real {0} ∧ galtonWatsonOffspringMean μ = 1 ∧
      ∃ P : Measure (ℕ → Row), IsProbabilityMeasure P ∧
        IsGaltonWatsonModel P μ (fun j v => v j) := by
  let ν : Measure ℕ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2
  have hprob : IsProbabilityMeasure ν := by
    constructor
    simp only [ν, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.inv_two_add_inv_two
  have hint : Integrable (fun y : ℕ => (y : ℝ)) ν := by
    refine Integrable.add_measure ?_ ?_ <;>
      exact (integrable_dirac (by simp)).smul_measure (by simp)
  refine ⟨ν, hprob, hint, ?_, ?_, isGaltonWatsonModel_exists ν⟩
  · simp [ν, measureReal_def, Measure.add_apply]
  · rw [galtonWatsonOffspringMean, integral_add_measure, integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac]
    · norm_num
    · exact (integrable_dirac (by simp)).smul_measure (by simp)
    · exact (integrable_dirac (by simp)).smul_measure (by simp)

/-! ### The critical martingale: extinction, no u.i., no `L^p` bound, heavy maximum -/

/-- Lines 2033–2052, for every critical Galton–Watson model (`μ(0) > 0`, finite mean
`1`), with `M_n = gwRealPopulation V n` and `T = gwExtinctionTime V`:
* `M` is a nonnegative martingale (natural filtration of `M`), integrable with
  `E(M_n) = 1`, hence bounded in `L¹` (`‖M_n‖₁ = 1`);
* `P(T < ∞)` is a fixed point of the generating function `g` of `μ`, and here
  `P(T < ∞) = 1`, i.e. `T < ∞` a.s.;
* `M_n → 0` a.s., and every a.s. limit `M_∞` of `M_n` is `0` a.s.;
* no `L¹` convergence: for no function `g` does `‖M_n - g‖₁ → 0`;
* `M` is not uniformly integrable;
* `M` is bounded in no `L^p`, `p > 1`: `sup_n E|M_n|^p = ∞`;
* `sup_n |M_n| ∉ L¹`: `E(sup_n |M_n|) = ∞` (supremum and expectation in `[0,∞]`),
  equivalently no integrable `G` dominates every `|M_n|` a.e. -/
theorem source_critical_galton_watson_not_UI (hM : IsGaltonWatsonModel P μ V)
    (hμ : Integrable (fun y : ℕ => (y : ℝ)) μ) (hp0 : 0 < μ.real {0})
    (hm : galtonWatsonOffspringMean μ = 1) :
    Martingale (gwRealPopulation V) (gwNaturalFiltration hM.measurable) P ∧
      (∀ n ω, 0 ≤ gwRealPopulation V n ω) ∧
      (∀ n, Integrable (gwRealPopulation V n) P ∧ ∫ ω, gwRealPopulation V n ω ∂P = 1) ∧
      (∀ n, eLpNorm (gwRealPopulation V n) 1 P = 1) ∧
      gwPGF μ (P.real {ω | gwExtinctionTime V ω < ⊤}) =
        P.real {ω | gwExtinctionTime V ω < ⊤} ∧
      P.real {ω | gwExtinctionTime V ω < ⊤} = 1 ∧
      (∀ᵐ ω ∂P, gwExtinctionTime V ω < ⊤) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n => gwRealPopulation V n ω) atTop (𝓝 0)) ∧
      (∀ Y : Ω → ℝ, (∀ᵐ ω ∂P, Tendsto (fun n => gwRealPopulation V n ω) atTop (𝓝 (Y ω))) →
        Y =ᵐ[P] 0) ∧
      (∀ g : Ω → ℝ,
        ¬ Tendsto (fun n => eLpNorm (gwRealPopulation V n - g) 1 P) atTop (𝓝 0)) ∧
      ¬ UniformIntegrable (gwRealPopulation V) 1 P ∧
      (∀ p : ℝ, 1 < p →
        ¬ (⨆ n, ∫⁻ ω, ENNReal.ofReal (|gwRealPopulation V n ω| ^ p) ∂P) < ∞) ∧
      (∫⁻ ω, ⨆ n, ENNReal.ofReal |gwRealPopulation V n ω| ∂P) = ∞ ∧
      ¬ ∃ G : Ω → ℝ, Integrable G P ∧ ∀ n, ∀ᵐ ω ∂P, |gwRealPopulation V n ω| ≤ G ω := by
  have hp01 := critical_gw_nondegenerate hp0 hm
  have hN : gwNormalized μ V = gwRealPopulation V := by
    funext n ω; simp [gwNormalized, gwRealPopulation, hm]
  obtain ⟨hmart, hnn, hone⟩ := hM.normalized_martingale hμ hp01
  rw [hN] at hmart hnn hone
  have hint : ∀ n, Integrable (gwRealPopulation V n) P := hmart.integrable
  have habs : ∀ n ω, |gwRealPopulation V n ω| = gwRealPopulation V n ω :=
    fun n ω => abs_of_nonneg (hnn n ω)
  have hL1 : ∀ n, eLpNorm (gwRealPopulation V n) 1 P = 1 := by
    intro n
    rw [eLpNorm_one_eq_lintegral_enorm (hint n).aestronglyMeasurable]
    have : ∫⁻ ω, ‖gwRealPopulation V n ω‖ₑ ∂P =
        ∫⁻ ω, ENNReal.ofReal (gwRealPopulation V n ω) ∂P :=
      lintegral_congr fun ω => Real.enorm_eq_ofReal (hnn n ω)
    rw [this, ← ofReal_integral_eq_lintegral_ofReal (hint n) (ae_of_all _ (hnn n)), hone n,
      ENNReal.ofReal_one]
  obtain ⟨-, hP1, hTae⟩ := hM.extinction_of_mean_le_one hμ hp01 hm.le
  have hfix := hM.extinction_probability.2.2.1
  have hlim0 : ∀ᵐ ω ∂P, Tendsto (fun n => gwRealPopulation V n ω) atTop (𝓝 0) := by
    filter_upwards [hTae] with ω hT
    obtain ⟨k, hk⟩ := (gwExtinctionTime_lt_top_iff V ω).1 hT
    exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨k, fun n hn => by
      simp [gwRealPopulation, gwGeneration_absorbed V hk n hn]⟩)
  have hY : ∀ Y : Ω → ℝ, (∀ᵐ ω ∂P, Tendsto (fun n => gwRealPopulation V n ω) atTop
      (𝓝 (Y ω))) → Y =ᵐ[P] 0 := by
    intro Y hYt
    filter_upwards [hYt, hlim0] with ω h1 h2
    exact tendsto_nhds_unique h1 h2
  have hnoL1 : ∀ g : Ω → ℝ,
      ¬ Tendsto (fun n => eLpNorm (gwRealPopulation V n - g) 1 P) atTop (𝓝 0) := by
    intro g hT
    have hTM := tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hT
    obtain ⟨ns, hns, hnsae⟩ := hTM.exists_seq_tendsto_ae
    have hg0 : g =ᵐ[P] 0 := by
      filter_upwards [hnsae, hlim0] with ω h1 h2
      exact tendsto_nhds_unique h1 (h2.comp hns.tendsto_atTop)
    have hc : ∀ n, eLpNorm (gwRealPopulation V n - g) 1 P = 1 := by
      intro n
      have hae : gwRealPopulation V n - g =ᵐ[P] gwRealPopulation V n := by
        filter_upwards [hg0] with ω h
        simp [h]
      rw [eLpNorm_congr_ae hae, hL1 n]
    simp only [hc] at hT
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hT)
  have hnotUI : ¬ UniformIntegrable (gwRealPopulation V) 1 P := by
    intro hUI
    exact hnoL1 0
      ((source_L1_convergence_iff_UI_general (gwRealPopulation V) 0 hint
        (integrable_zero Ω ℝ P) hlim0).2 hUI)
  refine ⟨hmart, hnn, fun n => ⟨hint n, hone n⟩, hL1, hfix, hP1, hTae, hlim0, hY, hnoL1,
    hnotUI, ?_, ?_⟩
  · intro q hq hB
    obtain ⟨L, hSub, -, -, -⟩ :=
      martingale_or_positive_submartingale_Lp_bounded_source_with_subcritical
        (gwNaturalFiltration hM.measurable) (gwRealPopulation V) (Or.inl hmart) q hq hB
    have hT1 := (hSub 1 le_rfl hq).2.2.2
    simp only [ENNReal.ofReal_one] at hT1
    exact hnoL1 L hT1
  · obtain ⟨h1, h2⟩ := hM.normalized_sup_not_integrable hμ hp01 hm.le
    rw [hN] at h1 h2
    exact ⟨by simpa only [habs] using h1, by simpa only [habs] using h2⟩

/-! ### Footnote: the Markov chain argument -/

/-- Footnote of lines 2040–2044: `M` is a Markov chain on `ℕ` (transition of the
Galton–Watson chain); `0` is absorbing; every state `z ≠ 0` leads to `0` in one step
(`𝐏(z,0) = μ(0)^z > 0`) and is therefore transient; consequently, almost surely,
either `M_n` reaches (hence converges to) `0` or `M_n → ∞`. -/
theorem source_critical_gw_markov_footnote (hM : IsGaltonWatsonModel P μ V)
    (hp0 : 0 < μ.real {0}) :
    (∃ S : SourceMarkovProcess Ω ℕ, S.measure = P ∧
      (∀ n ω, S.trajectory ω n = gwGeneration V n ω) ∧
      S.transition = (fun z y => galtonWatsonTransitionMeasure μ z {y}) ∧
      (∀ n y, countableKernelPower S.transition n 0 y = if y = 0 then 1 else 0) ∧
      ∀ z, z ≠ 0 → 0 < (S.transition z 0).toReal ∧
        (S.transition z 0).toReal = (μ.real {0}) ^ z ∧
        sourceStateTransient S.transition S.transition_row_sum z) ∧
      ∀ᵐ ω ∂P, (Tendsto (fun n => gwGeneration V n ω) atTop (𝓝 0) ∨
        Tendsto (fun n => gwGeneration V n ω) atTop atTop) := by
  obtain ⟨S, hSP, hST, hSK⟩ := hM.markov
  refine ⟨⟨S, hSP, hST, hSK, ?_, fun z hz => ?_⟩, ?_⟩
  · have hz1 := gw_positive_states_transient hp0 S hSK 1 one_ne_zero
    exact hz1.2.2.1
  · obtain ⟨h1, h2, -, h4⟩ := gw_positive_states_transient hp0 S hSK z hz
    exact ⟨h1, h2, h4⟩
  · filter_upwards [hM.extinction_or_explosion hp0] with ω hω
    obtain ⟨-, -, hor, h0, -⟩ := hω
    rcases hor with h | h
    · exact Or.inl (h0 ((gwExtinctionTime_lt_top_iff V ω).2 h))
    · exact Or.inr h

end ProSto.Martingales
