import ProSto.Markov.SourceGaltonWatsonExtinction
import Mathlib.Probability.Martingale.Convergence

/-! The normalized Galton–Watson martingale `Y_n = Z_n / m^n` of `ch-markov.tex`
(subsection "Martingales" of the Galton–Watson example): martingale for the
natural filtration of `Z`, almost sure convergence to a nonnegative integrable
`Y_∞`, growth `Z_n ∼ m^n Y_∞` on `{Y_∞ > 0}`, inclusion `{T < ∞} ⊂ {Y_∞ = 0}`,
`P(Y_∞ > 0) = 0` when `m ≤ 1`, and non-integrability of `sup_n Z_n / m^n` when
`m ≤ 1`. -/

open MeasureTheory ProbabilityTheory Filter Topology Set ProSto.Conditioning
open scoped ENNReal NNReal

noncomputable section
namespace ProSto.Markov

local notation "Row" => ℕ → ℕ

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Natural filtration of the population process `(Z_n)`: `σ(Z_0, …, Z_n)`. -/
def gwNaturalFiltration {V : ℕ → Ω → Row} (hm : ∀ j, Measurable (V j)) :
    Filtration ℕ ‹MeasurableSpace Ω› :=
  generalPathNaturalFiltration (fun ω n => gwGeneration V n ω)
    (fun i => gwGeneration_measurable hm i)

/-- The normalized population `Y_n = Z_n / m^n`. -/
def gwNormalized (μ : Measure ℕ) (V : ℕ → Ω → Row) (n : ℕ) (ω : Ω) : ℝ :=
  (gwGeneration V n ω : ℝ) / galtonWatsonOffspringMean μ ^ n

private lemma filtration_congr {X Y : Ω → ℕ → ℕ} (h : X = Y)
    (hX : ∀ i, Measurable (fun ω => X ω i)) (hY : ∀ i, Measurable (fun ω => Y ω i)) :
    generalPathNaturalFiltration X hX = generalPathNaturalFiltration Y hY := by
  subst h; rfl

variable {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℕ} [IsProbabilityMeasure μ]
  {V : ℕ → Ω → Row}

/-- `(Y_n = Z_n/m^n)` is a nonnegative martingale for the natural filtration of `Z`,
with `E(Y_n) = 1`. -/
theorem IsGaltonWatsonModel.normalized_martingale (hM : IsGaltonWatsonModel P μ V)
    (hμ : Integrable (fun y : ℕ => (y : ℝ)) μ) (hp01 : μ.real {0} + μ.real {1} < 1) :
    Martingale (gwNormalized μ V) (gwNaturalFiltration hM.measurable) P ∧
      (∀ n ω, 0 ≤ gwNormalized μ V n ω) ∧ ∀ n, ∫ ω, gwNormalized μ V n ω ∂P = 1 := by
  have hm := gw_mean_pos hp01 hμ
  refine ⟨?_, fun n ω => div_nonneg (Nat.cast_nonneg _) (pow_nonneg hm.le n), fun n => ?_⟩
  · obtain ⟨S, hSP, hST, hSK⟩ := hM.markov
    subst hSP
    let := S.probability
    have h0ae : (fun ω => (S.trajectory ω 0 : ℝ)) =ᵐ[S.measure] fun _ => (1 : ℝ) := by
      filter_upwards [hM.start] with ω hω
      simp [hST, gwGeneration, branchingPopulation, hω]
    have h0 : Integrable (fun ω => (S.trajectory ω 0 : ℝ)) S.measure :=
      (integrable_const (1 : ℝ)).congr h0ae.symm
    have hmart := galtonWatson_normalized_chain_martingale S μ hμ (fun z y => by rw [hSK]) h0 hm
    have htraj : S.trajectory = fun ω n => gwGeneration V n ω := funext fun ω => funext fun n => hST n ω
    have hF : sourceMarkovProcessFiltration S = gwNaturalFiltration hM.measurable :=
      filtration_congr htraj _ _
    rw [← hF]
    convert hmart using 1
    funext n ω
    simp [gwNormalized, hST]
  · show ∫ ω, (gwGeneration V n ω : ℝ) / galtonWatsonOffspringMean μ ^ n ∂P = 1
    rw [integral_div, (hM.mean_generation hμ hp01 n).2]
    exact div_self (pow_ne_zero _ hm.ne')

/-- `Y_n` converges almost surely to a nonnegative integrable (hence a.s. finite)
real random variable `Y_∞`. -/
theorem IsGaltonWatsonModel.normalized_limit (hM : IsGaltonWatsonModel P μ V)
    (hμ : Integrable (fun y : ℕ => (y : ℝ)) μ) (hp01 : μ.real {0} + μ.real {1} < 1) :
    ∃ Y : Ω → ℝ, Integrable Y P ∧ (∀ᵐ ω ∂P, 0 ≤ Y ω) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n => gwNormalized μ V n ω) atTop (𝓝 (Y ω)) := by
  obtain ⟨hmart, hnn, hone⟩ := hM.normalized_martingale hμ hp01
  have hbdd : ∀ n, eLpNorm (gwNormalized μ V n) 1 P ≤ (1 : ℝ≥0) := by
    intro n
    rw [eLpNorm_one_eq_lintegral_eNorm (hmart.integrable n).aestronglyMeasurable]
    have : ∫⁻ ω, ‖gwNormalized μ V n ω‖ₑ ∂P = ∫⁻ ω, ENNReal.ofReal (gwNormalized μ V n ω) ∂P :=
      lintegral_congr fun ω => Real.eNorm_eq_ofReal (hnn n ω)
    rw [this, ← ofReal_integral_eq_lintegral_ofReal (hmart.integrable n)
      (ae_of_all _ (hnn n)), hone n]
    simp
  have hbdd' := (iSup_le hbdd).trans_lt ENNReal.coe_lt_top
  let Y := (gwNaturalFiltration hM.measurable).limitProcess (gwNormalized μ V) P
  have hlim := hmart.submartingale.ae_tendsto_limitProcess hbdd'
  refine ⟨Y, (memLp_one_iff_integrable.1 (hmart.submartingale.memLp_limitProcess hbdd')), ?_, hlim⟩
  filter_upwards [hlim] with ω hω
  exact ge_of_tendsto' hω fun n => hnn n ω

/-- For any almost sure limit `Y_∞` of `Y_n`: `Z_n ∼ m^n Y_∞` almost surely on
`{Y_∞ > 0}`, and `{T < ∞} ⊂ {Y_∞ = 0}` almost surely (since `Y_n = 0` for `n ≥ T`). -/
theorem IsGaltonWatsonModel.normalized_limit_growth (hM : IsGaltonWatsonModel P μ V)
    (hμ : Integrable (fun y : ℕ => (y : ℝ)) μ) (hp01 : μ.real {0} + μ.real {1} < 1)
    (Y : Ω → ℝ) (hY : ∀ᵐ ω ∂P, Tendsto (fun n => gwNormalized μ V n ω) atTop (𝓝 (Y ω))) :
    (∀ (n : ℕ) ω, gwExtinctionTime V ω ≤ (n : ℕ∞) → gwNormalized μ V n ω = 0) ∧
      (∀ᵐ ω ∂P, 0 < Y ω → Tendsto (fun n => (gwGeneration V n ω : ℝ) /
        (galtonWatsonOffspringMean μ ^ n * Y ω)) atTop (𝓝 1)) ∧
      ∀ᵐ ω ∂P, gwExtinctionTime V ω < ⊤ → Y ω = 0 := by
  have hm := gw_mean_pos hp01 hμ
  have hzero : ∀ (n : ℕ) ω, gwExtinctionTime V ω ≤ (n : ℕ∞) → gwNormalized μ V n ω = 0 := by
    intro n ω h
    simp [gwNormalized, gwGeneration_eq_zero_of_extinctionTime_le V h]
  refine ⟨hzero, ?_, ?_⟩
  · filter_upwards [hY] with ω hω hpos
    have h := hω.div_const (Y ω)
    rw [div_self hpos.ne'] at h
    refine h.congr fun n => ?_
    simp only [gwNormalized]
    rw [div_div]
  · filter_upwards [hY] with ω hω hT
    obtain ⟨k, hk⟩ := (gwExtinctionTime_lt_top_iff V ω).1 hT
    have h0 : Tendsto (fun n => gwNormalized μ V n ω) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_atTop.2 ⟨k, fun n hn =>
        (hzero n ω ((gwExtinctionTime_le_of_eq_zero V hk).trans (by exact_mod_cast hn))).symm⟩)
    exact tendsto_nhds_unique hω h0

/-- Sub-critical and critical cases (`m ≤ 1`): `P(Y_∞ > 0) = 0`. -/
theorem IsGaltonWatsonModel.normalized_limit_zero_of_mean_le_one
    (hM : IsGaltonWatsonModel P μ V)
    (hμ : Integrable (fun y : ℕ => (y : ℝ)) μ) (hp01 : μ.real {0} + μ.real {1} < 1)
    (hm1 : galtonWatsonOffspringMean μ ≤ 1)
    (Y : Ω → ℝ) (hY : ∀ᵐ ω ∂P, Tendsto (fun n => gwNormalized μ V n ω) atTop (𝓝 (Y ω))) :
    P {ω | 0 < Y ω} = 0 := by
  have hext := (hM.extinction_of_mean_le_one hμ hp01 hm1).2.2
  have hinc := (hM.normalized_limit_growth hμ hp01 Y hY).2.2
  have h : ∀ᵐ ω ∂P, ¬ (0 < Y ω) := by
    filter_upwards [hext, hinc] with ω h1 h2
    rw [h2 h1]; exact lt_irrefl 0
  rw [ae_iff] at h
  simpa only [not_not] using h

/-- Sub-critical and critical cases (`m ≤ 1`): `sup_n Z_n/m^n ∉ L¹`, i.e.
`E(sup_n Y_n) = ∞` (supremum taken in `[0,∞]`); equivalently no integrable
function dominates all the `Y_n`. -/
theorem IsGaltonWatsonModel.normalized_sup_not_integrable (hM : IsGaltonWatsonModel P μ V)
    (hμ : Integrable (fun y : ℕ => (y : ℝ)) μ) (hp01 : μ.real {0} + μ.real {1} < 1)
    (hm1 : galtonWatsonOffspringMean μ ≤ 1) :
    ∫⁻ ω, ⨆ n, ENNReal.ofReal (gwNormalized μ V n ω) ∂P = ∞ ∧
      ¬ ∃ G : Ω → ℝ, Integrable G P ∧ ∀ n, ∀ᵐ ω ∂P, |gwNormalized μ V n ω| ≤ G ω := by
  obtain ⟨hmart, hnn, hone⟩ := hM.normalized_martingale hμ hp01
  have hext := (hM.extinction_of_mean_le_one hμ hp01 hm1).2.2
  have hmeas : ∀ n, Measurable (gwNormalized μ V n) := fun n =>
    ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
      (gwGeneration_measurable hM.measurable n)).div_const _
  have hlim0 : ∀ᵐ ω ∂P, Tendsto (fun n => gwNormalized μ V n ω) atTop (𝓝 0) := by
    filter_upwards [hext] with ω hT
    obtain ⟨k, hk⟩ := (gwExtinctionTime_lt_top_iff V ω).1 hT
    exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨k, fun n hn => by
      simp [gwNormalized, gwGeneration_absorbed V hk n hn]⟩)
  have hint1 : ∀ n, ∫⁻ ω, ENNReal.ofReal (gwNormalized μ V n ω) ∂P = 1 := by
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (hmart.integrable n) (ae_of_all _ (hnn n)),
      hone n, ENNReal.ofReal_one]
  -- dominated convergence in `[0,∞]` with the bound `sup_n Y_n` would give `1 → 0`
  have key : ∀ bound : Ω → ℝ≥0∞, Measurable bound → ∫⁻ ω, bound ω ∂P ≠ ∞ →
      (∀ n, ∀ᵐ ω ∂P, ENNReal.ofReal (gwNormalized μ V n ω) ≤ bound ω) → False := by
    intro bound hbm hfin hb
    have h := tendsto_lintegral_of_dominated_convergence (μ := P)
      (F := fun n ω => ENNReal.ofReal (gwNormalized μ V n ω)) (f := fun _ => 0) bound
      (fun n => ENNReal.measurable_ofReal.comp (hmeas n)) hb hfin
      (by
        filter_upwards [hlim0] with ω hω
        have := (ENNReal.continuous_ofReal.tendsto 0).comp hω
        rw [ENNReal.ofReal_zero] at this
        exact this)
    simp only [hint1, lintegral_zero] at h
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)
  refine ⟨?_, ?_⟩
  · by_contra hne
    exact key _ (Measurable.iSup fun n => ENNReal.measurable_ofReal.comp (hmeas n)) hne
      (fun n => ae_of_all _ fun ω => le_iSup (fun n => ENNReal.ofReal (gwNormalized μ V n ω)) n)
  · rintro ⟨G, hG, hdom⟩
    have hGm := hG.aemeasurable
    refine key (fun ω => ENNReal.ofReal (hGm.mk G ω))
      (ENNReal.measurable_ofReal.comp hGm.measurable_mk) ?_ fun n => ?_
    · have hc : ∫⁻ ω, ENNReal.ofReal (hGm.mk G ω) ∂P = ∫⁻ ω, ENNReal.ofReal (G ω) ∂P :=
        lintegral_congr_ae (by filter_upwards [hGm.ae_eq_mk] with ω h; rw [h])
      rw [hc]
      exact hG.lintegral_lt_top.ne
    · filter_upwards [hdom n, hGm.ae_eq_mk] with ω h1 h2
      rw [← h2]
      exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans h1)

end ProSto.Markov
