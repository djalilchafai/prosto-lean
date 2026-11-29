import ProSto.Martingales.ReverseMartingaleSourceUpcrossingBound
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! Source `cvmarenv`: the decreasing L¹ moments and Fatou make the extended
limit finite almost surely and integrable. No integrable-limit premise is used. -/
open MeasureTheory Filter
open scoped Topology ENNReal
namespace ProSto.Martingales

theorem SourceReverseMartingale.norm_integral_antitone
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → ℝ}
    (hX : SourceReverseMartingale G X μ) : Antitone (fun n => ∫ ω, ‖X n ω‖ ∂μ) := by
  intro i j hij
  have he := integral_congr_ae ((hX.conditional_iterate hij).fun_comp norm)
  exact he.symm.trans_le (integral_norm_condExp_le (μ := μ) (m := G j) (X i))

theorem SourceReverseMartingale.norm_integral_le_initial
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → ℝ}
    (hX : SourceReverseMartingale G X μ) (n : ℕ) :
    (∫ ω, ‖X n ω‖ ∂μ) ≤ ∫ ω, ‖X 0 ω‖ ∂μ := by
  exact hX.norm_integral_antitone (Nat.zero_le n)

theorem SourceReverseMartingale.real_integrable_limit
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : ℕ → MeasurableSpace Ω} {X : ℕ → Ω → ℝ}
    (hX : SourceReverseMartingale G X μ) :
    ∃ L : Ω → ℝ, Integrable L μ ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (L ω))) ∧
      (∫ ω, ‖L ω‖ ∂μ) ≤ ∫ ω, ‖X 0 ω‖ ∂μ := by
  let R : Ω → ℝ≥0∞ := fun ω => liminf (fun n => ENNReal.ofReal ‖X n ω‖) atTop
  let F : Ω → EReal := fun ω => liminf (fun n => (X n ω : EReal)) atTop
  let L : Ω → ℝ := fun ω => (F ω).toReal
  have hm (n : ℕ) : Measurable (X n) := ((hX.measurable n).mono (hX.le_ambient n)).measurable
  have hRmeas : Measurable R := Measurable.liminf (fun n => ENNReal.measurable_ofReal.comp (hm n).norm)
  have hFmeas : Measurable F := Measurable.liminf (fun n => measurable_coe_real_ereal.comp (hm n))
  have hFatou : (∫⁻ ω, R ω ∂μ) ≤ ENNReal.ofReal (∫ ω, ‖X 0 ω‖ ∂μ) := by
    apply (lintegral_liminf_le (fun n => ENNReal.measurable_ofReal.comp (hm n).norm)).trans
    apply liminf_le_of_frequently_le'
    apply Filter.Frequently.of_forall
    intro n
    change (∫⁻ ω, ENNReal.ofReal ‖X n ω‖ ∂μ) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal (hX.integrable n).norm
      (ae_of_all μ fun ω => norm_nonneg (X n ω))]
    exact ENNReal.ofReal_le_ofReal (hX.norm_integral_le_initial n)
  have hRfinite : ∀ᵐ ω ∂μ, R ω < ⊤ := ae_lt_top hRmeas (hFatou.trans_lt ENNReal.ofReal_lt_top).ne
  have hFconv : ∀ᵐ ω ∂μ, Tendsto (fun n => (X n ω : EReal)) atTop (𝓝 (F ω)) := by
    filter_upwards [hX.extended_limit] with ω hω
    obtain ⟨ell,hell⟩ := hω
    have he : F ω=ell := hell.liminf_eq
    rwa [he]
  have hreal : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (L ω)) := by
    filter_upwards [hFconv,hRfinite] with ω hconv hfin
    have hpos : (F ω).toENNReal ≤ R ω := by
      have hc : Tendsto (fun n => ENNReal.ofReal (X n ω)) atTop (𝓝 ((F ω).toENNReal)) := by
        simpa only [Function.comp_def, EReal.real_coe_toENNReal] using EReal.continuous_toENNReal.continuousAt.tendsto.comp hconv
      rw [← hc.liminf_eq]
      exact liminf_le_liminf (Filter.Eventually.of_forall fun n => ENNReal.ofReal_le_ofReal (le_abs_self _))
    have hneg : (-F ω).toENNReal ≤ R ω := by
      have hc : Tendsto (fun n => ENNReal.ofReal (-X n ω)) atTop (𝓝 ((-F ω).toENNReal)) := by
        simpa only [Function.comp_def, ← EReal.coe_neg, EReal.real_coe_toENNReal] using
          EReal.continuous_toENNReal.continuousAt.tendsto.comp hconv.neg
      rw [← hc.liminf_eq]
      exact liminf_le_liminf (Filter.Eventually.of_forall fun n => ENNReal.ofReal_le_ofReal (neg_le_abs _))
    have htop : F ω ≠ ⊤ := by intro he; rw [he] at hpos; simpa using hpos.trans_lt hfin
    have hbot : F ω ≠ ⊥ := by intro he; rw [he] at hneg; simpa using hneg.trans_lt hfin
    have hc := (EReal.tendsto_toReal htop hbot).comp hconv
    simpa only [Function.comp_def, EReal.toReal_coe] using hc
  have hLeq : (fun ω => ENNReal.ofReal ‖L ω‖) =ᵐ[μ] R := by
    filter_upwards [hreal] with ω hω
    exact ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp hω.norm).liminf_eq).symm
  have hNormInt : Integrable (fun ω => ‖L ω‖) μ := by
    apply (lintegral_ofReal_ne_top_iff_integrable (hFmeas.ereal_toReal.norm.aestronglyMeasurable)
      (ae_of_all μ fun ω => norm_nonneg (L ω))).mp
    rw [lintegral_congr_ae hLeq]
    exact (hFatou.trans_lt ENNReal.ofReal_lt_top).ne
  have hLint : Integrable L μ := (integrable_norm_iff hFmeas.ereal_toReal.aestronglyMeasurable).mp hNormInt
  refine ⟨L,hLint,hreal,?_⟩
  have he : ENNReal.ofReal (∫ ω, ‖L ω‖ ∂μ) ≤ ENNReal.ofReal (∫ ω, ‖X 0 ω‖ ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hNormInt (ae_of_all μ fun ω => norm_nonneg (L ω)),
      lintegral_congr_ae hLeq]
    exact hFatou
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  simpa only [ENNReal.toReal_ofReal (integral_nonneg fun ω => norm_nonneg (L ω)),
    ENNReal.toReal_ofReal (integral_nonneg fun ω => norm_nonneg (X 0 ω))] using hr

end ProSto.Martingales
