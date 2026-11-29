import ProSto.Martingales.DoobPositiveSupermartingaleOrdinaryFatou
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Conditional Fatou step for `doobsurmartpos`

Source: `ch-martingales.tex`, lines 1818–1822.  The source proves the
conditional inequality by testing against every event in `ℱ n`, applying
ordinary Fatou to the restricted integrals, and then identifying the
conditional expectation from its defining integrals.  The restricted-measure
Fatou step and the test-set identification are both proved below; only the
source theorem's process-limit inputs remain explicit.
-/

open MeasureTheory
open Filter
open scoped Topology ENNReal

namespace ProSto.Martingales

/-- Ordinary Fatou on a measurable event, in the nonnegative real-valued
form used in the course proof. An eventual upper bound on the integrals is
passed through Fatou directly, avoiding any unproved conditional Fatou API. -/
theorem setIntegral_le_of_eventually_integral_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {s : Set Ω}
    (X : ℕ → Ω → ℝ) (Xlim : Ω → ℝ)
    (hXint : ∀ n, Integrable (X n) μ)
    (hXnonneg : ∀ n, 0 ≤ᵐ[μ] X n)
    (hLimInt : Integrable Xlim μ)
    (hLimNonneg : 0 ≤ᵐ[μ] Xlim)
    (hConverges : ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 (Xlim ω)))
    (L : ℝ) (hLnonneg : 0 ≤ L)
    (hBound : ∀ᶠ n : ℕ in atTop,
      (∫ ω in s, X n ω ∂μ) ≤ L) :
    (∫ ω in s, Xlim ω ∂μ) ≤ L := by
  let z : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal (X n ω)
  have hzMeas (n : ℕ) : AEMeasurable (z n) μ := by
    dsimp [z]
    exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (hXint n).1.aemeasurable
  have hConvergesRestrict : ∀ᵐ ω ∂μ.restrict s,
      Tendsto (fun n => z n ω) atTop (𝓝 (ENNReal.ofReal (Xlim ω))) := by
    filter_upwards [hConverges.filter_mono ae_restrict_le] with ω hω
    exact (ENNReal.continuous_ofReal.tendsto _).comp hω
  have hLiminfEq : ∀ᵐ ω ∂μ.restrict s,
      Filter.liminf (fun n => z n ω) atTop = ENNReal.ofReal (Xlim ω) := by
    filter_upwards [hConvergesRestrict] with ω hω
    exact hω.liminf_eq
  have hFatou :
      (∫⁻ ω, Filter.liminf (fun n => z n ω) atTop ∂μ.restrict s) ≤
        Filter.liminf (fun n => ∫⁻ ω, z n ω ∂μ.restrict s) atTop :=
    lintegral_liminf_le' (fun n => (hzMeas n).restrict)
  have hLimitIntegralEq : ENNReal.ofReal (∫ ω in s, Xlim ω ∂μ) =
      ∫⁻ ω, ENNReal.ofReal (Xlim ω) ∂μ.restrict s :=
    ofReal_integral_eq_lintegral_ofReal hLimInt.integrableOn
      (hLimNonneg.filter_mono ae_restrict_le)
  have hSequenceIntegralEq (n : ℕ) : ENNReal.ofReal (∫ ω in s, X n ω ∂μ) =
      ∫⁻ ω, z n ω ∂μ.restrict s := by
    dsimp [z]
    exact ofReal_integral_eq_lintegral_ofReal (hXint n).integrableOn
      ((hXnonneg n).filter_mono ae_restrict_le)
  have hIntegralBound : ∀ᶠ n : ℕ in atTop,
      ∫⁻ ω, z n ω ∂μ.restrict s ≤ ENNReal.ofReal L := by
    filter_upwards [hBound] with n hn
    rw [← hSequenceIntegralEq]
    exact ENNReal.ofReal_le_ofReal hn
  have hLiminfBound :
      Filter.liminf (fun n => ∫⁻ ω, z n ω ∂μ.restrict s) atTop ≤ ENNReal.ofReal L :=
    Filter.liminf_le_of_frequently_le' hIntegralBound.frequently
  have hLimitBound : ∫⁻ ω, ENNReal.ofReal (Xlim ω) ∂μ.restrict s ≤ ENNReal.ofReal L := by
    calc
      ∫⁻ ω, ENNReal.ofReal (Xlim ω) ∂μ.restrict s =
          ∫⁻ ω, Filter.liminf (fun n => z n ω) atTop ∂μ.restrict s := by
        apply lintegral_congr_ae
        filter_upwards [hLiminfEq] with ω hω
        exact hω.symm
      _ ≤ Filter.liminf (fun n => ∫⁻ ω, z n ω ∂μ.restrict s) atTop := hFatou
      _ ≤ ENNReal.ofReal L := hLiminfBound
  rw [← hLimitIntegralEq, ENNReal.ofReal_le_ofReal_iff hLnonneg] at hLimitBound
  exact hLimitBound

/-- If the integral comparison holds on every `ℱ`-measurable event, then it
holds almost everywhere between the conditional expectation and the
`ℱ`-measurable comparison function.  This is the final test-set step in the
course's conditional Fatou argument. -/
theorem condExp_ae_le_of_setIntegral_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : MeasurableSpace Ω)
    (X Y : Ω → ℝ) (hℱ : ℱ ≤ mΩ)
    (hX : Integrable X μ) (hY : Integrable Y μ)
    (hYmeas : StronglyMeasurable[ℱ] Y)
    (hTests : ∀ s, MeasurableSet[ℱ] s →
      (∫ ω in s, X ω ∂μ) ≤ ∫ ω in s, Y ω ∂μ) :
    μ[X | ℱ] ≤ᵐ[μ] Y := by
  classical
  let C : Ω → ℝ := fun ω => μ[X | ℱ] ω
  have hCmeas : StronglyMeasurable[ℱ] C := stronglyMeasurable_condExp
  have hCint : Integrable C μ := integrable_condExp
  have hBadMeas : MeasurableSet[ℱ] {ω | Y ω < C ω} :=
    measurableSet_lt hYmeas.measurable hCmeas.measurable
  have hBadNull : μ {ω | Y ω < C ω} = 0 := by
    by_contra hBadPositive
    have hDiffInt : Integrable (fun ω => C ω - Y ω) μ := hCint.sub hY
    have hDiffNonneg : 0 ≤ᵐ[μ.restrict {ω | Y ω < C ω}]
        (fun ω => C ω - Y ω) := by
      filter_upwards [ae_restrict_mem (hℱ _ hBadMeas)] with ω hω
      exact sub_nonneg.mpr (le_of_lt hω)
    have hDiffIntOn : IntegrableOn (fun ω => C ω - Y ω)
        {ω | Y ω < C ω} μ := hDiffInt.integrableOn
    have hSupportPositive : 0 < μ
        (Function.support (fun ω => C ω - Y ω) ∩ {ω | Y ω < C ω}) := by
      have hsub : {ω | Y ω < C ω} ⊆
          Function.support (fun ω => C ω - Y ω) ∩ {ω | Y ω < C ω} := by
        intro ω hω
        constructor
        · change C ω - Y ω ≠ 0
          exact ne_of_gt (sub_pos.mpr hω)
        · exact hω
      exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hBadPositive) (measure_mono hsub)
    have hIntegralPositive : 0 <
        ∫ ω in {ω | Y ω < C ω}, (C ω - Y ω) ∂μ :=
      (setIntegral_pos_iff_support_of_nonneg_ae hDiffNonneg hDiffIntOn).2
        hSupportPositive
    have hCtest : (∫ ω in {ω | Y ω < C ω}, C ω ∂μ) =
        ∫ ω in {ω | Y ω < C ω}, X ω ∂μ :=
      setIntegral_condExp hℱ hX hBadMeas
    have hDiffEq : (∫ ω in {ω | Y ω < C ω}, (C ω - Y ω) ∂μ) =
        (∫ ω in {ω | Y ω < C ω}, X ω ∂μ) -
          ∫ ω in {ω | Y ω < C ω}, Y ω ∂μ := by
      rw [integral_sub hCint.integrableOn hY.integrableOn]
      rw [hCtest]
    have hDiffNonpos :
        (∫ ω in {ω | Y ω < C ω}, (C ω - Y ω) ∂μ) ≤ 0 := by
      rw [hDiffEq]
      linarith [hTests {ω | Y ω < C ω} hBadMeas]
    linarith
  have hResult : C ≤ᵐ[μ] Y := by
    change ∀ᵐ ω ∂μ, C ω ≤ Y ω
    rw [ae_iff]
    simpa [not_le] using hBadNull
  exact hResult

/-- Conditional Fatou for a nonnegative supermartingale, proved in the
course's order: restricted ordinary Fatou on each `ℱ n` event, the
supermartingale set-integral bound, then the defining integral property of
conditional expectation. -/
theorem supermartingale_condExp_limit_ae_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (Xlim : Ω → ℝ)
    (hX : Supermartingale X ℱ μ)
    (hXnonneg : ∀ n, 0 ≤ᵐ[μ] X n)
    (hXlim : Integrable Xlim μ)
    (hXlimNonneg : 0 ≤ᵐ[μ] Xlim)
    (hConverges : ∀ᵐ ω ∂μ,
      Tendsto (fun m => X m ω) atTop (𝓝 (Xlim ω)))
    (n : ℕ) :
    μ[Xlim | ℱ n] ≤ᵐ[μ] X n := by
  apply condExp_ae_le_of_setIntegral_le (ℱ n) Xlim (X n) (ℱ.le n)
    hXlim (hX.integrable n) (hX.stronglyMeasurable n)
  intro s hs
  apply setIntegral_le_of_eventually_integral_le (X := X) (Xlim := Xlim)
    (hXint := hX.integrable) (hXnonneg := hXnonneg)
    (hLimInt := hXlim) (hLimNonneg := hXlimNonneg)
    (hConverges := hConverges) (L := ∫ ω in s, X n ω ∂μ)
  · exact integral_nonneg_of_ae ((hXnonneg n).filter_mono ae_restrict_le)
  · filter_upwards [eventually_atTop.2 ⟨n, fun m hnm => hX.setIntegral_le hnm hs⟩]
      with m hm
    exact hm

end ProSto.Martingales
