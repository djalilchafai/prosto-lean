import ProSto.Martingales.DoobPositiveSupermartingaleInverseLimit
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Ordinary Fatou for the limit in `doobsurmartpos`

Source: `ch-martingales.tex`, proof of `doobsurmartpos`, lines 1814–1817.
The a.s. extended-real limit supplied by the inverse-transform step is
measurable as the liminf of the adapted coordinates. Ordinary Fatou gives its
integral bound, while the supermartingale inequality bounds every coordinate's
expectation by the initial one. Finiteness a.e. and integrability of the
`toReal` representative follow from that finite integral.

This is the unconditional Fatou step only; the conditional Fatou argument at
source lines 1818–1822 is not included.
-/

open Filter MeasureTheory
open scoped ENNReal Topology NNReal

namespace ProSto.Martingales

/-- The source's ordinary Fatou estimate and integrability conclusion for
the extended-real limit of a nonnegative supermartingale. -/
theorem doobPositiveSupermartingale_ordinaryFatou
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (Xlim : Ω → ℝ≥0∞)
    (hX : Supermartingale X ℱ μ)
    (hXnonneg : ∀ n, 0 ≤ᵐ[μ] X n)
    (hXlimit : ∀ᵐ ω ∂μ,
      Tendsto (fun n => ENNReal.ofReal (X n ω)) atTop (𝓝 (Xlim ω))) :
    Integrable (fun ω => (Xlim ω).toReal) μ ∧
      ∫ ω, (Xlim ω).toReal ∂μ ≤ ∫ ω, X 0 ω ∂μ ∧
      (∀ᵐ ω ∂μ, Xlim ω < ∞) := by
  classical
  let z : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal (X n ω)
  have hzMeas (n : ℕ) : Measurable (z n) := by
    dsimp [z]
    exact ENNReal.measurable_ofReal.comp
      ((hX.stronglyAdapted n).mono (ℱ.le n)).measurable
  have hLiminfEq : ∀ᵐ ω ∂μ,
      Filter.liminf (fun n => z n ω) atTop = Xlim ω := by
    filter_upwards [hXlimit] with ω hω
    exact hω.liminf_eq
  have hXlimMeas : AEMeasurable Xlim μ := by
    have hLiminfMeas : AEMeasurable
        (fun ω => Filter.liminf (fun n => z n ω) atTop) μ :=
      AEMeasurable.liminf fun n => (hzMeas n).aemeasurable
    exact hLiminfMeas.congr hLiminfEq
  have hCoordinateExpectation (n : ℕ) :
      ∫ ω, X n ω ∂μ ≤ ∫ ω, X 0 ω ∂μ := by
    have hConditional := hX.2.1 0 n (Nat.zero_le n)
    calc
      ∫ ω, X n ω ∂μ = ∫ ω, μ[X n | ℱ 0] ω ∂μ := by
        symm
        exact integral_condExp (ℱ.le 0)
      _ ≤ ∫ ω, X 0 ω ∂μ :=
        integral_mono_ae integrable_condExp (hX.integrable 0) hConditional
  have hzIntegralBound (n : ℕ) :
      ∫⁻ ω, z n ω ∂μ ≤ ENNReal.ofReal (∫ ω, X 0 ω ∂μ) := by
    calc
      ∫⁻ ω, z n ω ∂μ = ENNReal.ofReal (∫ ω, X n ω ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal (hX.integrable n) (hXnonneg n)).symm
      _ ≤ ENNReal.ofReal (∫ ω, X 0 ω ∂μ) :=
        ENNReal.ofReal_le_ofReal (hCoordinateExpectation n)
  have hFatou :
      (∫⁻ ω, Filter.liminf (fun n => z n ω) atTop ∂μ) ≤
        Filter.liminf (fun n => ∫⁻ ω, z n ω ∂μ) atTop :=
    lintegral_liminf_le hzMeas
  have hLiminfEqSymm : Xlim =ᵐ[μ]
      fun ω => Filter.liminf (fun n => z n ω) atTop :=
    hLiminfEq.mono fun _ h => h.symm
  have hIntegralLiminfBound :
      Filter.liminf (fun n => ∫⁻ ω, z n ω ∂μ) atTop ≤
        ENNReal.ofReal (∫ ω, X 0 ω ∂μ) :=
    Filter.liminf_le_of_frequently_le'
      (Filter.Frequently.of_forall hzIntegralBound)
  have hXlimIntegral :
      ∫⁻ ω, Xlim ω ∂μ ≤ ENNReal.ofReal (∫ ω, X 0 ω ∂μ) := by
    calc
      ∫⁻ ω, Xlim ω ∂μ =
          ∫⁻ ω, Filter.liminf (fun n => z n ω) atTop ∂μ :=
        lintegral_congr_ae hLiminfEqSymm
      _ ≤ Filter.liminf (fun n => ∫⁻ ω, z n ω ∂μ) atTop := hFatou
      _ ≤ ENNReal.ofReal (∫ ω, X 0 ω ∂μ) := hIntegralLiminfBound
  have hXlimFinite : ∀ᵐ ω ∂μ, Xlim ω < ∞ :=
    ae_lt_top' hXlimMeas
      (ne_of_lt (lt_of_le_of_lt hXlimIntegral ENNReal.ofReal_lt_top))
  have hEmbedding : (fun ω => ENNReal.ofReal (Xlim ω).toReal) =ᵐ[μ] Xlim := by
    filter_upwards [hXlimFinite] with ω hω
    exact ENNReal.ofReal_toReal hω.ne
  have hXlimRealNonneg : 0 ≤ᵐ[μ] fun ω => (Xlim ω).toReal := by
    filter_upwards with ω
    exact ENNReal.toReal_nonneg
  have hXlimRealIntegrable : Integrable (fun ω => (Xlim ω).toReal) μ := by
    apply (lintegral_ofReal_ne_top_iff_integrable
      (hXlimMeas.ennreal_toReal.aestronglyMeasurable) hXlimRealNonneg).1
    have hIntegralEq := lintegral_congr_ae hEmbedding
    rw [hIntegralEq]
    exact ne_of_lt (lt_of_le_of_lt hXlimIntegral ENNReal.ofReal_lt_top)
  have hRealEmbeddingIntegral :
      ENNReal.ofReal (∫ ω, (Xlim ω).toReal ∂μ) =
        ∫⁻ ω, ENNReal.ofReal (Xlim ω).toReal ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hXlimRealIntegrable hXlimRealNonneg
  have hENNRealRealBound :
      ∫⁻ ω, ENNReal.ofReal (Xlim ω).toReal ∂μ ≤
        ENNReal.ofReal (∫ ω, X 0 ω ∂μ) := by
    rw [lintegral_congr_ae hEmbedding]
    exact hXlimIntegral
  have hInitialNonneg : 0 ≤ ∫ ω, X 0 ω ∂μ :=
    integral_nonneg_of_ae (hXnonneg 0)
  have hRealBound := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (le_trans (le_of_eq hRealEmbeddingIntegral) hENNRealRealBound)
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hXlimRealNonneg),
    ENNReal.toReal_ofReal hInitialNonneg] at hRealBound
  exact ⟨hXlimRealIntegrable, hRealBound, hXlimFinite⟩

/-- Assemble the source's pathwise inverse-transform convergence with ordinary
Fatou. The limit is explicitly the inverse of the `Y∞` already constructed by
the Doob decomposition module; it is not an additional limit hypothesis. -/
theorem doobPositiveSupermartingale_sourceFatou
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (X Y M A : ℕ → Ω → ℝ)
    (f : ℝ≥0 ≃ DoobPositiveTransformRange)
    (hFStrict : StrictAnti (fun x : ℝ≥0 => (f x).val))
    (hXsuper : Supermartingale X ℱ μ)
    (hM : Martingale M ℱ μ)
    (hM0 : ∀ ω, M 0 ω = 0)
    (hAadapted : ∀ k, StronglyMeasurable[ℱ k] (A (k + 1)))
    (hDecomp : ∀ k ω, Y k ω = Y 0 ω + M k ω + A k ω)
    (hYadapted : ∀ k, StronglyMeasurable[ℱ k] (Y k))
    (hA0 : ∀ ω, A 0 ω = 0)
    (hAmono : ∀ k ω, A k ω ≤ A (k + 1) ω)
    (hYrange : ∀ k ω, 0 ≤ Y k ω ∧ Y k ω ≤ 1)
    (hYeqfX : ∀ n ω,
      Y n ω = doobPositiveTransformReal f (X n ω))
    (hXnonneg : ∀ n ω, 0 ≤ X n ω) :
    ∃ Mlim : Lp ℝ 2 μ,
      Integrable (fun ω =>
        (doobPositiveXInfinity (doobPositiveYInfinity Y A Mlim)
          (doobPositiveInverseReal f) ω).toReal) μ ∧
      (∫ ω,
        (doobPositiveXInfinity (doobPositiveYInfinity Y A Mlim)
          (doobPositiveInverseReal f) ω).toReal ∂μ) ≤
        ∫ ω, X 0 ω ∂μ ∧
      (∀ᵐ ω ∂μ,
        doobPositiveXInfinity (doobPositiveYInfinity Y A Mlim)
          (doobPositiveInverseReal f) ω < ∞) := by
  obtain ⟨Mlim, hXlimConverges⟩ :=
    doobPositiveSupermartingale_inverse_limit ℱ X Y M A f hFStrict
      hM hM0 hAadapted hDecomp hYadapted hA0 hAmono hYrange hYeqfX hXnonneg
  have hXnonnegAE : ∀ n, 0 ≤ᵐ[μ] X n := by
    intro n
    exact Filter.Eventually.of_forall (hXnonneg n)
  have hFatou := doobPositiveSupermartingale_ordinaryFatou ℱ X
    (doobPositiveXInfinity (doobPositiveYInfinity Y A Mlim)
      (doobPositiveInverseReal f)) hXsuper hXnonnegAE hXlimConverges
  exact ⟨Mlim, hFatou.1, hFatou.2.1, hFatou.2.2⟩

end ProSto.Martingales
