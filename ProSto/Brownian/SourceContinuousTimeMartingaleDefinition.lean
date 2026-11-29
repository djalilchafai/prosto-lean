import Mathlib.Probability.Martingale.Basic
import Mathlib.Analysis.Complex.Basic

/-! Real and complex martingales indexed by nonnegative real time,
as in the French Brownian chapter, lines 358–368. -/

open MeasureTheory
open scoped NNReal

namespace ProSto.Brownian

/-- On a filtration in continuous time, the three source conditions are
equivalent to the martingale property. Measurability at each time is raw
filtration measurability, and the conditional equality holds almost surely. -/
theorem continuous_time_martingale_iff
    {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → E) :
    Martingale M F P ↔
      (∀ t, Measurable[F t] (M t)) ∧ (∀ t, Integrable (M t) P) ∧
      (∀ s t, s ≤ t → P[M t | F s] =ᵐ[P] M s) := by
  constructor
  · exact fun h => ⟨fun t => (h.stronglyMeasurable t).measurable,
      h.integrable, fun _ _ hst => h.condExp_ae_eq hst⟩
  · exact fun ⟨hm, _, hc⟩ => ⟨fun t => (hm t).stronglyMeasurable, hc⟩

private theorem martingale_linear_image {Ω E G : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → E}
    (h : Martingale M F P) (L : E →L[ℝ] G) : Martingale (fun t ω => L (M t ω)) F P := by
  refine ⟨fun t => L.continuous.comp_stronglyMeasurable (h.stronglyMeasurable t), ?_⟩
  intro s t hst
  filter_upwards [L.comp_condExp_comm (m := F s) (h.integrable t), h.condExp_ae_eq hst]
    with ω he hω
  exact he.symm.trans (congrArg L hω)

/-- A complex-valued process is a martingale exactly when both real
coordinate processes are martingales for the given filtration. -/
theorem continuous_time_complex_martingale_iff_re_im
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 mΩ) (M : ℝ≥0 → Ω → ℂ) :
    Martingale M F P ↔ Martingale (fun t ω => (M t ω).re) F P ∧
      Martingale (fun t ω => (M t ω).im) F P := by
  constructor
  · exact fun h => ⟨martingale_linear_image h Complex.reCLM,
      martingale_linear_image h Complex.imCLM⟩
  · rintro ⟨hr, hi⟩
    have hsum := (martingale_linear_image hr Complex.ofRealCLM).add
      (martingale_linear_image hi (Complex.I • Complex.ofRealCLM))
    convert hsum using 1
    funext t ω
    change M t ω = ((M t ω).re : ℂ) + Complex.I * ((M t ω).im : ℂ)
    rw [mul_comm, Complex.re_add_im]

end ProSto.Brownian
