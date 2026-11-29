import ProSto.Exams.SourceV2Partiel2627Ex4LLogLMoments
import Mathlib.MeasureTheory.Function.ConditionalLExpectation

/-!
# Partiel 2026–2027, solution of Q6(i): a nonnegative variable vanishes where its conditional
expectation vanishes

Source: `partiel-prosto-2026-2027.tex` (v2), line 699, parenthetical remark in the solution of
Q6(i): « en `0`, où `f` peut sauter vers le haut, on utilise qu'une variable aléatoire positive
est nulle p.s. là où son espérance conditionnelle s'annule ».

* `census_p2627_ae_eq_zero_of_condExp_eq_zero`: the general lemma. If `X ≥ 0` a.s. is
  integrable and `𝒢` is a sub-σ-algebra (σ-finite trimmed measure, e.g. a probability measure),
  then almost surely `E[X | 𝒢] = 0 → X = 0`.
* `census_p2627_ae_eq_zero_of_condLExp_eq_zero`: the same lemma for the course's positive
  conditional expectation (ch-conditionnement), defined for every measurable `[0,∞]`-valued `X`
  with no integrability: Mathlib's `μ⁻[X | 𝒢]` (`condLExp`); almost surely
  `E[X | 𝒢] = 0 → X = 0`.
* `census_p2627_martingale_zero_propagation`: its use in the Q6(i) model: for a nonnegative
  martingale and `m ≤ n`, `X_n = 0` a.s. on `{X_m = 0}` (since `E[X_n | 𝓕_m] = X_m`).

The Jensen step itself, for every `f` convex on `ℝ₊` (`ConvexOn ℝ (Ici 0) f`, which allows
an upward jump at `0`), is the accepted endpoint
`ProSto.Exams.P2627Ex4.source_p2627_q6_jensen`.
-/

open MeasureTheory ProbabilityTheory Set Filter

namespace ProSto.Exams.P2627Ex4

/-- Line 699 (general lemma): a nonnegative integrable random variable is almost surely zero on
the set where its conditional expectation given `𝒢` vanishes. -/
theorem census_p2627_ae_eq_zero_of_condExp_eq_zero {Ω : Type*} {m m0 : MeasurableSpace Ω}
    {μ : Measure Ω} (hm : m ≤ m0) [SigmaFinite (μ.trim hm)] {X : Ω → ℝ}
    (hX0 : 0 ≤ᵐ[μ] X) (hXi : Integrable X μ) :
    ∀ᵐ ω ∂μ, μ[X | m] ω = 0 → X ω = 0 := by
  set A : Set Ω := {ω | μ[X | m] ω = 0} with hAdef
  have hA : MeasurableSet[m] A :=
    (stronglyMeasurable_condExp (m := m) (μ := μ) (f := X)).measurableSet_eq_fun
      stronglyMeasurable_const
  have hA0 : MeasurableSet A := hm _ hA
  have h1 : ∫ ω in A, X ω ∂μ = 0 := by
    rw [← setIntegral_condExp hm hXi hA]
    exact setIntegral_eq_zero_of_forall_eq_zero fun ω hω => hω
  have h2 := (setIntegral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae hX0)
    hXi.integrableOn).1 h1
  rw [EventuallyEq, ae_restrict_iff' hA0] at h2
  filter_upwards [h2] with ω h hω
  exact h hω

/-- Line 699 (general lemma, positive version): for every measurable `X : Ω → [0,∞]`, with no
integrability assumption, `X = 0` almost surely on the set where its positive conditional
expectation `μ⁻[X | m]` (the course's `E[X | 𝒢]` for positive variables) vanishes. -/
theorem census_p2627_ae_eq_zero_of_condLExp_eq_zero {Ω : Type*} {m m0 : MeasurableSpace Ω}
    {μ : Measure Ω} (hm : m ≤ m0) [SigmaFinite (μ.trim hm)] {X : Ω → ENNReal}
    (hX : Measurable X) :
    ∀ᵐ ω ∂μ, μ⁻[X | m] ω = 0 → X ω = 0 := by
  set A : Set Ω := {ω | μ⁻[X | m] ω = 0} with hAdef
  have hA : MeasurableSet[m] A := measurable_condLExp m μ X (measurableSet_singleton 0)
  have hA0 : MeasurableSet A := hm _ hA
  have h0 : ∫⁻ ω in A, μ⁻[X | m] ω ∂μ = 0 := by
    rw [lintegral_eq_zero_iff ((measurable_condLExp m μ X).mono hm le_rfl),
      Filter.EventuallyEq, ae_restrict_iff' hA0]
    exact Filter.Eventually.of_forall fun ω hω => hω
  have h1 : ∫⁻ ω in A, X ω ∂μ = 0 := by
    rw [← setLIntegral_condLExp hm μ X hA]; exact h0
  rw [lintegral_eq_zero_iff hX, Filter.EventuallyEq, ae_restrict_iff' hA0] at h1
  filter_upwards [h1] with ω h hω using h hω

/-- Line 699, in the model of Q6(i): for a nonnegative martingale and `m ≤ n`, almost surely
`X_m = 0 → X_n = 0` (the conditional expectation `E[X_n | 𝓕_m] = X_m` vanishes there). -/
theorem census_p2627_martingale_zero_propagation {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {𝓕 : Filtration ℕ m0} {X : ℕ → Ω → ℝ}
    (hmart : Martingale X 𝓕 μ) (hpos : ∀ n ω, 0 ≤ X n ω) {m n : ℕ} (hmn : m ≤ n) :
    ∀ᵐ ω ∂μ, X m ω = 0 → X n ω = 0 := by
  filter_upwards [census_p2627_ae_eq_zero_of_condExp_eq_zero (𝓕.le m)
    (ae_of_all _ fun ω => hpos n ω) (hmart.integrable n), hmart.condExp_ae_eq hmn]
    with ω h hce hXm
  exact h (hce.trans hXm)

end ProSto.Exams.P2627Ex4
