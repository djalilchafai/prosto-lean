import ProSto.Basics.SlutskyCharacteristicPerturbation
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Integrating the characteristic-function split in Slutsky's proof

Source: `ch-rappels.tex`, proof of “Lemme de Slutsky”, lines 599–613.
The preceding module gives the pointwise split of the exponential difference.
Here we integrate that split: the bad event contributes `2 P(|Yₙ-Y|≥η)`;
the near event contributes `ε` by uniform continuity at the fixed frequency
`s`. The probability-convergence threshold is supplied explicitly as a
hypothesis. This is only the perturbation estimate; it does not connect the
other characteristic-function limit or prove Slutsky's theorem.
-/

open MeasureTheory

namespace ProSto.Basics

/-- Integrating the course's pointwise split gives the estimate
`‖E(f)‖ ≤ 2 P(A) + ε`. Here `f` stands for the characteristic-function
integrand difference, `A` is `{|Yₙ-Y| ≥ η}`, and `hSplit` is the pointwise
consequence of the uniform-continuity split from
`characteristic_exponential_split`. -/
theorem characteristic_expectation_split_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Set Ω) (hA : MeasurableSet A) (ε : ℝ)
    (f : Ω → ℂ) (hInt : Integrable f μ)
    (hSplit : ∀ ω, ‖f ω‖ ≤ 2 * A.indicator (fun _ : Ω => (1 : ℝ)) ω + ε) :
    ‖∫ ω, f ω ∂μ‖ ≤ 2 * μ.real A + ε := by
  classical
  let g : Ω → ℝ := fun ω => (2 : ℝ) • A.indicator (fun _ : Ω => (1 : ℝ)) ω + ε
  have hIndicator : Integrable (A.indicator (fun _ : Ω => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hA
  have hIndicator' : Integrable (fun ω => (2 : ℝ) • A.indicator (fun _ : Ω => (1 : ℝ)) ω) μ :=
    hIndicator.smul (2 : ℝ)
  have hconst : Integrable (fun _ : Ω => ε) μ := integrable_const ε
  have hg : Integrable g μ := by
    exact hIndicator'.add hconst
  have hnormInt : Integrable (fun ω => ‖f ω‖) μ := hInt.norm
  have hmono : (fun ω => ‖f ω‖) ≤ᵐ[μ] g := by
    filter_upwards with ω
    simpa [g] using hSplit ω
  have hIntBound : (∫ ω, ‖f ω‖ ∂μ) ≤ ∫ ω, g ω ∂μ :=
    integral_mono_ae hnormInt hg hmono
  have hG : (∫ ω, g ω ∂μ) = 2 * μ.real A + ε := by
    rw [show g = (fun ω => (2 : ℝ) • A.indicator (fun _ : Ω => (1 : ℝ)) ω) +
        (fun _ : Ω => ε) by rfl]
    change ∫ ω, ((2 : ℝ) • A.indicator (fun _ : Ω => (1 : ℝ)) ω + ε) ∂μ = _
    rw [integral_add hIndicator' hconst, integral_smul, integral_indicator_const (1 : ℝ) hA, integral_const]
    simp [IsProbabilityMeasure.measure_univ, Measure.real_def]
  calc
    ‖∫ ω, f ω ∂μ‖ ≤ ∫ ω, ‖f ω‖ ∂μ := norm_integral_le_integral_norm f
    _ ≤ ∫ ω, g ω ∂μ := hIntBound
    _ = 2 * μ.real A + ε := hG

/-- With the eventual probability bound from convergence in probability, the
expectation perturbation is at most `3 ε`, matching lines 607–613 of the
course. `hSplit` is the uniform-continuity pointwise estimate at the fixed
frequency, and `hProb` supplies its bad-event probability bound. -/
theorem characteristic_expectation_eventually_small
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Set Ω) (hA : ∀ n, MeasurableSet (A n))
    (ε : ℝ)
    (f : ℕ → Ω → ℂ) (hInt : ∀ n, Integrable (f n) μ)
    (hSplit : ∀ n ω, ‖f n ω‖ ≤ 2 * (A n).indicator (fun _ : Ω => (1 : ℝ)) ω + ε)
    (N : ℕ) (hProb : ∀ n ≥ N, μ.real (A n) ≤ ε) :
    ∀ n ≥ N, ‖∫ ω, f n ω ∂μ‖ ≤ 3 * ε := by
  intro n hn
  have h := characteristic_expectation_split_bound μ (A n) (hA n) ε
    (f n) (hInt n) (hSplit n)
  calc
    ‖∫ ω, f n ω ∂μ‖ ≤ 2 * μ.real (A n) + ε := h
    _ ≤ 3 * ε := by linarith [hProb n hn]

/-- Concrete Slutsky perturbation estimate from `ch-rappels.tex:607–613`.
For fixed frequency `s`, uniform continuity bounds the exponential difference
on `|Yₙ-y|<η`; the complementary event contributes at most two. The
unit-modulus `phase` represents `exp(i t Xₙ)` from the displayed source
formula. The eventual probability hypothesis is the defining threshold
consequence of `Yₙ → y` in probability. Integrability is stated explicitly
for the complex integrand. -/
theorem slutsky_characteristic_expectation_perturbation
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : ℕ → Ω → ℝ) (y s η ε : ℝ) (hε : 0 < ε)
    (hYmeas : ∀ n, Measurable (Y n))
    (phase : ℕ → Ω → ℂ)
    (hphase : ∀ n ω, ‖phase n ω‖ = 1)
    (hUniform : ∀ u v, |u - v| < η →
      ‖Complex.exp ((s * u : ℝ) * Complex.I) -
        Complex.exp ((s * v : ℝ) * Complex.I)‖ ≤ ε)
    (N : ℕ)
    (hProb : ∀ n ≥ N, μ.real {ω | η ≤ |Y n ω - y|} ≤ ε)
    (hInt : ∀ n, Integrable
      (fun ω => phase n ω *
        (Complex.exp ((s * Y n ω : ℝ) * Complex.I) -
          Complex.exp ((s * y : ℝ) * Complex.I))) μ) :
    ∀ n ≥ N,
      ‖∫ ω, phase n ω *
        (Complex.exp ((s * Y n ω : ℝ) * Complex.I) -
          Complex.exp ((s * y : ℝ) * Complex.I)) ∂μ‖ ≤ 3 * ε := by
  intro n hn
  let A : Set Ω := {ω | η ≤ |Y n ω - y|}
  have hA : MeasurableSet A := by
    change MeasurableSet ((fun ω => |Y n ω - y|) ⁻¹' Set.Ici η)
    exact MeasurableSet.preimage measurableSet_Ici (measurable_abs.comp ((hYmeas n).sub measurable_const))
  have hSplit : ∀ ω, ‖phase n ω *
      (Complex.exp ((s * Y n ω : ℝ) * Complex.I) -
        Complex.exp ((s * y : ℝ) * Complex.I))‖ ≤
        2 * A.indicator (fun _ : Ω => (1 : ℝ)) ω + ε := by
    intro ω
    have h := characteristic_exponential_split s (Y n ω) y η ε hε
      (fun hnear => hUniform (Y n ω) y hnear)
    rw [norm_mul, hphase]
    simpa [A, Set.indicator_apply] using h
  exact characteristic_expectation_eventually_small μ
    (fun k => {ω | η ≤ |Y k ω - y|})
    (fun k => by
      change MeasurableSet ((fun ω => |Y k ω - y|) ⁻¹' Set.Ici η)
      exact MeasurableSet.preimage measurableSet_Ici (measurable_abs.comp ((hYmeas k).sub measurable_const)))
    ε (fun k ω => phase k ω *
      (Complex.exp ((s * Y k ω : ℝ) * Complex.I) -
        Complex.exp ((s * y : ℝ) * Complex.I))) hInt
    (fun k ω => by
      have hk := characteristic_exponential_split s (Y k ω) y η ε hε
        (fun hnear => hUniform (Y k ω) y hnear)
      rw [norm_mul, hphase]
      simpa [Set.indicator_apply] using hk)
    N hProb n hn

end ProSto.Basics
