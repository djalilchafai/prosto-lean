import ProSto.Markov.GeneralProcessStrongMarkovStoppedEventFactorization
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Nonnegative test-function form of the stopped-event identity

Source: `ch-markov.tex:634–651`. Starting from the event-level path-measure
factorization, integrate an arbitrary measurable nonnegative test function on
the future path space. This uses the exact space `E^ℕ` for the test function
and the exact stopped σ-algebra `F_T` for the past event. Mathlib's map and
scalar-measure integral theorems perform the extension from indicator tests
to all measurable nonnegative tests directly; no unproved monotone-class
closure is assumed.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace ProSto.Markov

variable {Ω : Type*} [MeasurableSpace Ω]
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E]

/-- For any measurable nonnegative function of the entire future path, its
integral on `A∩{T<∞,X_T=x}`, divided by the positive endpoint mass, factors
into the canonical expectation from x times the conditional probability of A.
The statement is in ENNReal, so it also covers infinite nonnegative
expectations. -/
theorem generalProcess_strongMarkov_stoppedEvent_lintegral
    (X : Ω → ℕ → E) (hX : Measurable X)
    (hXcoord : ∀ i, Measurable (fun ω => X ω i))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : E → ℝ≥0∞) (hν : ∑' z, ν z = 1)
    (P : E → E → ℝ≥0∞) (hP : ∀ z, ∑' y, P z y = 1)
    (hInitial : ∀ z, μ {ω | X ω 0 = z} = ν z)
    (hMarkov : ∀ (n : ℕ) (a : Fin (n + 1) → E) (y : E),
      μ {ω | ∀ i : Fin (n + 1), X ω i.val = a i} ≠ 0 →
        μ {ω | (∀ i : Fin (n + 1), X ω i.val = a i) ∧
              X ω (n + 1) = y} /
          μ {ω | ∀ i : Fin (n + 1), X ω i.val = a i} =
            P (a (Fin.last n)) y)
    (default x : E) (T : Ω → WithTop ℕ)
    (hT : IsStoppingTime (generalPathNaturalFiltration X hXcoord) T)
    (A : Set Ω) (hA : MeasurableSet[hT.measurableSpace] A)
    (hPositive : μ (generalPathStoppedAtEndpoint X T Set.univ x) ≠ 0)
    (f : (ℕ → E) → ℝ≥0∞) (hf : Measurable f) :
    (μ (generalPathStoppedAtEndpoint X T Set.univ x))⁻¹ *
        ∫⁻ ω, f (generalPathRandomTimeShift X T default ω) ∂
          μ.restrict (generalPathStoppedAtEndpoint X T A x) =
      (μ (generalPathStoppedAtEndpoint X T A x) /
        μ (generalPathStoppedAtEndpoint X T Set.univ x)) *
        ∫⁻ z, f z ∂
          ProSto.Poisson.nonExplosionConstructCmPathLaw
            (constructCmPointInitialLaw x) (constructCmPointInitialLaw_sum x)
            P hP default := by
  let H := generalPathStoppedAtEndpoint X T Set.univ x
  let HA := generalPathStoppedAtEndpoint X T A x
  let shift := generalPathRandomTimeShift X T default
  let source := ProSto.Poisson.nonExplosionConstructCmPathLaw
    (constructCmPointInitialLaw x) (constructCmPointInitialLaw_sum x)
    P hP default
  have hFactor := generalProcess_strongMarkov_stoppedEvent_factorization
    X hX hXcoord μ ν hν P hP hInitial hMarkov default x T hT A hA hPositive
  have hIntegral := congrArg
      (fun ρ : Measure (ℕ → E) => ∫⁻ z, f z ∂ρ) hFactor
  rw [lintegral_smul_measure, lintegral_smul_measure] at hIntegral
  have hShift := measurable_generalPathRandomTimeShift X hXcoord T hT default
  rw [lintegral_map hf hShift] at hIntegral
  simpa [H, HA, shift, source, smul_eq_mul] using hIntegral

end ProSto.Markov
