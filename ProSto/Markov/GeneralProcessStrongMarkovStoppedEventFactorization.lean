import ProSto.Markov.GeneralProcessStrongMarkovShiftedLaw
import ProSto.Markov.ConstructCmGeneralSpaceShiftedPathMeasure

/-!
# Strong-Markov event factorization for a general process

Source: `ch-markov.tex:634–651`. For `A∈F_T`, the course first proves the
unnormalized identity on `A∩{T<∞,X_T=x}` and then divides by the positive
mass of `{T<∞,X_T=x}`. This module composes the already formalized path-law
representation with that stopped-section identity and performs exactly this
normalization. It states the event factorization on path measures; the
equivalent conditional-expectation formulations are not included.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace ProSto.Markov

variable {Ω : Type*} [MeasurableSpace Ω]
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E]

/-- For every stopped-past event `A∈F_T`, normalize the shifted-path image
restricted to `A∩{T<∞,X_T=x}` by the conditioning mass. The result is the
canonical path law from x scaled by the conditional probability of A. -/
theorem generalProcess_strongMarkov_stoppedEvent_factorization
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
    (_hPositive : μ (generalPathStoppedAtEndpoint X T Set.univ x) ≠ 0) :
    (μ (generalPathStoppedAtEndpoint X T Set.univ x))⁻¹ •
      Measure.map (generalPathRandomTimeShift X T default)
        (μ.restrict (generalPathStoppedAtEndpoint X T A x)) =
      (μ (generalPathStoppedAtEndpoint X T A x) /
        μ (generalPathStoppedAtEndpoint X T Set.univ x)) •
        ProSto.Poisson.nonExplosionConstructCmPathLaw
          (constructCmPointInitialLaw x) (constructCmPointInitialLaw_sum x)
          P hP default := by
  let H := generalPathStoppedAtEndpoint X T Set.univ x
  let HA := generalPathStoppedAtEndpoint X T A x
  let shift := generalPathRandomTimeShift X T default
  let source := ProSto.Poisson.nonExplosionConstructCmPathLaw
    (constructCmPointInitialLaw x) (constructCmPointInitialLaw_sum x)
    P hP default
  have hPathLaw := generalProcess_map_eq_constructCm_of_markovCondition
    X hX μ ν hν P hP hInitial hMarkov default
  have hImage := generalPathStoppedShift_measure_eq X hXcoord hX μ
    (Measure.map X μ) ν hν P hP default x rfl hPathLaw T hT A hA
  have hImage' : Measure.map shift (μ.restrict HA) = μ HA • source := by
    simpa [HA, shift, source] using hImage
  calc
    (μ H)⁻¹ • Measure.map shift (μ.restrict HA) =
        (μ H)⁻¹ • (μ HA • source) := by rw [hImage']
    _ = ((μ HA) * (μ H)⁻¹) • source := by
      rw [smul_smul]
      congr 1
      exact mul_comm _ _
    _ = (μ HA / μ H) • source := by simp [div_eq_mul_inv]
  
end ProSto.Markov
