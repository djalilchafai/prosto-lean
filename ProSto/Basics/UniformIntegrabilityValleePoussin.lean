import Mathlib

/-!
# Uniform integrability and the de la Vallée Poussin criterion

Formalization target: `ch-rappels.tex`, theorem `ui` and its proof (lines
670–893). The random variables are represented by nonnegative measurable
`NNReal`-valued functions and expectations by `lintegral`. The module is kept
out of the aggregate imports pending an independent audit.
-/

open MeasureTheory Set
open scoped ENNReal

namespace ProSto.Basics

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- The tail integral of a nonnegative random variable at threshold `R`. -/
noncomputable def uiTail (μ : Measure Ω) (X : Ω → NNReal) (R : NNReal) : ENNReal :=
  ∫⁻ ω, (if R ≤ X ω then (X ω : ENNReal) else 0) ∂μ

/-- The event-restricted first moment. -/
noncomputable def uiEventMoment (μ : Measure Ω) (X : Ω → NNReal) (A : Set Ω) : ENNReal := by
  classical
  exact ∫⁻ ω, (if ω ∈ A then (X ω : ENNReal) else 0) ∂μ

/-- Uniform integrability, in the tail-integral formulation from the text. -/
def IsUniformlyIntegrable (μ : Measure Ω) (X : ι → Ω → NNReal) : Prop :=
  ∀ ε : NNReal, 0 < ε → ∃ R : NNReal, ∀ i, uiTail μ (X i) R ≤ ε

/-- The epsilon-delta and boundedness formulation from the text. -/
def HasUniformAbsoluteContinuity (μ : Measure Ω) (X : ι → Ω → NNReal) : Prop :=
  (∃ C : ENNReal, C < ∞ ∧ ∀ i, ∫⁻ ω, (X i ω : ENNReal) ∂μ ≤ C) ∧
  ∀ ε : NNReal, 0 < ε → ∃ δ : ENNReal, 0 < δ ∧
    ∀ A : Set Ω, μ A ≤ δ → ∀ i, uiEventMoment μ (X i) A ≤ ε

/-- A source-style de la Vallée Poussin certificate. `hSuperlinear` is the
quantitative meaning of `φ(x)/x → +∞` on nonnegative reals. -/
def HasValleePoussinPotential (μ : Measure Ω) (X : ι → Ω → NNReal) : Prop :=
  ∃ φ : NNReal → NNReal, Measurable φ ∧ Monotone φ ∧
    (∀ c : NNReal, 0 < c → ∃ R : NNReal, ∀ x, R ≤ x → x ≤ c * φ x) ∧
    ∃ C : ENNReal, C < ∞ ∧ ∀ i, ∫⁻ ω, (φ (X i ω) : ENNReal) ∂μ ≤ C

/-- The forward Vallée Poussin implication from the text: superlinear growth
controls the first-moment tails by the uniformly bounded potential moment. -/
theorem valleePoussin_implies_uniformIntegrability
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → NNReal}
    (hXmeas : ∀ i, Measurable (X i))
    (h : HasValleePoussinPotential μ X) : IsUniformlyIntegrable μ X := by
  classical
  rcases h with ⟨φ, hφmeas, _hφmono, hsuper, C, hCfinite, hmoment⟩
  intro ε hε
  let c : NNReal := ε / (C.toNNReal + 1)
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨R, hR⟩ := hsuper c hc
  refine ⟨R, ?_⟩
  intro i
  calc
    uiTail μ (X i) R ≤ ∫⁻ ω, (c * φ (X i ω) : ENNReal) ∂μ := by
      unfold uiTail
      apply lintegral_mono
      intro ω
      by_cases hω : R ≤ X i ω
      · have hpoint := hR (X i ω) hω
        have hcast : (X i ω : ENNReal) ≤ ((c * φ (X i ω) : NNReal) : ENNReal) :=
          ENNReal.coe_le_coe.mpr hpoint
        simpa [hω, mul_comm] using hcast
      · simp [hω]
    _ = (c : ENNReal) * ∫⁻ ω, (φ (X i ω) : ENNReal) ∂μ := by
      exact lintegral_const_mul (c : ENNReal)
        ((hφmeas.comp (hXmeas i)).coe_nnreal_ennreal)
    _ ≤ (c : ENNReal) * C := by
      gcongr
      exact hmoment i
    _ ≤ ε := by
      have hCcast : C = (C.toNNReal : ENNReal) := by
        exact (ENNReal.coe_toNNReal (ne_of_lt hCfinite)).symm
      rw [hCcast]
      apply ENNReal.coe_le_coe.mpr
      have hnn : c * C.toNNReal ≤ ε := by
        dsimp [c]
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ (by positivity : (0:NNReal) < C.toNNReal + 1)).2
        gcongr
        exact le_add_of_nonneg_right (by norm_num : (0 : NNReal) ≤ 1)
      exact hnn

end ProSto.Basics
