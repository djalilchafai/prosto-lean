import Mathlib

/-! `ch-rappels.tex` lines 156–167: the common probability space and laws of
`(X_n)` and `X`, and the definition of almost sure convergence, including the
measurability of the convergence event (footnote, lines 164–165).

The sequence `(X_n)_{n ≥ 1}` is indexed by `ℕ`; the shift of the first index
does not affect limits along `atTop`. -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

noncomputable section
namespace ProSto.Basics

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Lines 156–157: real random variables `X_n`, `X` on one probability space
`(Ω, 𝒜, P)` have laws `μ_n = P ∘ X_n⁻¹`, `μ = P ∘ X⁻¹`, which are
probability measures on `ℝ` with `μ_n(B) = P(X_n ∈ B)`, `μ(B) = P(X ∈ B)`. -/
theorem source_common_space_laws (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (Xlim : Ω → ℝ) (hX : ∀ n, Measurable (X n)) (hXl : Measurable Xlim) :
    (∀ n, IsProbabilityMeasure (P.map (X n))) ∧ IsProbabilityMeasure (P.map Xlim) ∧
      (∀ n (B : Set ℝ), MeasurableSet B → P.map (X n) B = P (X n ⁻¹' B)) ∧
      (∀ B : Set ℝ, MeasurableSet B → P.map Xlim B = P (Xlim ⁻¹' B)) :=
  ⟨fun _ => inferInstance,
    inferInstance,
    fun n _ hB => Measure.map_apply (hX n) hB,
    fun _ hB => Measure.map_apply hXl hB⟩

/-- Footnote (lines 164–165): the event `{ω : lim X_n(ω) = X(ω)}` is measurable,
for variables valued in any second-countable (pseudo)metrizable space with its
Borel structure, in particular `ℝ`. -/
theorem source_convergence_event_measurable {γ : Type*} [TopologicalSpace γ]
    [SecondCountableTopology γ] [TopologicalSpace.PseudoMetrizableSpace γ]
    [MeasurableSpace γ] [OpensMeasurableSpace γ]
    (X : ℕ → Ω → γ) (Xlim : Ω → γ) (hX : ∀ n, Measurable (X n)) (hXl : Measurable Xlim) :
    MeasurableSet {ω | Tendsto (fun n => X n ω) atTop (𝓝 (Xlim ω))} :=
  measurableSet_tendsto_fun hX hXl

/-- The real case of `source_convergence_event_measurable`. -/
theorem source_convergence_event_measurable_real
    (X : ℕ → Ω → ℝ) (Xlim : Ω → ℝ) (hX : ∀ n, Measurable (X n)) (hXl : Measurable Xlim) :
    MeasurableSet {ω | Tendsto (fun n => X n ω) atTop (𝓝 (Xlim ω))} :=
  source_convergence_event_measurable X Xlim hX hXl

/-- Lines 159–166: `X_n → X` almost surely, defined as
`P({ω : lim X_n(ω) = X(ω)}) = 1`, is equivalent to Mathlib's
`∀ᵐ ω ∂P, X_n(ω) → X(ω)`. -/
theorem source_almost_sure_convergence_iff (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (Xlim : Ω → ℝ) (hX : ∀ n, Measurable (X n)) (hXl : Measurable Xlim) :
    P {ω | Tendsto (fun n => X n ω) atTop (𝓝 (Xlim ω))} = 1 ↔
      ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Xlim ω)) := by
  have hm := source_convergence_event_measurable_real X Xlim hX hXl
  rw [ae_iff_measure_eq hm.nullMeasurableSet, measure_univ]

end ProSto.Basics
