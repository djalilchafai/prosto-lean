import ProSto.Basics.UIValleePoussinConstruction
import ProSto.Basics.UniformIntegrabilityValleePoussin

/-!
# Assembly of the source Vallée–Poussin construction

This file connects the construction proved in
`UIValleePoussinConstruction.lean` to the certificate used by theorem `ui`.
The ingredients are exactly the source potential, its source growth estimate,
and the integral estimate established term by term there.
-/

open MeasureTheory
open scoped ENNReal

namespace ProSto.Basics.UIValleePoussinConstruction

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- The source construction yields the Vallée–Poussin certificate together
with the additional convexity and quadratic bound stated after criterion (iii).
The displayed properties all concern the same explicit potential
`sourcePotentialNN (threshold μ X hT)`. -/
theorem tailCriterion_implies_sourcePotential_with_properties
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → NNReal}
    (hXmeas : ∀ i, Measurable (X i))
    (hT : TailCriterion μ X) :
    ProSto.Basics.HasValleePoussinPotential μ X ∧
      ConvexNNReal (sourcePotentialNN (threshold μ X hT)) ∧
      (∀ x, sourcePotentialNN (threshold μ X hT) x ≤ x * x) := by
  let τ := threshold μ X hT
  have hτ : ∀ n : ℕ, (n + 1 : NNReal) ≤ τ n := by
    intro n
    exact threshold_ge_index μ X hT n
  have hcertificate : ProSto.Basics.HasValleePoussinPotential μ X := by
    refine ⟨sourcePotentialNN τ, sourcePotentialNN_measurable τ,
      sourcePotentialNN_monotone τ hτ, ?_, ?_⟩
    · intro c hc
      exact sourcePotentialNN_superlinear τ hτ c hc
    · refine ⟨1, by norm_num, ?_⟩
      intro i
      have hbound := sourcePotential_integral_le_one hXmeas hT i
      have hrewrite :
          (∫⁻ ω, (sourcePotentialNN τ (X i ω) : ENNReal) ∂μ) =
            ∫⁻ ω, sourcePotential τ (X i ω) ∂μ := by
        apply lintegral_congr
        intro ω
        exact (sourcePotential_eq_coe_nnreal τ hτ (X i ω)).symm
      rw [hrewrite]
      exact hbound
  refine ⟨hcertificate, sourcePotentialNN_convex τ hτ, ?_⟩
  intro x
  exact sourcePotentialNN_le_sq τ hτ x

/-- The minimal direction (i) → (iii) follows as a separate corollary from
the stronger source-construction theorem above. -/
theorem tailCriterion_implies_hasValleePoussinPotential
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → NNReal}
    (hXmeas : ∀ i, Measurable (X i))
    (hT : TailCriterion μ X) :
    ProSto.Basics.HasValleePoussinPotential μ X :=
  (tailCriterion_implies_sourcePotential_with_properties hXmeas hT).1

end ProSto.Basics.UIValleePoussinConstruction
