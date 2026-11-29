import ProSto.Conditioning.ConditionalExpectationOnEventSourceFormula

/-! The finite-observation kernel formula in `ch-conditionnement.tex:claim-1245-183`
(lines 1245–1258). This endpoint is derived from the accepted two-atom
conditional-expectation theorem; it does not formalize the subsequent
conditional-law assertion. -/

open MeasureTheory ProbabilityTheory
namespace ProSto.Conditioning

/-- The source's event-conditioned evaluation of a test function at the two
values of the Bernoulli observation. -/
noncomputable def sourceEventKernelEvaluation {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → E) (A : Set Ω) (φ : E → ℝ) (y : ℝ) : ℝ :=
  sourceMeanOnEvent P (fun ω => φ (X ω)) A * y +
    sourceMeanOnEvent P (fun ω => φ (X ω)) Aᶜ * (1 - y)

theorem source_condExp_test_given_event_kernel
    {Ω E : Type*} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → E) (hX : Measurable X) (φ : E → ℝ)
    (hφX : Integrable (fun ω => φ (X ω)) P)
    (A : Set Ω) (hA : MeasurableSet A)
    (hA0 : 0 < P A) (hA1 : P A < 1) :
    (fun ω => sourceEventKernelEvaluation P X A φ
        (sourceBernoulliObservation A ω)) =ᵐ[P]
      P[(fun ω => φ (X ω)) |
        MeasurableSpace.comap (sourceBernoulliObservation A) inferInstance] := by
  have hBase := sourceTwoAtom_condExp_formula P (fun ω => φ (X ω)) hφX A hA hA0 hA1
  have hpoint : sourceTwoAtomConditionalMean P (fun ω => φ (X ω)) A =
      (fun ω => sourceEventKernelEvaluation P X A φ (sourceBernoulliObservation A ω)) := by
    funext ω
    by_cases hω : ω ∈ A
    · simp [sourceTwoAtomConditionalMean, sourceEventKernelEvaluation,
        sourceBernoulliObservation, Set.indicator, hω]
    · simp [sourceTwoAtomConditionalMean, sourceEventKernelEvaluation,
        sourceBernoulliObservation, Set.indicator, hω]
  rw [hpoint] at hBase
  exact hBase

end ProSto.Conditioning
