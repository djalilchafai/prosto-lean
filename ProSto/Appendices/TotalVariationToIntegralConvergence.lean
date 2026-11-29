import ProSto.Appendices.CountableProbabilityPairing
import ProSto.Appendices.TotalVariationToWeakConvergence

/-!
# Total variation convergence implies convergence of bounded-test integrals

Source: `ch-appendices.tex`, Lemma `vtcvl`, implication (iii)⇒(i), lines
114–129. The proof assembles the source's bounded-pairing estimate and
`DVT = ½ ‖μ−ν‖₁` identity with the discrete-law integral formula.
-/

open Filter Topology MeasureTheory

namespace ProSto.Appendices

noncomputable section

/-- If countable probability masses converge in total variation, their
discrete laws converge against every bounded real test function. -/
theorem setSupTotalVariation_tendsto_zero_implies_integral_tendsto
    {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
    (μ : α → ℝ) (μn : ℕ → α → ℝ)
    (hμ_nonneg : ∀ x, 0 ≤ μ x) (hμ : HasSum μ 1)
    (hμn_nonneg : ∀ n x, 0 ≤ μn n x)
    (hμn : ∀ n, HasSum (μn n) 1)
    (hTV : Tendsto (fun n => setSupTotalVariation (μn n) μ)
      atTop (𝓝 0))
    (f : α → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x, |f x| ≤ C) :
    Tendsto (fun n => ∫ x, f x ∂countableProbabilityMeasure (μn n)) atTop
      (𝓝 (∫ x, f x ∂countableProbabilityMeasure μ)) := by
  have hpair := setSupTotalVariation_tendsto_zero_implies_boundedPairing_tendsto
    μ μn hμ hμn hTV f hC hf
  have hμintegral := integral_countableProbabilityMeasure_eq_pairing
    μ f hμ_nonneg hμ C hC hf
  have hμnintegral (n : ℕ) := integral_countableProbabilityMeasure_eq_pairing
    (μn n) f (hμn_nonneg n) (hμn n) C hC hf
  have hsequence :
      (fun n => ∫ x, f x ∂countableProbabilityMeasure (μn n)) =
        fun n => countablePairing (μn n) f := by
    funext n
    exact hμnintegral n
  rw [hsequence, hμintegral]
  exact hpair

end
end ProSto.Appendices
