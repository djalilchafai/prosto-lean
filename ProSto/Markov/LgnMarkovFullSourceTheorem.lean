import ProSto.Markov.RecurrentInvariantTimeStrongLaws

/-! Full original `lgn-markov`, ch-markov.tex:2211–2302. All three numbered
clauses, on arbitrary original Ω and with arbitrary initial law. Actual
nonzero invariant measures finite on singletons are the chapter's convention;
μ-integrability is genuine measure integrability. The original weighted sums
are identified with the integrals and retained in the endpoint conclusions. -/
open MeasureTheory ProbabilityTheory Classical Filter
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {E : Type*} [Countable E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [DecidableEq E]

/-- Exactly the source invariant measure and its chapter-wide convention.
No finite total mass or normalization is required. -/
def SourceInvariantMeasure (K : E → E → ℝ≥0∞) (μ : Measure E) : Prop :=
  (∀ y, μ {y} ≠ ⊤) ∧ μ ≠ 0 ∧ InvariantENNWeight K (fun y => μ {y})

/-- Complete original Chacon–Ornstein–Hopf source theorem: (i) signed ratios,
(ii) null recurrent time averages, and (iii) positive recurrent time averages.
All excursion laws, reward integrability, stopping history, actual visit-count
bounds, proportionality and SLLN interfaces have been derived. -/
theorem sourceMarkov_lgn_markov_full_source_theorem
    {Ω : Type*} [MeasurableSpace Ω] (S : SourceMarkovProcess Ω E)
    (hirr : ∀ u v : E, ∃ n : ℕ, 0<n ∧ 0<countableKernelPower S.transition n u v)
    (hrec : CanonicalKernelRecurrent S.transition S.transition_row_sum) :
    (∀ (μ : Measure E), SourceInvariantMeasure S.transition μ →
      ∀ (f g : E → ℝ), Integrable f μ → Integrable g μ → (∫ y, g y ∂μ) ≠ 0 →
      ∀ᵐ ω ∂S.measure,
        Tendsto (fun n => pathRewardSum f n (S.trajectory ω) / pathRewardSum g n (S.trajectory ω)) atTop
          (𝓝 ((∑' y, f y * (μ {y}).toReal)/(∑' y, g y * (μ {y}).toReal)))) ∧
    ((∀ x, canonicalMeanReturnTime S.transition S.transition_row_sum x = ⊤) →
      ∀ (μ : Measure E), SourceInvariantMeasure S.transition μ →
      ∀ (f : E → ℝ), Integrable f μ →
      ∀ᵐ ω ∂S.measure,
        Tendsto (fun n => pathRewardSum f n (S.trajectory ω)/(n : ℝ)) atTop (𝓝 0)) ∧
    ((∀ x, canonicalMeanReturnTime S.transition S.transition_row_sum x < ⊤) →
      ∀ (μ : Measure E), IsProbabilityMeasure μ →
      InvariantENNWeight S.transition (fun y => μ {y}) →
      ∀ (f : E → ℝ), Integrable f μ →
      ∀ᵐ ω ∂S.measure,
        Tendsto (fun n => pathRewardSum f n (S.trajectory ω)/(n : ℝ)) atTop
          (𝓝 (∑' y, f y * (μ {y}).toReal))) := by
  have hr (x : E) : sourceStateRecurrent S.transition S.transition_row_sum x :=
    (sourceStateRecurrent_iff_actual_return S.transition S.transition_row_sum x).mpr (hrec x)
  refine ⟨?_, ?_, ?_⟩
  · intro μ hμ f g hf hg hg0
    obtain ⟨hfinite, hne, hInv⟩ := hμ
    have hh := sourceMarkov_recurrent_invariant_ratio_strongLaw S hirr hr μ hfinite hne hInv f g hf hg hg0
    rw [← hh.2]
    exact hh.1
  · intro hnull μ hμ f hf
    exact sourceMarkov_null_invariant_time_strongLaw S hirr hr hnull μ hμ.1 hμ.2.1 hμ.2.2 f hf
  · intro _ μ hprob hInv f hf
    have hh := sourceMarkov_probability_invariant_time_strongLaw S hirr hr μ hprob hInv f hf
    rw [← hh.2]
    exact hh.1

end ProSto.Markov
