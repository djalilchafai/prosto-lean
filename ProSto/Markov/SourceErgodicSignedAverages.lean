import ProSto.Markov.LgnMarkovFullSourceTheorem
import ProSto.Markov.SourcePositiveAndNullExamples

/-! Chacon–Ornstein–Hopf in the notation of the source: signed original
time sums, nonzero denominator eventually, and actual state-space integrals. -/
open Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [Countable E] [MeasurableSpace E] [MeasurableSingletonClass E]
  [DecidableEq E] [MeasurableSpace Ω]

theorem ergodic_signed_ratio (S : SourceMarkovProcess Ω E)
    (hi : ∀ u v, sourceKernelLeads S.transition u v)
    (hr : ∀ x, sourceStateRecurrent S.transition S.transition_row_sum x)
    (μ : Measure E) (hinv : SourceInvariantMeasure S.transition μ)
    (f g : E → ℝ) (hf : Integrable f μ) (hg : Integrable g μ) (hzero : (∫ z, g z ∂μ) ≠ 0) :
    let A := fun (h : E → ℝ) (n : ℕ) (ω : Ω) => ∑ j ∈ Finset.range n, h (S.trajectory ω j)
    (∑' z, f z * (μ {z}).toReal)/(∑' z, g z * (μ {z}).toReal) =
        (∫ z, f z ∂μ)/(∫ z, g z ∂μ) ∧
    ∀ᵐ ω ∂S.measure, (∀ᶠ n in atTop, A g n ω ≠ 0) ∧
      Tendsto (fun n => A f n ω / A g n ω) atTop (𝓝 ((∫ z, f z ∂μ)/(∫ z, g z ∂μ))) := by
  intro A
  obtain ⟨hgfin,hgne,hgi⟩ := hinv
  obtain ⟨hlimit,heq⟩ := sourceMarkov_recurrent_invariant_ratio_strongLaw S hi hr μ hgfin hgne hgi f g hf hg hzero
  have hnn : ∀ᵐ ω ∂S.measure, ∀ᶠ n in atTop, A g n ω ≠ 0 := by
    obtain ⟨seed,hseed⟩ := sourceMeasure_has_positive_atom μ hgne
    apply sourceMarkov_ae_of_canonical_all_starts S seed (fun w => ∀ᶠ n in atTop, pathRewardSum g n w ≠ 0)
    intro x
    have hpos := invariantENNWeight_pos_of_irreducible S.transition (fun y => μ {y}) hgi
      ⟨seed,hseed⟩ hi x
    have hmean := mul_ne_zero (inv_ne_zero (ENNReal.toReal_pos hpos.ne' (hgfin x)).ne') hzero
    have lim := canonical_invariant_reward_per_visit_strongLaw S.transition S.transition_row_sum hi
      μ hgfin hgne hgi x (hr x) g hg
    filter_upwards [lim] with w hw
    filter_upwards [hw.eventually_ne hmean] with n hn
    exact fun he => hn (by simp [he])
  exact ⟨heq.symm,hnn.and hlimit⟩

theorem ergodic_null_and_positive_time_averages (S : SourceMarkovProcess Ω E)
    (hi : ∀ u v, sourceKernelLeads S.transition u v)
    (hr : ∀ x, sourceStateRecurrent S.transition S.transition_row_sum x) :
    let A := fun (f : E → ℝ) (n : ℕ) (ω : Ω) => (∑ j ∈ Finset.range n, f (S.trajectory ω j))/(n:ℝ)
    ((∀ x, chapterNullRecurrent S.transition S.transition_row_sum x) →
      ∀ (μ : Measure E), SourceInvariantMeasure S.transition μ → ∀ f : E → ℝ, Integrable f μ →
        ∀ᵐ ω ∂S.measure, Tendsto (fun n => A f n ω) atTop (𝓝 0)) ∧
    ((∀ x, chapterPositiveRecurrent S.transition S.transition_row_sum x) →
      ∀ (μ : Measure E), IsProbabilityMeasure μ → InvariantENNWeight S.transition (fun y => μ {y}) →
      ∀ f : E → ℝ, Integrable f μ →
        (∑' z, f z * (μ {z}).toReal) = ∫ z, f z ∂μ ∧
        ∀ᵐ ω ∂S.measure, Tendsto (fun n => A f n ω) atTop (𝓝 (∫ z, f z ∂μ))) := by
  intro A
  have hrec : CanonicalKernelRecurrent S.transition S.transition_row_sum :=
    fun x => (sourceStateRecurrent_iff_actual_return _ _ x).mp (hr x)
  have h := sourceMarkov_lgn_markov_full_source_theorem S hi hrec
  refine ⟨fun hn => h.2.1 (fun x => (hn x).2),?_⟩
  intro hp μ hm hμ f hf
  have he := source_integral_eq_weighted_tsum μ f hf
  refine ⟨he.symm,?_⟩
  rw [he]
  exact h.2.2 (fun x => (hp x).2) μ hm hμ f hf

end ProSto.Markov
