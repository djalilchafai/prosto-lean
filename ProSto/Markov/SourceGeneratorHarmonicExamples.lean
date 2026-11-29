import ProSto.Markov.SourceGeneratorMartingaleClauses
import ProSto.Markov.SourceAbsorptionLeastSolutions
import ProSto.Markov.SourceMatrixExpectation
import ProSto.Markov.SourceWrightFisherMarkov

/-! Original-space harmonic examples, French Markov lines 1363–1370. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E]
  [MeasurableSpace E] [MeasurableSingletonClass E]

/-- The real probability of ever reaching a closed target is bounded between
zero and one and is harmonic at every state, including the target itself. -/
theorem generator_closed_hit_probability_harmonic (S : SourceMarkovProcess Ω E) (F : Set E)
    (hF : sourceKernelClassClosed S.transition S.transition_row_sum F) :
    let a := fun x => (sourceFirstHitProbability S.transition S.transition_row_sum F x).toReal
    (∀ x, a x ∈ Icc 0 1) ∧ ∀ x, sourceMarkovTransitionAverage S a x = a x := by
  classical
  let a := fun x => (sourceFirstHitProbability S.transition S.transition_row_sum F x).toReal
  have H := absorption_full_source_theorem S.transition S.transition_row_sum F
  have hbound (x : E) : a x ∈ Icc 0 1 := ⟨ENNReal.toReal_nonneg,
    by simpa [a] using ENNReal.toReal_mono ENNReal.one_ne_top (H.probability_le_one x)⟩
  refine ⟨hbound,fun x => ?_⟩
  let μ := transitionRowMeasure S.transition x
  let : IsProbabilityMeasure μ := transitionRowMeasure_isProbability S.transition S.transition_row_sum x
  have hi : Integrable a μ := (integrable_const (1:ℝ)).mono' (measurable_of_countable a).aestronglyMeasurable
    (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (hbound y).1]; exact (hbound y).2)
  have hs := (countable_law_mean_hasSum μ a hi).tsum_eq.symm
  change (∫ y, a y ∂μ) = a x
  rw [hs]
  simpa only [μ,Measure.real_def,source_transitionRowMeasure_singleton,a,sub_eq_zero] using
    sub_eq_zero.mp (H.closed_probability_generator
      ((closedSet_iff_no_exit_edge _ S.transition_row_sum _).1 hF) x)

/-- A countable real state space with row mean equal to the current state
gives an integrable martingale in its original natural filtration. -/
theorem generator_identity_harmonic_martingale (A : Set ℝ) [Countable A]
    (S : SourceMarkovProcess Ω A) (hi : ∀ n, Integrable (fun ω => (S.trajectory ω n : ℝ)) S.measure)
    (hm : ∀ x, Integrable ((↑) : A → ℝ) (transitionRowMeasure S.transition x) ∧
      (∫ y : A, (y : ℝ) ∂transitionRowMeasure S.transition x) = x) :
    (∀ x : A, sourceMarkovTransitionAverage S ((↑) : A → ℝ) x = x) ∧
      Martingale (fun n ω => (S.trajectory ω n : ℝ)) (sourceMarkovProcessFiltration S) S.measure := by
  classical
  have he (x : A) : sourceMarkovTransitionAverage S ((↑) : A → ℝ) x = x := (hm x).2
  have hf := (generator_marginal_integrability_iff S ((↑) : A → ℝ)).2 hi
  exact ⟨he,(markovGenerator_full_source_theorem S _ hf).2.2.2.2.1 he⟩

/-- In the Wright–Fisher specialization the binomial row mean is the current
count, and the original count is consequently a martingale. -/
theorem generator_wright_fisher_identity_example {N : ℕ} [NeZero N]
    (S : SourceMarkovProcess Ω (Fin (N+1)))
    (hK : ∀ x y, S.transition x y = wrightFisherRow x {y}) :
    (∀ x, (∫ y : Fin (N+1), (y.val : ℝ) ∂transitionRowMeasure S.transition x) = x.val) ∧
      Martingale (fun n ω => ((S.trajectory ω n).val : ℝ)) (sourceMarkovProcessFiltration S) S.measure := by
  refine ⟨fun x => ?_,wrightFisher_chain_martingale S hK⟩
  have hrow : transitionRowMeasure S.transition x = wrightFisherRow x := by
    apply Measure.ext_of_singleton
    intro y
    rw [source_transitionRowMeasure_singleton,hK]
  have hlaw : HasLaw (fun y : Fin (N+1) => (y.val : ℝ))
      Bin(ℝ, N, wrightFisherFrequency x) (wrightFisherRow x) := by
    refine ⟨(measurable_of_countable _).aemeasurable,?_⟩
    rw [← wrightFisherRow_binomial x, Measure.map_map (measurable_of_countable (Nat.cast : ℕ → ℝ))
      (measurable_of_countable Fin.val)]
    rfl
  rw [hrow,integral_of_hasLaw_binomial hlaw]
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N))

end ProSto.Markov
