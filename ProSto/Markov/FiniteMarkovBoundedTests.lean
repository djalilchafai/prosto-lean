import ProSto.Markov.FiniteMarkovInvariantMean
import ProSto.Markov.MarkovGeneratorFullSourceTheorem

/-! Every original finite-state test is bounded and integrable. The actual
transition expectation and invariant integral equal their literal finite sums. -/
open MeasureTheory Classical
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {E Ω : Type*} [Fintype E] [DecidableEq E]
  [MeasurableSpace E] [MeasurableSingletonClass E] [MeasurableSpace Ω]

theorem finiteMarkov_test_bound (g : E → ℝ) : ∃ C : ℝ,0≤C ∧ ∀ x,|g x|≤C := by
  refine ⟨∑ x,|g x|,Finset.sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
  intro x
  exact Finset.single_le_sum (f := fun x : E => |g x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)

theorem finiteMarkov_test_memLp (μ : Measure E) [IsFiniteMeasure μ] (g : E → ℝ) (p : ℝ≥0∞) : MemLp g p μ := by
  obtain ⟨C,_,hC⟩ := finiteMarkov_test_bound g
  apply MemLp.of_bound (measurable_of_countable g).aestronglyMeasurable C
  exact Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hC x

theorem finiteMarkov_test_integrable (μ : Measure E) [IsFiniteMeasure μ] (g : E → ℝ) : Integrable g μ :=
  (finiteMarkov_test_memLp μ g 1).integrable (by norm_num)

theorem finiteMarkov_coordinate_memLp (S : SourceMarkovProcess Ω E) (g : E → ℝ) (n : ℕ) (p : ℝ≥0∞) :
    MemLp (fun ω => g (S.trajectory ω n)) p S.measure := by
  letI := S.probability
  obtain ⟨C,_,hC⟩ := finiteMarkov_test_bound g
  apply MemLp.of_bound ((measurable_of_countable g).comp (sourceMarkovProcess_coordinate_measurable S n)).aestronglyMeasurable C
  exact Filter.Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs,Function.comp_apply] using hC (S.trajectory ω n)

theorem finiteMarkov_coordinate_integrable (S : SourceMarkovProcess Ω E) (g : E → ℝ) (n : ℕ) :
    Integrable (fun ω => g (S.trajectory ω n)) S.measure := by
  letI := S.probability
  exact (finiteMarkov_coordinate_memLp S g n 1).integrable (by norm_num)

theorem finiteMarkovMean_eq_integral (μ : Measure E) (hμ : IsProbabilityMeasure μ) (g : E → ℝ) :
    finiteMarkovMean μ g=∫ x,g x ∂μ := by
  letI := hμ
  obtain ⟨C,hC,hg⟩ := finiteMarkov_test_bound g
  rw [ProSto.Appendices.sourceProbabilityMeasure_integral μ g C hC hg]
  simp only [finiteMarkovMean_apply,ProSto.Appendices.countablePairing,
    ProSto.Appendices.sourceProbabilityMass,tsum_fintype]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem finiteMarkov_transitionAverage_eq_operator (S : SourceMarkovProcess Ω E)
    (K : E → E → ℝ) (hK : ∀ x y,0≤K x y) (hrow : ∀ x,∑' y,K x y=1)
    (htransition : S.transition=realKernelENN K) (g : E → ℝ) :
    sourceMarkovTransitionAverage S g=finiteMarkovOperator K g := by
  ext x
  rw [sourceMarkovTransitionAverage,htransition]
  haveI : IsProbabilityMeasure (transitionRowMeasure (realKernelENN K) x) :=
    transitionRowMeasure_isProbability _ (sourcePeriodENN_rows K hK hrow) x
  rw [← finiteMarkovMean_eq_integral _ inferInstance g]
  simp only [finiteMarkovMean_apply,source_transitionRowMeasure_singleton,realKernelENN,
    ENNReal.toReal_ofReal (hK _ _),finiteMarkovOperator_apply]
  apply Finset.sum_congr rfl
  intro y _
  ring

end ProSto.Markov
