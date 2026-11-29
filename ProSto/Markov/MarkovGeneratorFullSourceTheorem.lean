import ProSto.Markov.SourceMarkovUnboundedConditionalMean
import ProSto.Markov.CanonicalInitialRestrictionAndPowers
import ProSto.Markov.GeneratorMartingale

/-!
# Full source Markov-chain martingale theorem

Source: `ch-markov.tex:mark-mart`. Only the original primitive chain and
integrability for the explicit laws νP^n are inputs. The actual natural
filtration, unbounded conditional mean, and compensator integrability are
derived; the harmonic/subharmonic/superharmonic conclusions are independent.
-/
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace ProSto.Markov
variable {Ω E : Type*} [MeasurableSpace Ω] [Countable E]
  [MeasurableSpace E] [MeasurableSingletonClass E] [DecidableEq E]

/-- The explicit source row-vector/matrix product law νP^n. -/
def sourceMarkovMarginalLaw (S : SourceMarkovProcess Ω E) (n : ℕ) : Measure E :=
  Measure.sum (fun y => (∑' x, S.initialLaw x * countableKernelPower S.transition n x y) •
    Measure.dirac y)

theorem sourceMarkovMarginalLaw_eq_actual (S : SourceMarkovProcess Ω E) (n : ℕ) :
    sourceMarkovMarginalLaw S n = S.measure.map (fun ω => S.trajectory ω n) := by
  apply Measure.ext_of_singleton
  intro y
  rw [Measure.map_apply (sourceMarkovProcess_coordinate_measurable S n) (measurableSet_singleton y)]
  change (transitionRowMeasure (fun (_ : E) z =>
    ∑' x, S.initialLaw x * countableKernelPower S.transition n x z) y {y}) = _
  rw [source_transitionRowMeasure_singleton]
  exact (sourceMarkovProcess_marginal S n y).symm

omit [DecidableEq E] in
theorem sourceMarkovProcess_coordinate_adapted
    (S : SourceMarkovProcess Ω E) (n : ℕ) :
    Measurable[sourceMarkovProcessFiltration S n] (fun ω => S.trajectory ω n) := by
  have hm : Measurable[sourceMarkovProcessFiltration S n]
      (generalPathPrefix S.trajectory n) := comap_measurable _
  exact (measurable_pi_apply (Fin.last n)).comp hm

/-- All source conclusions, from original Markov hypotheses and L¹(νP^n). -/
theorem markovGenerator_full_source_theorem
    (S : SourceMarkovProcess Ω E) (f : E → ℝ)
    (hf : ∀ n, Integrable f (sourceMarkovMarginalLaw S n)) :
    letI : IsProbabilityMeasure S.measure := S.probability
    let X := fun n ω => S.trajectory ω n
    let Pf := sourceMarkovTransitionAverage S f
    Martingale (markovGeneratorCompensated X f Pf) (sourceMarkovProcessFiltration S) S.measure ∧
    markovGeneratorCompensated X f Pf 0 = 0 ∧
    (∀ n ω, f (X n ω) = f (X 0 ω) + markovGeneratorCompensated X f Pf n ω +
      ∑ k ∈ Finset.range n, markovGenerator f Pf (X k ω)) ∧
    (∀ n ω, f (X n ω) = f (X 0 ω) + markovGeneratorCompensated X f Pf n ω +
      ∫ t in (0 : ℝ)..(n : ℝ), markovGeneratorStaircase X f Pf ω t) ∧
    ((∀ x, Pf x = f x) → Martingale (fun n ω => f (X n ω))
      (sourceMarkovProcessFiltration S) S.measure) ∧
    ((∀ x, f x ≤ Pf x) → Submartingale (fun n ω => f (X n ω))
      (sourceMarkovProcessFiltration S) S.measure) ∧
    ((∀ x, Pf x ≤ f x) → Supermartingale (fun n ω => f (X n ω))
      (sourceMarkovProcessFiltration S) S.measure) := by
  let := S.probability
  let X := fun n ω => S.trajectory ω n
  let Pf := sourceMarkovTransitionAverage S f
  let ℱ := sourceMarkovProcessFiltration S
  have hfm : Measurable f := measurable_of_countable _
  have hPf : Measurable Pf := measurable_of_countable _
  have hi (n : ℕ) : Integrable (fun ω => f (X n ω)) S.measure := by
    have h := hf n
    rw [sourceMarkovMarginalLaw_eq_actual] at h
    exact (integrable_map_measure hfm.aestronglyMeasurable
      (sourceMarkovProcess_coordinate_measurable S n).aemeasurable).mp h
  have ha (n : ℕ) : Measurable[ℱ n] (X n) := sourceMarkovProcess_coordinate_adapted S n
  have hw (n : ℕ) : S.measure[fun ω => f (X (n + 1) ω) | ℱ n] =ᵐ[S.measure]
      fun ω => Pf (X n ω) := sourceMarkovProcess_condExp_integrable_next S n f (hi (n + 1))
  refine ⟨markovGeneratorCompensated_isMartingale S.measure ℱ X f Pf ha hfm hPf hi hw,
    ?_, ?_, markovGenerator_doobDecomposition X f Pf, ?_, ?_, ?_⟩
  · funext ω
    simp [markovGeneratorCompensated]
  · intro n ω
    dsimp [markovGeneratorCompensated]
    ring
  · exact markov_harmonic_isMartingale S.measure ℱ X f Pf ha hfm hi hw
  · exact markov_subharmonic_isSubmartingale S.measure ℱ X f Pf ha hfm hi hw
  · exact markov_superharmonic_isSupermartingale S.measure ℱ X f Pf ha hfm hi hw

end ProSto.Markov
